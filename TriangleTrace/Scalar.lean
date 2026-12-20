module

public import TriangleTrace.Pole
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! A scalar corner transform. No boundary regularity of the transform
on the real axis is assumed. The shift equation supplies continuation. -/

@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology ComplexConjugate
open Complex (I)

namespace TriangleTrace.Strip

def Mild (H : ℂ → ℂ) := ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
  ∀ z : ℂ, z.im ∈ Icc δ (π-δ) → ‖H z‖ ≤ C * (exp (-z.re) + exp (-z.re/2))

structure Scalar (a : ℝ) (ε : ℂ) (H : ℂ → ℂ) : Prop where
  angle : a ∈ Ioo (0:ℝ) π
  sign : ε = 1 ∨ ε = -1
  analytic : AnalyticOnNhd ℂ H (Band 0 π)
  growth : Mild H
  real : ∀ z ∈ Band 0 π, H (π*I + conj z) = conj (H z)
  rule : ∀ z ∈ Band 0 (π-a), (Complex.exp z - 1) * H z =
    ε * ((Complex.exp (z+a*I) + 1) * H (z+a*I))

def continuation (a : ℝ) (ε : ℂ) (H : ℂ → ℂ) (z : ℂ) :=
  if 0 < z.im then (Complex.exp z - 1) * H z
  else ε * ((Complex.exp (z+a*I) + 1) * H (z+a*I))

variable {a p : ℝ} {H A : ℂ → ℂ} {ε : ℂ} {z : ℂ}

namespace Scalar

variable (h : Scalar a ε H)
include h

lemma sq : ε^2 = 1 := by rcases h.sign with rfl|rfl <;> norm_num

lemma lower (hz : z.im < π-a) : continuation a ε H z =
    ε * ((Complex.exp (z+a*I) + 1) * H (z+a*I)) := by
  unfold continuation; split_ifs with he
  · exact h.rule _ ⟨he,hz⟩
  · rfl

lemma shift (hz : z ∈ Band (-a) (π-a)) :
    cotH (z+a*I) * continuation a ε H (z+a*I) = ε * continuation a ε H z := by
  have hw : (z+a*I).im ∈ Ioo (0:ℝ) π := by
    simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
    constructor <;> linarith [hz.1,hz.2]
  have hn := exp_ne (z := z+a*I) ⟨(neg_lt_zero.mpr pi_pos).trans hw.1, hw.2⟩
    (fun he => by rw [he, Complex.zero_im] at hw; exact lt_irrefl _ hw.1)
  rw [h.lower hz.2, ← mul_assoc ε, ← pow_two, h.sq, one_mul, continuation, ite_eq_left hw.1,
    cotH, ← mul_assoc, div_mul_cancel₀ _ hn]

private lemma smooth : AnalyticOnNhd ℂ (continuation a ε H) (Band (-a) π) := by
  apply DifferentiableOn.analyticOnNhd _ (band_open _ _)
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  by_cases hu : 0 < z.im
  · apply (((Complex.differentiable_exp z).sub_const 1).mul
      (h.analytic z ⟨hu,hz.2⟩).differentiableAt).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hu)] with w hw
    exact ite_eq_left hw
  have hl : z.im < π-a := by linarith [h.angle.2]
  have hd := (h.analytic (z+a*I) (by
    simp only [Band, mem_ofPred_eq, Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
    constructor <;> linarith [hz.1])).differentiableAt
  have ht : DifferentiableAt ℂ (fun w : ℂ => w+a*I) z := by fun_prop
  apply ((((Complex.differentiable_exp _).comp z ht).add_const 1).mul (hd.comp z ht) |>.const_mul ε).congr_of_eventuallyEq
  filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds hl)] with w hw
  exact h.lower hw

lemma gate : Gate a ε (continuation a ε H) := by
  obtain ⟨ha,hπ⟩ := h.angle
  refine ⟨h.smooth, ?_, fun z hz => h.shift ⟨by linarith, by linarith⟩⟩
  let δ := min (a/2) ((π-a)/2)
  obtain ⟨C,hC,hb⟩ := h.growth δ (by unfold δ; positivity)
  have hl : δ ≤ a/2 := min_le_left _ _
  have hr : δ ≤ (π-a)/2 := min_le_right _ _
  refine ⟨4*C, fun z hz _ => ?_⟩
  have bound (w : ℂ) (hw : w.im ∈ Icc δ (π-δ)) :
      (‖Complex.exp w‖+1) * ‖H w‖ ≤ 4*C * exp (1*|w.re|) := by
    refine (mul_le_mul_of_nonneg_left (hb w hw) (by positivity)).trans ?_
    rw [Complex.norm_exp, one_mul, mul_left_comm, show 4*C = C*4 by ring, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    rw [add_mul, one_mul, mul_add, ← exp_add, ← exp_add, add_neg_cancel, exp_zero]
    have h₁ := le_abs_self w.re
    have h₂ := neg_le_abs w.re
    linarith [one_le_exp (abs_nonneg w.re), exp_le_exp.mpr h₂,
      exp_le_exp.mpr (show w.re + -w.re/2 ≤ |w.re| by linarith),
      exp_le_exp.mpr (show -w.re/2 ≤ |w.re| by linarith)]
  by_cases hu : (π-a)/2 ≤ z.im
  · rw [continuation, ite_eq_left (by linarith), norm_mul]
    exact (mul_le_mul_of_nonneg_right (by simpa using norm_sub_le (Complex.exp z) 1)
      (norm_nonneg _)).trans (bound z ⟨by linarith, by linarith [hz.2]⟩)
  have hw : (z+a*I).im ∈ Icc δ (π-δ) := by
    simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
    constructor <;> linarith [hz.1]
  have hn : ‖ε‖ = 1 := by rcases h.sign with rfl|rfl <;> simp
  rw [h.lower (by linarith), norm_mul, hn, one_mul, norm_mul]
  have he := bound (z+a*I) hw
  simp only [Complex.add_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero] at he
  exact (mul_le_mul_of_nonneg_right (by simpa using norm_add_le (Complex.exp (z+a*I)) 1)
    (norm_nonneg _)).trans he

lemma nonzero (hU : ∀ z ∈ Band (-a) a, continuation a ε H z ≠ 0)
    (hz : z ∈ Band 0 π) : continuation a ε H z ≠ 0 := by
  have ha := h.angle.1
  obtain ⟨n,hn⟩ := exists_nat_gt (z.im/a)
  replace hn := (div_lt_iff₀ ha).mp hn
  induction n generalizing z with
  | zero => simp only [Nat.cast_zero,zero_mul] at hn; linarith [hz.1]
  | succ n ih =>
    by_cases hb : z.im < a
    · exact hU _ ⟨by linarith [hz.1],hb⟩
    let w := z-a*I
    have hw : w.im = z.im-a := by simp [w]
    have hm : w ∈ Band (-a) (π-a) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have he := h.shift hm
    rw [show w+a*I = z from sub_add_cancel ..] at he
    intro hn'
    rw [hn',mul_zero,eq_comm,mul_eq_zero] at he
    have hn₁ := he.resolve_left (by rcases h.sign with rfl|rfl <;> simp)
    rcases lt_or_ge 0 w.im with h₁|h₂
    · exact ih ⟨h₁,by linarith [hm.2]⟩ (by push_cast at hn; linarith) hn₁
    · exact hU w ⟨hm.1, by linarith⟩ hn₁

end Scalar

lemma Gate.unique (h : Gate a ε A) (ha : 0 < a) (hp : 1 < p)
    (hu : ∀ z ∈ Band (-a) a, joined p A A z = 0) : ∀ z ∈ Band (-a) π, A z = 0 := by
  have hz : (0:ℂ) ∈ Band (-a) π := by simp [Band,ha,pi_pos]
  have hk := (K_analytic p (z := 0) (by simp [Band,pi_pos])).continuousAt.eventually_ne
    (show K p 0 ≠ 0 by rw [K_zero]; exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)))
  suffices ∀ᶠ z in 𝓝 (0:ℂ), A z = 0 from fun _ hw => h.analytic.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (band_connected _ _) hz this hw
  rcases (h.analytic 0 hz).eventually_eq_zero_or_eventually_ne_zero with he|he
  · exact he
  exfalso
  have ht : Tendsto (fun z : ℂ => -z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0:ℂ)).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    · filter_upwards [self_mem_nhdsWithin] with w hw using neg_ne_zero.mpr hw
  obtain ⟨w,h₁,h₂,h₃,h₄⟩ := (he.and ((ht.eventually he).and ((hk.and
    ((band_open (-a) a).eventually_mem (show (0:ℂ) ∈ Band (-a) a by simp [Band,ha]))).filter_mono
    nhdsWithin_le_nhds))).exists
  exact mul_ne_zero (mul_ne_zero h₃ h₁) h₂ (hu w h₄)

end TriangleTrace.Strip
