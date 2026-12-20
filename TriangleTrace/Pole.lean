module

public import TriangleTrace.Parity
import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Removing the pole of coth(z/2) and applying the parity calculation
to A(z) and its reflection in the imaginary axis. -/

@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology ComplexConjugate
open Complex (I)

namespace TriangleTrace.Strip

def cotH (z : ℂ) := (Complex.exp z + 1) / (Complex.exp z - 1)

def K (p : ℝ) (z : ℂ) := dslope (fun w : ℂ => Complex.sinh (p*w)) 0 z *
  (Complex.exp z + 1) / dslope Complex.exp 0 z

def mirror (A : ℂ → ℂ) (z : ℂ) := conj (A (-conj z))

def joined (p : ℝ) (A B : ℂ → ℂ) (z : ℂ) := K p z * A z * B (-z)

variable {a p : ℝ} {A B : ℂ → ℂ} {ε η : ℂ} {z : ℂ}

lemma neg_cotH (z : ℂ) : cotH (-z) = -cotH z := by
  unfold cotH
  rw [Complex.exp_neg, ← one_div, div_add_one (Complex.exp_ne_zero _),
    div_sub_one (Complex.exp_ne_zero _), div_div_div_cancel_right₀ (Complex.exp_ne_zero _),
    add_comm, ← neg_sub, div_neg]

lemma exp_ne (hz : z ∈ Band (-π) π) (hn : z ≠ 0) : Complex.exp z - 1 ≠ 0 := by
  intro he
  exact hn (Complex.exp_inj_of_neg_pi_lt_of_le_pi hz.1 hz.2.le (by simp [pi_pos]) (by simp [pi_pos.le])
    ((sub_eq_zero.mp he).trans Complex.exp_zero.symm))

lemma K_zero (p : ℝ) : K p 0 = 2 * (p:ℂ) := by
  have h := ((Complex.hasDerivAt_sinh (p * (0:ℂ))).comp (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).const_mul (p:ℂ)))
  simp only [Function.comp_def] at h
  rw [K, dslope_same, dslope_same, h.deriv, (Complex.hasDerivAt_exp _).deriv]
  simp; ring

lemma K_eq (p : ℝ) (hn : z ≠ 0) : K p z = Complex.sinh (p*z) * cotH z := by
  rw [K, dslope_of_ne _ hn, dslope_of_ne _ hn, slope_def_field, slope_def_field,
    mul_zero, Complex.sinh_zero, sub_zero, Complex.exp_zero, sub_zero, div_mul_eq_mul_div,
    div_div_div_cancel_right₀ hn, cotH, mul_div_assoc]

lemma K_neg (p : ℝ) (z : ℂ) : K p (-z) = K p z := by
  by_cases h : z = 0
  · simp [h]
  rw [K_eq p (neg_ne_zero.mpr h), K_eq p h, mul_neg, Complex.sinh_neg, neg_cotH, neg_mul_neg]

lemma K_analytic (p : ℝ) (hz : z ∈ Band (-π) π) : AnalyticAt ℂ (K p) z := by
  have he : dslope Complex.exp 0 z ≠ 0 := by
    by_cases hn : z = 0
    · rw [hn, dslope_same, (Complex.hasDerivAt_exp _).deriv, Complex.exp_zero]; exact one_ne_zero
    rw [dslope_of_ne _ hn, slope_def_field, sub_zero, Complex.exp_zero]
    exact div_ne_zero (exp_ne hz hn) hn
  have hs : AnalyticAt ℂ (fun w : ℂ => Complex.sinh (p*w)) z := by
    exact (show Differentiable ℂ (fun w : ℂ => Complex.sinh (p*w)) by fun_prop).analyticAt z
  have hx : AnalyticAt ℂ Complex.exp z := by fun_prop
  exact ((hs.dslope _).mul (hx.add analyticAt_const)).div (hx.dslope _) he

private lemma cotH_bound (hz : 1 ≤ |z.re|) : ‖cotH z‖ ≤ 3 := by
  have h (w : ℂ) (hw : 1 ≤ w.re) : ‖cotH w‖ ≤ 3 := by
    have hu : 2 ≤ ‖Complex.exp w‖ := by rw [Complex.norm_exp]; linarith [add_one_le_exp w.re]
    have hd := norm_sub_norm_le (Complex.exp w) 1
    have hn := norm_add_le (Complex.exp w) 1
    rw [norm_one] at hd hn
    rw [cotH, norm_div, div_le_iff₀ (by linarith)]
    linarith
  rcases le_abs.mp hz with h₁|h₂
  · exact h _ h₁
  · simpa only [neg_cotH, norm_neg] using h (-z) (by rw [Complex.neg_re]; linarith)

private lemma K_bound (hp : 0 < p) (hz : 1 ≤ |z.re|) : ‖K p z‖ ≤ 3 * exp (p*|z.re|) := by
  have hn : z ≠ 0 := by intro he; norm_num [he] at hz
  have h₁ : ‖Complex.exp (p*z)‖ ≤ exp (p*|z.re|) := by
    rw [← rise.eq_def, rise_norm]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le)
  have h₂ : ‖Complex.exp (-(p*z))‖ ≤ exp (p*|z.re|) := by
    rw [← mul_neg, ← rise.eq_def, rise_norm, Complex.neg_re]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs _) hp.le)
  have hs : ‖Complex.sinh (p*z)‖ ≤ exp (p*|z.re|) := by
    rw [Complex.sinh, norm_div, Complex.norm_ofNat]
    linarith [norm_sub_le (Complex.exp (p*z)) (Complex.exp (-(p*z)))]
  rw [K_eq p hn, norm_mul, mul_comm (3:ℝ)]
  exact mul_le_mul hs (cotH_bound hz) (norm_nonneg _) (exp_pos _).le

structure Gate (a : ℝ) (ε : ℂ) (A : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ A (Band (-a) π)
  growth : Growth A (-a/2) a 1
  shift : ∀ z : ℂ, z.im = -a/2 → cotH (z+a*I) * A (z+a*I) = ε * A z

lemma Gate.reflected (h : Gate a ε A) (hs : ε = 1 ∨ ε = -1) : Gate a (-ε) (mirror A) := by
  constructor
  · refine DifferentiableOn.analyticOnNhd ?_ (band_open _ _)
    intro z hz
    have ha := (h.analytic (-conj z) (by simpa [Band] using hz)).differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    have hd := (ha.comp (conj z) (differentiableAt_id.neg)).conj_conj
    rw [starRingEnd_self_apply] at hd
    exact hd
  · obtain ⟨C, hc⟩ := h.growth
    refine ⟨C, fun z hz hr => ?_⟩
    simpa [mirror] using hc (-conj z) (by simpa using hz) (by simpa using hr)
  · intro z hz
    have ht := congrArg (conj : ℂ → ℂ) (h.shift (-conj z) (by simpa using hz))
    have he : conj ε = ε := by rcases hs with rfl|rfl <;> simp
    have he' : -conj z + a*I = -conj (z+a*I) := by simp; ring
    have hc (w : ℂ) : conj (cotH (-conj w)) = -cotH w := by
      rw [neg_cotH, map_neg]; simp [cotH, Complex.exp_conj]
    rw [he', map_mul, map_mul, he, hc, neg_mul, neg_eq_iff_eq_neg] at ht
    rw [mirror, mirror, neg_mul, ht]

lemma joined_channel (ha : a ∈ Ioo (0 : ℝ) π) (hp : p*a = π) (hp' : 1 < p)
    (hA : Gate a ε A) (hB : Gate a η B) (hs : η^2 = 1) :
    Channel (joined p A B) a p (ε*η) := by
  refine ⟨fun z hz => ?_, ?_, fun z hz => ?_⟩
  · have hb : -z ∈ Band (-a) π := ⟨by rw [Complex.neg_im]; linarith [hz.2, ha.2],
      by rw [Complex.neg_im]; linarith [hz.1, ha.2]⟩
    exact ((K_analytic p ⟨by linarith [hz.1, ha.2], hz.2.trans ha.2⟩).mul
      (hA.analytic _ ⟨hz.1, hz.2.trans ha.2⟩)).mul
        ((hB.analytic _ hb).comp (f := fun z => -z) (by fun_prop))
  · obtain ⟨C,hc⟩ := hA.growth
    obtain ⟨D,hd⟩ := hB.growth
    refine ⟨3*C*D, fun z hz hr => ?_⟩
    have h := hd (-z) (by rw [Complex.neg_im]; constructor <;> linarith [hz.1, hz.2])
      (by simpa using hr)
    rw [Complex.neg_re, abs_neg] at h
    have h' := hc z hz hr
    rw [joined, norm_mul, norm_mul]
    have h₁ := mul_le_mul (K_bound (by linarith : 0 < p) hr) h' (norm_nonneg _) (by positivity)
    exact (mul_le_mul h₁ h (norm_nonneg _) ((mul_nonneg (norm_nonneg _)
      (norm_nonneg _)).trans h₁)).trans_eq (by
        rw [show (p+2)*|z.re| = p*|z.re|+1*|z.re|+1*|z.re| by ring, exp_add, exp_add]
        ring)
  · let w := z+a*I
    have hw : w.im = a/2 := by simp [w, hz]; ring
    have hn : z ≠ 0 := by intro he; rw [he, Complex.zero_im] at hz; linarith [ha.1]
    have hn' : w ≠ 0 := by intro he; rw [he, Complex.zero_im] at hw; linarith [ha.1]
    have ht := hB.shift (-w) (by rw [Complex.neg_im, hw, neg_div])
    rw [show -w+a*I = -z by unfold w; ring, neg_cotH] at ht
    have hsinh : Complex.sinh (p*w) = -Complex.sinh (p*z) := by
      rw [show (p:ℂ)*w = p*z + π*I by rw [← hp, Complex.ofReal_mul]; unfold w; ring,
        Complex.sinh_add_pi_mul_I]
    change joined p A B w = _
    have h₁ : cotH w * A w = ε * A z := hA.shift z hz
    have h₂ : B (-w) = η * (-cotH z * B (-z)) := by rw [ht, ← mul_assoc, ← sq, hs, one_mul]
    rw [joined, joined, K_eq p hn', K_eq p hn, hsinh, h₂, mul_assoc _ (cotH w), h₁]; ring

lemma identity (A : ℂ → ℂ) (p : ℝ) (x : ℝ) : ‖joined p A A x‖ ^ 2 =
    ‖joined p (mirror A) A x‖ * ‖joined p (mirror A) A (-x)‖ := by
  simp only [joined, mirror, map_neg, Complex.conj_ofReal, neg_neg, norm_mul, Complex.norm_conj,
    K_neg]; ring

end TriangleTrace.Strip
