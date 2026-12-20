module

public import TriangleTrace.Horizontal
import Mathlib.Analysis.Fourier.AddCircle

/-! Laurent truncation on one period strip. After an exponential twist,
the vertical Fourier coefficients are independent of the real coordinate
by Cauchy's theorem. Growth at the two ends bounds the possible indices. -/

@[expose] public section
noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology Interval
open Complex (I)

namespace TriangleTrace.Strip

def rise (r : ℝ) (z : ℂ) := Complex.exp (r * z)

lemma rise_add (r : ℝ) (z w : ℂ) : rise r (z+w) = rise r z * rise r w := by
  rw [rise, mul_add, Complex.exp_add]; rfl

lemma rise_norm (r : ℝ) (z : ℂ) : ‖rise r z‖ = exp (r * z.re) := by
  simp [rise, Complex.norm_exp]

def Growth (F : ℂ → ℂ) (h a b : ℝ) := ∃ C : ℝ, ∀ z : ℂ, z.im ∈ Icc h (h+a) →
  1 ≤ |z.re| → ‖F z‖ ≤ C * exp (b * |z.re|)

def Band (h k : ℝ) := {z : ℂ | z.im ∈ Ioo h k}

lemma band_open (h k : ℝ) : IsOpen (Band h k) := isOpen_Ioo.preimage Complex.continuous_im

lemma band_connected (h k : ℝ) : IsPreconnected (Band h k) :=
  ((convex_Ioo h k).linear_preimage Complex.imCLM.toLinearMap).isPreconnected

variable {a b h s p : ℝ} {F : ℂ → ℂ}

private def moment (F : ℂ → ℂ) (h a r x : ℝ) :=
  ∫ y in h..h+a, rise (-r) (liftPoint x y) * F (liftPoint x y)

private lemma twisted_period {r : ℝ}
    (hs : ∀ x, F (liftPoint x (h+a)) = rise r (a*I) * F (liftPoint x h)) (t : ℝ) :
    rise (-r) (liftPoint t (h+a)) * F (liftPoint t (h+a)) =
      rise (-r) (liftPoint t h) * F (liftPoint t h) := by
  have he : rise (-r) (a*I) * rise r (a*I) = 1 := by
    rw [rise, rise, ← Complex.exp_add, Complex.ofReal_neg, neg_mul, neg_add_cancel,
      Complex.exp_zero]
  rw [hs, show liftPoint t (h+a) = liftPoint t h + a*I by unfold liftPoint; push_cast; ring,
    rise_add, mul_assoc, ← mul_assoc (rise _ (a*I)), he, one_mul]

private lemma vertical (ha : 0 < a) (hd : ∀ z : ℂ, z.im ∈ Icc h (h+a) → DifferentiableAt ℂ F z)
    {r : ℝ} (hs : ∀ x, F (liftPoint x (h+a)) = rise r (a*I) * F (liftPoint x h)) (x : ℝ) :
    moment F h a r x = moment F h a r 0 := by
  let G z := rise (-r) z * F z
  have hb (t) : G (liftPoint t (h+a)) = G (liftPoint t h) := twisted_period hs t
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    (liftPoint 0 h) (liftPoint x (h+a)) (by
      intro z hz
      have hz' : z.im ∈ Icc h (h+a) := by
        simpa only [lift_im, uIcc_of_le (le_add_of_nonneg_right ha.le)] using! hz.2
      exact ((show DifferentiableAt ℂ (rise (-r)) z by unfold rise; fun_prop).mul
        (hd _ hz')).differentiableWithinAt)
  have he' : (I:ℂ) * moment F h a r x = I * moment F h a r 0 := by
    apply sub_eq_zero.mp
    simpa only [lift_re, lift_im, ← liftPoint.eq_def, hb, sub_self, zero_add, smul_eq_mul]
      using! he
  exact mul_left_cancel₀ Complex.I_ne_zero he'

private lemma vanish (ha : 0 < a) (hg : Growth F h a b) {r : ℝ} (hr : b < |r|)
    (he : ∀ x, moment F h a r x = moment F h a r 0) : moment F h a r 0 = 0 := by
  obtain ⟨C, hc⟩ := hg
  have ht := ((Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hr))).const_mul C).mul_const a
  simp only [mul_zero, zero_mul, Function.comp_apply, id] at ht
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht₁
  obtain ⟨x, hx, hxt⟩ : ∃ x : ℝ, |x| = t ∧ r*x = |r| * t := by
    rcases le_total 0 r with hr | hr
    · exact ⟨t, abs_of_nonneg (by linarith), by rw [abs_of_nonneg hr]⟩
    · exact ⟨-t, by rw [abs_neg, abs_of_nonneg (by linarith)], by rw [abs_of_nonpos hr]; ring⟩
  rw [← he x, moment]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := C * exp ((b-|r|)*t)) ?_) (by rw [add_sub_cancel_left, abs_of_pos ha])
  intro y hy
  rw [uIoc_of_le (le_add_of_nonneg_right ha.le)] at hy
  rw [norm_mul, rise_norm, lift_re]
  have hxy := hc (liftPoint x y) (by rw [lift_im]; exact Ioc_subset_Icc_self hy)
    (by rwa [lift_re, hx])
  refine (mul_le_mul_of_nonneg_left hxy (exp_pos _).le).trans_eq ?_
  rw [lift_re, hx, mul_left_comm, ← exp_add, neg_mul, hxt]; congr 2; ring

private lemma twist (hp : p*a = π) (n : ℤ) (s : ℝ) :
    rise (s+2*n*p) (a*I) = rise s (a*I) := by
  simp only [rise, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast, add_mul, Complex.exp_add]
  rw [show (2:ℂ) * n * p * (a*I) = n * (2*π*I) by rw [← hp, Complex.ofReal_mul]; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem truncate (ha : 0 < a) (hp : p*a = π)
    (hd : ∀ z : ℂ, z.im ∈ Icc h (h+a) → DifferentiableAt ℂ F z)
    (hs : ∀ x, F (liftPoint x (h+a)) = rise s (a*I) * F (liftPoint x h))
    (hg : Growth F h a b) (S : Finset ℤ) (hS : ∀ n ∉ S, b < |s+2*(n:ℤ)*p|) :
    ∃ c : ℤ → ℂ, ∀ z : ℂ, z.im ∈ Ioc h (h+a) → F z = ∑ n ∈ S, c n * rise (s+2*n*p) z := by
  have : Fact (0 < a) := ⟨ha⟩
  let r (n : ℤ) := s+2*n*p
  have he (n : ℤ) := vertical (r := r n) ha hd (fun x => by rw [hs, twist hp])
  let c (n : ℤ) : ℂ := (1 / (a:ℂ)) * moment F h a (r n) 0
  refine ⟨c, fun z hz => ?_⟩
  let x := z.re
  let g y := rise (-s) (liftPoint x y) * F (liftPoint x y)
  have ge : g h = g (h+a) := (twisted_period hs x).symm
  have gc : ContinuousOn g (Icc h (h+a)) := by
    intro y hy
    have h₁ : ContinuousAt (liftPoint x) y := by unfold liftPoint; fun_prop
    have h₂ : ContinuousAt (rise (-s)) (liftPoint x y) := by unfold rise; fun_prop
    exact ((h₂.comp h₁).mul ((hd _ (by rwa [lift_im])).continuousAt.comp h₁)).continuousWithinAt
  let G : C(AddCircle a, ℂ) := ⟨_, AddCircle.liftIoc_continuous ge gc⟩
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpa : (p:ℂ)*a = π := by exact_mod_cast hp
  have hm (n : ℤ) : AddCircle.fourierCoeff G n = c n * rise (2*n*p) x := by
    change AddCircle.fourierCoeff (AddCircle.liftIoc a h g) n = _
    rw [AddCircle.fourierCoeff_liftIoc_eq, AddCircle.fourierCoeffOn_eq_integral,
      add_sub_cancel_left, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
    unfold c
    rw [← he n x, mul_assoc, moment, ← intervalIntegral.integral_mul_const]
    congr 1
    apply intervalIntegral.integral_congr
    intro y _
    simp only [smul_eq_mul, AddCircle.fourier_coe_apply, g, r, rise, liftPoint]
    rw [← mul_assoc, mul_right_comm _ (F _), ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    rw [← hpa]; field_simp; ring
  have hfin (n) (hn : n ∉ S) : AddCircle.fourierCoeff G n = 0 := by
    rw [hm, show c n = 0 by unfold c; rw [vanish ha hg (hS n hn) (he n), mul_zero], zero_mul]
  have hG := (AddCircle.hasSum_fourier_series_apply_of_summable (f := G)
    (summable_of_ne_finset_zero hfin) (z.im : AddCircle a)).tsum_eq.symm
  rw [tsum_eq_sum (s := S) (fun n hn => by rw [hfin n hn, zero_smul])] at hG
  have hz' : G (z.im : AddCircle a) = rise (-s) z * F z := by
    change AddCircle.liftIoc a h g ↑z.im = _
    rw [AddCircle.liftIoc_coe_apply hz]; simp [g, liftPoint, x]
  apply mul_left_cancel₀ (show rise (-s) z ≠ 0 from Complex.exp_ne_zero _)
  rw [← hz', hG, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [smul_eq_mul, hm, AddCircle.fourier_coe_apply, mul_assoc, mul_left_comm (rise (-s) _)]
  simp only [rise, ← Complex.exp_add]
  congr 2
  conv_rhs => rw [← z.re_add_im]
  unfold x
  push_cast
  rw [← hpa]; field_simp; ring

end TriangleTrace.Strip
