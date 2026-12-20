module

public import TriangleTrace.Horizontal
public import TriangleTrace.Contour
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Holomorphic integrands and their upper boundary values. In particular,
`1 - z` approaches the negative real axis from below when `x > 1`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open Complex (I)
open scoped ComplexConjugate Topology

namespace TriangleTrace

def logF (a b c : ℝ) (z : ℂ) : ℂ := logScale a b c + ((a : ℂ) - 1) * Complex.log z +
  ((b : ℂ) - 1) * Complex.log (1 - z)

def analyticBracket (a b c y : ℝ) (z : ℂ) : ℂ :=
  Complex.log (z - y) + (logF a b c z + log (scWeight a b c y)) / 2

def integrand (a b c y : ℝ) (z : ℂ) : ℂ := Complex.exp (logF a b c z) * analyticBracket a b c y z

def phase (a b x : ℝ) : ℝ := if x < 0 then a - 1 else if x < 1 then 0 else 1 - b

def direction (a b x : ℝ) : ℂ := if x < 0 then ray a else if x < 1 then 1 else conj (ray b)

variable {a b c x y : ℝ}

lemma weight_pos (a b c x : ℝ) : 0 < scWeight a b c x := exp_pos _

lemma kernel_expand (a b c : ℝ) (hxy : x ≠ y) :
    lineKernel (scWeight a b c) (x,y) = log |x - y| +
      (log (scWeight a b c x) + log (scWeight a b c y)) / 2 := by
  have hp := mul_pos (weight_pos a b c x) (weight_pos a b c y)
  rw [lineKernel, log_mul (abs_pos.mpr (sub_ne_zero.mpr hxy)).ne' (Real.sqrt_pos.mpr hp).ne',
    log_sqrt hp.le, log_mul (weight_pos a b c x).ne' (weight_pos a b c y).ne']

lemma logF_diff (a b c : ℝ) (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ (logF a b c) z := by
  have h₁ : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inr hz.ne')
  have h₂ : 1 - z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inr (by simp [hz.ne']))
  exact (((Complex.differentiableAt_log h₁).const_mul _).const_add _).add
    ((((hasDerivAt_id' z).differentiableAt.const_sub 1).clog h₂).const_mul _)

lemma integrand_diff (a b c y : ℝ) (z : ℂ) (hz : 0 < z.im) :
    DifferentiableAt ℂ (integrand a b c y) z := by
  have h : z - y ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inr (by simp [hz.ne']))
  have hd := logF_diff a b c z hz
  exact hd.cexp.mul ((((hasDerivAt_id' z).differentiableAt.sub_const (y : ℂ)).clog h).add
    ((hd.add_const _).div_const _))

lemma lift_limit (x : ℝ) : Tendsto (liftPoint x) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
  have hc : Continuous (liftPoint x) := by unfold liftPoint; fun_prop
  simpa [liftPoint] using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto

lemma lift_upper (x : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (liftPoint x t).im := by
  filter_upwards [self_mem_nhdsWithin] with t ht using by simpa using mem_Ioi.mp ht

variable {F : ℝ → ℂ}

private lemma upper_log (hx : x ≠ 0) (hf : Tendsto F (𝓝[>] 0) (𝓝 (x : ℂ)))
    (hu : ∀ᶠ t in 𝓝[>] 0, 0 < (F t).im) :
    Tendsto (fun t => Complex.log (F t)) (𝓝[>] 0)
      (𝓝 ((log |x| : ℂ) + if x < 0 then (π : ℂ) * I else 0)) := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · have ht : Tendsto F (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] (x : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hf, hu.mono fun _ h => h.le⟩
    rw [ite_eq_left hn]
    simpa [Function.comp_def] using
      (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := x) hn rfl).comp ht
  · rw [ite_eq_right hp.not_gt, add_zero, abs_of_pos hp, Complex.ofReal_log hp.le]
    exact hf.clog (Complex.mem_slitPlane_iff.mpr (.inl hp))

private lemma lower_log (hx : x ≠ 1) (hf : Tendsto F (𝓝[>] 0) (𝓝 (x : ℂ)))
    (hp' : ∀ᶠ t in 𝓝[>] 0, 0 < (F t).im) :
    Tendsto (fun t => Complex.log (1 - F t)) (𝓝[>] 0)
      (𝓝 ((log |1 - x| : ℂ) - if x < 1 then 0 else (π : ℂ) * I)) := by
  have ht : Tendsto (fun t => 1 - F t) (𝓝[>] 0) (𝓝 ((1 - x : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    exact hf.const_sub _
  rcases lt_or_gt_of_ne hx with hp | hn
  · rw [ite_eq_left hp, sub_zero, abs_of_pos (sub_pos.mpr hp), Complex.ofReal_log (sub_nonneg.mpr hp.le)]
    exact ht.clog (Complex.mem_slitPlane_iff.mpr (.inl (sub_pos.mpr hp)))
  · have hu : Tendsto (fun t => 1 - F t) (𝓝[>] 0)
        (𝓝[{z : ℂ | z.im < 0}] ((1 - x : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
      filter_upwards [hp'] with t ht using by simpa using ht
    rw [ite_eq_right hn.not_gt]
    simpa only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs] using
      (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
        (z := ((1 - x : ℝ) : ℂ)) (sub_neg.mpr hn) rfl).comp hu

private lemma logF_limit (a b c : ℝ) (hx : x ≠ 0) (hx' : x ≠ 1)
    (hf : Tendsto F (𝓝[>] 0) (𝓝 (x : ℂ))) (hu : ∀ᶠ t in 𝓝[>] 0, 0 < (F t).im) :
    Tendsto (fun t => logF a b c (F t)) (𝓝[>] 0)
      (𝓝 (log (scWeight a b c x) + (π : ℂ) * phase a b x * I)) := by
  convert! (((upper_log hx hf hu).const_mul ((a : ℂ) - 1)).const_add (logScale a b c : ℂ)).add
    ((lower_log hx' hf hu).const_mul ((b : ℂ) - 1)) using 2
  rw [scWeight, log_exp, logFactors, phase]
  split_ifs with h h' h' <;> first | linarith | (push_cast; ring)

private lemma exp_ray (a : ℝ) : Complex.exp ((π : ℂ) * ((a : ℂ) - 1) * I) = ray a := by
  rw [mul_sub, mul_one, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_mul_I,
    ray, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul]
  ring

lemma derivative_approach (a b c : ℝ) (hx : x ≠ 0) (hx' : x ≠ 1)
    (hf : Tendsto F (𝓝[>] 0) (𝓝 (x : ℂ))) (hu : ∀ᶠ t in 𝓝[>] 0, 0 < (F t).im) :
    Tendsto (fun t => Complex.exp (logF a b c (F t))) (𝓝[>] 0)
      (𝓝 ((scWeight a b c x : ℂ) * direction a b x)) := by
  have h := (logF_limit a b c hx hx' hf hu).cexp
  rw [Complex.exp_add, ← Complex.ofReal_exp, exp_log (weight_pos ..)] at h
  suffices Complex.exp ((π : ℂ) * phase a b x * I) = direction a b x by rwa [this] at h
  unfold phase direction
  split_ifs
  · rw [Complex.ofReal_sub, Complex.ofReal_one, exp_ray]
  · simp
  · rw [← exp_ray b, ← Complex.exp_conj, map_mul, map_mul, map_sub, map_one,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub, Complex.ofReal_one]
    congr 1
    ring

lemma derivative_limit (a b c : ℝ) (hx : x ≠ 0) (hx' : x ≠ 1) :
    Tendsto (fun t => Complex.exp (logF a b c (liftPoint x t))) (𝓝[>] 0)
      (𝓝 ((scWeight a b c x : ℂ) * direction a b x)) :=
  derivative_approach a b c hx hx' (lift_limit x) (lift_upper x)

lemma integrand_limit (a b c : ℝ) (hx : x ≠ 0) (hx' : x ≠ 1) (hxy : x ≠ y) :
    Tendsto (fun t => integrand a b c y (liftPoint x t)) (𝓝[>] 0)
      (𝓝 ((scWeight a b c x : ℂ) *
        (direction a b x * bracket (scWeight a b c) (phase a b x) (x,y)))) := by
  have ht := upper_log (sub_ne_zero.mpr hxy) (lift_limit _) (lift_upper _)
  have he (t : ℝ) : liftPoint (x - y) t = liftPoint x t - y := by
    rw [liftPoint, liftPoint, Complex.ofReal_sub]; ring
  simp_rw [he, sub_neg] at ht
  rw [← mul_assoc]
  apply (derivative_limit a b c hx hx').mul
  have h := logF_limit a b c hx hx' (lift_limit _) (lift_upper _)
  convert! ht.add ((h.add_const (log (scWeight a b c y) : ℂ)).div_const 2) using 2
  rw [bracket, kernel_expand a b c hxy, halfI, jump]
  split_ifs <;> push_cast <;> ring

end TriangleTrace
