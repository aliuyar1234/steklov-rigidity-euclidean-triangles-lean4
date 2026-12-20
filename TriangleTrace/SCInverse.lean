module

public import TriangleTrace.SCImage
import Mathlib.Analysis.Calculus.MeanValue

/-! The inverse map into the disk has bounded derivative even at arbitrarily
sharp corners. Compare any interior approach to a vertical one in the
half-plane to identify both its boundary value and the normal derivative. -/

@[expose] public section
noncomputable section
open Filter Set Real
open Complex (I)
open scoped Topology

namespace TriangleTrace

def omega (a b c x : ℝ) := 2 / (1 + x ^ 2) / scWeight a b c x

lemma omega_pos (a b c x : ℝ) : 0 < omega a b c x := div_pos (by positivity) (weight_pos ..)

namespace Triangle

variable (T : Triangle) {z : ℂ} {x : ℝ}

def disk (z : ℂ) := (z - I) / (z + I)
def G (z : ℂ) := disk (T.inverse z)

lemma denom (hz : 0 ≤ z.im) : z + I ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at he
  linarith

private lemma disk_bound (hz : z ∈ upper) : ‖disk z‖ ≤ 1 := by
  have hp : 0 < z.im := hz
  rw [disk, norm_div, div_le_one (norm_pos_iff.mpr (denom hp.le)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_add, Complex.conj_I,
    mul_neg, Complex.neg_re, Complex.mul_I_re]
  linarith

lemma G_chart (hz : z ∈ upper) : T.G (T.chart z) = disk z := by rw [G, T.inverse_chart hz]

lemma G_bound (hz : z ∈ T.domain) : ‖T.G z‖ ≤ 1 := by
  rw [← T.chart_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [T.G_chart hw]
  exact disk_bound hw

lemma G_deriv (hz : z ∈ upper) :
    HasDerivAt T.G (2 * I / (z + I) ^ 2 / T.speed z) (T.chart z) := by
  have h : HasDerivAt disk (2 * I / (z + I) ^ 2) z := by
    have hd := hasDerivAt_id' z
    convert! (hd.sub_const I).div (hd.add_const I) (denom (le_of_lt hz)) using 1
    ring
  rw [div_eq_mul_inv _ (T.speed z)]
  have he : HasDerivAt disk (2 * I / (z + I) ^ 2) (T.inverse (T.chart z)) := by
    rwa [T.inverse_chart hz]
  exact he.comp _ (T.inverse_deriv hz)

lemma G_diff (z : ℂ) (hz : z ∈ T.domain) : DifferentiableAt ℂ T.G z := by
  rw [← T.chart_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact (T.G_deriv hw).differentiableAt

private lemma scale_bound (hz : z ∈ upper) :
    exp (logScale T.a T.b T.c - log 2) ≤ ‖z + I‖ ^ 2 * ‖SC.velocity T.a T.b T.c z‖ := by
  have hp : 0 < z.im := hz
  have h1 : 1 ≤ ‖z + I‖ := by
    have h := (le_abs_self _).trans (Complex.abs_im_le_norm (z + I))
    rw [Complex.add_im, Complex.I_im] at h
    linarith
  have h2 : ‖z‖ ≤ ‖z + I‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_add, Complex.conj_I, mul_neg, Complex.neg_re, Complex.mul_I_re,
      Complex.normSq_I]
    linarith
  have h3 : ‖1 - z‖ ≤ 2 * ‖z + I‖ := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hz₀ : 0 < ‖z‖ := norm_pos_iff.mpr fun h => by simp [h] at hp
  have hz₁ : 0 < ‖1 - z‖ := norm_pos_iff.mpr fun h => by rw [← sub_eq_zero.mp h] at hp; simp at hp
  have hd := zero_lt_one.trans_le h1
  have hs := log_le_log hz₁ h3
  rw [log_mul (by norm_num) hd.ne'] at hs
  rw [SC.velocity, Complex.norm_exp, ← exp_log (pow_pos hd 2), log_pow, ← exp_add, exp_le_exp]
  simp only [logF, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.log_re,
    sub_zero, zero_mul, Nat.cast_ofNat]
  have h := T.angles
  have hd' := log_nonneg h1
  linear_combination mul_le_mul_of_nonneg_left (log_le_log hz₀ h2) (sub_nonneg.mpr h.first.2.le) +
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h.swap.first.2.le) +
    mul_nonneg h.ha.le hd' + mul_nonneg h.hb.le (add_nonneg hd' (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))

def bound := 2 / (T.L * exp (logScale T.a T.b T.c - log 2))

lemma deriv_bound (z : ℂ) (hz : z ∈ T.domain) : ‖deriv T.G z‖ ≤ T.bound := by
  rw [← T.chart_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [(T.G_deriv hw).deriv, norm_div, norm_div, norm_mul, Complex.norm_two, Complex.norm_I,
    mul_one, norm_pow, speed, norm_mul, T.vC_norm, ← div_mul_eq_div_div, bound]
  apply div_le_div_of_nonneg_left zero_le_two (mul_pos T.pos (exp_pos _))
  rw [mul_left_comm (‖w + I‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left (T.scale_bound hw) T.pos.le

lemma chart_mem (hz : z ∈ upper) : T.chart z ∈ T.domain := T.chart_image ▸ mem_image_of_mem _ hz

variable {F : ℝ → ℂ}

lemma G_limit (ht : Tendsto F (𝓝[>] 0) (𝓝 (T.chart x)))
    (hu : ∀ᶠ t in 𝓝[>] 0, F t ∈ T.domain) :
    Tendsto (fun t => T.G (F t)) (𝓝[>] 0) (𝓝 (cayley x)) := by
  have hv : Tendsto (fun t => T.G (T.chart (liftPoint x t))) (𝓝[>] 0) (𝓝 (cayley x)) := by
    apply (((lift_limit x).sub_const I).div ((lift_limit x).add_const I) (denom (by simp))).congr'
    filter_upwards [lift_upper x] with t ht using (T.G_chart ht).symm
  apply hv.congr_dist
  have hc := T.chart_cont.continuousAt.tendsto.comp (lift_limit x)
  have he := ((hc.sub ht).norm.const_mul T.bound)
  rw [sub_self, norm_zero, mul_zero] at he
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ he
  filter_upwards [hu, lift_upper x] with t hf hp
  rw [dist_eq_norm]
  exact T.hull_convex.interior.norm_image_sub_le_of_norm_deriv_le T.G_diff T.deriv_bound
    hf (T.chart_mem hp)

lemma recover (hz : 0 ≤ z.im) :
    1 - disk z ≠ 0 ∧ I * (1 + disk z) / (1 - disk z) = z := by
  have hd := denom hz
  have h : 1 - disk z = 2 * I / (z + I) := by unfold disk; field_simp; ring
  rw [h, disk]
  refine ⟨by exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hd, ?_⟩
  field_simp
  ring

lemma inverse_limit (ht : Tendsto F (𝓝[>] 0) (𝓝 (T.chart x)))
    (hu : ∀ᶠ t in 𝓝[>] 0, F t ∈ T.domain) :
    Tendsto (fun t => T.inverse (F t)) (𝓝[>] 0) (𝓝 (x : ℂ)) ∧
      ∀ᶠ t in 𝓝[>] 0, 0 < (T.inverse (F t)).im := by
  have hpos : ∀ᶠ t in 𝓝[>] 0, 0 < (T.inverse (F t)).im := by
    filter_upwards [hu] with t hf
    rw [← T.chart_image] at hf
    obtain ⟨w, hw, he⟩ := hf
    rw [← he, T.inverse_chart hw]
    exact hw
  refine ⟨?_, hpos⟩
  have h := T.G_limit ht hu
  have hx := recover (z := (x : ℂ)) (by simp)
  change Tendsto _ _ (𝓝 (disk x)) at h
  have hr := ((h.const_add 1).const_mul I).div (h.const_sub 1) hx.1
  rw [hx.2] at hr
  exact hr.congr' (hpos.mono fun _ h => (recover h.le).2)

lemma normal_limit (hx : x ≠ 0) (hx' : x ≠ 1) (ht : Tendsto F (𝓝[>] 0) (𝓝 (T.chart x)))
    (hu : ∀ᶠ t in 𝓝[>] 0, F t ∈ T.domain) :
    Tendsto (fun t => deriv T.G (F t) * T.normal (position T.a T.b T.c x)) (𝓝[>] 0)
      (𝓝 (omega T.a T.b T.c x * cayley x / (T.L : ℂ))) := by
  obtain ⟨h, hp⟩ := T.inverse_limit ht hu
  have hk := derivative_approach T.a T.b T.c hx hx' h hp
  have hw := Complex.ofReal_ne_zero.mpr (weight_pos T.a T.b T.c x).ne'
  have hd : direction T.a T.b x ≠ 0 := norm_pos_iff.mp (by rw [SC.direction_norm]; exact zero_lt_one)
  have ht' := denom (z := (x : ℂ)) (by simp)
  have hn := ((tendsto_const_nhds (x := 2 * I)).div ((h.add_const I).pow 2)
    (pow_ne_zero _ ht')).div (hk.const_mul T.vC) (mul_ne_zero T.vC_ne (mul_ne_zero hw hd))
  have he : (2 * I / ((x : ℂ) + I) ^ 2 / (T.vC * (scWeight T.a T.b T.c x * direction T.a T.b x))) *
      T.normal (position T.a T.b T.c x) = omega T.a T.b T.c x * cayley x / (T.L : ℂ) := by
    rw [normal, T.speed_chart, omega, cayley]
    have hL := Complex.ofReal_ne_zero.mpr T.pos.ne'
    have hv := T.vC_ne
    have hx'' : 1 + (x : ℂ) ^ 2 = (x + I) * (x - I) := by
      rw [add_mul, mul_sub, mul_sub, Complex.I_mul_I]; ring
    have hb : (x : ℂ) - I ≠ 0 := fun he => by simpa using congrArg Complex.im (sub_eq_zero.mp he)
    push_cast
    rw [hx'']
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [← he]
  apply (hn.mul_const _).congr'
  filter_upwards [hu] with t hf
  rw [← T.chart_image] at hf
  obtain ⟨w, hw, he⟩ := hf
  simp only [Pi.div_apply]
  rw [← he, (T.G_deriv hw).deriv, T.inverse_chart hw]
  rfl

end Triangle
end TriangleTrace
