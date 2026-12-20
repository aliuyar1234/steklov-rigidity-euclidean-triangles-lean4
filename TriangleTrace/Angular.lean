module

public import TriangleTrace.Tests
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Angular measure in the arclength coordinate. Its total mass is 2π.
The integral of a positive power is zero by a primitive on the real line. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory Real
open Complex (I)
open scoped ComplexConjugate Topology

namespace TriangleTrace

private lemma cayley_end {l : Filter ℝ} (hl : Tendsto abs l atTop) :
    Tendsto cayley l (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => ‖(x : ℂ) + I‖) l atTop :=
    tendsto_atTop_mono (fun x => by simpa using Complex.abs_re_le_norm ((x : ℂ) + I)) hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply (tendsto_const_nhds.div_atTop h (a := ‖-(2 * I)‖)).congr'
  filter_upwards with x
  rw [← norm_div, cayley, div_sub_one (Triangle.denom (by simp))]
  congr 2
  ring

private lemma rotation (x : ℝ) :
    HasDerivAt cayley (I * ((2 / (1 + x ^ 2) : ℝ) : ℂ) * cayley x) x := by
  have h := (hasDerivAt_id' x).ofReal_comp
  have h₀ := Triangle.denom (z := (x : ℂ)) (by simp)
  have h₁ : (x : ℂ) - I ≠ 0 := fun he => by simpa using congrArg Complex.im (sub_eq_zero.mp he)
  have he : 1 + (x : ℂ) ^ 2 = (x + I) * (x - I) := by
    rw [add_mul, mul_sub, mul_sub, Complex.I_mul_I]; ring
  convert! (h.sub_const I).div (h.add_const I) h₀ using 1
  rw [cayley]
  push_cast
  rw [he]
  field_simp
  ring

private lemma line_moment (n : ℕ) :
    (∫ x : ℝ, ((2 / (1 + x ^ 2) : ℝ) : ℂ) * cayley x ^ n) = if n = 0 then 2 * π else 0 := by
  cases n with
  | zero =>
    simp only [pow_zero, mul_one, ↓reduceIte, integral_complex_ofReal, div_eq_mul_inv,
      integral_const_mul, integral_univ_inv_one_add_sq]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), Complex.ofReal_zero]
    let u := fun x : ℝ => ((2 / (1 + x ^ 2) : ℝ) : ℂ) * cayley x ^ (n + 1)
    let v := ((n : ℂ) + 1) * I
    have hu : Integrable u := by
      have hm : Measurable cayley := by unfold cayley; fun_prop
      apply (integrable_inv_one_add_sq.const_mul 2).mono'
        (show Measurable u from by unfold u; fun_prop).aestronglyMeasurable
      filter_upwards with x
      unfold u
      rw [norm_mul, norm_pow, cayley_norm, one_pow, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    have hd (x : ℝ) : HasDerivAt (fun x => cayley x ^ (n + 1)) (v * u x) x := by
      convert! (rotation x).fun_pow (n + 1) using 1
      simp only [v, u, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
      ring
    have he := integral_of_hasDerivAt_of_tendsto hd (hu.const_mul v)
      ((cayley_end tendsto_abs_atBot_atTop).pow _) ((cayley_end tendsto_abs_atTop_atTop).pow _)
    rw [sub_self, integral_const_mul] at he
    have hv : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hv Complex.I_ne_zero)

namespace Angles

variable {a b c : ℝ} (h : Angles a b c)

lemma turn_pos (s : ℝ) : 0 < h.turn s := omega_pos ..

lemma turn_meas : Measurable h.turn := by
  have := h.point_meas
  unfold turn omega scWeight logFactors
  fun_prop

theorem angular (n : ℕ) :
    (∫ s, (h.turn s : ℂ) * h.circlePoint s ^ n ∂ds) = if n = 0 then 2 * π else 0 := by
  have hw : Measurable (fun x => ENNReal.ofReal (scWeight a b c x)) := by
    unfold scWeight logFactors; fun_prop
  rw [← h.pos_transport.integral_comp h.pos_embed, arclength,
    integral_withDensity_eq_integral_toReal_smul hw (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← line_moment n]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Complex.real_smul, ENNReal.toReal_ofReal (weight_pos a b c x).le, turn, circlePoint,
    h.point_pos, omega, Complex.ofReal_div, ← mul_assoc,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (weight_pos a b c x).ne')]

lemma mass : (∫ s, h.turn s ∂ds) = 2 * π := by
  have he := h.angular 0
  simp only [pow_zero, mul_one, integral_complex_ofReal] at he
  exact_mod_cast he

lemma angular_zero (n : ℕ) : (∫ s, (h.turn s : ℂ) * h.circlePoint s ^ (n + 1) ∂ds) = 0 := by
  rw [h.angular, ite_eq_right (Nat.succ_ne_zero _), Complex.ofReal_zero]

lemma turn_int : Integrable h.turn ds := Integrable.of_integral_ne_zero
  (h.mass.trans_ne (mul_pos zero_lt_two pi_pos).ne')

lemma cross (m n : ℕ) :
    (∫ s, (h.turn s : ℂ) * (h.circlePoint s ^ m * conj (h.circlePoint s ^ n)) ∂ds) =
      if m = n then 2 * π else 0 := by
  have he (s : ℝ) (k : ℕ) : h.circlePoint s ^ k * conj (h.circlePoint s ^ k) = 1 := by
    rw [Complex.mul_conj', norm_pow, h.circle_norm, one_pow, Complex.ofReal_one, one_pow]
  rcases le_total n m with hl | hl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
    simp only [Nat.add_eq_left, ← h.angular k]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [pow_add, mul_right_comm (h.circlePoint s ^ n), he, one_mul]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
    have hh := congrArg (starRingEnd ℂ) (h.angular k)
    rw [← integral_conj, Complex.conj_ofReal] at hh
    simp only [eq_comm (a := m) (b := m + k), Nat.add_eq_left, ← hh]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [pow_add, map_mul, map_mul, Complex.conj_ofReal, ← mul_assoc (h.circlePoint s ^ m), he,
      one_mul]

end Angles
end TriangleTrace
