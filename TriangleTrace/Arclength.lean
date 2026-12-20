module

public import TriangleTrace.Dixon
public import TriangleTrace.Branches

/-! Normalize the Schwarz–Christoffel density on the whole real line. Both
unbounded intervals reduce to the same beta integral as the middle one. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set Real

namespace TriangleTrace

variable {a b c x : ℝ}

private lemma middle_mass (h : Angles a b c) :
    (∫ x, scWeight a b c x ∂onC volume) = side c a b := by
  have hc := Gamma_pos_of_pos h.hc
  have ha := Gamma_pos_of_pos h.ha
  have hb := Gamma_pos_of_pos h.hb
  have hs := h.sum_pos
  have he := Gamma_mul_Gamma_one_sub c
  rw [show 1 - c = a + b by linarith [h.sum]] at he
  simp only [onC, scWeight, exp_add, integral_const_mul]
  rw [Interlacing.beta_eval h.ha h.hb, Interlacing.beta, logScale,
    exp_log (by positivity : 0 < π / (sineSum a b c * Gamma a * Gamma b * Gamma c)), side,
    show sineSum c a b = sineSum a b c by unfold sineSum; ring]
  have := Gamma_pos_of_pos (add_pos h.ha h.hb)
  have := sin_angle_pos h.flip.swap.first
  field_simp at he ⊢
  linear_combination -he

private lemma inverse_weight (h : Angles a b c) (hx : x ∈ Ioo (0 : ℝ) 1) :
    (x ^ 2)⁻¹ * scWeight a b c x⁻¹ = scWeight c b a x := by
  have hx₀ := hx.1
  have hx₁ := sub_pos.mpr hx.2
  have he : 1 - x⁻¹ = -((1 - x) / x) := by field_simp; ring
  have hs : logScale a b c = logScale c b a := by unfold logScale sineSum; congr 2; ring
  apply log_injOn_pos (by simp [mem_Ioi, scWeight]; positivity) (exp_pos _)
  rw [log_mul (by positivity) (weight_pos a b c _).ne', log_inv, log_pow]
  simp only [scWeight, logFactors, log_exp, hs, he, log_abs, log_neg_eq_log, log_inv,
    log_div hx₁.ne' hx₀.ne', Nat.cast_ofNat]
  linear_combination -log x * h.sum

lemma right_mass (h : Angles a b c) :
    (∫ x, scWeight a b c x ∂onA volume) = side a b c := by
  have he : (fun x : ℝ => x⁻¹) '' Ioo 0 1 = Ioi 1 := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (one_lt_inv₀ hz.1).mpr hz.2
    · intro hy
      exact ⟨y⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hy), inv_lt_one_of_one_lt₀ hy⟩, inv_inv _⟩
  have hi : InjOn (fun x : ℝ => x⁻¹) (Ioo 0 1) := inv_injective.injOn
  rw [onA, ← he, integral_image_eq_integral_abs_deriv_smul (f' := fun x => -(x ^ 2)⁻¹)
    measurableSet_Ioo (fun x hx => (hasDerivAt_inv hx.1.ne').hasDerivWithinAt) hi,
    show side a b c = side a c b by unfold side sineSum; ring, ← middle_mass h.flip.swap.flip]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  rw [smul_eq_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (x ^ 2)⁻¹), inverse_weight h hx]

lemma left_mass (h : Angles a b c) :
    (∫ x, scWeight a b c x ∂onB volume) = side b a c := by
  have he : (fun x : ℝ => 1 - x) '' Ioi 1 = Iio 0 := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact sub_neg.mpr hz
    · intro hy; exact ⟨1 - y, by rw [mem_Ioi]; linarith [mem_Iio.mp hy], sub_sub_cancel ..⟩
  have hi : InjOn (fun x : ℝ => 1 - x) (Ioi 1) := fun _ _ _ _ he => sub_right_injective he
  rw [onB, ← he, integral_image_eq_integral_abs_deriv_smul (f' := fun _ => -1)
    measurableSet_Ioi (fun x _ => ((hasDerivAt_id' x).const_sub 1).hasDerivWithinAt) hi,
    ← right_mass h.swap]
  have hs : logScale a b c = logScale b a c := by unfold logScale sineSum; congr 2; ring
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp [scWeight, logFactors, hs, add_comm]

theorem weight_integral (h : Angles a b c) : (∫ x, scWeight a b c x) = 1 := by
  have hi := Integrable.of_integral_ne_zero ((right_mass h).trans_ne
    (div_pos (sin_angle_pos h.first) h.sum_pos).ne')
  have hj := Integrable.of_integral_ne_zero ((left_mass h).trans_ne
    (div_pos (sin_angle_pos h.swap.first) h.swap.sum_pos).ne')
  have hk := Integrable.of_integral_ne_zero ((middle_mass h).trans_ne
    (div_pos (sin_angle_pos h.flip.swap.first) h.flip.swap.sum_pos).ne')
  rw [side_partition (volume : Measure ℝ), integral_add_measure hi (hj.add_measure hk),
    integral_add_measure hj hk, right_mass h, left_mass h, middle_mass h, side, side, side,
    show sineSum b a c = sineSum a b c by unfold sineSum; ring,
    show sineSum c a b = sineSum a b c by unfold sineSum; ring,
    ← add_div, ← add_div, ← add_assoc]
  exact div_self h.sum_pos.ne'

lemma weight_int (h : Angles a b c) : Integrable (scWeight a b c) :=
  Integrable.of_integral_ne_zero ((weight_integral h).trans_ne one_ne_zero)

lemma sc_measure (h : Angles a b c) {s : Set ℝ} (hs : MeasurableSet s) :
    arclength a b c s = ENNReal.ofReal (∫ x in s, scWeight a b c x) := by
  rw [arclength, withDensity_apply _ hs,
    ofReal_integral_eq_lintegral_ofReal (weight_int h).restrict
      (Eventually.of_forall fun t => (weight_pos a b c t).le)]

theorem sc_probability (h : Angles a b c) : IsProbabilityMeasure (arclength a b c) := by
  constructor
  rw [sc_measure h MeasurableSet.univ, restrict_univ, weight_integral h, ENNReal.ofReal_one]

theorem sc_masses (h : Angles a b c) : Masses a b c (arclength a b c) := by
  constructor
  · rw [onA, measureReal_def, restrict_apply_univ, sc_measure h measurableSet_Ioi, right_mass h, side,
      ENNReal.toReal_ofReal (div_pos (sin_angle_pos h.first) h.sum_pos).le]
  · rw [onB, measureReal_def, restrict_apply_univ, sc_measure h measurableSet_Iio, left_mass h, side,
      ENNReal.toReal_ofReal (div_pos (sin_angle_pos h.swap.first) h.swap.sum_pos).le]
  · rw [onC, measureReal_def, restrict_apply_univ, sc_measure h measurableSet_Ioo, middle_mass h, side,
      ENNReal.toReal_ofReal (div_pos (sin_angle_pos h.flip.swap.first) h.flip.swap.sum_pos).le]

end TriangleTrace
