module

public import TriangleTrace.Dixon
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Evaluate the mean on (0,1)² by differentiating one Selberg integral.
Its three parameters vary together so the derivative includes both log weights. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Real Set
open scoped Topology

namespace TriangleTrace

def selbergLog (a b z : ℝ) :=
  log (Gamma a) + log (Gamma b) + log (Gamma (a + z)) + log (Gamma (b + z)) +
  log (Gamma (1 + 2 * z)) - log (Gamma (a + b + z)) - log (Gamma (a + b + 2 * z)) -
  log (Gamma (1 + z))

/-- DLMF 5.14.4 with `n=2`, `m=0` on the positive octant. The logarithmic
notation changes values only on the diagonal, a null set. -/
theorem selberg_two {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    (∫ p, exp (logFactors a b p.1 + logFactors a b p.2 + 2 * z * log |p.1 - p.2|)
      ∂(onC volume).prod (onC volume)) = exp (selbergLog a b z) := by
  change (∫ p, Interlacing.pair a b z p ∂(onC volume).prod (onC volume)) = _
  rw [Interlacing.square ha hb hz]
  simp (disch := exact Gamma_pos_of_pos (by positivity)) only [selbergLog, exp_add,
    exp_sub, exp_log]
  rw [add_comm 1 z, add_comm 1 (2 * z), Gamma_add_one hz.ne',
    Gamma_add_one (mul_pos two_pos hz).ne']
  unfold Interlacing.beta
  rw [show a + z + (b + z) = a + b + 2 * z by ring, ← add_assoc a b z, ← two_mul z]
  have := Gamma_pos_of_pos (add_pos hb hz)
  have := Gamma_pos_of_pos (add_pos (add_pos ha hb) hz)
  have := Gamma_pos_of_pos (show 0 < a + b + 2 * z by positivity)
  have := Gamma_pos_of_pos hz
  have := Gamma_pos_of_pos (mul_pos two_pos hz)
  field_simp

private def tilted (a b c z : ℝ) := 2 * (1 + z) * logScale a b c +
  selbergLog (a + (a - 1) * z) (b + (b - 1) * z) z

variable {a b c : ℝ}

private lemma shift_log {x : ℝ} (hx : 0 < x) (r : ℝ) :
    HasDerivAt (fun z => log (Gamma (x + r * z))) (psi x * r) 0 := by
  have h := (logGamma_deriv (x := x + r * 0) (by simpa using hx)).comp (0 : ℝ)
    (((hasDerivAt_id' (0 : ℝ)).const_mul r).const_add x)
  simpa [Function.comp_def] using h

private lemma tilted_deriv (h : Angles a b c) : HasDerivAt (tilted a b c)
    (2 * (base a b c + π * (c - 1 / 2) * ct c)) 0 := by
  have hs := add_pos h.ha h.hb
  have h₀ := (((hasDerivAt_id' (0 : ℝ)).const_add 1).const_mul 2).mul_const (logScale a b c)
  have h₁ := (((((((shift_log h.ha (a - 1)).add (shift_log h.hb (b - 1))).add
    (shift_log h.ha a)).add (shift_log h.hb b)).add (shift_log zero_lt_one 2)).sub
    (shift_log hs (a + b - 1))).sub (shift_log hs (a + b))).sub (shift_log zero_lt_one 1)
  convert! h₀.add h₁ using 1
  · funext z
    simp only [tilted, selbergLog, Pi.add_apply, Pi.sub_apply]
    ring_nf
  · have hH := h.sum_pos
    have ha := Gamma_pos_of_pos h.ha
    have hb := Gamma_pos_of_pos h.hb
    have hc := Gamma_pos_of_pos h.hc
    have hr := psi_reflect h.flip.swap.first
    rw [show 1 - c = a + b by linarith [h.sum], neg_div, mul_div_assoc, ← ct] at hr
    rw [logScale, log_div pi_ne_zero (by positivity), log_mul (by positivity) hc.ne',
      log_mul (by positivity) hb.ne', log_mul hH.ne' ha.ne', base, f, f, f]
    linear_combination 2 * psi (a + b) * h.sum + (2 * c - 1) * hr

private lemma tilted_integral (h : Angles a b c) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), mgf (fun p => 2 * lineKernel (scWeight a b c) p)
      ((onC (arclength a b c)).prod (onC (arclength a b c))) z = exp (tilted a b c z) := by
  have hp (x : ℝ) (hx : 0 < x) : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < x + (x - 1) * z :=
    ((show Continuous (fun z => x + (x - 1) * z) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using hx))).filter_mono nhdsWithin_le_nhds
  have hw : Measurable (fun x => ENNReal.ofReal (scWeight a b c x)) := by
    unfold scWeight logFactors
    fun_prop
  filter_upwards [hp a h.ha, hp b h.hb, self_mem_nhdsWithin] with z ha hb hz
  rw [mgf, onC, arclength, restrict_withDensity measurableSet_Ioo, prod_withDensity hw hw,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun p : ℝ × ℝ => ENNReal.ofReal (scWeight a b c p.1) * ENNReal.ofReal (scWeight a b c p.2))
      ((hw.comp measurable_fst).mul (hw.comp measurable_snd))
      (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top),
    tilted, exp_add, ← selberg_two ha hb (mem_Ioi.mp hz), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [off_diagonal] with p hne
  have hp (x : ℝ) : 0 < scWeight a b c x := exp_pos _
  have hxy := mul_pos (hp p.1) (hp p.2)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp p.1).le, ENNReal.toReal_ofReal (hp p.2).le,
    smul_eq_mul, lineKernel, log_mul (abs_pos.mpr (sub_ne_zero.mpr hne)).ne'
      (Real.sqrt_pos.mpr hxy).ne', log_sqrt hxy.le, log_mul (hp p.1).ne' (hp p.2).ne']
  simp only [scWeight, log_exp, ← exp_add, logFactors]
  congr 1
  ring

/-- The slope at a small positive `d` and the tangent at zero bound all
intermediate slopes. No evaluation of negative exponential moments is needed. -/
private lemma log_moment {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {F : ℝ → ℝ} {v : ℝ} (hi : Integrable X μ) (hf : HasDerivAt F v 0)
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), mgf X μ t = exp (F t)) :
    (∫ p, X p ∂μ) / μ.real univ = v := by
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), Integrable (fun p => exp (t * X p)) μ :=
    he.mono fun _ h => Integrable.of_integral_ne_zero (h.trans_ne (exp_pos _).ne')
  obtain ⟨d, hd, id⟩ := (eventually_mem_nhdsWithin.and hm).exists
  have hd : 0 < d := hd
  let Q (t : ℝ) (p : Ω) := (exp (t * X p) - 1) / t
  have hq (t : ℝ) (ht : Integrable (fun p => exp (t * X p)) μ) : Integrable (Q t) μ :=
    (ht.sub (integrable_const 1)).div_const t
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂μ, ‖Q t p‖ ≤ |X p| + |Q d p| := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with t ht ht'
    have ht : 0 < t := ht
    filter_upwards with p
    have hc : ConvexOn ℝ univ (fun t => exp (t * X p)) := by
      simpa [Function.comp_def, mul_comm (X p)] using
        convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ (X p))
    have hu : Q t p ≤ Q d p := by
      simpa [Q] using hc.secant_mono (mem_univ 0) (mem_univ t) (mem_univ d) ht.ne' hd.ne'
        (le_of_lt ht')
    have hl : X p ≤ Q t p := (le_div_iff₀ ht).mpr (by
      rw [mul_comm]; linarith [Real.add_one_le_exp (t * X p)])
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_le_abs (X p), abs_nonneg (X p), le_abs_self (Q d p),
      abs_nonneg (Q d p)]
  have hl : ∀ᵐ p ∂μ, Tendsto (fun t => Q t p) (𝓝[>] 0) (𝓝 (X p)) := by
    filter_upwards with p
    simpa [Q, div_eq_inv_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (X p)).exp.tendsto_slope_zero_right)
  have ht := tendsto_integral_filter_of_dominated_convergence _
    (hm.mono fun t h => (hq t h).aestronglyMeasurable) hb (hi.abs.add (hq d id).abs) hl
  have hD : HasDerivWithinAt (mgf X μ) (∫ p, X p ∂μ) (Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl _)]
    apply ht.congr'
    filter_upwards [hm] with t h
    simp only [Q, slope_def_field, sub_zero, mgf, zero_mul, exp_zero, integral_div,
      integral_sub h (integrable_const 1), integral_const, smul_eq_mul, mul_one]
  have he₀ := tendsto_nhds_unique_of_eventuallyEq hD.continuousWithinAt
    (hf.exp.continuousAt.continuousWithinAt) he
  have hE := hf.exp.hasDerivWithinAt.congr_of_eventuallyEq (f₁ := mgf X μ) he he₀
  have hv := (hD.derivWithin (uniqueDiffWithinAt_Ioi _)).symm.trans
    (hE.derivWithin (uniqueDiffWithinAt_Ioi _))
  rw [mgf_zero'] at he₀
  rw [hv, he₀, mul_div_cancel_left₀ _ (exp_pos _).ne']

theorem same_mean (h : Angles a b c) [IsFiniteMeasure (arclength a b c)]
    (hi : Integrable (lineKernel (scWeight a b c)) ((arclength a b c).prod (arclength a b c))) :
    sideMean (scWeight a b c) (onC (arclength a b c)) (onC (arclength a b c)) =
      base a b c + π * (c - 1 / 2) * ct c := by
  have hd := log_moment (X := fun p => 2 * lineKernel (scWeight a b c) p)
    ((hi.const_mul 2).mono_measure (prod_mono restrict_le_self restrict_le_self))
    (tilted_deriv h) (tilted_integral h)
  rw [integral_const_mul, prod_mass, mul_div_assoc] at hd
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hd

end TriangleTrace
