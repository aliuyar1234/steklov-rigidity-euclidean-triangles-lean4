module

public import TriangleTrace.Damping
public import TriangleTrace.Arclength

/-! Apply the horizontal contour argument to the actual Schwarz–Christoffel
weight. The integral with the logarithmic factor gives the three column identities. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Real Set
open scoped ComplexConjugate Topology

namespace TriangleTrace

variable {a b c : ℝ}

private lemma weighted_zero {G : ℂ → ℂ} {M : ℝ → ℝ} {B : ℝ → ℂ}
    (hg : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ G z) (hm : Integrable M (arclength a b c))
    (h : ∀ᵐ x, (∀ t, ‖G (liftPoint x t)‖ ≤ scWeight a b c x * M x) ∧
      Tendsto (fun t => G (liftPoint x t)) atTop (𝓝 0) ∧
      Tendsto (fun t => G (liftPoint x t)) (𝓝[>] 0) (𝓝 ((scWeight a b c x : ℂ) * B x))) :
    (∫ x, B x ∂arclength a b c) = 0 := by
  have hw : Measurable (fun x => ENNReal.ofReal (scWeight a b c x)) := by
    unfold scWeight logFactors
    fun_prop
  have ht : ∀ᵐ x : ℝ, ENNReal.ofReal (scWeight a b c x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [arclength, integrable_withDensity_iff_integrable_smul' hw ht] at hm
  rw [arclength, integral_withDensity_eq_integral_toReal_smul hw ht]
  simp only [ENNReal.toReal_ofReal (weight_pos a b c _).le, smul_eq_mul, Complex.real_smul] at hm ⊢
  exact boundary_zero hg hm (h.mono fun _ hx t _ => hx.1 t) (h.mono fun _ hx => hx.2.1)
    (h.mono fun _ hx => hx.2.2)

private lemma split_zero {μ : Measure ℝ} [NullSingletonClass μ] {f : ℝ → ℝ → ℂ}
    (hB : Integrable (f (a - 1)) μ) (hC : Integrable (f 0) μ) (hA : Integrable (f (1 - b)) μ)
    (hz : (∫ x, direction a b x * f (phase a b x) x ∂μ) = 0) :
    ray a * (∫ x, f (a - 1) x ∂onB μ) + (∫ x, f 0 x ∂onC μ) +
      conj (ray b) * (∫ x, f (1 - b) x ∂onA μ) = 0 := by
  let g (x : ℝ) := direction a b x * f (phase a b x) x
  have eA : g =ᵐ[onA μ] fun x => conj (ray b) * f (1 - b) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [g, direction, phase, (mem_Ioi.mp hx).not_gt, (zero_lt_one.trans hx).not_gt]
  have eB : g =ᵐ[onB μ] fun x => ray a * f (a - 1) x := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    simp [g, direction, phase, mem_Iio.mp hx]
  have eC : g =ᵐ[onC μ] f 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp [g, direction, phase, hx.1.not_gt, hx.2]
  have iA := ((hA.const_mul (conj (ray b))).restrict).congr eA.symm
  have iB := ((hB.const_mul (ray a)).restrict).congr eB.symm
  have iC := hC.restrict.congr eC.symm
  change (∫ x, g x ∂μ) = 0 at hz
  rw [side_partition μ, integral_add_measure iA (iB.add_measure iC), integral_add_measure iB iC,
    integral_congr_ae eA, integral_congr_ae eB, integral_congr_ae eC, integral_const_mul,
    integral_const_mul, add_comm] at hz
  exact hz

variable [IsProbabilityMeasure (arclength a b c)]

theorem sc_boundary (h : Angles a b c) (hk : Integrable (lineKernel (scWeight a b c))
    ((arclength a b c).prod (arclength a b c))) :
    BoundaryZero a b (scWeight a b c) (arclength a b c) := by
  let μ := arclength a b c
  filter_upwards [μ.ae_ne 0, μ.ae_ne 1, hk.prod_left_ae, (bracket_int (a - 1) hk).prod_left_ae,
    (bracket_int 0 hk).prod_left_ae, (bracket_int (1 - b) hk).prod_left_ae] with y hy hy' hi hB hC hA
  obtain ⟨d, hd⟩ := integrand_bound h hy hy'
  apply split_zero (f := fun z x => bracket (scWeight a b c) z (x,y)) hB hC hA
  apply weighted_zero (integrand_diff a b c y) (hi.abs.add (integrable_const d))
  filter_upwards [volume.ae_ne 0, volume.ae_ne 1, volume.ae_ne y] with x hx hx' hxy
  exact ⟨(hd x hx hx' hxy).1, (hd x hx hx' hxy).2, integrand_limit a b c hx hx' hxy⟩

end TriangleTrace
