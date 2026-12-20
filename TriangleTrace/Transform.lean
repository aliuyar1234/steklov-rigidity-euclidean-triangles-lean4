module

public import TriangleTrace.Segments
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The Fourier-Laplace transform of the actual trace on a side.
The elementary bounds here use only the boundary norm. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Real Metric
open scoped Topology ComplexConjugate RealInnerProductSpace
open Complex (I)

namespace TriangleTrace

lemma boundary_sq (e : BoundarySpace) : (∫ s, ‖e s‖ ^ 2 ∂ds) = ‖e‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, L2.inner_def]

lemma boundary_int (e : BoundarySpace) : Integrable (fun s => (e s : ℂ)) ds := by
  have := ds_probability
  exact ((Lp.memLp e).integrable (by norm_num)).ofReal

lemma continuous_weight (e : BoundarySpace) {g : ℝ → ℂ} (hg : Continuous g) :
    Integrable (fun s => (e s:ℂ) * g s) ds := by
  apply (integrableOn_Icc_iff_integrableOn_Ioo (a := (0:ℝ)) (b := 1)).mp
  exact ((integrableOn_Icc_iff_integrableOn_Ioo).mpr (boundary_int e)).mul_continuousOn
    hg.continuousOn isCompact_Icc

lemma travel_conj (R x : ℝ) (w : ℂ) : travel R x (-conj w) = conj (travel R x w) := by
  simp [travel, ← Complex.exp_conj]

namespace Triangle

variable (T : Triangle) (e : BoundarySpace) (R : ℝ)

def transform (i : Ray) (w : ℂ) := (R:ℂ) *
  ∫ s in T.arc i, (e s:ℂ) * travel R (T.alongRay i s) w

lemma transform_real (i w) : T.transform e R i (-conj w) = conj (T.transform e R i w) := by
  simp only [transform, travel_conj,map_mul,Complex.conj_ofReal,← integral_conj]

lemma transform_entire (i) : Differentiable ℂ (T.transform e R i) := by
  intro w
  let g (v : ℂ) (s : ℝ) := travel R (T.alongRay i s) v
  let d (v : ℂ) (s : ℝ) := g v s * (I * R * T.alongRay i s)
  let μ := (volume : Measure ℝ).restrict (T.arc i)
  have hc := T.along_cont i
  have h (v) : Integrable (fun s => (e s:ℂ) * g v s) μ :=
    (continuous_weight e (by unfold g travel; fun_prop)).mono_measure (T.arc_le i)
  have h' : Integrable (fun s => (e s:ℂ) * d w s) μ :=
    (continuous_weight e (by unfold d g travel; fun_prop)).mono_measure (T.arc_le i)
  have hd : Continuous (fun p : ℂ × ℝ => d p.1 p.2) := by unfold d g travel; fun_prop
  obtain ⟨b,hb⟩ := ((isCompact_closedBall w 1).prod
    (isCompact_Icc (a := T.lo i) (b := T.hi i))).exists_bound_of_continuousOn hd.continuousOn
  have ht := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun v s => (e s:ℂ) * g v s) (F' := fun v s => (e s:ℂ) * d v s)
    (closedBall_mem_nhds w zero_lt_one) (Eventually.of_forall fun v => (h v).aestronglyMeasurable)
    (h w) h'.aestronglyMeasurable (bound := fun s => ‖(e s:ℂ)‖ * b) (by
      filter_upwards [show ∀ᵐ s ∂μ, s ∈ T.arc i from ae_restrict_mem measurableSet_Ioo] with s hs
      intro v hv; rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb (v,s) ⟨hv,Ioo_subset_Icc_self hs⟩) (norm_nonneg _))
    (((boundary_int e).mono_measure (T.arc_le i)).norm.mul_const b) (by
      refine Eventually.of_forall fun s v _ => ?_
      simpa [g, d, travel] using
        (((hasDerivAt_id' v).const_mul (I * R * T.alongRay i s)).cexp.const_mul (e s:ℂ)))
  exact (ht.2.const_mul (R:ℂ)).differentiableAt

private lemma cauchy (he : ‖e‖ = 1) (i) (w : ℂ) : ‖T.transform e R i w‖^2 ≤
    R^2 * ∫ x in (0:ℝ)..T.len i, ‖travel R x w‖^2 := by
  let μ := (volume : Measure ℝ).restrict (T.arc i)
  let g (s) := ‖travel R (T.alongRay i s) w‖
  have hc : Continuous g := by have := T.along_cont i; unfold g travel; fun_prop
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    (((hc.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self)
  have hf := (Lp.memLp e).norm.mono_measure (T.arc_le i)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) HolderConjugate.two_two
    (f := fun s => ‖e s‖) (g := g) (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ => norm_nonneg _) (by simpa using hf) (by simpa using hg)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hh
  have h₁ := integral_mono_measure (T.arc_le i) (Eventually.of_forall fun _ => sq_nonneg _)
    (Lp.memLp e).norm.integrable_sq
  rw [boundary_sq,he,one_pow] at h₁
  rw [transform,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← T.along_integral]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hn := norm_integral_le_integral_norm (μ := μ) (fun s => (e s:ℂ) * travel R (T.alongRay i s) w)
  simp only [norm_mul,Complex.norm_real] at hn
  have h₂ := (hn.trans hh).trans (mul_le_of_le_one_left (sqrt_nonneg _) (by
    rw [sqrt_le_iff]; exact ⟨zero_le_one, by simpa using h₁⟩))
  exact (Real.le_sqrt (norm_nonneg _) (integral_nonneg fun _ => sq_nonneg _)).mp h₂

lemma transform_bound (he : ‖e‖ = 1) (hR : 0 < R) (i) (w : ℂ) (hw : 0 ≤ w.im) :
    ‖T.transform e R i w‖ ≤ R := by
  apply le_of_sq_le_sq _ hR.le
  refine (T.cauchy e R he i w).trans (mul_le_of_le_one_right (sq_nonneg _) ?_)
  rw [intervalIntegral.integral_of_le (T.len_pos i).le]
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Ioc 0 (T.len i)) := integrableOn_const
    (measure_Ioc_lt_top.ne)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact pow_le_one₀ (norm_nonneg _) (travel_le hR hx.1 hw)
  simpa [setIntegral_const,volume_real_Ioc,(T.len_pos i).le] using T.len_le i

lemma transform_decay (he : ‖e‖ = 1) (hR : 0 < R) (i) (w : ℂ) (hw : 0 < w.im) :
    ‖T.transform e R i w‖^2 * w.im ≤ R := by
  have h : (∫ x in (0:ℝ)..T.len i, ‖travel R x w‖^2) * (-(2*R*w.im)) =
      exp (-(2*R*w.im)*T.len i) - 1 := by
    rw [← intervalIntegral.integral_mul_const]
    have hc : Continuous (fun x => ‖travel R x w‖^2 * (-(2*R*w.im))) := by unfold travel; fun_prop
    convert intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => exp (-(2*R*w.im)*x))
      (fun x _ => ?_) (hc.intervalIntegrable 0 (T.len i)) using 1
    · simp
    simpa [travel_norm,sq,← exp_add,show -(R*x*w.im) + -(R*x*w.im) = -(2*R*w.im)*x by ring] using
      ((hasDerivAt_id' x).const_mul (-(2*R*w.im))).exp
  refine (mul_le_mul_of_nonneg_right (T.cauchy e R he i w) hw.le).trans ?_
  have h' := mul_pos hR (exp_pos (-(2*R*w.im)*T.len i))
  linarith [congrArg (R * ·) h]

end Triangle
end TriangleTrace
