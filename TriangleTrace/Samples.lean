module

public import TriangleTrace.Green
import Mathlib.Analysis.Fourier.AddCircle

/-! Sample the entire boundary, not each side separately. Multiplication
by a fixed phase shifts the Fourier grid without changing Parseval. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology ComplexConjugate RealInnerProductSpace
open Complex (I)

namespace TriangleTrace

def sample (e : BoundarySpace) (r : ℝ) := ∫ s, (e s:ℂ) * cis (r*s) ∂ds
def grid (θ : ℝ) (k : ℤ) := 2*π*k + θ

lemma sample_neg (e : BoundarySpace) (r) : sample e (-r) = conj (sample e r) := by
  simp [sample,← integral_conj, cis_neg]

lemma sample_abs (e : BoundarySpace) (r) : ‖sample e r‖ = ‖sample e |r|‖ := by
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,sample_neg,Complex.norm_conj]

lemma sample_sum {J : Type} [Fintype J] (e : J → BoundarySpace) (c : J → ℝ) (r) :
    sample (∑ j, c j • e j) r = ∑ j, (c j:ℂ) * sample (e j) r := by
  have hc : Continuous (fun s => cis (r*s)) := cis_cont.comp (by fun_prop)
  have h (j) : Integrable (fun s => (c j:ℂ) * ((e j s:ℂ) * cis (r*s))) ds :=
    (continuous_weight (e j) hc).const_mul _
  simp only [sample,← integral_const_mul, ← integral_finsetSum _ (fun i _ => h i)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => c j • e j),
    eventually_all.mpr (fun j => Lp.coeFn_smul (c j) (e j))] with s hs ht
  simp only [hs,Finset.sum_apply, ht, Pi.smul_apply, smul_eq_mul,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.sum_mul,mul_assoc]

lemma parseval (e : BoundarySpace) (θ : ℝ) :
    HasSum (fun k : ℤ => ‖sample e (grid θ k)‖ ^ 2) (‖e‖^2) := by
  let f (s : ℝ) := (e s:ℂ) * cis (θ*s)
  have hn (s) : ‖f s‖ = ‖e s‖ := by simp [f,cis_norm]
  have hm : MemLp f 2 (volume.restrict (Ioc 0 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (Lp.memLp e).of_le (continuous_weight e (cis_cont.comp (by fun_prop))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => (hn s).le)
  have h := ((Equiv.neg ℤ).hasSum_iff).mpr (AddCircle.hasSum_sq_fourierCoeffOn zero_lt_one hm)
  have he (k : ℤ) : AddCircle.fourierCoeffOn zero_lt_one f (-k) = sample e (grid θ k) := by
    rw [AddCircle.fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, neg_neg, sub_zero, div_one, one_smul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s _
    simp only [smul_eq_mul,AddCircle.fourier_coe_apply,Complex.ofReal_one, div_one,f,grid,
      add_mul,cis_add]
    rw [mul_left_comm, show Complex.exp _ = cis (2*π*k*s) by unfold cis; push_cast; congr 1; ring]
  simpa only [Function.comp_def, Equiv.neg_apply, he, sub_zero,inv_one,one_smul,hn,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← boundary_sq e,
    ds,onC] using h

lemma sample_le (e : BoundarySpace) (r : ℝ) : ‖sample e r‖ ≤ ‖e‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simpa [grid] using le_hasSum (parseval e r) 0 (fun _ _ => sq_nonneg _)

lemma sample_fixed (e : HilbertBasis ℕ ℝ BoundarySpace) (r : ℝ) :
    Tendsto (fun j => sample (e j) r) atTop (𝓝 0) := by
  have ht (f : ℝ → ℝ) (hf : Continuous f) :
      Tendsto (fun j => ∫ s, e j s * f s ∂ds) atTop (𝓝 0) := by
    have hm : MemLp f 2 ds := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
      ((hf.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    let x := hm.toLp f
    have h := (e.summable_inner_mul_inner x x).tendsto_atTop_zero
    have h' := h.sqrt
    rw [sqrt_zero] at h'
    have he (j) : (∫ s, e j s * f s ∂ds) = ⟪e j,x⟫ := by
      rw [L2.inner_def]
      exact integral_congr_ae (hm.coeFn_toLp.mono fun s hs => by simp only [Real.inner_apply,show x s = f s from hs])
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact h'.congr' (Eventually.of_forall fun j => by
      rw [Function.comp_apply,he, real_inner_comm x,← sq, sqrt_sq_eq_abs])
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (ht (fun s => cos (r*s)) (by fun_prop))
  have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (ht (fun s => sin (r*s)) (by fun_prop))
  have h := hr.add (hi.mul_const I)
  simp only [Complex.ofReal_zero,zero_mul,add_zero,Function.comp_def] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  have h₁ := continuous_weight (e j) (g := fun s => (cos (r*s):ℂ)) (by fun_prop)
  have h₂ := continuous_weight (e j) (g := fun s => (sin (r*s):ℂ)) (by fun_prop)
  rw [← integral_complex_ofReal,← integral_complex_ofReal,← integral_mul_const]
  simp only [Complex.ofReal_mul]
  rw [← integral_add h₁ (h₂.mul_const I)]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by simp [cis,Complex.exp_mul_I]; ring

namespace Triangle

def component (T : Triangle) (e : BoundarySpace) (i : Ray) (r : ℝ) :=
  ∫ s in T.arc i, (e s:ℂ) * cis (r*T.alongRay i s)

lemma transform_at (T : Triangle) (e : BoundarySpace) (i) (r : ℝ) {R : ℝ} (hR : 0 < R) :
    T.transform e R i (↑(r/R:ℝ)) = R * T.component e i r := by
  rw [transform,component]; congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  dsimp only
  rw [travel,cis]; push_cast
  have := Complex.ofReal_ne_zero.mpr hR.ne'
  congr 2; field_simp

lemma decomposition (T : Triangle) (e : BoundarySpace) (r : ℝ) :
    sample e r = cis (r*T.lo 0) * T.component e 0 r + cis (r*T.lo 2) * T.component e 2 r +
      cis (r*T.lo 4) * T.component e 4 r := by
  have h (i) (hi : forward i = true) :
      (∫ s in T.arc i, (e s:ℂ)*cis (r*s)) = cis (r*T.lo i) * T.component e i r := by
    rw [component,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s _
    dsimp only
    rw [alongRay,ite_eq_left hi,mul_left_comm,← cis_add,← mul_add,add_sub_cancel]
  have hh := T.split_integral 0 (continuous_weight e (g := fun s => cis (r*s)) (cis_cont.comp (by fun_prop)))
  change sample e r = _ at hh
  rw [hh]
  change (∫ s in T.arc 0, _) + (∫ s in T.arc 4, _) + (∫ s in T.arc 2, _) = _
  rw [h 0 rfl,h 2 rfl,h 4 rfl,add_right_comm]

end Triangle
end TriangleTrace
