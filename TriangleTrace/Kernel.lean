module

public import TriangleTrace.Trace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! The diagonal and the product kernel are separate almost-everywhere hypotheses:
an equality on the product space alone says nothing about the diagonal. -/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory MeasureTheory.Measure
open scoped RealInnerProductSpace Topology

namespace TriangleTrace

variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]

/-- A rank-one integral representing the kernel and its prescribed diagonal. -/
structure Split (μ : Measure Ω) (ν : Measure ι) (D : Ω → ℝ) (K : Ω × Ω → ℝ) where
  u : ι → Ω → ℝ
  v : ι → Ω → ℝ
  w : ι → ℝ
  mu : Measurable (uncurry u)
  mv : Measurable (uncurry v)
  hu : ∀ i, MemLp (u i) 2 μ
  hv : ∀ i, MemLp (v i) 2 μ
  hw : Integrable w ν
  bound : ∀ᵐ i ∂ν, ‖(hu i).toLp (u i)‖ * ‖(hv i).toLp (v i)‖ ≤ w i
  diag : ∀ᵐ s ∂μ, (∫ i, u i s * v i s ∂ν) = D s
  kernel : ∀ᵐ p ∂μ.prod μ, (∫ i, u i p.1 * v i p.2 ∂ν) = K p

variable {μ : Measure Ω} {ν : Measure ι} {D : Ω → ℝ} {K : Ω × Ω → ℝ}

private lemma product_eq {u v : Ω → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ s, u s * v s ∂μ) = ⟪hu.toLp u, hv.toLp v⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with s h k
  rw [Real.inner_apply, h, k]

private lemma product_bound {u v : Ω → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ s, ‖u s * v s‖ ∂μ) ≤ ‖hu.toLp u‖ * ‖hv.toLp v‖ := by
  simp_rw [norm_mul]
  rw [product_eq hu.norm hv.norm]
  refine (real_inner_le_norm _ _).trans_eq ?_
  simp only [Lp.norm_toLp, eLpNorm_norm u hu.aestronglyMeasurable,
    eLpNorm_norm v hv.aestronglyMeasurable]

variable [SFinite ν]

private lemma integrate_both [SFinite μ] {F : ι → Ω → ℝ} {w g : ι → ℝ} {h : Ω → ℝ}
    (hm : Measurable (uncurry F)) (hi : ∀ i, Integrable (F i) μ) (hw : Integrable w ν)
    (hb : ∀ᵐ i ∂ν, (∫ s, ‖F i s‖ ∂μ) ≤ w i) (hg : ∀ i, (∫ s, F i s ∂μ) = g i)
    (hh : ∀ᵐ s ∂μ, (∫ i, F i s ∂ν) = h s) :
    Integrable g ν ∧ Integrable h μ ∧ (∫ i, g i ∂ν) = ∫ s, h s ∂μ := by
  have hf : Integrable (uncurry F) (ν.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨Eventually.of_forall hi,
      hw.mono' hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards [hb] with i h
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact h
  have he : (fun i => ∫ s, F i s ∂μ) =ᵐ[ν] g := Eventually.of_forall hg
  exact ⟨hf.integral_prod_left.congr he, hf.integral_prod_right.congr hh,
    (integral_congr_ae he.symm).trans ((integral_integral_swap hf).trans (integral_congr_ae hh))⟩

variable [IsProbabilityMeasure μ]

private lemma kernel_form (r : Split μ ν D K) (x : Lp ℝ 2 μ) :
    let g := fun i => ⟪(r.hu i).toLp _, x⟫ * ⟪x, (r.hv i).toLp _⟫
    let h := fun p : Ω × Ω => K p * x p.1 * x p.2
    Integrable g ν ∧ Integrable h (μ.prod μ) ∧ (∫ i, g i ∂ν) = ∫ p, h p ∂μ.prod μ := by
  let F (i : ι) (p : Ω × Ω) := (r.u i p.1 * x p.1) * (x p.2 * r.v i p.2)
  have mx := (Lp.stronglyMeasurable x).measurable
  have hm : Measurable (uncurry F) :=
    ((r.mu.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (mx.comp (measurable_fst.comp measurable_snd))).mul
      ((mx.comp (measurable_snd.comp measurable_snd)).mul
        (r.mv.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  refine integrate_both hm (fun i => ((r.hu i).integrable_mul (Lp.memLp x)).mul_prod
    ((Lp.memLp x).integrable_mul (r.hv i))) (r.hw.mul_const (‖x‖ ^ 2)) ?_ ?_ ?_
  · filter_upwards [r.bound] with i hi
    simp only [F, norm_mul]
    rw [integral_prod_mul (fun s => ‖r.u i s‖ * ‖x s‖) (fun t => ‖x t‖ * ‖r.v i t‖)]
    simp_rw [← norm_mul]
    refine (mul_le_mul (product_bound (r.hu i) (Lp.memLp x))
      (product_bound (Lp.memLp x) (r.hv i)) (integral_nonneg fun _ => norm_nonneg _)
      (by positivity)).trans ?_
    rw [Lp.toLp_coeFn]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hi (sq_nonneg ‖x‖))
  · intro i
    unfold F
    rw [integral_prod_mul (fun s => r.u i s * x s) (fun t => x t * r.v i t),
      product_eq (r.hu i) (Lp.memLp x), product_eq (Lp.memLp x) (r.hv i), Lp.toLp_coeFn]
  · filter_upwards [r.kernel] with p hp
    rw [← hp, ← integral_mul_const, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun i => by unfold F; ring)

def quadratic (K : Ω × Ω → ℝ) (x : Lp ℝ 2 μ) := ∫ p, K p * x p.1 * x p.2 ∂μ.prod μ

/-- Trace on the complement of constants for an arbitrary separated kernel.
The correction to the integrated diagonal is exactly the double average. -/
theorem kernel_trace (e : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (hone : ∀ᵐ s ∂μ, e 0 s = 1)
    (r : Split μ ν D K) :
    Integrable D μ ∧ Integrable K (μ.prod μ) ∧
    (∀ x : Lp ℝ 2 μ, Integrable (fun p => K p * x p.1 * x p.2) (μ.prod μ)) ∧
    Tendsto (fun N => ∑ j ∈ Finset.range N, quadratic K (e (j + 1))) atTop
      (𝓝 ((∫ s, D s ∂μ) - ∫ p, K p ∂μ.prod μ)) := by
  have hd := integrate_both (F := fun i s => r.u i s * r.v i s) (r.mu.mul r.mv)
    (fun i => (r.hu i).integrable_mul (r.hv i)) r.hw
    (r.bound.mono fun i h => (product_bound (r.hu i) (r.hv i)).trans h)
    (fun i => product_eq (r.hu i) (r.hv i)) r.diag
  have hc : (fun p => K p * e 0 p.1 * e 0 p.2) =ᵐ[μ.prod μ] K := by
    filter_upwards [quasiMeasurePreserving_fst.ae hone, quasiMeasurePreserving_snd.ae hone]
      with p hp hq
    simp only [hp, hq, mul_one]
  have hm := kernel_form r (e 0)
  refine ⟨hd.2.1, hm.2.1.congr hc, fun x => (kernel_form r x).2.1, ?_⟩
  rw [← hd.2.2, ← integral_congr_ae hc, ← hm.2.2, ← integral_sub hd.1 hm.1]
  exact trace_along e (quadratic K) r.hw r.bound fun x =>
    ⟨(kernel_form r x).1, (kernel_form r x).2.2⟩

end TriangleTrace
