module

public import TriangleTrace.Kernel
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Resolve the kernel at a corner by integrating in the first variable only.
Each of the six half-sides is parametrized from its vertex (0) to its midpoint (1).
An atom at 1 supplies the integration constant. -/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory MeasureTheory.Measure Real Set

namespace TriangleTrace

abbrev radialMeasure : Measure ℝ := volume.restrict (Ioo 0 1) + dirac 1

abbrev halfSideMeasure : Measure (Fin 6 × ℝ) := count.prod radialMeasure

private lemma radial_integral {F G : ℝ → ℝ} {C y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hc : ContinuousOn F (Ioc 0 1)) (hm : Measurable G)
    (hb : ∀ r ∈ Ioo (0 : ℝ) 1, ‖G r‖ ≤ C / r)
    (hd : ∃ z, ∀ r ∈ Ioo (0 : ℝ) 1, r ≠ z → HasDerivAt F (G r) r) :
    (∫ r, (Ioi y).indicator (fun z => if z ∈ Ioo (0 : ℝ) 1 then -G z else F 1) r
      ∂radialMeasure) = F y := by
  let P (z : ℝ) := if z ∈ Ioo (0 : ℝ) 1 then -G z else F 1
  have hiG : IntegrableOn G (Ioo y 1) := by
    refine Integrable.mono' (g := fun _ => |C| / y) (integrableOn_const (by finiteness))
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (hb r ⟨hy.1.trans hr.1, hr.2⟩).trans
      (div_le_div₀ (abs_nonneg _) (le_abs_self _) hy.1 hr.1.le)
  have he : EqOn P (-G) (Ioo y 1) := fun _ hr =>
    ite_eq_left (show _ ∈ Ioo (0 : ℝ) 1 from ⟨hy.1.trans hr.1, hr.2⟩)
  have hi : Integrable ((Ioi y).indicator P) (volume.restrict (Ioo 0 1)) := by
    rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn, restrict_restrict measurableSet_Ioi,
      Ioi_inter_Ioo, max_eq_left hy.1.le]
    exact hiG.neg.congr_fun he.symm measurableSet_Ioo
  have ht : (∫ r in y..1, G r) = F 1 - F y := by
    obtain ⟨z, hz⟩ := hd
    have reg {l u : ℝ} (hl : y ≤ l) (h : l ≤ u) (hu : u ≤ 1) : IntervalIntegrable G volume l u :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le h).mpr (hiG.mono_set (Ioo_subset_Ioo hl hu))
    have eq {l u : ℝ} (hl : y ≤ l) (h : l ≤ u) (hu : u ≤ 1) (hne : z ∉ Ioo l u) :
        (∫ r in l..u, G r) = F u - F l :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
        (hc.mono (Icc_subset_Ioc (hy.1.trans_le hl) hu)) (fun r hr =>
          hz r (Ioo_subset_Ioo (hy.1.le.trans hl) hu hr) (ne_of_mem_of_not_mem hr hne))
        (reg hl h hu)
    by_cases h : z ∈ Ioo y 1
    · rw [← intervalIntegral.integral_add_adjacent_intervals (reg le_rfl h.1.le h.2.le)
        (reg h.1.le h.2.le le_rfl), eq le_rfl h.1.le h.2.le right_notMem_Ioo,
        eq h.1.le h.2.le le_rfl left_notMem_Ioo]
      ring
    exact eq le_rfl hy.2.le le_rfl h
  rw [intervalIntegral.integral_of_le hy.2.le, integral_Ioc_eq_integral_Ioo] at ht
  change (∫ r, (Ioi y).indicator P r ∂radialMeasure) = _
  rw [radialMeasure, integral_add_measure hi (integrable_dirac (by finiteness)),
    integral_indicator measurableSet_Ioi, restrict_restrict measurableSet_Ioi,
    Ioi_inter_Ioo, max_eq_left hy.1.le, setIntegral_congr_fun measurableSet_Ioo he,
    integral_dirac, indicator_of_mem (mem_Ioi.mpr hy.2)]
  simp only [P, right_notMem_Ioo, ↓reduceIte, Pi.neg_apply, integral_neg, ht]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Ω → ℝ} {K : Ω × Ω → ℝ}

/-- Analytic input: a row chart on each half-side, with bounded midpoint values
and first derivative at most `C / r`, uniformly in the second argument. Both
the prescribed diagonal and the off-diagonal kernel must be the indicated rows. -/
structure Rows (μ : Measure Ω) (D : Ω → ℝ) (K : Ω × Ω → ℝ) where
  part : Ω → Fin 6
  dist : Ω → ℝ
  part_meas : Measurable part
  dist_meas : Measurable dist
  dist_mem : ∀ᵐ s ∂μ, dist s ∈ Ioo (0 : ℝ) 1
  size : ∀ j, ∀ r ∈ Ioc (0 : ℝ) 1, μ.real {s | part s = j ∧ dist s < r} ≤ r
  F : Fin 6 × ℝ → Ω → ℝ
  G : Fin 6 × ℝ → Ω → ℝ
  mF : Measurable (uncurry F)
  mG : Measurable (uncurry G)
  cont : ∀ j t, ContinuousOn (fun r => F (j, r) t) (Ioc 0 1)
  deriv : ∀ j t, ∃ z, ∀ r ∈ Ioo (0 : ℝ) 1, r ≠ z →
    HasDerivAt (fun x => F (j, x) t) (G (j, r) t) r
  C : ℝ
  anchor : ∀ j t, ‖F (j, 1) t‖ ≤ C
  growth : ∀ i : Fin 6 × ℝ, i.2 ∈ Ioo (0 : ℝ) 1 → ∀ t, ‖G i t‖ ≤ C / i.2
  diag : ∀ᵐ s ∂μ, F (part s, dist s) s = D s
  kernel : ∀ᵐ p ∂μ.prod μ, F (part p.1, dist p.1) p.2 = K p

namespace Rows

variable (R : Rows μ D K)

private def U (i : Fin 6 × ℝ) : Ω → ℝ :=
  {s | R.part s = i.1 ∧ R.dist s < i.2}.indicator (fun _ => 1)

private def V (i : Fin 6 × ℝ) (t : Ω) :=
  if i.2 ∈ Ioo (0 : ℝ) 1 then -R.G i t else R.F (i.1, 1) t

private lemma factors {s : Ω} (hs : R.dist s ∈ Ioo (0 : ℝ) 1) (t : Ω) :
    (∫ i, R.U i s * R.V i t ∂halfSideMeasure) = R.F (R.part s, R.dist s) t := by
  let P (j : Fin 6) : ℝ := if R.part s = j then 1 else 0
  let Q := (Ioi (R.dist s)).indicator fun r => R.V (R.part s, r) t
  have he (i : Fin 6 × ℝ) : R.U i s * R.V i t = P i.1 * Q i.2 := by
    rcases i with ⟨j, r⟩
    by_cases h : R.part s = j
    · subst j
      by_cases h : R.dist s < r <;> simp [U, P, Q, indicator, h]
    · simp [U, P, indicator, h]
  simp_rw [he]
  rw [integral_prod_mul P Q, integral_count, show ∑ j, P j = 1 by simp [P], one_mul]
  exact radial_integral hs (R.cont _ t) (R.mG.comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const))
    (fun r hr => R.growth (_, r) hr t) (R.deriv _ t)

private lemma measurable_U : Measurable (uncurry R.U) := by
  have he : MeasurableSet {p : (Fin 6 × ℝ) × Ω | R.part p.2 = p.1.1} :=
    measurableSet_eq_fun (R.part_meas.comp measurable_snd) (measurable_fst.comp measurable_fst)
  have hl : MeasurableSet {p : (Fin 6 × ℝ) × Ω | R.dist p.2 < p.1.2} :=
    measurableSet_lt (R.dist_meas.comp measurable_snd) (measurable_snd.comp measurable_fst)
  exact Measurable.ite (he.inter hl) measurable_const measurable_const

private lemma measurable_V : Measurable (uncurry R.V) :=
  Measurable.ite ((measurable_snd.comp measurable_fst) measurableSet_Ioo) R.mG.neg
    (R.mF.comp (((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk
      measurable_snd))

variable [IsProbabilityMeasure μ]

private lemma left_L2 (i : Fin 6 × ℝ) : MemLp (R.U i) 2 μ :=
  memLp_indicator_const 2 ((measurableSet_eq_fun R.part_meas measurable_const).inter
    (measurableSet_lt R.dist_meas measurable_const)).nullMeasurableSet 1 (.inr (by finiteness))

private lemma right_L2 (i : Fin 6 × ℝ) : MemLp (R.V i) 2 μ := by
  refine MemLp.of_bound R.measurable_V.of_uncurry_left.aestronglyMeasurable
    (max (R.C / i.2) R.C) (Eventually.of_forall fun t => ?_)
  unfold V
  split_ifs with hi
  · rw [norm_neg]; exact le_max_of_le_left (R.growth i hi t)
  · exact le_max_of_le_right (R.anchor _ _)

private lemma left_bound (i : Fin 6 × ℝ) (hi : i.2 ∈ Ioc (0 : ℝ) 1) :
    ‖(R.left_L2 i).toLp _‖ ≤ √i.2 := by
  have hm : MeasurableSet {s | R.part s = i.1 ∧ R.dist s < i.2} :=
    (measurableSet_eq_fun R.part_meas measurable_const).inter
      (measurableSet_lt R.dist_meas measurable_const)
  change ‖indicatorConstLp (μ := μ) 2 hm (by finiteness) (1 : ℝ)‖ ≤ _
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
    ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
  exact sqrt_le_sqrt (R.size i.1 _ hi)

private lemma right_bound (i : Fin 6 × ℝ) (hi : i.2 ∈ Ioc (0 : ℝ) 1) :
    ‖(R.right_L2 i).toLp _‖ ≤ R.C / i.2 := by
  have h : ‖(R.right_L2 i).toLp _‖ ≤ R.C / i.2 * ‖Lp.const 2 μ (1 : ℝ)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(R.right_L2 i).coeFn_toLp, Lp.coeFn_const 2 μ (1 : ℝ)] with t h₁ h₂
    rw [h₁, h₂, const_apply, norm_one, mul_one, V]
    rcases hi.2.eq_or_lt with h | h
    · rw [h, div_one, ite_eq_right right_notMem_Ioo]
      exact R.anchor _ _
    · rw [ite_eq_left (show i.2 ∈ Ioo (0 : ℝ) 1 from ⟨hi.1, h⟩), norm_neg]
      exact R.growth i ⟨hi.1, h⟩ t
  simpa [Lp.norm_const 2 μ (1 : ℝ) (by norm_num), Measure.real] using h

include R in
/-- The factor norms have integrable product despite the `1/r` derivative bound. -/
theorem split : Nonempty (Split μ halfSideMeasure D K) := ⟨{
  u := R.U
  v := R.V
  w i := R.C * i.2 ^ ((1 / 2 : ℝ) - 1)
  mu := R.measurable_U
  mv := R.measurable_V
  hu := R.left_L2
  hv := R.right_L2
  hw := by
    have h : Integrable (fun r : ℝ => r ^ ((1 / 2 : ℝ) - 1)) radialMeasure :=
      integrable_add_measure.mpr ⟨(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
        (by norm_num), integrable_dirac (by finiteness)⟩
    exact (h.const_mul R.C).comp_snd _
  bound := by
    have h : ∀ᵐ r ∂radialMeasure, r ∈ Ioc (0 : ℝ) 1 := by
      rw [radialMeasure, ae_add_measure_iff, ae_dirac_eq]
      exact ⟨(ae_restrict_mem measurableSet_Ioo).mono fun _ hr => Ioo_subset_Ioc_self hr,
        show (1 : ℝ) ∈ Ioc (0 : ℝ) 1 from ⟨zero_lt_one, le_rfl⟩⟩
    filter_upwards [quasiMeasurePreserving_snd.ae h] with i hi
    refine (mul_le_mul (R.left_bound i hi) (R.right_bound i hi) (norm_nonneg _)
      (sqrt_nonneg _)).trans_eq ?_
    rw [rpow_sub_one hi.1.ne', Real.sqrt_eq_rpow]
    ring
  diag := by
    filter_upwards [R.dist_mem, R.diag] with s hs h using (R.factors hs s).trans h
  kernel := by
    filter_upwards [quasiMeasurePreserving_fst.ae R.dist_mem, R.kernel] with p hp h
      using (R.factors hp p.2).trans h
}⟩

end Rows
end TriangleTrace
