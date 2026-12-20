module

public import TriangleTrace.Arclength
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The increasing arclength coordinate and its inverse identify the weighted
line with the open unit interval, preserving both arclength and its order. -/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory MeasureTheory.Measure Set Real
open scoped Topology

namespace TriangleTrace

abbrev ds : Measure ℝ := onC volume

lemma ds_probability : IsProbabilityMeasure ds := by
  constructor
  rw [ds, onC, restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

def position (a b c x : ℝ) := ∫ y in Iic x, scWeight a b c y

variable {a b c x s : ℝ}

def rate (a b x : ℝ) := (a - 1) / x + (b - 1) / (x - 1)

lemma log_weight_deriv (a b c : ℝ) (hx : x ≠ 0) (hx' : x ≠ 1) :
    HasDerivAt (fun t => log (scWeight a b c t)) (rate a b x) x := by
  simp only [scWeight, log_exp, logFactors, log_abs]
  have h := (((hasDerivAt_log hx).const_mul (a - 1)).add
    ((((hasDerivAt_id' x).const_sub 1).log (sub_ne_zero.mpr hx'.symm)).const_mul
      (b - 1))).const_add (logScale a b c)
  convert! h using 1
  rw [rate, ← neg_sub x 1, neg_div_neg_eq]
  ring

lemma weight_deriv (a b c : ℝ) (hx : x ≠ 0) (hx' : x ≠ 1) :
    HasDerivAt (scWeight a b c) (scWeight a b c x * rate a b x) x := by
  simpa only [exp_log (weight_pos ..)] using (log_weight_deriv a b c hx hx').exp

namespace Angles

variable (h : Angles a b c)
include h

lemma pos_diff (x y : ℝ) : position a b c y - position a b c x = ∫ t in x..y, scWeight a b c t :=
  intervalIntegral.integral_Iic_sub_Iic (weight_int h).integrableOn (weight_int h).integrableOn

lemma pos_cont : Continuous (position a b c) := by
  have he : position a b c = fun x => (∫ t in (0 : ℝ)..x, scWeight a b c t) + position a b c 0 :=
    funext fun x => (sub_eq_iff_eq_add.mp (h.pos_diff 0 x))
  rw [he]
  exact ((weight_int h).continuous_primitive 0).add continuous_const

lemma pos_deriv (hx : x ≠ 0) (hx' : x ≠ 1) :
    HasDerivAt (position a b c) (scWeight a b c x) x := by
  have hm : Measurable (scWeight a b c) := by unfold scWeight logFactors; fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right (a := x) (weight_int h).intervalIntegrable
    hm.stronglyMeasurable.stronglyMeasurableAtFilter (weight_deriv a b c hx hx').continuousAt
  exact (hd.add_const (position a b c x)).congr_of_eventuallyEq
    (Eventually.of_forall fun y => sub_eq_iff_eq_add.mp (h.pos_diff x y))

lemma pos_mono : StrictMono (position a b c) := by
  intro x y hxy
  rw [← sub_pos, h.pos_diff, intervalIntegral.integral_of_le hxy.le,
    setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun t => (weight_pos a b c t).le) (weight_int h).integrableOn]
  have he : support (scWeight a b c) = univ := eq_univ_of_forall fun z => (weight_pos a b c z).ne'
  rw [he, univ_inter, Real.volume_Ioc, ENNReal.ofReal_pos]
  exact sub_pos.mpr hxy

omit h in
lemma pos_bot (a b c : ℝ) : Tendsto (position a b c) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

lemma pos_top : Tendsto (position a b c) atTop (𝓝 1) := by
  have ht := (tendsto_integral_Ioi_zero (μ := volume) (f := scWeight a b c) tendsto_id).const_sub 1
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards with y
  simp only [id, ← compl_Iic, setIntegral_compl measurableSet_Iic (weight_int h),
    weight_integral h, sub_sub_cancel, position]

lemma pos_mem (x : ℝ) : position a b c x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨y, hy⟩ := exists_lt x
  obtain ⟨z, hz⟩ := exists_gt x
  exact ⟨lt_of_le_of_lt (le_of_tendsto (pos_bot a b c) ((eventually_le_atBot y).mono
    fun _ he => h.pos_mono.monotone he)) (h.pos_mono hy),
    lt_of_lt_of_le (h.pos_mono hz) (ge_of_tendsto h.pos_top ((eventually_ge_atTop z).mono
      fun _ he => h.pos_mono.monotone he))⟩

lemma pos_range : range (position a b c) = Ioo (0 : ℝ) 1 := by
  refine Subset.antisymm (range_subset_iff.mpr h.pos_mem) (fun y hy => ?_)
  obtain ⟨u, hu⟩ := ((pos_bot a b c).eventually (gt_mem_nhds hy.1)).exists
  obtain ⟨v, hv⟩ := (h.pos_top.eventually (lt_mem_nhds hy.2)).exists
  exact intermediate_value_univ u v h.pos_cont ⟨le_of_lt hu, le_of_lt hv⟩

lemma pos_embed : MeasurableEmbedding (position a b c) :=
  h.pos_cont.measurableEmbedding h.pos_mono.injective

/-- Real preimage of the point at arclength `s` measured from the prevertex at infinity. -/
def point : ℝ → ℝ := h.pos_embed.invFun

lemma point_pos (x : ℝ) : h.point (position a b c x) = x := h.pos_embed.leftInverse_invFun x

lemma pos_point (hs : s ∈ Ioo (0 : ℝ) 1) : position a b c (h.point s) = s := by
  rw [← h.pos_range] at hs
  obtain ⟨x, rfl⟩ := hs
  rw [h.point_pos]

lemma point_meas : Measurable h.point := h.pos_embed.measurable_invFun

lemma point_cont (hs : s ∈ Ioo (0 : ℝ) 1) : ContinuousAt h.point s := by
  have ht := h.pos_mono.isEmbedding_of_ordConnected (by rw [h.pos_range]; exact ordConnected_Ioo)
  rw [ContinuousAt, ht.tendsto_nhds_iff, h.pos_point hs]
  exact tendsto_id.congr' ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hs)).mono
    fun _ ht => (h.pos_point ht).symm)

lemma point_deriv (hs : s ∈ Ioo (0 : ℝ) 1) (hx : h.point s ≠ 0) (hx' : h.point s ≠ 1) :
    HasDerivAt h.point (scWeight a b c (h.point s))⁻¹ s :=
  HasDerivAt.of_local_left_inverse (h.point_cont hs) (h.pos_deriv hx hx') (weight_pos ..).ne'
    ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hs)).mono fun _ => h.pos_point)

lemma point_transport : MeasurePreserving h.point ds (arclength a b c) := by
  refine ⟨h.point_meas, Measure.ext_of_Iic _ _ (fun x => ?_)⟩
  have he : h.point ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Ioc 0 (position a b c x) := by
    ext t
    rw [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨ht, hs⟩
      exact ⟨hs.1, (h.pos_point hs).symm.trans_le (h.pos_mono.monotone ht)⟩
    · rintro ⟨ht, ht'⟩
      have hs : t ∈ Ioo (0 : ℝ) 1 := ⟨ht, ht'.trans_lt (h.pos_mem x).2⟩
      exact ⟨h.pos_mono.le_iff_le.mp ((h.pos_point hs).trans_le ht'), hs⟩
  rw [map_apply h.point_meas measurableSet_Iic, ds, onC,
    restrict_apply (h.point_meas measurableSet_Iic), he, Real.volume_Ioc, sub_zero,
    sc_measure h measurableSet_Iic, position]

lemma pos_transport : MeasurePreserving (position a b c) (arclength a b c) ds := by
  refine ⟨h.pos_cont.measurable, ?_⟩
  have he : position a b c ∘ h.point =ᵐ[ds] id :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ => h.pos_point
  rw [← h.point_transport.map_eq, Measure.map_map h.pos_cont.measurable h.point_meas,
    Measure.map_congr he, Measure.map_id]

end Angles

def angleAt (s : ℝ) := 2 * π * s

lemma disk_transport : MeasurePreserving angleAt ds uniformAngle := by
  have hp : 0 < 2 * π := by positivity
  have hm : Measurable angleAt := measurable_const.mul measurable_id
  have he : angleAt ⁻¹' Ioc (0 : ℝ) (2 * π) = Ioc 0 1 := by
    ext t
    simp [angleAt, mul_pos_iff_of_pos_left hp, mul_le_iff_le_one_right hp]
  refine ⟨hm, ?_⟩
  rw [ds, onC, restrict_congr_set Ioo_ae_eq_Ioc, ← he, ← restrict_map hm measurableSet_Ioc]
  unfold angleAt uniformAngle
  rw [Real.map_volume_mul_left hp.ne', abs_of_pos (inv_pos.mpr hp), restrict_smul]

end TriangleTrace
