module

public import TriangleTrace.Damping
public import TriangleTrace.Position
import Mathlib.Analysis.Complex.HasPrimitives

/-! The Schwarz–Christoffel primitive based at infinity. Integrating along
horizontal lines gives continuity even at the two finite prevertices. At
infinity use the shorter tail; the integral over the full line is zero. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set Real Metric
open Complex (I)
open scoped Topology ComplexConjugate

namespace TriangleTrace.SC

variable {a b c x : ℝ}

def velocity (a b c : ℝ) (z : ℂ) := Complex.exp (logF a b c z)

lemma velocity_diff (a b c : ℝ) (z : ℂ) (hz : 0 < z.im) :
    DifferentiableAt ℂ (velocity a b c) z := (logF_diff a b c z hz).cexp

lemma velocity_ne (a b c : ℝ) (z : ℂ) : velocity a b c z ≠ 0 := Complex.exp_ne_zero _

/-- Reflect the height for the auxiliary extension to the lower half-plane. -/
def profile (a b c t x : ℝ) : ℂ :=
  if t = 0 then scWeight a b c x * direction a b x else velocity a b c (liftPoint x |t|)

def primitive (a b c : ℝ) (z : ℂ) := ∫ x in Iic z.re, profile a b c z.im x

lemma profile_zero (a b c x : ℝ) : profile a b c 0 x = scWeight a b c x * direction a b x :=
  ite_eq_left rfl

lemma profile_pos (a b c : ℝ) {t : ℝ} (ht : 0 < t) :
    profile a b c t = fun x => velocity a b c (liftPoint x t) := by
  ext1 x
  simp [profile, ht.ne', abs_of_pos ht]

private lemma profile_cont (a b c : ℝ) (hx : x ≠ 0) (hx' : x ≠ 1) :
    Continuous (fun t => profile a b c t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    rw [continuousAt_iff_punctured_nhds, profile_zero]
    have h : Tendsto (fun u : ℝ => |u|) (𝓝[≠] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (continuous_abs.continuousWithinAt
        (s := {0}ᶜ) (x := (0 : ℝ))).tendsto, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu using abs_pos.mpr hu
    apply ((derivative_limit a b c hx hx').comp h).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu using (ite_eq_right (show u ≠ 0 from hu)).symm
  · have h := (velocity_diff a b c (liftPoint x |t|) (by simpa using abs_pos.mpr ht)).continuousAt
    apply (h.comp (f := fun u => liftPoint x |u|) (by unfold liftPoint; fun_prop)).congr
    filter_upwards [eventually_ne_nhds ht] with u hu using (ite_eq_right hu).symm

lemma ray_norm (a : ℝ) : ‖ray a‖ = 1 := by
  rw [ray, norm_neg, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
  simp [Complex.norm_exp]

lemma direction_norm (a b x : ℝ) : ‖direction a b x‖ = 1 := by
  unfold direction
  split_ifs <;> simp [ray_norm]

private lemma bounded (h : Angles a b c) : ∀ᵐ x : ℝ, ∀ t, ‖profile a b c t x‖ ≤ scWeight a b c x := by
  filter_upwards [volume.ae_ne 0, volume.ae_ne 1] with x hx hx'
  intro t
  by_cases ht : t = 0
  · rw [ht, profile_zero, norm_mul, direction_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (weight_pos ..)]
  rw [profile, ite_eq_right ht]
  exact (derivative_bound h hx hx').1 _

lemma profile_int (h : Angles a b c) (t : ℝ) : Integrable (profile a b c t) := by
  refine (weight_int h).mono' ?_ ((bounded h).mono fun x hx => hx t)
  by_cases ht : t = 0
  · subst t
    simp only [funext (profile_zero a b c)]
    have hd : Measurable (direction a b) := Measurable.piecewise measurableSet_Iio
      measurable_const (Measurable.piecewise measurableSet_Iio measurable_const measurable_const)
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (weight_int h).aestronglyMeasurable).mul hd.aestronglyMeasurable
  · have he : profile a b c t = fun x => velocity a b c (liftPoint x |t|) := by
      funext x; exact ite_eq_right ht
    rw [he]
    exact (horizontal_cont (velocity_diff a b c) _ (abs_pos.mpr ht)).aestronglyMeasurable

private lemma hb (h : Angles a b c) :
    ∀ᵐ x, ∀ t, 0 < t → ‖velocity a b c (liftPoint x t)‖ ≤ scWeight a b c x := by
  filter_upwards [bounded h] with x hx
  intro t ht
  simpa only [profile_pos a b c ht] using hx t

private lemma profile_top (h : Angles a b c) (hx : x ≠ 0) (hx' : x ≠ 1) :
    Tendsto (fun t => profile a b c t x) atTop (𝓝 0) := by
  apply (derivative_bound h hx hx').2.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [profile_pos a b c ht]; rfl

lemma profile_total (h : Angles a b c) (t : ℝ) : (∫ x, profile a b c t x) = 0 := by
  by_cases ht : t = 0
  · subst t
    refine boundary_zero (velocity_diff a b c) (weight_int h) (hb h) ?_ ?_
    · filter_upwards [volume.ae_ne 0, volume.ae_ne 1] with x hx hx' using
        (derivative_bound h hx hx').2
    · filter_upwards [volume.ae_ne 0, volume.ae_ne 1] with x hx hx' using
        (by rw [profile_zero]; exact derivative_limit a b c hx hx')
  have he : profile a b c t = fun x => velocity a b c (liftPoint x |t|) := by
    funext x; exact ite_eq_right ht
  have htend := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (F := profile a b c) (f := fun _ => 0) (scWeight a b c)
    (Eventually.of_forall fun u => (profile_int h u).aestronglyMeasurable)
    (Eventually.of_forall fun u => (bounded h).mono fun _ hx => hx u) (weight_int h)
    (by filter_upwards [volume.ae_ne 0, volume.ae_ne 1] with x hx hx' using profile_top h hx hx')
  rw [integral_zero] at htend
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) htend
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [he, profile_pos a b c hu]
  exact (horizontal_shift (velocity_diff a b c) (weight_int h) (hb h) hu (abs_pos.mpr ht)).1

theorem primitive_cont (h : Angles a b c) : Continuous (primitive a b c) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let F (w : ℂ) := (Iic w.re).indicator (profile a b c w.im)
  have he : primitive a b c = fun w => ∫ x, F w x := by
    funext w; exact (integral_indicator measurableSet_Iic).symm
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (F := F) (scWeight a b c)
    (Eventually.of_forall fun w => ((profile_int h w.im).indicator measurableSet_Iic).aestronglyMeasurable)
    (Eventually.of_forall fun w => (bounded h).mono fun x hx =>
      (norm_indicator_le_norm_self _ _).trans (hx w.im)) (weight_int h) ?_
  filter_upwards [volume.ae_ne 0, volume.ae_ne 1, volume.ae_ne z.re] with x hx hx' hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have ht := (profile_cont a b c hx hx').tendsto z.im
    change Tendsto _ _ (𝓝 (F z x))
    rw [show F z x = profile a b c z.im x from indicator_of_mem hl.le _]
    apply (ht.comp (Complex.continuous_im.tendsto z)).congr'
    filter_upwards [(Complex.continuous_re.tendsto z).eventually_const_lt hl] with w hw
    simp [F, hw.le]
  · simp only [F, indicator_of_notMem (show x ∉ Iic z.re from hl.not_ge)]
    apply tendsto_const_nhds.congr'
    filter_upwards [(Complex.continuous_re.tendsto z).eventually_lt_const hl] with w hw
    simp [hw.not_ge]

theorem primitive_deriv (h : Angles a b c) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (primitive a b c) (velocity a b c z) z := by
  have ho : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp ho z hz
  have hd : DifferentiableOn ℂ (velocity a b c) (ball z r) :=
    fun w hw => (velocity_diff a b c w (hs hw)).differentiableWithinAt
  have hw := hd.isConservativeOn.hasDerivAt_wedgeIntegral hd.continuousOn (mem_ball_self hr)
  apply (hw.const_add (primitive a b c z)).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hz] with w hw
  change 0 < w.im at hw
  have hi := profile_int h z.im
  rw [profile_pos a b c hz] at hi
  have hd := intervalIntegral.integral_Iic_sub_Iic (a := z.re) (b := w.re)
    hi.integrableOn hi.integrableOn
  have hv := (horizontal_shift (velocity_diff a b c) (weight_int h) (hb h) hz hw).2 w.re
  simp only [primitive, profile_pos a b c hw, profile_pos a b c hz, Complex.wedgeIntegral]
  unfold liftPoint at hd hv ⊢
  linear_combination hd + hv

private def tailRow (a b c : ℝ) (z : ℂ) :=
  if z.re ≤ 0 then (Iic z.re).indicator (profile a b c z.im)
  else -((Iic z.re)ᶜ.indicator (profile a b c z.im))

private lemma tail_lim (h : Angles a b c) (hx : x ≠ 0) (hx' : x ≠ 1) :
    Tendsto (fun z => tailRow a b c z x) (cocompact ℂ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((profile_top h hx hx').norm.eventually_lt_const
    (by simpa using he : ‖(0 : ℂ)‖ < ε))
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually
      (eventually_ge_atTop (|x| + N))] with z hz
  have hm : |x| + N ≤ |z.re| + |z.im| := hz.trans (Complex.norm_le_abs_re_add_abs_im _)
  have ht : profile a b c z.im x = profile a b c |z.im| x := by simp [profile]
  rw [dist_zero_right, tailRow]
  split_ifs with h₀
  · by_cases hxz : x ≤ z.re
    · rw [indicator_of_mem hxz, ht]
      apply hN
      rw [abs_of_nonpos h₀, abs_of_nonpos (hxz.trans h₀)] at hm
      linarith
    · simpa [hxz] using he
  · rw [Pi.neg_apply, norm_neg]
    by_cases hxz : x ≤ z.re
    · simpa [hxz] using he
    · rw [indicator_of_mem (show x ∈ (Iic z.re)ᶜ from hxz), ht]
      apply hN
      rw [abs_of_pos (not_le.mp h₀), abs_of_pos ((not_le.mp h₀).trans (not_le.mp hxz))] at hm
      linarith

theorem primitive_infty (h : Angles a b c) : Tendsto (primitive a b c) (cocompact ℂ) (𝓝 0) := by
  have : (cocompact ℂ).IsCountablyGenerated := by rw [← cobounded_eq_cocompact]; infer_instance
  have he : primitive a b c = fun z => ∫ x, tailRow a b c z x := by
    funext z
    unfold primitive tailRow
    split_ifs
    · exact (integral_indicator measurableSet_Iic).symm
    · simp only [Pi.neg_apply, integral_neg, integral_indicator measurableSet_Iic.compl,
        setIntegral_compl measurableSet_Iic (profile_int h _), profile_total h, zero_sub, neg_neg]
  rw [he, ← integral_zero ℝ ℂ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence (F := tailRow a b c)
    (scWeight a b c) (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    (weight_int h) ?_
  · unfold tailRow
    split_ifs
    · exact ((profile_int h _).indicator measurableSet_Iic).aestronglyMeasurable
    · exact ((profile_int h _).indicator measurableSet_Iic.compl).neg.aestronglyMeasurable
  · filter_upwards [bounded h] with x hx
    unfold tailRow
    split_ifs
    · exact (norm_indicator_le_norm_self _ _).trans (hx z.im)
    · rw [Pi.neg_apply, norm_neg]
      exact (norm_indicator_le_norm_self _ _).trans (hx z.im)
  · filter_upwards [volume.ae_ne 0, volume.ae_ne 1] with x hx hx' using tail_lim h hx hx'

end TriangleTrace.SC
