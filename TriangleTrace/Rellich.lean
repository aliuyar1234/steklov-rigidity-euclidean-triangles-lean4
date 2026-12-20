module

public import TriangleTrace.Poincare
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TriangleTrace.Rolle

/-! Compact trace on the triangle. For any ultrafilter on the smooth unit
ball, differences have small means on every cell. Subdivide in the two
coordinates to get the bulk L² estimate, then use the trace inequality. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace TriangleTrace.Triangle

variable {T : Triangle} {p : Ultrafilter T.Fields} {S : Set ℂ} {d : ℝ}

private def differences (p : Ultrafilter T.Fields) : Filter T.Fields :=
  map (fun z => z.1 - z.2) ((p : Filter T.Fields) ×ˢ (p : Filter T.Fields))

private def Controlled (p : Ultrafilter T.Fields) (d : ℝ) (S : Set ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w in differences p,
    (∫ z in S, w.1 z ^ 2) ≤ 2*d^2 * (∫ z in S, ‖w.2.1 z‖^2) + ε

private def Small (T : Triangle) : Set T.Fields := Metric.ball 0 1 ∩ (T.smooth : Set T.Fields)

private lemma small_diff (hp : T.Small ∈ p) :
    ∀ᶠ w in differences p, w ∈ T.smooth ∧ ‖w.2.1‖ ≤ 2 := by
  have he : ∀ᶠ x in (p : Filter T.Fields), ‖x‖ < 1 ∧ x ∈ T.smooth := by
    filter_upwards [show ∀ᶠ x in (p : Filter T.Fields), x ∈ T.Small from hp] with x hx
    exact ⟨mem_ball_zero_iff.mp hx.1,hx.2⟩
  apply eventually_map.mpr
  filter_upwards [he.prod_mk he] with z hz
  have hn := (norm_sub_le z.1 z.2).trans (show ‖z.1‖ + ‖z.2‖ ≤ 2 by linarith [hz.1.1,hz.2.1])
  rw [Prod.norm_def, Prod.norm_def (z.1-z.2).2] at hn
  exact ⟨T.smooth.sub_mem hz.1.2 hz.2.2, (max_le_iff.mp (max_le_iff.mp hn).2).1⟩

private lemma control_cell (hp : T.Small ∈ p) (hS : S ⊆ T.domain) (hs : MeasurableSet S)
    (hc : Convex ℝ S) (hd : ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖ ≤ d) : Controlled p d S := by
  let e := indicatorConstLp 2 hs (measure_ne_top T.area S) (1 : ℝ)
  let m (w : T.Fields) := ⟪e,w.1⟫
  have hm : ∀ᶠ w in (p : Filter T.Fields), m w ∈ Metric.closedBall 0 ‖e‖ := by
    filter_upwards [show ∀ᶠ x in (p : Filter T.Fields), x ∈ T.Small from hp] with w hw
    have hn := hw.1
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hn
    exact mem_closedBall_zero_iff.mpr ((norm_inner_le_norm (𝕜 := ℝ) e w.1).trans
      (mul_le_of_le_one_right (norm_nonneg _) (le_max_left .. |>.trans hn.le)))
  obtain ⟨a, -, ha⟩ := ultra_limit (isCompact_closedBall _ _) hm
  have hm' : Tendsto m (differences p) (𝓝 0) := by
    rw [differences, tendsto_map'_iff]
    simpa only [m, sub_self, Function.comp_def, Prod.fst_sub, inner_sub_right] using
      (ha.comp tendsto_fst).sub (ha.comp tendsto_snd)
  intro ε hε
  have ht := (hm'.pow 2).div_const (volume.real S)
  filter_upwards [small_diff hp, ht.eventually_lt_const (by simpa : 0^2 / volume.real S < ε)]
    with w hw h
  obtain ⟨u,hu,hx,hg,-⟩ := hw.1
  have ha : ae (volume.restrict S) ≤ ae T.area := ae_mono (Measure.restrict_mono_set _ hS)
  have he : m w = ∫ z in S, u z := by
    have hμ : T.area.restrict S = volume.restrict S := Measure.restrict_restrict_of_subset hS
    unfold m e
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner, hμ]
    apply integral_congr_ae
    filter_upwards [hx.filter_mono ha] with x h using by simp [h]
  rw [he] at h
  have hx' : (∫ z in S, w.1 z^2) = ∫ z in S, u z^2 := by
    apply integral_congr_ae
    filter_upwards [hx.filter_mono ha] with z hz using by rw [hz]
  have hg' : (∫ z in S, ‖w.2.1 z‖^2) = ∫ z in S, ‖grad u z‖^2 := by
    apply integral_congr_ae
    filter_upwards [hg.filter_mono ha] with z hz using by rw [hz]
  rw [hx',hg']
  exact (cell_estimate hu (hS.trans interior_subset) hs hc hd).trans (add_le_add_right h.le _)

private lemma Controlled.split (hS : S ⊆ T.domain) (hs : MeasurableSet S)
    (f : ℂ →L[ℝ] ℝ) (a : ℝ) (hl : Controlled p d (S ∩ {z | f z ≤ a}))
    (hr : Controlled p d (S ∩ {z | a < f z})) : Controlled p d S := by
  let A := S ∩ {z | f z ≤ a}
  let B := S ∩ {z | a < f z}
  have hb : MeasurableSet B := hs.inter (isOpen_lt continuous_const f.continuous).measurableSet
  have hd : Disjoint A B := disjoint_left.mpr fun z hx hy => (show a < f z from hy.2).not_ge hx.2
  have he : S = A ∪ B := by ext; simp [A, B, ← and_or_left, le_or_gt]
  have add {g : ℂ → ℝ} (hi : Integrable g T.area) :
      (∫ z in S, g z) = (∫ z in A, g z) + ∫ z in B, g z := by
    have hi' : IntegrableOn g T.domain := hi
    rw [he, setIntegral_union hd hb (hi'.mono_set (inter_subset_left.trans hS))
      (hi'.mono_set (inter_subset_left.trans hS))]
  intro ε hε
  filter_upwards [hl _ (half_pos hε), hr _ (half_pos hε)] with w h₁ h₂
  rw [add ((memLp_two_iff_integrable_sq (Lp.memLp w.1).aestronglyMeasurable).mp (Lp.memLp w.1)),
    add ((memLp_two_iff_integrable_sq_norm (Lp.memLp w.2.1).aestronglyMeasurable).mp
      (Lp.memLp w.2.1))]
  unfold A B
  linarith only [h₁,h₂]

private lemma slice (f : ℂ →L[ℝ] ℝ) (hd : 0 < d) (hS : S ⊆ T.domain)
    (hs : MeasurableSet S) (hc : Convex ℝ S)
    (h : ∀ A ⊆ S, MeasurableSet A → Convex ℝ A →
      (∀ x ∈ A, ∀ y ∈ A, |f y - f x| ≤ d/2) → Controlled p d A) : Controlled p d S := by
  obtain ⟨C,hC⟩ := T.hull_compact.exists_bound_of_continuousOn f.continuous.continuousOn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*C/(d/2)) (by norm_num : (1:ℝ) < 2)
  suffices ∀ A ⊆ S, MeasurableSet A → Convex ℝ A → ∀ a : ℝ,
      (∀ x ∈ A, a ≤ f x ∧ f x ≤ a + 2^n * (d/2)) → Controlled p d A by
    refine this S Subset.rfl hs hc (-C) fun x hx => ?_
    have hb := hC x (interior_subset (hS hx))
    rw [Real.norm_eq_abs, abs_le] at hb
    exact ⟨hb.1, by linarith [hb.2, (div_lt_iff₀ (half_pos hd)).mp hn]⟩
  clear hn
  have hf : IsLinearMap ℝ f := ⟨map_add f, map_smul f⟩
  induction n with
  | zero =>
    intro A hA ha hca a hb
    exact h A hA ha hca (fun x hx y hy => abs_le.mpr (by constructor <;> linarith [hb x hx,hb y hy]))
  | succ n ih =>
    intro A hA ha hca a hb
    let b := a + 2^n * (d/2)
    apply Controlled.split (hA.trans hS) ha f b
    · exact ih _ (inter_subset_left.trans hA)
        (ha.inter (isClosed_le f.continuous continuous_const).measurableSet)
        (hca.inter (convex_halfSpace_le hf b)) a (fun _ hx => ⟨(hb _ hx.1).1,hx.2⟩)
    · refine ih _ (inter_subset_left.trans hA)
        (ha.inter (isOpen_lt continuous_const f.continuous).measurableSet)
        (hca.inter (convex_halfSpace_gt hf b)) b (fun x hx => ⟨hx.2.le, ?_⟩)
      have he := (hb x hx.1).2
      rw [pow_succ] at he
      unfold b
      linarith

private lemma bulk (hp : T.Small ∈ p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in differences p, ‖w.1‖^2 < ε := by
  let d := Real.sqrt (ε/32)
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have h : Controlled p d T.domain := by
    apply slice Complex.reCLM hd Subset.rfl isOpen_interior.measurableSet T.hull_convex.interior
    intro A hA ha hca hx
    apply slice Complex.imCLM hd hA ha hca
    intro B hB hb hcb hy
    refine control_cell hp (hB.trans hA) hb hcb fun x h y k => ?_
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.sub_re, Complex.sub_im]
    exact (add_le_add (hx x (hB h) y (hB k)) (hy x h y k)).trans_eq (add_halves _)
  filter_upwards [h _ (half_pos hε), small_diff hp] with w hw hn
  have h' : ‖w.1‖^2 ≤ 2*d^2 * ‖w.2.1‖^2 + ε/2 := by
    rw [l2_sq_real (x := w.1) (.refl _ _), l2_sq (x := w.2.1) (.refl _ _)]
    exact hw
  have hg := pow_le_pow_left₀ (norm_nonneg _) hn.2 2
  refine h'.trans_lt ((add_le_add_left (mul_le_mul_of_nonneg_left hg (by positivity)) _).trans_lt ?_)
  rw [show d^2 = ε/32 from Real.sq_sqrt (by positivity)]
  linarith

private lemma trace_cauchy (hp : T.Small ∈ p) :
    Cauchy (map (fun w => w.2.2) (p : Filter T.Fields)) := by
  obtain ⟨C,hC,h⟩ := T.estimates
  refine cauchy_map_iff.mpr ⟨p.neBot, Metric.uniformity_basis_dist.tendsto_right_iff.mpr ?_⟩
  intro ε hε
  suffices ∀ᶠ w in differences p, ‖w.2.2‖ < ε by
    exact (eventually_map.mp this).mono fun z hz => by
      change dist z.1.2.2 z.2.2.2 < ε
      rw [dist_eq_norm]; exact hz
  let D := det T.p T.q T.r
  have hD : 0 < D := T.det_pos
  let δ := D*ε^2/8
  have hδ : 0 < δ := by unfold δ; positivity
  have hq : 0 < 6+C^2/δ := by positivity
  filter_upwards [small_diff hp, bulk hp (div_pos (show 0 < D*ε^2/2 by positivity) hq)]
    with w hw h₁
  have h₂ : D * ‖w.2.2‖^2 ≤ (6+C^2/δ)*‖w.1‖^2 + δ*‖w.2.1‖^2 :=
    (h ⟨w,T.smooth.le_topologicalClosure hw.1⟩ δ hδ).1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw.2 2) hδ.le
  have h₄ := (lt_div_iff₀ hq).mp h₁
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  apply lt_of_mul_lt_mul_left _ hD.le
  linarith only [h₂,h₃,h₄, show δ = D*ε^2/8 from rfl]

theorem compact_trace (T : Triangle) : IsCompactOperator T.tr := by
  let f (w : T.Fields) := w.2.2
  have hb : TotallyBounded (f '' T.Small) := by
    apply totallyBounded_iff_ultrafilter.mpr
    intro q hq
    have he : f '' T.Small ∈ q := le_principal_iff.mp hq
    rw [← Ultrafilter.ofComapInfPrincipal_eq_of_map he, Ultrafilter.coe_map]
    exact trace_cauchy (Ultrafilter.ofComapInfPrincipal_mem he)
  refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mpr
    ⟨Metric.ball 0 1, Metric.ball_mem_nhds _ zero_lt_one, _root_.closure (f '' T.Small),
      hb.closure.isCompact_of_isClosed isClosed_closure, ?_⟩
  rintro _ ⟨w,hw,rfl⟩
  have hf : Continuous f := continuous_snd.comp continuous_snd
  exact image_closure_subset_closure_image hf ⟨w.val, Metric.isOpen_ball.inter_closure
    ⟨mem_ball_zero_iff.mpr (mem_ball_zero_iff.mp hw), w.property⟩, rfl⟩

end TriangleTrace.Triangle
