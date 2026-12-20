module

public import TriangleTrace.Estimates
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Approximate the identity on L² by averaging in balls about inward
dilates. Every ball lies strictly inside the triangle, including those
used at the vertices. The row integral is 1 and the column integral is
bounded by the inverse Jacobian of the dilation. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology Convolution BoundedContinuousFunction RealInnerProductSpace

namespace TriangleTrace.Triangle

variable (T : Triangle) (t : ℝ) (b : ContDiffBump (0 : ℂ))

def bumpRow (x y : ℂ) := b.normed volume (T.shrink t x - y)

def Fits := ∀ x ∈ T.hull, tsupport (T.bumpRow t b x) ⊆ T.domain

theorem interior_bumps : ∃ φ : ℝ → ContDiffBump (0 : ℂ),
    Tendsto (fun t => (φ t).rOut) (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ t in 𝓝[>] 0, T.Fits t (φ t) := by
  have h (t : ℝ) : ∃ b : ContDiffBump (0 : ℂ), t ∈ Ioo (0:ℝ) 1 → b.rOut ≤ t ∧ T.Fits t b := by
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · have hc : Continuous (T.shrink t) := by unfold shrink; fun_prop
      obtain ⟨δ,hδ,hs⟩ := (T.hull_compact.image hc).exists_cthickening_subset_open
        isOpen_interior (image_subset_iff.mpr fun _ hx => T.inside ht hx)
      have hd := lt_min ht.1 hδ
      let b : ContDiffBump (0 : ℂ) := ⟨_, min t δ, half_pos hd, half_lt_self hd⟩
      refine ⟨b,fun _ => ⟨min_le_left ..,fun x hx y hy => hs ?_⟩⟩
      have hm := tsupport_comp_subset_preimage (f := fun y => T.shrink t x - y)
        (b.normed volume) (by fun_prop) hy
      rw [b.tsupport_normed_eq, mem_preimage, mem_closedBall, dist_zero_right] at hm
      exact mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hx)
        (by rw [dist_eq_norm_sub']; exact hm.trans (min_le_right ..))
    exact ⟨default,fun ht' => (ht ht').elim⟩
  choose φ hφ using h
  have ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), (φ t).rOut ≤ t ∧ T.Fits t (φ t) :=
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one).mono hφ
  exact ⟨φ,squeeze_zero' (Eventually.of_forall fun t => (φ t).rOut_pos.le)
    (ha.mono fun _ h => h.1) nhdsWithin_le_nhds,ha.mono fun _ h => h.2⟩

variable {T t b}

private lemma Fits.zero (hb : T.Fits t b) {x : ℂ} (hx : x ∈ T.hull) (y : ℂ) (hy : y ∉ T.domain) :
    T.bumpRow t b x y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hb x hx h)

private lemma row_mass (hb : T.Fits t b) {x : ℂ} (hx : x ∈ T.hull) :
    (∫ y, T.bumpRow t b x y ∂T.area) = 1 := by
  rw [area, setIntegral_eq_integral_of_forall_compl_eq_zero (hb.zero hx)]
  exact (integral_sub_left_eq_self _ volume _).trans b.integral_normed

private lemma column_mass (T : Triangle) (b : ContDiffBump (0 : ℂ)) (ht : t < 1/2) (y : ℂ) :
    (∫ x, T.bumpRow t b x y ∂T.area) ≤ 4 := by
  have h : 0 < 1 - t := by linarith
  let g (z : ℂ) := b.normed volume ((t:ℂ) * T.chart Complex.I - y + z)
  have hg : (∫ z, g z) = 1 := (integral_add_left_eq_self _ _).trans b.integral_normed
  have he (x : ℂ) : T.bumpRow t b x y = g ((1-t) • x) := by
    simp only [g, bumpRow, shrink, Complex.real_smul, add_sub_right_comm]
  simp_rw [area,he]
  refine (setIntegral_le_integral ((integrable_of_integral_eq_one hg).comp_smul h.ne')
    (Eventually.of_forall fun _ => b.nonneg_normed _)).trans ?_
  rw [Measure.integral_comp_smul_of_nonneg _ _ _ (hR := h.le),Complex.finrank_real_complex,hg,
    smul_eq_mul,mul_one, inv_le_iff_one_le_mul₀ (sq_pos_of_pos h)]
  nlinarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (t b) (u : Lp E 2 T.area)

def mollify (x : ℂ) := ∫ y, T.bumpRow t b x y • u y ∂T.area

lemma mollify_diff : ContDiff ℝ 1 (mollify t b u) := by
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip
  have h := (b.hasCompactSupport_normed (μ := volume)).contDiff_convolution_right (n := 1) L
    ((Lp.memLp u).integrable (by norm_num)).locallyIntegrable b.contDiff_normed
  exact h.comp (show ContDiff ℝ 1 (T.shrink t) by unfold shrink; fun_prop)

def mollifyLp : Lp E 2 T.area := (T.area_L2 (mollify_diff t b u).continuous.continuousOn).toLp _

lemma mollify_ae : ⇑(mollifyLp t b u) =ᵐ[T.area] mollify t b u :=
  (T.area_L2 (mollify_diff t b u).continuous.continuousOn).coeFn_toLp

private lemma row_int (x : ℂ) : Integrable (fun y => T.bumpRow t b x y • u y) T.area :=
  b.hasCompactSupport_normed.convolutionExists_right
    (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip
    ((Lp.memLp u).integrable (by norm_num)).locallyIntegrable b.continuous_normed _

variable {t b} [CompleteSpace E]

private lemma mollify_bound (ht : t < 1/2) (hb : T.Fits t b) :
    ‖mollifyLp t b u‖ ≤ 2 * ‖u‖ := by
  let g (x y : ℂ) := T.bumpRow t b x y * ‖u y‖^2
  obtain ⟨C,hC⟩ := (b.hasCompactSupport_normed (μ := volume)).exists_bound_of_continuous
    b.continuous_normed
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  have hg : Integrable (Function.uncurry g) (T.area.prod T.area) := by
    have hc : Continuous (Function.uncurry (T.bumpRow t b)) :=
      b.continuous_normed.comp (f := fun p : ℂ × ℂ => T.shrink t p.1 - p.2) (by unfold shrink; fun_prop)
    exact (hi.comp_snd T.area).bdd_mul hc.aestronglyMeasurable (Eventually.of_forall fun _ => hC _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [l2_sq (mollify_ae t b u), mul_pow, l2_sq (x := u) (.refl _ _), ← integral_const_mul]
  refine le_trans (b := ∫ x, ∫ y, g x y ∂T.area ∂T.area) (integral_mono_ae ?_
    hg.integral_prod_left ?_) ?_
  · have h := T.area_L2 (mollify_diff t b u).continuous.continuousOn
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  · filter_upwards [T.area_mem,hg.prod_right_ae] with x hx hgx
    let w := mollify t b u x
    have hw := row_int t b u x
    have hx' : Integrable (T.bumpRow t b x) T.area := integrable_of_integral_eq_one (row_mass hb hx)
    have h := integral_mono (((hw.const_inner w).const_mul 2).sub (hx'.mul_const (‖w‖^2))) hgx
      (fun y => by
        simp only [g,real_inner_smul_right,Pi.sub_apply,Function.uncurry_apply_pair]
        have h := mul_nonneg (show 0 ≤ T.bumpRow t b x y from b.nonneg_normed _)
          (sq_nonneg ‖w-u y‖)
        rw [norm_sub_sq_real] at h
        linarith only [h])
    simp only [Pi.sub_apply,Function.uncurry_apply_pair] at h
    rw [integral_sub ((hw.const_inner w).const_mul _) (hx'.mul_const _), integral_const_mul,
      integral_inner hw, integral_mul_const, row_mass hb hx, show (∫ y, T.bumpRow t b x y • u y ∂T.area) = w from rfl,
      real_inner_self_eq_norm_sq] at h
    change ‖w‖^2 ≤ _
    linarith only [h]
  rw [integral_integral_swap hg]
  refine integral_mono hg.integral_prod_right (hi.const_mul _) fun y => ?_
  unfold g
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (by norm_num; exact column_mass T b ht y) (sq_nonneg _)

private lemma mollify_dist (v : Lp E 2 T.area) (ht : t < 1/2) (hb : T.Fits t b) :
    dist (mollifyLp t b u) (mollifyLp t b v) ≤ 2 * dist u v := by
  have h : mollifyLp t b u - mollifyLp t b v = mollifyLp t b (u-v) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (mollifyLp t b u) (mollifyLp t b v), mollify_ae t b u,
      mollify_ae t b v, mollify_ae t b (u-v)] with x hx hu hv hw
    rw [hx, Pi.sub_apply, hu, hv, hw, mollify, mollify, mollify,
      ← integral_sub (row_int t b u x) (row_int t b v x)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v] with y hy using by rw [hy,Pi.sub_apply,smul_sub]
  rw [dist_eq_norm_sub, h, dist_eq_norm_sub]
  exact mollify_bound _ ht hb

variable {φ : ℝ → ContDiffBump (0 : ℂ)}

private lemma mollify_continuous (g : ℂ →ᵇ E)
    (hl : Tendsto (fun t => (φ t).rOut) (𝓝[>] 0) (𝓝 0))
    (hf : ∀ᶠ t in 𝓝[>] 0, T.Fits t (φ t)) :
    Tendsto (fun t => mollifyLp t (φ t) (BoundedContinuousFunction.toLp 2 T.area ℝ g))
      (𝓝[>] 0) (𝓝 (BoundedContinuousFunction.toLp 2 T.area ℝ g)) := by
  let v := BoundedContinuousFunction.toLp 2 T.area ℝ g
  let F (t : ℝ) : ℂ → E := (φ t).normed volume ⋆[lsmul ℝ ℝ] (g : ℂ → E)
  have he (t : ℝ) (ht : T.Fits t (φ t)) (x : ℂ) (hx : x ∈ T.hull) :
      mollify t (φ t) v x = F t (T.shrink t x) := by
    unfold F mollify
    rw [convolution_lsmul_swap]
    refine Eq.trans (b := ∫ y, T.bumpRow t (φ t) x y • g y ∂T.area) (integral_congr_ae ?_)
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [ht.zero hx y hy,zero_smul]))
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 T.area ℝ g] with y hy
    rw [show v y = _ from hy]
  have h (x : ℂ) : Tendsto (fun t => F t (T.shrink t x)) (𝓝[>] 0) (𝓝 (g x)) :=
    convolution_tendsto_right (Eventually.of_forall fun t => (φ t).nonneg_normed)
      (Eventually.of_forall fun t => (φ t).integral_normed)
      (ContDiffBump.tendsto_support_normed_smallSets hl)
      (Eventually.of_forall fun _ => g.continuous.aestronglyMeasurable)
      ((g.continuous.tendsto _).comp tendsto_snd) (T.shrink_limit _)
  have hb (t : ℝ) (x : ℂ) : ‖F t x‖ ≤ ‖g‖ := by
    rw [← dist_zero_right]
    exact dist_convolution_le (norm_nonneg g) (φ t).support_normed_eq.subset (φ t).nonneg_normed
      (φ t).integral_normed g.continuous.aestronglyMeasurable
      (fun y _ => by rw [dist_zero_right]; exact g.norm_coe_le_norm _)
  let k (t : ℝ) (x : ℂ) := ‖mollify t (φ t) v x - g x‖^2
  have hh : Tendsto (fun t => ∫ x, k t x ∂T.area) (𝓝[>] 0) (𝓝 (∫ _ : ℂ, (0:ℝ) ∂T.area)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (‖g‖ + ‖g‖)^2) _ _
      (integrable_const _)
    · filter_upwards [T.area_mem] with x hx
      simpa using (((h x).congr' (hf.mono fun _ ht => (he _ ht x hx).symm)).sub_const (g x)).norm.pow 2
    · exact Eventually.of_forall fun t =>
        (((mollify_diff t (φ t) v).continuous.sub g.continuous).norm.pow 2).aestronglyMeasurable
    filter_upwards [hf] with t ht
    filter_upwards [T.area_mem] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _),he _ ht x hx]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hb _ _) (g.norm_coe_le_norm _))) _
  rw [integral_zero] at hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hh.eventually_lt_const (sq_pos_of_pos hε)] with t ht
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [dist_eq_norm_sub, l2_sq ((Lp.coeFn_sub _ _).trans ((mollify_ae t (φ t) v).sub
    (BoundedContinuousFunction.coeFn_toLp 2 T.area ℝ g)))]
  exact ht

theorem mollify_limit (hl : Tendsto (fun t => (φ t).rOut) (𝓝[>] 0) (𝓝 0))
    (hf : ∀ᶠ t in 𝓝[>] 0, T.Fits t (φ t)) :
    Tendsto (fun t => mollifyLp t (φ t) u) (𝓝[>] 0) (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg⟩ := (BoundedContinuousFunction.toLp_denseRange E T.area ℝ (p := 2) (by simp)).exists_dist_lt
    u (show 0 < ε/4 by positivity)
  let v := BoundedContinuousFunction.toLp 2 T.area ℝ g
  filter_upwards [hf, (show ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/2 from
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))), Metric.tendsto_nhds.mp
    (mollify_continuous g hl hf) (ε/4) (by positivity)] with t h ht ha
  refine (dist_triangle4 _ (mollifyLp t (φ t) v) v _).trans_lt ?_
  change dist u v < ε/4 at hg
  rw [dist_comm v u]
  linarith only [hg,ha,mollify_dist u v ht h]

end TriangleTrace.Triangle
