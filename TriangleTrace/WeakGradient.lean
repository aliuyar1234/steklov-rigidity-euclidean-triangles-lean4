module

public import TriangleTrace.Mollify
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The completion with boundary traces is exactly W¹,² on the open
triangle. Only compactly supported smooth tests enter the definition of
the distributional gradient. No boundary extension theorem is needed. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open Complex (I)
open scoped ContDiff Topology Convolution NNReal

namespace TriangleTrace.Triangle

variable (T : Triangle)

/-- The two distributional derivatives, packaged as one complex field. -/
def HasWeakGradient (u : Lp ℝ 2 T.area) (v : Lp ℂ 2 T.area) : Prop :=
  ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ T.domain →
    (∫ z, f z • v z ∂T.area) = -∫ z, u z • grad f z ∂T.area

private def jet : T.H1 →L[ℝ] Lp ℝ 2 T.area × Lp ℂ 2 T.area :=
  ((fst ℝ _ _).comp T.H1.subtypeL).prod T.gradient

private lemma jet_bound : ∃ K : ℝ≥0, AntilipschitzWith K T.jet := by
  obtain ⟨C,_,he⟩ := T.estimates
  let D := det T.p T.q T.r
  have hd : 0 < D := T.det_pos
  let B := Real.sqrt ((7+C^2)/D)
  refine ⟨⟨max 1 B,by positivity⟩,T.jet.antilipschitz_of_bound fun w => ?_⟩
  let a := ‖T.jet w‖
  have hn : 0 ≤ a := norm_nonneg _
  have ha : a = max ‖w.val.1‖ ‖T.gradient w‖ := Prod.norm_def _
  have hx : ‖w.val.1‖ ≤ a := ha.symm ▸ le_max_left ..
  have hg : ‖T.gradient w‖ ≤ a := ha.symm ▸ le_max_right ..
  have h : a ≤ max 1 B * a := le_mul_of_one_le_left hn (le_max_left ..)
  change ‖w.val‖ ≤ max 1 B * a
  rw [Prod.norm_def, Prod.norm_def w.val.2]
  refine max_le (hx.trans h) (max_le (hg.trans h) (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right 1 B) hn)))
  change ‖T.tr w‖ ≤ B * a
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hn)
  rw [mul_pow, show B^2 = _ from Real.sq_sqrt (show 0 ≤ (7+C^2)/D by positivity),
    div_mul_eq_mul_div, le_div_iff₀ hd]
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (show 0 ≤ 6+C^2 by positivity)
  have hh := (he w 1 zero_lt_one).1
  rw [div_one] at hh
  unfold D
  linarith only [hh,hu,pow_le_pow_left₀ (norm_nonneg _) hg 2]

variable {T}

theorem weak_gradient (w : T.H1) : T.HasWeakGradient w.val.1 (T.gradient w) := by
  intro f hf _ hs
  have h : ContDiff ℝ 1 f := contDiff_infty.mp hf 1
  have hr : T.Regular f := fun _ _ => h.contDiffAt
  have hi : Integrable (fun z => f z • (T.gradient w) z) T.area := by
    simp_rw [Complex.real_smul]
    exact (T.area_L2 hr.cont).ofReal.integrable_mul (Lp.memLp _)
  have hj : Integrable (fun z => w.val.1 z • grad f z) T.area := by
    simp_rw [Complex.real_smul]
    exact (Lp.memLp _).ofReal.integrable_mul (T.area_L2 hr.grad_cont)
  have he := ibp w (f := Complex.ofRealCLM ∘ f) fun _ _ => (Complex.ofRealCLM.contDiff.comp h).contDiffAt
  rw [eq_neg_iff_add_eq_zero, ← integral_add hi hj]
  refine (integral_congr_ae ?_).trans (he.trans ?_)
  · filter_upwards with z
    have ha := (Complex.ofRealCLM.hasFDerivAt.comp z (h.differentiable one_ne_zero z).hasFDerivAt).fderiv
    have hg : grad f z = (fderiv ℝ f z 1:ℂ) + (fderiv ℝ f z I:ℂ) * I :=
      (Complex.re_add_im (grad f z)).symm
    simp only [Complex.real_smul, dx, dy, ha, comp_apply, Complex.ofRealCLM_apply,
      Function.comp_apply,hg]
    ring
  refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae ?_)
  filter_upwards [show ∀ᵐ s ∂ds, s ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo] with s hs'
  have h₀ : f (T.path s) = 0 := image_eq_zero_of_notMem_tsupport
    fun h' => (T.path_boundary (Ioo_subset_Icc_self hs')).2 (hs h')
  simp [h₀]

variable {u : Lp ℝ 2 T.area} {v : Lp ℂ 2 T.area} {b : ContDiffBump (0 : ℂ)} {t : ℝ}

private lemma deriv_mollify (x d : ℂ) :
    fderiv ℝ (mollify t b u) x d = (1-t) * ∫ y, u y *
      fderiv ℝ (b.normed volume) (T.shrink t x-y) d ∂T.area := by
  let g := T.domain.indicator (⇑u)
  have hm : MeasurableSet T.domain := isOpen_interior.measurableSet
  have hu : IntegrableOn (⇑u) T.domain volume := (Lp.memLp u).integrable (by norm_num)
  have hg : LocallyIntegrable g volume := (hu.integrable_indicator hm).locallyIntegrable
  have he : mollify t b u = (g ⋆[mul ℝ ℝ] b.normed volume) ∘ T.shrink t := by
    funext z
    rw [Function.comp_apply,convolution_mul,mollify]
    unfold area
    rw [← integral_indicator hm]
    apply integral_congr_ae
    filter_upwards with y
    simp only [g,smul_eq_mul,indicator_mul_right,bumpRow]
    exact mul_comm ..
  have hh : HasFDerivAt (T.shrink t) ((1-t) • ContinuousLinearMap.id ℝ ℂ) x := by
    unfold shrink
    simpa only [Complex.real_smul, Pi.smul_def, id_eq] using
      (((hasFDerivAt_id (𝕜 := ℝ) (x := x)).const_smul (1-t)).const_add ((t:ℂ)*T.chart I))
  have hc := b.hasCompactSupport_normed (μ := volume)
  have hd : ContDiff ℝ 1 (b.normed volume) := b.contDiff_normed (n := 1)
  rw [he, ((hc.hasFDerivAt_convolution_right (mul ℝ ℝ) hg hd _).comp x hh).fderiv,
    comp_apply, smul_apply, id_apply,map_smul,smul_eq_mul,
    convolution_precompR_apply _ hg (hc.fderiv ℝ) (hd.continuous_fderiv one_ne_zero),
    convolution_mul]
  unfold area
  rw [← integral_indicator hm]
  simp only [indicator_mul_left,g]
  rfl

private lemma HasWeakGradient.mollify_grad (hv : T.HasWeakGradient u v) (hb : T.Fits t b)
    {x : ℂ} (hx : x ∈ T.hull) : grad (mollify t b u) x = (1-t) • mollify t b v x := by
  let f := T.bumpRow t b x
  have hf : ContDiff ℝ ∞ f := (b.contDiff_normed (n := ⊤)).comp (contDiff_const.sub contDiff_id)
  have hs : HasCompactSupport f := b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft _)
  have hh : mollify t b v x = -∫ z, u z • grad f z ∂T.area := hv f hf hs (hb x hx)
  have hr : T.Regular f := fun _ _ => (contDiff_infty.mp hf 1).contDiffAt
  have hi : Integrable (fun z => u z • grad f z) T.area := by
    simp_rw [Complex.real_smul]
    exact (Lp.memLp u).ofReal.integrable_mul (T.area_L2 hr.grad_cont)
  have hd (y d : ℂ) : fderiv ℝ f y d = -fderiv ℝ (b.normed volume) (T.shrink t x-y) d := by
    have hg : ContDiff ℝ 1 (b.normed volume) := b.contDiff_normed (n := 1)
    have h := ((hg.differentiable one_ne_zero _).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) (x := y)).const_sub (T.shrink t x))).fderiv
    change fderiv ℝ f y = _ at h
    rw [h,comp_apply, neg_apply, id_apply,map_neg,id_eq]
  rw [hh]
  apply Complex.ext
  · have he := integral_re hi
    simp only [RCLike.re_to_complex] at he
    rw [Complex.smul_re,Complex.neg_re,← he]
    simp [grad,deriv_mollify,hd,integral_neg]
  have he := integral_im hi
  simp only [RCLike.im_to_complex] at he
  rw [Complex.smul_im,Complex.neg_im,← he]
  simp [grad,deriv_mollify,hd,integral_neg]

private def regularized (u : Lp ℝ 2 T.area) (t : ℝ) (b : ContDiffBump (0 : ℂ)) : T.H1 :=
  (show T.Regular (mollify t b u) from fun _ _ => (mollify_diff t b u).contDiffAt).lift

private lemma HasWeakGradient.limit (hv : T.HasWeakGradient u v) {φ : ℝ → ContDiffBump (0 : ℂ)}
    (hl : Tendsto (fun t => (φ t).rOut) (𝓝[>] 0) (𝓝 0))
    (hf : ∀ᶠ t in 𝓝[>] 0, T.Fits t (φ t)) :
    Tendsto (fun t => T.jet (regularized u t (φ t))) (𝓝[>] 0) (𝓝 (u,v)) := by
  have h : Tendsto (fun t : ℝ => 1-t) (𝓝[>] 0) (𝓝 1) := by
    have h' : Continuous (fun t : ℝ => 1-t) := by fun_prop
    simpa using (h'.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hg := h.smul (mollify_limit v hl hf)
  rw [one_smul] at hg
  refine ((mollify_limit u hl hf).prodMk_nhds hg).congr' (hf.mono fun t ht => ?_)
  refine Prod.ext rfl (Lp.ext ?_)
  have hr : T.Regular (mollify t (φ t) u) := fun _ _ => (mollify_diff t (φ t) u).contDiffAt
  change ⇑((1-t) • mollifyLp t (φ t) v) =ᵐ[T.area] ⇑(T.gradient hr.lift)
  filter_upwards [T.area_mem,hr.lift_grad,Lp.coeFn_smul (1-t) (mollifyLp t (φ t) v),
    mollify_ae t (φ t) v] with x hx h₁ h₂ h₃
  rw [h₁,h₂,Pi.smul_apply,h₃,hv.mollify_grad ht hx]

/-- Every L² function with distributional gradient in L² has an H¹ lift,
and every H¹ lift has the indicated distributional gradient. -/
theorem sobolev_iff : T.HasWeakGradient u v ↔ ∃ w : T.H1, w.val.1 = u ∧ T.gradient w = v := by
  constructor
  · intro hv
    obtain ⟨φ,hl,hf⟩ := T.interior_bumps
    obtain ⟨_,h⟩ := T.jet_bound
    obtain ⟨w,hw⟩ := (h.isClosed_range T.jet.uniformContinuous).mem_of_tendsto (hv.limit hl hf)
      (Eventually.of_forall fun _ => mem_range_self _)
    exact ⟨w,Prod.mk.inj hw⟩
  rintro ⟨w,rfl,rfl⟩
  exact weak_gradient w

/-- Neither the gradient nor the trace contributes independent data. -/
theorem value_injective (T : Triangle) : Function.Injective (fun w : T.H1 => w.val.1) := by
  intro w z he
  obtain ⟨φ,hl,hf⟩ := T.interior_bumps
  obtain ⟨_,h⟩ := T.jet_bound
  have hw := (weak_gradient w).limit hl hf
  change w.val.1 = z.val.1 at he
  rw [he] at hw
  have hh := tendsto_nhds_unique hw ((weak_gradient z).limit hl hf)
  exact h.injective (Prod.ext he (Prod.mk.inj hh).2)

end TriangleTrace.Triangle
