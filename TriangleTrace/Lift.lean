module

public import TriangleTrace.Sobolev

/-! Each variational solution satisfies both Cartesian identities. The trace
has dense range by testing against the regularized inverse chart. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open Complex (I)
open scoped RealInnerProductSpace ComplexConjugate

namespace TriangleTrace.Triangle

variable {T : Triangle} {u : ℂ → ℝ} {f : ℂ → ℂ}

lemma Regular.green (hu : T.Regular u) (hf : ∀ z ∈ T.hull, ContDiffAt ℝ 1 f z) :
    (∫ z, grad u z * f z + u z * (dx f z + I * dy f z) ∂T.area) =
      (T.L:ℂ) * ∫ s, (u (T.path s):ℂ) * (f (T.path s) * T.normal s) ∂ds := by
  have hh := T.gauss (f := fun z => (u z:ℂ) * f z) fun z hz =>
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hu z hz)).mul (hf _ hz)
  simp only [mul_assoc] at hh
  refine Eq.trans ?_ hh
  apply integral_congr_ae
  filter_upwards [T.area_mem] with z hz
  have h := Complex.ofRealCLM.hasFDerivAt.comp z ((hu _ hz).differentiableAt one_ne_zero).hasFDerivAt
  change HasFDerivAt (fun x => (u x:ℂ)) _ z at h
  unfold dx dy
  rw [fderiv_fun_mul h.differentiableAt ((hf z hz).differentiableAt one_ne_zero), h.fderiv]
  have e : grad u z = (fderiv ℝ u z 1:ℂ) + (fderiv ℝ u z I:ℂ) * I :=
    (Complex.re_add_im (grad u z)).symm
  simp [e]
  ring

section
variable {α : Type} [MeasurableSpace α] {μ : Measure α} {g : α → ℂ}

private lemma complex_pair (hg : MemLp g 2 μ) :
    Continuous (fun v : Lp ℂ 2 μ => ∫ z, v z * g z ∂μ) := by
  have h : MemLp (fun z => conj (g z)) 2 μ := hg.star
  refine ((continuous_const (y := h.toLp _)).inner (𝕜 := ℂ) continuous_id').congr ?_
  intro v
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with z hz
  rw [RCLike.inner_apply', hz, starRingEnd_self_apply, mul_comm]

private lemma real_pair (hg : MemLp g 2 μ) :
    Continuous (fun v : Lp ℝ 2 μ => ∫ z, (v z:ℂ) * g z ∂μ) := by
  have h (p : ℂ →L[ℝ] ℝ) (hp : MemLp (fun z => p (g z)) 2 μ) :
      Continuous (fun v : Lp ℝ 2 μ => p (∫ z, (v z:ℂ) * g z ∂μ)) := by
    refine (continuous_id'.inner (𝕜 := ℝ) (continuous_const (y := hp.toLp _))).congr ?_
    intro v
    have hi : Integrable (fun z => (v z:ℂ) * g z) μ := (Lp.memLp v).ofReal.integrable_mul hg
    rw [L2.inner_def, ← p.integral_comp_comm hi]
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with z hz
    rw [Real.inner_apply, hz, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  exact ((Complex.continuous_ofReal.comp (h Complex.reCLM hg.re)).add
    ((Complex.continuous_ofReal.comp (h Complex.imCLM hg.im)).mul continuous_const)).congr
      fun _ => Complex.re_add_im _

end

theorem ibp (w : T.H1) (hf : ∀ z ∈ T.hull, ContDiffAt ℝ 1 f z) :
    (∫ z, (T.gradient w) z * f z + w.val.1 z * (dx f z + I * dy f z) ∂T.area) =
      (T.L:ℂ) * ∫ s, ((T.tr w) s:ℂ) * (f (T.path s) * T.normal s) ∂ds := by
  have hc : ContinuousOn f T.hull := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fderiv ℝ f) T.hull := fun z hz =>
    ((hf z hz).continuousAt_fderiv one_ne_zero).continuousWithinAt
  let g (z : ℂ) := dx f z + I * dy f z
  have hg : MemLp g 2 T.area := T.area_L2 ((hd.clm_apply continuousOn_const).add
    (continuousOn_const.mul (hd.clm_apply continuousOn_const)))
  have hw : Continuous (fun x : T.Fields => ∫ z, x.2.1 z * f z + x.1 z * g z ∂T.area) := by
    refine (((complex_pair (T.area_L2 hc)).comp (continuous_fst.comp continuous_snd)).add
      ((real_pair hg).comp continuous_fst)).congr fun x => ?_
    exact (integral_add (show Integrable (fun z => x.2.1 z * f z) T.area from
      (Lp.memLp _).integrable_mul (T.area_L2 hc)) (show Integrable (fun z => (x.1 z:ℂ) * g z)
        T.area from (Lp.memLp _).ofReal.integrable_mul hg)).symm
  have he : Continuous (fun x : T.Fields =>
      (T.L:ℂ) * ∫ s, (x.2.2 s:ℂ) * (f (T.path s) * T.normal s) ∂ds) :=
    continuous_const.mul ((real_pair (T.with_normal hc)).comp (continuous_snd.comp continuous_snd))
  refine closure_minimal (s := (T.smooth : Set T.Fields)) ?_ (isClosed_eq hw he) w.property
  rintro x ⟨u,hu,hx,hv,hb⟩
  refine (integral_congr_ae ?_).trans ((hu.green hf).trans (congrArg ((T.L:ℂ) * ·)
    (integral_congr_ae ?_)))
  · filter_upwards [hx,hv] with z hz hz' using by rw [hz, hz']
  · filter_upwards [hb] with s hs using by rw [hs]

private lemma test_tr (e : BoundarySpace) (p : ℂ →L[ℝ] ℝ)
    (hf : ∀ z ∈ T.hull, ContDiffAt ℝ 1 f z) (hg : T.Regular (p ∘ f)) :
    p (∫ s, (e s:ℂ) * f (T.path s) ∂ds) = ⟪e, T.tr hg.lift⟫ := by
  have hi : Integrable (fun s => (e s:ℂ) * f (T.path s)) ds :=
    (Lp.memLp e).ofReal.integrable_mul (T.boundary_L2 (f := f)
      fun z hz => (hf z hz).continuousAt.continuousWithinAt)
  rw [← p.integral_comp_comm hi, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.lift_tr] with s hs
  rw [← Complex.real_smul, map_smul, smul_eq_mul, Real.inner_apply, hs]; rfl

theorem variational_weak {w : T.H1} {σ : ℝ} (hw : w ∈ T.variational σ) :
    T.WeakMode σ (T.tr w) := by
  refine ⟨w.val.1, T.gradient w, Lp.memLp _, Lp.memLp _, fun _ hf => ibp w hf, ?_⟩
  intro f hf
  let v := T.gradient w
  have hd : ContinuousOn (fderiv ℝ f) T.hull := fun z hz =>
    ((hf z hz).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hi : Integrable (fun z => ((v z).re:ℂ) * dx f z + (v z).im * dy f z) T.area :=
    Integrable.add ((Lp.memLp v).re.ofReal.integrable_mul (T.area_L2 (hd.clm_apply continuousOn_const)))
      ((Lp.memLp v).im.ofReal.integrable_mul (T.area_L2 (hd.clm_apply continuousOn_const)))
  have parts (p : ℂ →L[ℝ] ℝ) :
      p (∫ z, ((v z).re:ℂ) * dx f z + (v z).im * dy f z ∂T.area) =
        p ((T.L:ℂ) * σ * ∫ s, ((T.tr w) s:ℂ) * f (T.path s) ∂ds) := by
    have hg : T.Regular (p ∘ f) := fun z hz => p.contDiff.contDiffAt.comp z (hf z hz)
    rw [← p.integral_comp_comm hi, ← Complex.ofReal_mul, ← Complex.real_smul, map_smul,
      smul_eq_mul, test_tr _ p hf hg, ← hw hg.lift, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [T.area_mem, hg.lift_grad] with z hz he
    rw [he, grad, (p.hasFDerivAt.comp z ((hf _ hz).differentiableAt one_ne_zero).hasFDerivAt).fderiv,
      map_add, ← Complex.real_smul, ← Complex.real_smul, map_smul, map_smul, Complex.inner]
    simp only [v, dx, dy, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    ring
  exact Complex.ext (parts Complex.reCLM) (parts Complex.imCLM)

theorem tr_total {e : BoundarySpace} (he : ∀ w : T.H1, ⟪e,T.tr w⟫ = 0) : e = 0 := by
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ..).symm
  refine T.angles.unique (Lp.stronglyMeasurable e).measurable (Lp.memLp e)
    (T.powers_of_annihilate ?_)
  intro f hf
  have h (p : ℂ →L[ℝ] ℝ) : p (∫ s, (e s:ℂ) * f (T.path s) ∂ds) = 0 := by
    have h' (z) (hz : z ∈ T.hull) := ((hf _ hz).contDiffAt (n := 1)).restrict_scalars ℝ
    exact (test_tr e p h' (fun z hz => p.contDiff.contDiffAt.comp _ (h' z hz))).trans (he _)
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

end TriangleTrace.Triangle
