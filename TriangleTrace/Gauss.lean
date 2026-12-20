module

public import TriangleTrace.Green
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Join
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.Jacobian

/-! Green's formula on the actual triangle. Integrate two oblique derivatives
by slicing the reference simplex, then combine them into ∂ₓ + i∂ᵧ. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open Complex (I)
open scoped ComplexConjugate

namespace TriangleTrace.Triangle

variable (T : Triangle)

lemma hull_compact : IsCompact T.hull := Finite.isCompact_convexHull ℝ (by simp)

lemma domain_ae : T.domain =ᵐ[volume] T.hull := by
  filter_upwards [show ∀ᵐ z ∂volume, z ∉ frontier T.hull from
    ae_iff.mpr (by simpa using T.hull_convex.addHaar_frontier volume)] with z hz
  exact ⟨fun h => interior_subset h, fun h => by_contra fun hh =>
    hz ⟨subset_closure h, hh⟩⟩

lemma det_pos : 0 < det T.p T.q T.r := by
  refine lt_of_le_of_ne T.ccw fun he => T.nondeg ?_
  let a := (T.r - T.p) / (T.q - T.p)
  have ha : (a.re : ℂ) = a := by
    apply Complex.ext
    · rfl
    simp only [a, Complex.ofReal_im, Complex.div_im]
    simp only [det, Complex.mul_im, Complex.conj_im, Complex.conj_re] at he
    rw [← sub_div, show (T.r-T.p).im * (T.q-T.p).re - (T.r-T.p).re * (T.q-T.p).im = 0 by linarith,
      zero_div]
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨T.p, T.q-T.p, ?_⟩
  rintro z (rfl | rfl | h)
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  exact ⟨a.re, by rw [mem_singleton_iff.mp h, vadd_eq_add, Complex.real_smul, ha,
    show a = _ from rfl, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne₁₂_of_not_collinear T.nondeg).symm),
    sub_add_cancel]⟩

private def base := {z : ℂ | z.re ∈ Icc 0 1 ∧ z.im ∈ Icc 0 (1 - z.re)}

private def frame (p q r : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (q-p) + Complex.imCLM.smulRight (r-p)

private lemma frame_det (p q r : ℂ) : (frame p q r).det = det p q r := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, frame,
    det, Complex.mul_im]
  ring

private lemma frame_image (p q r : ℂ) :
    (fun z => p + frame p q r z) '' base = convexHull ℝ {p,q,r} := by
  apply Subset.antisymm
  · rintro _ ⟨z, ⟨hx,hy⟩, rfl⟩
    have h := (convex_convexHull ℝ ({p,q,r} : Set ℂ)).sum_mem (t := Finset.univ)
      (w := ![1-z.re-z.im,z.re,z.im]) (z := ![p,q,r])
      (by intro i _; fin_cases i; exact sub_nonneg.mpr hy.2; exact hx.1; exact hy.1)
      (by simp [Fin.sum_univ_three]; ring)
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
    rw [Fin.sum_univ_three] at h
    convert h using 1
    change p + (z.re • (q-p) + z.im • (r-p)) = (1-z.re-z.im) • p + z.re • q + z.im • r
    module
  intro z hz
  rw [convexHull_insert (by simp), convexHull_pair, mem_convexJoin] at hz
  obtain ⟨a, ha, b, hb, hz⟩ := hz
  rw [mem_singleton_iff] at ha
  subst a
  rw [segment_eq_image] at hb hz
  obtain ⟨s, hs, rfl⟩ := hb
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨⟨t*(1-s),t*s⟩, ?_, ?_⟩
  · have h₁ := mul_nonneg ht.1 (sub_nonneg.mpr hs.2)
    have h₂ := mul_nonneg ht.1 hs.1
    exact ⟨⟨h₁, by change t*(1-s) ≤ 1; linarith [ht.2]⟩, h₂,
      by change t*s ≤ 1-t*(1-s); linarith [ht.2]⟩
  change p + ((t*(1-s)) • (q-p) + (t*s) • (r-p)) = _
  module

private def edge (f : ℂ → ℂ) (p q : ℂ) := ∫ t in (0:ℝ)..1, f (p + t • (q-p))

private lemma edge_flip (f : ℂ → ℂ) (p q : ℂ) : edge f p q = edge f q p := by
  unfold edge
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t : ℝ => f (p+t • (q-p))) 1
  rw [sub_self, sub_zero] at he
  rw [← he]
  exact intervalIntegral.integral_congr fun t _ => congrArg f (by module)

private lemma slice {p q r : ℂ} (hn : det p q r ≠ 0) {f : ℂ → ℂ}
    (hf : ∀ z ∈ convexHull ℝ ({p,q,r} : Set ℂ), ContDiffAt ℝ 1 f z) :
    (∫ z in convexHull ℝ ({p,q,r} : Set ℂ), fderiv ℝ f z (r-p)) =
      (|det p q r| : ℝ) • (edge f r q - edge f p q) := by
  let U := convexHull ℝ ({p,q,r} : Set ℂ)
  let F (z : ℂ) := p + frame p q r z
  let g (z : ℂ) := fderiv ℝ f z (r-p)
  have hg : ContinuousOn g U := fun z hz =>
    (((hf z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  have hi : Function.Injective F := fun _ _ h =>
    ((frame p q r).toLinearMap.equivOfDetNeZero ((frame_det p q r).trans_ne hn)).injective
      (add_left_cancel h)
  have hb : MeasurableSet base := by unfold base; measurability
  have hd (z) (_ : z ∈ base) : HasFDerivWithinAt F (frame p q r) base z :=
    ((frame p q r).hasFDerivAt.const_add p).hasFDerivWithinAt
  let V := Complex.measurableEquivRealProd.symm ⁻¹' base
  have hv : MeasurableSet V := Complex.measurableEquivRealProd.symm.measurable hb
  have hF : MapsTo F base U := fun _ hz => (frame_image p q r).subset (mem_image_of_mem _ hz)
  have ha : IntegrableOn (fun z => g (F z)) base := by
    have hc : IsCompact base := by
      have e : base = Complex.measurableEquivRealProd.symm '' V :=
        (image_preimage_eq _ Complex.measurableEquivRealProd.symm.surjective).symm
      rw [e]
      have hc : IsCompact V := by
        change IsCompact {w : ℝ × ℝ | w.1 ∈ Icc 0 1 ∧ w.2 ∈ Icc 0 (1 - w.1)}
        apply (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)).of_isClosed_subset
        · simp only [mem_Icc, ofPred_and]
          exact ((isClosed_le continuous_const continuous_fst).inter
            (isClosed_le continuous_fst continuous_const)).inter
              ((isClosed_le continuous_const continuous_snd).inter
                (isClosed_le continuous_snd (continuous_const.sub continuous_fst)))
        · exact fun w hw => ⟨hw.1, hw.2.1, hw.2.2.trans (sub_le_self _ hw.1.1)⟩
      exact hc.image Complex.equivRealProdCLM.symm.continuous
    exact ContinuousOn.integrableOn_compact hc (hg.comp
      (continuous_const.add (frame p q r).continuous).continuousOn hF)
  have hp := Complex.volume_preserving_equiv_real_prod.symm
  have he := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have ha' := ((hp.restrict_preimage_emb he base).integrable_comp_emb he
    (g := fun z => g (F z))).mpr ha
  let H (x y : ℝ) := p + (x • (q-p) + y • (r-p))
  have hh (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc 0 (1-x)) : H x y ∈ U :=
    hF (x := ⟨x,y⟩) ⟨hx,hy⟩
  have hf' : ContinuousOn f U := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hx' (a : ℝ → ℝ) (ca : Continuous a) (ha : ∀ x ∈ Icc (0:ℝ) 1, a x ∈ Icc 0 (1-x)) :
      IntervalIntegrable (fun x => f (H x (a x))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hf'.comp (show Continuous fun x => H x (a x) by unfold H; fun_prop).continuousOn
      (fun x hx => hh x hx _ (ha _ hx))
  have ht : (∫ x in (0:ℝ)..1, f (H x (1-x)) - f (H x 0)) = edge f r q - edge f p q := by
    rw [intervalIntegral.integral_sub (hx' (fun x => 1-x) (by fun_prop) fun _ h =>
      right_mem_Icc.mpr (sub_nonneg.mpr h.2)) (hx' _ continuous_const fun _ h =>
      left_mem_Icc.mpr (sub_nonneg.mpr h.2))]
    congr 1 <;> apply intervalIntegral.integral_congr <;> intro x _ <;> apply congrArg f <;>
      unfold H <;> module
  rw [← frame_image p q r, integral_image_eq_integral_abs_det_fderiv_smul volume hb hd hi.injOn,
    frame_det, integral_smul, ← hp.setIntegral_preimage_emb he, ← ht]
  congr 1
  change (∫ w in V, g (H w.1 w.2)) = _
  change IntegrableOn (fun w => g (H w.1 w.2)) V (volume.prod volume) at ha'
  rw [← integral_indicator hv, Measure.volume_eq_prod,
    integral_prod _ (IntegrableOn.integrable_indicator ha' hv),
    intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem hx]
    have hi' (y : ℝ) : V.indicator (fun w => g (H w.1 w.2)) (x,y) =
        (Icc 0 (1-x)).indicator (fun y => g (H x y)) y := by
      simp [indicator, show (x,y) ∈ V ↔ x ∈ Icc 0 1 ∧ y ∈ Icc 0 (1-x) from Iff.rfl, hx]
    simp_rw [hi']
    have hy := sub_nonneg.mpr hx.2
    rw [integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hy]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => f (H x y)) ?_ ?_
    · rw [uIcc_of_le hy]
      intro y h
      have hh' : HasDerivAt (H x) (r-p) y := by
        simpa [H] using ((((hasDerivAt_id' y).smul_const (r-p)).const_add (x • (q-p))).const_add p)
      exact ((hf _ (hh x hx y h)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ hh'
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hy]
      exact hg.comp (show Continuous (H x) by unfold H; fun_prop).continuousOn (hh x hx)
  · simp [indicator, show ∀ y : ℝ, (x,y) ∉ V from fun _ h => hx h.1, hx]

lemma path_mem : ∀ᵐ s ∂ds, T.path s ∈ T.hull := by
  filter_upwards [show ∀ᵐ s ∂ds, s ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo] with s hs
  exact (T.path_boundary (Ioo_subset_Icc_self hs)).1

lemma boundary_L2 {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ContinuousOn f T.hull) : MemLp (fun s => f (T.path s)) 2 ds := by
  have := ds_probability
  obtain ⟨C, hC⟩ := T.hull_compact.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.comp T.path_cont (fun _ hs =>
    (T.path_boundary (Ioo_subset_Icc_self hs)).1)).aestronglyMeasurable measurableSet_Ioo) C
      (T.path_mem.mono fun _ hs => hC _ hs)

lemma with_normal {f : ℂ → ℂ} (hf : ContinuousOn f T.hull) :
    MemLp (fun s => f (T.path s) * T.normal s) 2 ds := by
  refine (T.boundary_L2 hf).norm.mono' ((T.boundary_L2 hf).aestronglyMeasurable.mul
    T.normal_meas.aestronglyMeasurable) ?_
  filter_upwards with s
  simp [T.normal_norm]

private lemma arc_edge (f : ℂ → ℂ) (i) (hi : forward i = true) :
    (T.L:ℂ) * (∫ s in T.arc i, f (T.path s) * T.normal s) =
      -I * (T.vertexAt (back i) - T.vertexAt i) * edge f (T.vertexAt i) (T.vertexAt (back i)) := by
  let g (x : ℝ) := f (T.vertexAt i + x * T.velocityAt i)
  have hh : (∫ s in T.arc i, f (T.path s) * T.normal s) =
      (∫ x in (0:ℝ)..T.len i, g x) * (-I * T.velocityAt i / T.L) := by
    rw [← T.along_integral, ← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    simp [g, normal, (T.arc_path i hs).1, (T.arc_path i hs).2, sense, hi]
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g (T.len i)
  rw [mul_zero, mul_one, Complex.real_smul] at h
  have he : (∫ x in (0:ℝ)..1, g (T.len i * x)) = edge f (T.vertexAt i) (T.vertexAt (back i)) := by
    rw [edge, T.vertex_back, add_sub_cancel_left]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [g, Complex.ofReal_mul, Complex.real_smul, mul_assoc, mul_left_comm (x:ℂ)]
  rw [hh, ← h, he, T.vertex_back, add_sub_cancel_left]
  have hl := Complex.ofReal_ne_zero.mpr T.pos.ne'
  field_simp

lemma derivative_split {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ℂ →L[ℝ] E) (v : ℂ) : D v = v.re • D 1 + v.im • D I := by
  rw [← map_smul, ← map_smul, ← map_add, Complex.real_smul, Complex.real_smul, mul_one,
    Complex.re_add_im]

private lemma directions (D : ℂ →L[ℝ] ℂ) (a b : ℂ) :
    I * ((b * conj a).im : ℂ) * (D 1 + I * D I) = b * D a - a * D b := by
  rw [derivative_split D a, derivative_split D b]
  apply Complex.ext <;> simp [Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

theorem gauss {f : ℂ → ℂ} (hf : ∀ z ∈ T.hull, ContDiffAt ℝ 1 f z) :
    (∫ z in T.domain, dx f z + I * dy f z) = (T.L:ℂ) * ∫ s, f (T.path s) * T.normal s ∂ds := by
  have := ds_probability
  have h := T.det_pos
  have h₁ := slice h.ne' hf
  have hr : det T.p T.r T.q = -det T.p T.q T.r := by
    simp only [det, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have h₂ := slice (hr.trans_ne (neg_ne_zero.mpr h.ne')) (f := f) (by rw [pair_comm]; exact hf)
  rw [pair_comm, hr, abs_neg, abs_of_pos h, Complex.real_smul] at h₂
  rw [abs_of_pos h, Complex.real_smul, edge_flip f T.r T.q] at h₁
  have hi (v : ℂ) : IntegrableOn (fun z => fderiv ℝ f z v) T.hull :=
    ContinuousOn.integrableOn_compact T.hull_compact (fun z hz =>
      (((hf z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt)
  have hf' : ContinuousOn f T.hull := fun _ hz => (hf _ hz).continuousAt.continuousWithinAt
  have hb := (T.with_normal hf').integrable (by norm_num)
  rw [T.split_integral 0 hb, mul_add, mul_add, show T.arc (other 0) = T.arc 4 from rfl,
    show other (back 0) = 2 from rfl, T.arc_edge f 0 rfl, T.arc_edge f 4 rfl, T.arc_edge f 2 rfl]
  apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h.ne'))
  rw [setIntegral_congr_set T.domain_ae, ← integral_const_mul]
  simp only [dx, dy, det, directions]
  rw [integral_sub ((hi _).const_mul _) ((hi _).const_mul _), integral_const_mul, integral_const_mul,
    hull, h₂, h₁]
  simp only [vertexAt, back, Matrix.cons_val, Matrix.cons_val_zero]
  rw [edge_flip f T.p T.r, ← show det T.p T.q T.r = ((T.r-T.p) * conj (T.q-T.p)).im from rfl]
  linear_combination (T.q-T.p) * (det T.p T.q T.r : ℂ) * edge f T.p T.q * Complex.I_sq +
    (T.r-T.q) * (det T.p T.q T.r : ℂ) * edge f T.q T.r * Complex.I_sq +
    (T.p-T.r) * (det T.p T.q T.r : ℂ) * edge f T.r T.p * Complex.I_sq

end TriangleTrace.Triangle
