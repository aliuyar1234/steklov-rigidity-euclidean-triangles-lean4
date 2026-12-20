module

public import TriangleTrace.Estimates
import Mathlib.MeasureTheory.Function.Jacobian

/-! Local Poincaré estimate on every convex cell. Integrate from each
endpoint to the midpoint; the area Jacobian is then at least 1/4. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace

namespace TriangleTrace.Triangle

variable {T : Triangle} {u : ℂ → ℝ} {S : Set ℂ} {x y : ℂ} {d : ℝ}

private def step (x y : ℂ) (t : ℝ) := (1-t/2) • x + (t/2) • y

private lemma step_mem (hc : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : step x y t ∈ S :=
  hc hx hy (by linarith [ht.2]) (by linarith [ht.1]) (by ring)

private lemma unit_sq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    (∫ t in Icc (0:ℝ) 1, f t)^2 ≤ ∫ t in Icc (0:ℝ) 1, f t ^ 2 := by
  let m := ∫ t in Icc (0:ℝ) 1, f t
  have hi := ContinuousOn.integrableOn_compact isCompact_Icc hf (μ := volume)
  have hi' := ContinuousOn.integrableOn_compact isCompact_Icc (hf.pow 2) (μ := volume)
  have h : (∫ t in Icc (0:ℝ) 1, 2*m*f t - m^2) ≤ ∫ t in Icc (0:ℝ) 1, f t^2 :=
    integral_mono ((hi.const_mul _).sub (integrable_const _)) hi'
      (fun t => by dsimp; nlinarith [sq_nonneg (f t - m)])
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
    setIntegral_const, Real.volume_real_Icc] at h
  change m^2 ≤ _
  dsimp [m] at *
  norm_num at h
  linarith

private lemma step_sq (hu : T.Regular u) (hx : x ∈ T.hull) (hy : y ∈ T.hull)
    (hd : ‖y-x‖ ≤ d) :
    (u x - u (step x y 1))^2 ≤ (d/2)^2 * ∫ t in Icc (0:ℝ) 1, ‖grad u (step x y t)‖^2 := by
  let v := (1/2:ℝ) • (y-x)
  let g (t : ℝ) := fderiv ℝ u (step x y t) v
  have hm : MapsTo (step x y) (Icc 0 1) T.hull := fun _ ht => step_mem T.hull_convex hx hy ht
  have hh : Continuous (step x y) := by unfold step; fun_prop
  have hg : ContinuousOn g (Icc 0 1) := by
    have h : ContinuousOn (fderiv ℝ u) T.hull := fun _ hz =>
      ((hu _ hz).continuousAt_fderiv one_ne_zero).continuousWithinAt
    exact (h.comp hh.continuousOn hm).clm_apply continuousOn_const
  have he : (∫ t in Icc (0:ℝ) 1, g t) = u (step x y 1) - u x := by
    have h0 : step x y 0 = x := by simp [step]
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one]
    suffices (∫ t in (0:ℝ)..1, g t) = u (step x y 1) - u (step x y 0) by rwa [h0] at this
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := u ∘ step x y) ?_
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one]))
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hs : HasDerivAt (step x y) v t := by
      have ha : step x y = fun t => x + t • v := by funext; unfold step v; module
      rw [ha]
      simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
    exact ((hu _ (hm ht)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ hs
  have hn : ‖v‖ ≤ d/2 := by
    rw [show v = _ from rfl, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith
  rw [show (u x - u (step x y 1))^2 = (u (step x y 1)-u x)^2 by ring, ← he, ← integral_const_mul]
  refine (unit_sq hg).trans (setIntegral_mono_on ((hg.pow 2).integrableOn_compact isCompact_Icc)
    (((hu.grad_cont.comp hh.continuousOn hm).norm.pow 2).integrableOn_compact isCompact_Icc
      |>.const_mul _) measurableSet_Icc ?_)
  intro t _
  have hi : g t = ⟪v, grad u (step x y t)⟫ := by
    unfold g
    rw [derivative_split, Complex.inner]
    simp [grad, Complex.mul_re]; ring
  have h := (norm_inner_le_norm (𝕜 := ℝ) v (grad u (step x y t))).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  simpa only [Real.norm_eq_abs, sq_abs, mul_pow, hi] using pow_le_pow_left₀ (norm_nonneg _) h 2

private lemma step_area (hu : T.Regular u) (hS : S ⊆ T.hull) (hs : MeasurableSet S)
    (hc : Convex ℝ S) (hy : y ∈ S) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x in S, ‖grad u (step x y t)‖^2) ≤ 4 * ∫ x in S, ‖grad u x‖^2 := by
  let a := 1-t/2
  have ha : 1/2 ≤ a := by unfold a; linarith [ht.2]
  let F (x : ℂ) := step x y t
  let L := a • ContinuousLinearMap.id ℝ ℂ
  have hi : Function.Injective F := fun x z h =>
    smul_right_injective _ (by linarith : a ≠ 0) (add_right_cancel h)
  have hd (x) (_ : x ∈ S) : HasFDerivWithinAt F L S x :=
    (((hasFDerivAt_id (𝕜 := ℝ) (x := x)).const_smul a).add_const ((t/2) • y)).hasFDerivWithinAt
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hs hd hi.injOn
    (fun z => ‖grad u z‖^2)
  have he : L.det = a^2 := by
    change LinearMap.det (a • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) = _
    rw [LinearMap.det_smul, Complex.finrank_real_complex, LinearMap.det_id, mul_one]
  have hsub : F '' S ⊆ S := image_subset_iff.mpr fun _ hx => step_mem hc hx hy ht
  have hm := setIntegral_mono_set
    ((ContinuousOn.integrableOn_compact T.hull_compact (hu.grad_cont.norm.pow 2)).mono_set hS)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)
      (μ := volume)
  simp only [Pi.pow_apply] at hm
  rw [h,he,abs_of_nonneg (sq_nonneg _), integral_smul,smul_eq_mul] at hm
  have h0 : 0 ≤ ∫ x in S, ‖grad u (F x)‖^2 := integral_nonneg fun _ => sq_nonneg _
  change (∫ x in S, ‖grad u (F x)‖^2) ≤ _
  nlinarith only [hm, mul_nonneg (show 0 ≤ a^2-1/4 by nlinarith) h0]

private lemma half_cell (hu : T.Regular u) (hS : S ⊆ T.hull) (hs : MeasurableSet S)
    (hc : Convex ℝ S) (hy : y ∈ S) (hd : ∀ x ∈ S, ‖y-x‖ ≤ d) :
    (∫ x in S, (u x-u (step x y 1))^2) ≤ d^2 * ∫ z in S, ‖grad u z‖^2 := by
  let k (x : ℂ) (t : ℝ) := ‖grad u (step x y t)‖^2
  have hi : Integrable (Function.uncurry k) ((volume.restrict S).prod (volume.restrict (Icc 0 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine (ContinuousOn.integrableOn_compact (T.hull_compact.prod isCompact_Icc)
      (((hu.grad_cont.comp (f := fun p : ℂ × ℝ => step p.1 y p.2) ?_ ?_).norm).pow 2)).mono_set
        (prod_mono hS (Subset.refl _))
    · exact (show Continuous fun p : ℂ × ℝ => step p.1 y p.2 by unfold step; fun_prop).continuousOn
    · exact fun _ hp => step_mem T.hull_convex hp.1 (hS hy) hp.2
  have hi' : IntegrableOn (fun x => (u x - u (step x y 1))^2) S := by
    refine (ContinuousOn.integrableOn_compact T.hull_compact
      ((hu.cont.sub (hu.cont.comp (f := fun x => step x y 1) ?_ ?_)).pow 2)).mono_set hS
    · exact (show Continuous fun x => step x y 1 by unfold step; fun_prop).continuousOn
    · exact fun _ hx => step_mem T.hull_convex hx (hS hy) (right_mem_Icc.mpr zero_le_one)
  refine (setIntegral_mono_on hi' (hi.integral_prod_left.const_mul ((d/2)^2)) hs
    (fun _ hx => step_sq hu (hS hx) (hS hy) (hd _ hx))).trans ?_
  simp only [integral_const_mul, Function.uncurry_apply_pair]
  rw [integral_integral_swap hi]
  have hp := setIntegral_mono_on hi.integral_prod_right
    (integrableOn_const (s := Icc (0:ℝ) 1) (measure_Icc_lt_top.ne)) measurableSet_Icc
    (fun _ ht => step_area hu hS hs hc hy ht)
  rw [setIntegral_const, Real.volume_real_Icc] at hp
  norm_num at hp
  exact (mul_le_mul_of_nonneg_left hp (sq_nonneg (d/2))).trans_eq (by ring)

lemma cell_estimate (hu : T.Regular u) (hS : S ⊆ T.hull) (hs : MeasurableSet S)
    (hc : Convex ℝ S) (hd : ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖ ≤ d) :
    (∫ x in S, u x ^ 2) ≤ 2*d^2 * (∫ z in S, ‖grad u z‖^2) +
      (∫ x in S, u x)^2 / volume.real S := by
  by_cases h0 : volume S = 0
  · simp [Measure.restrict_eq_zero.mpr h0]
  have hf : volume S ≠ ⊤ := ((measure_mono hS).trans_lt T.hull_compact.measure_lt_top).ne
  have hp : 0 < volume.real S := ENNReal.toReal_pos h0 hf
  let μ := (volume : Measure ℂ).restrict S
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hf
  let k (p : ℂ × ℂ) := (u p.1 - u (step p.1 p.2 1))^2
  have hi : Integrable k (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have h₁ : ContinuousOn (fun p : ℂ × ℂ => u p.1) (T.hull ×ˢ T.hull) :=
      hu.cont.comp continuous_fst.continuousOn (fun _ h => h.1)
    refine (ContinuousOn.integrableOn_compact (T.hull_compact.prod T.hull_compact)
      ((h₁.sub (hu.cont.comp (f := fun p : ℂ × ℂ => step p.1 p.2 1) ?_ ?_)).pow 2)).mono_set
          (prod_mono hS hS)
    · exact (show Continuous fun p : ℂ × ℂ => step p.1 p.2 1 by unfold step; fun_prop).continuousOn
    · exact fun _ h => step_mem T.hull_convex h.1 h.2 (right_mem_Icc.mpr zero_le_one)
  have hk : (∫ p, k p ∂μ.prod μ) ≤ μ.real univ * (d^2 * ∫ z in S, ‖grad u z‖^2) := by
    erw [← integral_prod_swap, integral_prod _ hi.swap, ← smul_eq_mul, ← integral_const]
    exact setIntegral_mono_on hi.integral_prod_right (integrable_const _) hs
      (fun y hy => half_cell hu hS hs hc hy (fun x hx => hd x hx y hy))
  have h₁ : Integrable u μ := (hu.cont.integrableOn_compact T.hull_compact).mono_set hS
  have h₂ : Integrable (fun x => u x ^ 2) μ :=
    ((hu.cont.pow 2).integrableOn_compact T.hull_compact).mono_set hS
  have h := integral_mono (((h₂.comp_fst μ).add (h₂.comp_snd μ)).sub
    ((h₁.mul_prod h₁).const_mul 2)) ((hi.add hi.swap).const_mul 2) (by
      rintro ⟨x,y⟩
      have he : step y x 1 = step x y 1 := by unfold step; module
      dsimp [k]
      rw [he]
      nlinarith only [sq_nonneg (u x + u y - 2*u (step x y 1))])
  erw [integral_sub ((h₂.comp_fst μ).add (h₂.comp_snd μ)) ((h₁.mul_prod h₁).const_mul 2),
    integral_add (h₂.comp_fst μ) (h₂.comp_snd μ), integral_fun_fst (fun x => u x ^ 2),
    integral_fun_snd (fun x => u x ^ 2),
    integral_const_mul, integral_prod_mul, integral_const_mul, integral_add hi hi.swap,
    integral_prod_swap k, smul_eq_mul] at h
  have he : μ.real univ = volume.real S := measureReal_restrict_apply_univ _
  rw [he] at h hk
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, mul_div_cancel₀ _ hp.ne']
  unfold μ at h hk
  linarith only [h,hk]

end TriangleTrace.Triangle
