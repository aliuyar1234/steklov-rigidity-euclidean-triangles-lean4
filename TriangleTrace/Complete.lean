module

public import TriangleTrace.Angular
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Circle

/-! Fourier uniqueness for the actual arclength measure, which has an unbounded
density in the disk coordinate. Use uniform density on the compact circle,
followed by L² density for the pushforward measure, not Haar measure. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open Complex (I)
open scoped ComplexConjugate

namespace TriangleTrace.Angles

private abbrev Torus := AddCircle (1 : ℝ)

private lemma fourier_unique (μ : Measure Torus) [IsFiniteMeasure μ] (u : Torus → ℂ)
    (hu : MemLp u 2 μ) (hm : ∀ n : ℤ, (∫ z, conj (u z) * AddCircle.fourier n z ∂μ) = 0) :
    ∀ᵐ z ∂μ, u z = 0 := by
  let U := hu.toLp u
  let J : C(Torus, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  have h : (innerSL ℂ U).comp J = 0 := by
    refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (AddCircle.span_fourier_closure_eq_top (T := 1))) ?_
    rintro _ ⟨k, rfl⟩
    change inner ℂ U (J (AddCircle.fourier k)) = 0
    rw [L2.inner_def, ← hm k]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ
      (AddCircle.fourier k)] with z hz hk
    rw [RCLike.inner_apply', show U z = _ from hz, show J (AddCircle.fourier k) z = _ from hk]
  have he : (⇑(innerSL ℂ U)) = fun _ => 0 :=
    (ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) (by simp)).equalizer
      (innerSL ℂ U).continuous continuous_const (congrArg DFunLike.coe h)
  have hz : U = 0 := inner_self_eq_zero.mp (congrFun he U)
  have hu' : U =ᵐ[μ] u := hu.coeFn_toLp
  rw [hz] at hu'
  exact hu'.symm.trans (Lp.coeFn_zero _ _ _)

variable {a b c : ℝ} (h : Angles a b c)

private def coord (s : ℝ) : Torus := (AddCircle.homeomorphCircle one_ne_zero).symm
  ⟨h.circlePoint s, by change dist (h.circlePoint s) 0 = 1; rw [dist_zero_right, h.circle_norm]⟩

private lemma coord_meas : Measurable h.coord := by
  unfold coord
  apply (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm.continuous.measurable.comp
  exact Circle.measurable_iff.mpr h.circle_meas

private lemma to_circle (s : ℝ) : ((h.coord s).toCircle : ℂ) = h.circlePoint s := by
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero, coord]
  erw [Homeomorph.apply_symm_apply]

private def back (z : Torus) := position a b c
  (I * (1 + (z.toCircle : ℂ)) / (1 - (z.toCircle : ℂ))).re

include h in
private lemma back_meas : Measurable (back (a := a) (b := b) (c := c)) := by
  have hc : Continuous (fun z : Torus => (z.toCircle : ℂ)) :=
    continuous_subtypeVal.comp AddCircle.continuous_toCircle
  unfold back
  apply h.pos_cont.measurable.comp
  exact Complex.continuous_re.measurable.comp ((measurable_const.mul
    (measurable_const.add hc.measurable)).div (measurable_const.sub hc.measurable))

private lemma left : ∀ᵐ s ∂ds, back (a := a) (b := b) (c := c) (h.coord s) = s := by
  filter_upwards [show ∀ᵐ s ∂ds, s ∈ Ioo (0 : ℝ) 1 from ae_restrict_mem measurableSet_Ioo] with s hs
  have he := (Triangle.recover (z := (h.point s : ℂ)) (by simp)).2
  change I * (1 + h.circlePoint s) / (1 - h.circlePoint s) = (h.point s : ℂ) at he
  rw [back, h.to_circle, he, Complex.ofReal_re, h.pos_point hs]

lemma unique {u : ℝ → ℝ} (hu : Measurable u) (hi : MemLp u 2 ds)
    (hm : ∀ n : ℕ, (∫ s, (u s : ℂ) * h.circlePoint s ^ n ∂ds) = 0) : ∀ᵐ s ∂ds, u s = 0 := by
  have := ds_probability
  let μ := ds.map h.coord
  let f : Torus → ℂ := fun z => u (back (a := a) (b := b) (c := c) z)
  have hf : Measurable f := Complex.continuous_ofReal.measurable.comp (hu.comp h.back_meas)
  have he : f ∘ h.coord =ᵐ[ds] fun s => (u s : ℂ) := by
    filter_upwards [h.left] with s hs
    simp only [Function.comp_apply, f, hs]
  have hi' : MemLp f 2 μ := (memLp_map_measure_iff hf.aestronglyMeasurable
    h.coord_meas.aemeasurable).mpr ((memLp_congr_ae he).mpr hi.ofReal)
  have hk (n : ℕ) (s : ℝ) : AddCircle.fourier (n : ℤ) (h.coord s) = h.circlePoint s ^ n := by
    rw [AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow, h.to_circle]
  have ht (n : ℤ) : (∫ z, conj (f z) * AddCircle.fourier n z ∂μ) = 0 := by
    rw [show μ = _ from rfl, integral_map h.coord_meas.aemeasurable
      (show Measurable (fun z => conj (f z) * AddCircle.fourier n z) by fun_prop).aestronglyMeasurable]
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [← hm m]
      apply integral_congr_ae
      filter_upwards [he] with s hs
      rw [show f (h.coord s) = _ from hs, Complex.conj_ofReal, hk]
    · rw [← map_zero (starRingEnd ℂ), ← hm m, ← integral_conj]
      apply integral_congr_ae
      filter_upwards [he] with s hs
      rw [show f (h.coord s) = _ from hs, AddCircle.fourier_neg, hk, map_mul]
  have hmp : MeasurePreserving h.coord ds μ := ⟨h.coord_meas, rfl⟩
  filter_upwards [he, hmp.quasiMeasurePreserving.ae (fourier_unique μ f hi' ht)] with s hs hz
  exact Complex.ofReal_eq_zero.mp (hs.symm.trans hz)

end TriangleTrace.Angles
