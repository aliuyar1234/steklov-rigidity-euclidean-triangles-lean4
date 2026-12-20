module

public import TriangleTrace.Line
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! The two-dimensional change of variables in the interlacing proof of
Selberg's integral. At fixed `t`, send `0 < x < t < y < 1` to the open
simplex with coordinates `xy/t`, `(1-x)(1-y)/(1-t)`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace TriangleTrace.Interlacing

def box (t : ℝ) := Ioo 0 t ×ˢ Ioo t 1

def simplex := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

def coord (t : ℝ) (p : ℝ × ℝ) := (p.1 * p.2 / t, (1 - p.1) * (1 - p.2) / (1 - t))

variable {t : ℝ}

lemma residual (ht : t ∈ Ioo (0 : ℝ) 1) (p : ℝ × ℝ) :
    1 - (coord t p).1 - (coord t p).2 = (t - p.1) * (p.2 - t) / (t * (1 - t)) := by
  have h := ht.1
  have h' := sub_pos.mpr ht.2
  simp only [coord]
  field_simp
  ring

private lemma image (ht : t ∈ Ioo (0 : ℝ) 1) : coord t '' box t = simplex := by
  have ht₁ := sub_pos.mpr ht.2
  apply Subset.antisymm
  · rintro _ ⟨p, ⟨hx, hy⟩, rfl⟩
    refine ⟨div_pos (mul_pos hx.1 (ht.1.trans hy.1)) ht.1,
      div_pos (mul_pos (sub_pos.mpr (hx.2.trans ht.2)) (sub_pos.mpr hy.2)) ht₁, ?_⟩
    have hp := div_pos (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.1)) (mul_pos ht.1 ht₁)
    rw [← residual ht] at hp
    linarith
  · rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    let s := 1 + t * u - (1 - t) * v
    let P (x : ℝ) := x ^ 2 - s * x + t * u
    have hc : Continuous P := by unfold P; fun_prop
    have h₀ : 0 < P 0 := by simpa [P] using mul_pos ht.1 hu
    have h₁ : 0 < P 1 := by unfold P s; linarith [mul_pos ht₁ hv]
    have hm : P t < 0 := by
      unfold P s
      linear_combination mul_neg_of_pos_of_neg (mul_pos ht.1 ht₁) (sub_neg.mpr huv)
    obtain ⟨x, hx, hex⟩ := intermediate_value_Ioo' ht.1.le hc.continuousOn (show 0 ∈ _ from ⟨hm, h₀⟩)
    obtain ⟨y, hy, hey⟩ := intermediate_value_Ioo ht.2.le hc.continuousOn (show 0 ∈ _ from ⟨hm, h₁⟩)
    have hsum : x + y = s := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (hx.2.trans hy.1).ne)
      unfold P at hex hey
      linear_combination hex - hey
    have hp : x * y = t * u := by unfold P at hex; linear_combination x * hsum - hex
    refine ⟨(x, y), ⟨hx, hy⟩, Prod.ext ?_ ?_⟩
    · exact (div_eq_iff ht.1.ne').mpr (hp.trans (mul_comm ..))
    · simp only [coord, div_eq_iff ht₁.ne']
      unfold s at hsum
      linear_combination hp - hsum

private lemma injective (ht : t ∈ Ioo (0 : ℝ) 1) : InjOn (coord t) (box t) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨u, v⟩ ⟨hu, hv⟩ he
  simp only [coord, Prod.mk.injEq, div_left_inj₀ ht.1.ne', div_left_inj₀ (sub_pos.mpr ht.2).ne'] at he
  have hsum : x + y = u + v := by linear_combination he.1 - he.2
  have hxv : x ≠ v := (hx.2.trans hv.1).ne
  have hxu : x = u := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxv)
    linear_combination x * hsum - he.1
  exact Prod.ext hxu (by dsimp; linarith)

private def jac (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![p.2 / t, p.1 / t; -(1 - p.2) / (1 - t), -(1 - p.1) / (1 - t)]).toContinuousLinearMap

private lemma derivative (t : ℝ) (p : ℝ × ℝ) : HasFDerivAt (coord t) (jac t p) p := by
  have h₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  rw [jac, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! ((h₁.mul h₂).mul_const t⁻¹).prodMk
    (((h₁.const_sub 1).mul (h₂.const_sub 1)).mul_const (1 - t)⁻¹) using 1
  ext <;> simp [div_eq_mul_inv] <;> ring

lemma measurable_box (t : ℝ) : MeasurableSet (box t) := measurableSet_Ioo.prod measurableSet_Ioo

theorem change_variables (ht : t ∈ Ioo (0 : ℝ) 1) (f : ℝ × ℝ → ℝ) :
    (∫ q in simplex, f q) = ∫ p in box t, (p.2 - p.1) / (t * (1 - t)) * f (coord t p) := by
  rw [← image ht, integral_image_eq_integral_abs_det_fderiv_smul volume (measurable_box t)
    (fun p _ => (derivative t p).hasFDerivWithinAt) (injective ht)]
  apply setIntegral_congr_fun (measurable_box t)
  intro p hp
  have hh := ht.1
  have hh' := sub_pos.mpr ht.2
  have hd : (jac t p).det = -((p.2 - p.1) / (t * (1 - t))) := by
    simp only [jac, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
    field_simp
    ring
  dsimp only
  rw [hd, abs_neg, abs_of_pos (div_pos (sub_pos.mpr (hp.1.2.trans hp.2.1)) (mul_pos hh hh')),
    smul_eq_mul]

end TriangleTrace.Interlacing
