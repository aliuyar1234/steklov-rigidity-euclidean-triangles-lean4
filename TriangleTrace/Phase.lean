module

public import TriangleTrace.Scalar

/-! The two interior heights π/2 and (π-a)/2 fix the constant coefficient
of the antiperiodic product at zero. This works also at every exceptional
angle: there is no division by the sine or cosine of the phase. -/

@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology ComplexConjugate
open Complex (I)

namespace TriangleTrace.Strip

variable {a p : ℝ} {H A : ℂ → ℂ} {ε D E : ℂ}

private def mid : ℂ := π/2*I
private def low (a : ℝ) : ℂ := mid - (a:ℂ)/2*I

private lemma anchor (h : Scalar a ε H) :
    mirror (continuation a ε H) mid = I * continuation a ε H mid ∧
    mirror (continuation a ε H) (low a) = -ε * continuation a ε H (low a) := by
  have hm : mid ∈ Band 0 π := by simp [mid, Band, pi_pos]
  have hl : low a ∈ Band 0 π := by
    simp [low,mid,Band]; constructor <;> linarith [h.angle.1,h.angle.2]
  have hr := h.real mid hm
  rw [show (π:ℂ)*I + conj mid = mid by simp [mid,map_ofNat]; ring] at hr
  constructor
  · rw [mirror, show -conj mid = mid by simp [mid,map_ofNat], continuation, ite_eq_left hm.1,
      show Complex.exp mid = I from Complex.exp_pi_div_two_mul_I, map_mul, ← hr, map_sub,
      Complex.conj_I, map_one, ← mul_assoc, mul_sub, Complex.I_mul_I]; ring
  have ht := h.real (low a) hl
  have he : (π:ℂ)*I + conj (low a) = low a+a*I := by simp [low,mid,map_ofNat]; ring
  have hx : Complex.exp (low a+a*I) = -conj (Complex.exp (low a)) := by
    rw [← he, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_conj, neg_one_mul]
  rw [he] at ht
  have h₁ := h.lower (z := low a) (by simp [low,mid]; linarith [h.angle.2])
  rw [ht, hx] at h₁
  rw [mirror, show -conj (low a) = low a by simp [low,mid,map_ofNat]; ring]
  conv_rhs => rw [h₁]
  conv_lhs => rw [continuation, ite_eq_left hl.1, map_mul, map_sub, map_one]
  rw [neg_mul, ← mul_assoc ε, ← pow_two, h.sq]; ring

private lemma evaluate {u : ℂ} (hp : p*a = π)
    (h₁ : D * rise p mid + E * rise (-p) mid = u * I)
    (h₂ : D * rise p (low a) + E * rise (-p) (low a) = u * (-ε)) :
    D + E = u * (I * cos (p*π/2) - ε * sin (p*π/2)) := by
  let w := (a:ℂ)/2*I
  have hw : rise p (-w) = -I := by
    rw [rise, show (p:ℂ)*(-w) = -π/2*I by unfold w; rw [← hp, Complex.ofReal_mul]; ring,
      Complex.exp_neg_pi_div_two_mul_I]
  have hw' : rise (-p) (-w) = I := by
    rw [rise, Complex.ofReal_neg, neg_mul_neg, show (p:ℂ)*w = π/2*I by
      unfold w; rw [← hp, Complex.ofReal_mul]; ring, Complex.exp_pi_div_two_mul_I]
  rw [show low a = mid + -w by rfl, rise_add, rise_add, hw, hw'] at h₂
  have he : rise p mid * rise (-p) mid = 1 := by
    simp [rise, ← Complex.exp_add]
  have he₁ : rise p mid = cos (p*π/2) + sin (p*π/2)*I := by
    rw [rise, show (p:ℂ)*mid = ↑(p*π/2)*(I:ℂ) by unfold mid; push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have he₂ : rise (-p) mid = cos (p*π/2) - sin (p*π/2)*I := by
    rw [rise, show (↑(-p:ℝ):ℂ)*mid = -↑(p*π/2)*(I:ℂ) by unfold mid; push_cast; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin,
      neg_mul, sub_eq_add_neg]
  conv_lhs => rw [← one_mul (D+E), ← he]
  rw [he₁, he₂] at h₁ h₂ ⊢
  linear_combination (cos (p*π/2):ℂ) * h₁ + (sin (p*π/2):ℂ) * h₂

theorem Scalar.phase (h : Scalar a ε H) (hp : p*a = π) (hp' : 1 < p) :
    let w := continuation a ε H 0
    conj w = (I * cos (p*π/2) - ε * sin (p*π/2)) * w ∧
      (w = 0 → ∀ z ∈ Band 0 π, H z = 0) := by
  let A := continuation a ε H
  have ha := h.angle.1
  have hπ := h.angle.2
  have hA : Gate a ε A := h.gate
  have hB := hA.reflected h.sign
  have hU := joined_channel h.angle hp hp' hA hA h.sq
  have hV := joined_channel h.angle hp hp' hB hA h.sq
  rw [← pow_two, h.sq] at hU
  rw [neg_mul, ← pow_two, h.sq] at hV
  obtain ⟨D,E,ht⟩ := products ha hp hp' hU hV (identity A p)
  let u := joined p A A 0
  change conj (A 0) = _ * A 0 ∧ (A 0 = 0 → _)
  by_cases hn : A 0 = 0
  · have hz := hA.unique ha hp' (fun z hz => (ht z hz).1.trans (by simp [joined,hn]))
    refine ⟨by simp [hn], fun _ z hz' => ?_⟩
    have he : continuation a ε H z = 0 := hz z ⟨by linarith [hz'.1], hz'.2⟩
    rw [continuation, ite_eq_left hz'.1] at he
    exact (mul_eq_zero.mp he).resolve_left (exp_ne ⟨by linarith [hz'.1,pi_pos], hz'.2⟩
      (fun he => by rw [he] at hz'; exact lt_irrefl _ hz'.1))
  refine ⟨?_, fun he => (hn he).elim⟩
  have hk : K p 0 ≠ 0 := by rw [K_zero]; exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith))
  have hu : u ≠ 0 := by unfold u joined; rw [neg_zero]; exact mul_ne_zero (mul_ne_zero hk hn) hn
  have hc (z) (hz : z ∈ Band (-a) a) : A z ≠ 0 := fun he =>
    hu ((ht z hz).1.symm.trans (by rw [joined, he, mul_zero, zero_mul]))
  let V z := D * rise p z + E * rise (-p) z
  have hv : AnalyticOnNhd ℂ V (Band (-a) π) := by
    apply DifferentiableOn.analyticOnNhd _ (band_open _ _)
    unfold V rise; fun_prop
  have hq : EqOn (fun z => V z * A z) (fun z => u * mirror A z) (Band (-a) π) := by
    refine (hv.mul hA.analytic).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const.mul hB.analytic) (band_connected _ _)
      (show (0:ℂ) ∈ Band (-a) π by simp [Band,ha,pi_pos]) ?_
    filter_upwards [(band_open _ _).eventually_mem
      (show (0:ℂ) ∈ Band (-a) a by simp [Band,ha])] with z hz
    change (D * rise p z + E * rise (-p) z) * A z = joined p A A 0 * mirror A z
    rw [← (ht z hz).2, ← (ht z hz).1, joined, joined]; ring
  have hy (z) (hz : z ∈ Band 0 π) (w : ℂ) (hw : mirror A z = w * A z) : V z = u*w := by
    apply mul_right_cancel₀ (h.nonzero hc hz)
    rw [mul_assoc, ← hw]; exact hq ⟨by linarith [hz.1],hz.2⟩
  obtain ⟨hm,hl⟩ := anchor h
  have h₀ := evaluate (D := D) (E := E) hp
    (hy mid (by simp [Band,mid,pi_pos]) _ hm)
    (hy (low a) (by simp [Band,low,mid]; constructor <;> linarith) _ hl)
  have h₃ := (ht 0 (by simp [Band,ha])).2
  simp only [joined,mirror,map_zero,neg_zero, rise, mul_zero, Complex.exp_zero, mul_one] at h₃
  apply mul_right_cancel₀ hn
  apply mul_left_cancel₀ hk
  rw [← mul_assoc, h₃, h₀]
  unfold u joined; rw [neg_zero]; ring

end TriangleTrace.Strip
