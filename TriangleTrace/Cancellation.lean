module

public import TriangleTrace.Secant

/-! The singular terms in the two logarithmic derivatives cancel, uniformly
in the second variable, at a cost inverse in the distance to the vertices. -/

@[expose] public section
noncomputable section
open Real Set Metric

namespace TriangleTrace

variable {a b c s t z : ℝ}

private lemma sin_bound (hz : |z| < 1) : |z| * (1 - |z|) ≤ |sin (π * z)| := by
  have bound {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) : 2 * u ≤ sin (π * u) := by
    have he : π * u ≤ π / 2 := by nlinarith [pi_pos]
    exact le_trans (le_of_eq (by field_simp)) (mul_le_sin (by positivity) he)
  have hp := abs_nonneg z
  have he : |sin (π * z)| = |sin (π * |z|)| := by
    rcases le_total z 0 with h | h
    · rw [abs_of_nonpos h, mul_neg, sin_neg, abs_neg]
    · rw [abs_of_nonneg h]
  rw [he]
  apply le_trans _ (le_abs_self _)
  rcases le_total |z| (1 / 2) with h | h
  · nlinarith [bound hp h]
  · rw [← sin_pi_sub, show π - π * |z| = π * (1 - |z|) by ring]
    nlinarith [bound (sub_pos.mpr hz).le (by linarith)]

lemma sin_ne (h : z ≠ 0) (hz : |z| < 1) : sin (π * z) ≠ 0 :=
  abs_pos.mp ((mul_pos (abs_pos.mpr h) (sub_pos.mpr hz)).trans_le (sin_bound hz))

private lemma numerator (u : ℝ) : |u * cos u - sin u| ≤ |u| ^ 2 := by
  let D := closedBall (0 : ℝ) |u|
  have hd (x : ℝ) (_ : x ∈ D) : HasDerivWithinAt (fun v => v * cos v - sin v)
      (-(x * sin x)) D x := by
    have he := ((hasDerivAt_id' x).fun_mul (hasDerivAt_cos x)).sub (hasDerivAt_sin x)
    convert! he.hasDerivWithinAt using 1
    ring
  have hb (x : ℝ) (hx : x ∈ D) : ‖-(x * sin x)‖ ≤ |u| := by
    rw [Real.norm_eq_abs, abs_neg, abs_mul]
    rw [mem_closedBall, Real.dist_eq, sub_zero] at hx
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hx
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_closedBall _ _)
    (mem_closedBall_self (abs_nonneg u)) (show u ∈ D by simp [D, mem_closedBall])
  simpa [sq, Real.norm_eq_abs] using he

private lemma cot_bound (h : z ≠ 0) (hz : |z| < 1) :
    |π * cos (π * z) / sin (π * z) - 1 / z| ≤ π ^ 2 / (1 - |z|) := by
  have hn := sin_ne h hz
  rw [show π * cos (π * z) / sin (π * z) - 1 / z =
    (π * z * cos (π * z) - sin (π * z)) / (sin (π * z) * z) by field_simp, abs_div, abs_mul]
  have hp := abs_pos.mpr h
  refine (div_le_div₀ (sq_nonneg _) (numerator (π * z))
    (mul_pos (mul_pos hp (sub_pos.mpr hz)) hp)
    (mul_le_mul_of_nonneg_right (sin_bound hz) hp.le)).trans_eq ?_
  rw [abs_mul, abs_of_pos pi_pos]
  field_simp

namespace Angles

variable (h : Angles a b c)

def rowDeriv (s t : ℝ) :=
  π * cos (π * (s - t)) / sin (π * (s - t)) -
    (scWeight a b c (h.point s))⁻¹ / (h.point s - h.point t) +
    (scWeight a b c (h.point s))⁻¹ * h.point s / (1 + h.point s ^ 2)

lemma point_ne (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s ≠ t) :
    h.point s ≠ h.point t := fun he => hst ((h.pos_point hs).symm.trans
      ((congrArg (position a b c) he).trans (h.pos_point ht)))

lemma gap_of_margin {r : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hm : r ≤ margin (position a b c 0) (position a b c 1) s) : h.point s ≠ 0 ∧ h.point s ≠ 1 := by
  simp only [margin, le_min_iff] at hm
  have aux (x : ℝ) (hx : r ≤ |s - position a b c x|) : h.point s ≠ x := by
    intro he
    rw [← he, h.pos_point hs, sub_self, abs_zero] at hx
    exact hr.not_ge hx
  exact ⟨aux 0 hm.2.1, aux 1 hm.2.2⟩

lemma row_bound (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s ≠ t)
    {r : ℝ} (hr : 0 < r) (hm : r ≤ margin (position a b c 0) (position a b c 1) s) :
    |h.rowDeriv s t| ≤ (π ^ 2 + 34 / least a b c) / r := by
  have hz : r ≤ 1 - |s - t| := by
    simp only [margin, le_min_iff] at hm
    rw [le_sub_comm, abs_le]; constructor <;> linarith [hm.1.1, hm.1.2, ht.1, ht.2]
  obtain ⟨hx, hx'⟩ := h.gap_of_margin hs hr hm
  have hg := gap_pos hx hx'
  have hw := weight_pos a b c (h.point s)
  have hd := h.least_pos
  have h₁ := (cot_bound (sub_ne_zero.mpr hst) (sub_pos.mp (hr.trans_le hz))).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) hr hz)
  have h₂ := h.secant_bound hg (h.point_ne hs ht hst)
  rw [h.pos_point hs, h.pos_point ht] at h₂
  have h₃ : |h.point s / (1 + h.point s ^ 2)| ≤ 1 / gap (h.point s) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 1 + h.point s ^ 2), div_le_div_iff₀
      (by positivity) hg, one_mul]
    exact (mul_le_mul_of_nonneg_left (min_le_left |h.point s| |h.point s - 1|)
      (abs_nonneg _)).trans (by rw [← sq, sq_abs]; linarith)
  have h₄ := h.margin_bound hx hx' hr (by rwa [h.pos_point hs])
  rw [show h.rowDeriv s t = (π * cos (π * (s - t)) / sin (π * (s - t)) - 1 / (s - t)) +
      (scWeight a b c (h.point s))⁻¹ * ((scWeight a b c (h.point s) / (s - t) -
        1 / (h.point s - h.point t)) + h.point s / (1 + h.point s ^ 2)) by
        unfold rowDeriv; simp only [mul_add, mul_sub, ← mul_div_assoc, inv_mul_cancel₀ hw.ne']; ring,
    add_div]
  refine (abs_add_le _ _).trans (add_le_add h₁ ?_)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hw)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₂ h₃))
    (inv_pos.mpr hw).le).trans ?_
  rw [← add_div]
  field_simp
  linarith

end Angles
end TriangleTrace
