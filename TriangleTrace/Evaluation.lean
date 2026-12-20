module

public import TriangleTrace.Moments
public import TriangleTrace.Geometry

/-! Assemble the six kernel means, with the off-diagonal ones counted twice.
The result is the angle expression used in the recovery theorem. -/

@[expose] public section
noncomputable section
open Real

namespace TriangleTrace

def weighted (x y z aa bb cc ab bc ca : ℝ) :=
  x ^ 2 * aa + y ^ 2 * bb + z ^ 2 * cc + 2 * (x * y * ab + y * z * bc + z * x * ca)

variable {a b c : ℝ}

private lemma collect (B a b c x y z : ℝ) (hs : x + y + z = 1) :
    weighted x y z (B + π * (a - 1 / 2) * ct a) (B + π * (b - 1 / 2) * ct b)
        (B + π * (c - 1 / 2) * ct c) (B + π / 2 * (a * ct a + b * ct b))
        (B + π / 2 * (b * ct b + c * ct c)) (B + π / 2 * (c * ct c + a * ct a)) =
      B + π * ((a * x - x ^ 2 / 2) * ct a + (b * y - y ^ 2 / 2) * ct b +
        (c * z - z ^ 2 / 2) * ct c) := by
  unfold weighted
  linear_combination (B * (x + y + z + 1) + π * (a * x * ct a + b * y * ct b + c * z * ct c)) * hs

private lemma sine_identity (h : Angles a b c) :
    sin (π * a) * cos (π * a) + sin (π * b) * cos (π * b) + sin (π * c) * cos (π * c) =
      2 * sin (π * a) * sin (π * b) * sin (π * c) := by
  rw [sin_last h, cos_last h]
  linear_combination -sin (π * b) * cos (π * b) * sin_sq_add_cos_sq (π * a) -
    sin (π * a) * cos (π * a) * sin_sq_add_cos_sq (π * b)

private lemma contribution {H x : ℝ} (hs : 0 < H) (hx : 0 < sin (π * x)) :
    (x * (sin (π * x) / H) - (sin (π * x) / H) ^ 2 / 2) * ct x =
      x * cos (π * x) / H - sin (π * x) * cos (π * x) / (2 * H ^ 2) := by
  rw [ct, ← mul_div_assoc _ _ (sin (π * x)), div_eq_iff hx.ne']
  field_simp

/-- If the six real numbers obey one same-side integral evaluation and the
three averaged contour equations, their arclength average gives (4). -/
theorem moment_evaluation (h : Angles a b c) {aa bb cc ab bc ca : ℝ}
    (hcc : cc = base a b c + π * (c - 1 / 2) * ct c)
    (ha : balance b c a aa ca ab = 0) (hb : balance c a b bb ab bc = 0)
    (hc : balance a b c cc bc ca = 0) :
    log (2 * π) + weighted (side a b c) (side b a c) (side c a b) aa bb cc ab bc ca =
      log (2 * π ^ 2) + psi 1 / 2 + score a b c := by
  have hs := h.sum_pos
  have h₁ : sineSum b a c = sineSum a b c := by unfold sineSum; ring
  have h₂ : sineSum c a b = sineSum a b c := by unfold sineSum; ring
  have hsum : side a b c + side b a c + side c a b = 1 := by
    rw [side, side, side, h₁, h₂, ← add_div, ← add_div]
    exact div_self hs.ne'
  have hbc : bc = base a b c + π / 2 * (b * ct b + c * ct c) := by
    rw [mixed_closed h hc, hcc, add_sub_cancel_right]
  have hca : ca = base a b c + π / 2 * (c * ct c + a * ct a) := by
    rw [mixed_closed h.swap (reverse_balance h hc), hcc, add_sub_cancel_right, add_comm (a * ct a)]
  have haa : aa = base a b c + π * (a - 1 / 2) * ct a := by
    linear_combination hca - mixed_closed h.swap.flip ha
  have hbb : bb = base a b c + π * (b - 1 / 2) * ct b := by
    linear_combination hbc - mixed_closed h.flip.swap.swap (reverse_balance h.flip.swap hb)
  rw [mixed_closed h.flip.swap hb, hbb, add_sub_cancel_right, haa, hcc, hbc, hca,
    collect _ _ _ _ _ _ _ hsum]
  rw [side, side, side, h₁, h₂, contribution hs (sin_angle_pos h.first),
    contribution hs (sin_angle_pos h.swap.first), contribution hs (sin_angle_pos h.flip.swap.first),
    score, base, log_mul (by norm_num : (2 : ℝ) ≠ 0) pi_ne_zero,
    log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity), log_pow, Nat.cast_ofNat]
  linear_combination -π / (2 * sineSum a b c ^ 2) * sine_identity h

end TriangleTrace
