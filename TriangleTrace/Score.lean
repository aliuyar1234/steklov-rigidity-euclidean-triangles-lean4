module

public import TriangleTrace.Slice

/-! Strict increase of the symmetric angle expression under every two-angle spread. -/

@[expose] public section
noncomputable section
open Real Set

namespace TriangleTrace

/-- Interior angles in units of π. -/
structure Angles (a b c : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  sum : a + b + c = 1

variable {a b c d e : ℝ}

lemma Angles.swap (h : Angles a b c) : Angles b a c :=
  ⟨h.hb, h.ha, h.hc, by linarith [h.sum]⟩

lemma Angles.flip (h : Angles a b c) : Angles a c b :=
  ⟨h.ha, h.hc, h.hb, by linarith [h.sum]⟩

lemma Angles.first (h : Angles a b c) : a ∈ Ioo (0 : ℝ) 1 :=
  ⟨h.ha, by linarith [h.sum, h.hb, h.hc]⟩

def sineSum (a b c : ℝ) := sin (π * a) + sin (π * b) + sin (π * c)

lemma Angles.sum_pos (h : Angles a b c) : 0 < sineSum a b c :=
  add_pos (add_pos (sin_angle_pos h.first) (sin_angle_pos h.swap.first))
    (sin_angle_pos h.flip.swap.first)

/-- The nonconstant part of the relative trace, with the perimeter normalized to one. -/
def score (a b c : ℝ) : ℝ :=
  f a + f b + f c - log (sineSum a b c) +
    π * (a * cos (π * a) + b * cos (π * b) + c * cos (π * c)) / sineSum a b c -
    π * (sin (π * a) * sin (π * b) * sin (π * c)) / sineSum a b c ^ 2

lemma score_swap (a b c : ℝ) : score a b c = score b a c := by
  simp only [score, sineSum, add_comm (f a) (f b), add_comm (sin (π * a)) (sin (π * b)),
    add_comm (a * cos (π * a)) (b * cos (π * b)), mul_comm (sin (π * a)) (sin (π * b))]

lemma score_flip (a b c : ℝ) : score a b c = score a c b := by
  simp only [score, sineSum, add_right_comm _ (f b) (f c),
    add_right_comm _ (sin (π * b)) (sin (π * c)),
    add_right_comm _ (b * cos (π * b)) (c * cos (π * c)),
    mul_right_comm _ (sin (π * b)) (sin (π * c))]

private def halfSum (c : ℝ) := π * (1 - c) / 2

private def factor (c u : ℝ) := π * (c + (1 - c) * cos u ^ 2) / (2 * sin u)

private lemma halfSum_mem (hc : c ∈ Ioo (0 : ℝ) 1) : halfSum c ∈ Ioo (0 : ℝ) (π / 2) := by
  unfold halfSum
  exact ⟨half_pos (mul_pos pi_pos (sub_pos.mpr hc.2)),
    div_lt_div_of_pos_right (mul_lt_of_lt_one_right pi_pos (by linarith [hc.1])) zero_lt_two⟩

private lemma diff_mem (h : Angles a b c) (hba : b ≤ a) :
    π * (a - b) / 2 ∈ Ico (0 : ℝ) (halfSum c) := by
  unfold halfSum
  exact ⟨div_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr hba)) zero_le_two,
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith [h.sum, h.hb]) pi_pos) zero_lt_two⟩

private lemma sin_prod (u v : ℝ) :
    sin (u + v) * sin (u - v) = cos v ^ 2 - cos u ^ 2 := by
  rw [sin_add, sin_sub]
  linear_combination cos v ^ 2 * sin_sq_add_cos_sq u - cos u ^ 2 * sin_sq_add_cos_sq v

private lemma as_slice (h : Angles a b c) (hba : b ≤ a) :
    score a b c = slice (halfSum c) (factor c (halfSum c)) (π * (a - b) / 2) +
      (f c - log (2 * sin (halfSum c)) - π * c * cos (halfSum c) / (2 * sin (halfSum c))) := by
  let u := halfSum c
  let v := π * (a - b) / 2
  have hu : u ∈ Ioo (0 : ℝ) (π / 2) := halfSum_mem h.flip.swap.first
  have hv : v ∈ Ico (0 : ℝ) u := diff_mem h hba
  have hs := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, pi_pos])
  have ht := add_pos (cos_half_pos ⟨hu.1.le, hu.2⟩) (cos_half_pos ⟨hv.1, hv.2.trans hu.2⟩)
  have ha : π * a = u + v := by
    unfold u v halfSum
    linear_combination π / 2 * h.sum
  have hb : π * b = u - v := by
    unfold u v halfSum
    linear_combination π / 2 * h.sum
  have hc : π * c = π - 2 * u := by unfold u halfSum; ring
  have hS : sineSum a b c = 2 * sin u * (cos u + cos v) := by
    rw [sineSum, ha, hb, hc, sin_add, sin_sub, sin_pi_sub, sin_two_mul]
    ring
  have hN : a * cos (π * a) + b * cos (π * b) + c * cos (π * c) =
      (1 - c) * cos u * cos v - (a - b) * sin u * sin v + c * (1 - 2 * cos u ^ 2) := by
    rw [ha, hb, hc, cos_add, cos_sub, cos_pi_sub, cos_two_mul]
    linear_combination cos u * cos v * h.sum
  have hP : sin (π * a) * sin (π * b) * sin (π * c) =
      (cos v ^ 2 - cos u ^ 2) * (2 * sin u * cos u) := by
    rw [ha, hb, hc, sin_prod, sin_pi_sub, sin_two_mul]
  change score a b c = slice u (factor c u) v + (f c - log (2 * sin u) - π * c * cos u / (2 * sin u))
  rw [score, hS, hN, hP, log_mul (by positivity) ht.ne', slice, factor,
    show (u + v) / π = a from (div_eq_iff pi_ne_zero).mpr (by rw [← ha, mul_comm]),
    show (u - v) / π = b from (div_eq_iff pi_ne_zero).mpr (by rw [← hb, mul_comm])]
  field_simp
  unfold v
  ring

/-- A strict spread of the first two angles, leaving the third one fixed. This includes
the case where the two initial angles are equal. -/
theorem score_spread (h : Angles a b c) (h' : Angles d e c) (hba : b ≤ a) (had : a < d) :
    score a b c < score d e c := by
  have hed : e ≤ d := by linarith [h.sum, h'.sum]
  have hc := h.flip.swap.first
  have hu := halfSum_mem hc
  have hK : 0 < factor c (halfSum c) := by
    have := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, pi_pos])
    have := sub_pos.mpr hc.2
    have := hc.1
    unfold factor
    positivity
  rw [as_slice h hba, as_slice h' hed]
  exact add_lt_add_left (slice_strictMono hu hK (diff_mem h hba) (diff_mem h' hed)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith [h.sum, h'.sum]) pi_pos)
      zero_lt_two)) _

end TriangleTrace
