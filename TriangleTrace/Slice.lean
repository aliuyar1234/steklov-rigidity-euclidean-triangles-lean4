module

public import TriangleTrace.Gamma
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Keep the third angle fixed. Here `u` is the half sum of the first two angles,
`v` their nonnegative half difference, both in radians. -/

@[expose] public section
noncomputable section
open Real Set

namespace TriangleTrace

def slice (u K v : ℝ) : ℝ :=
  f ((u + v) / π) + f ((u - v) / π) - log (cos u + cos v) +
    (K - v * sin v) / (cos u + cos v)

lemma cos_half_pos {w : ℝ} (hw : w ∈ Ico (0 : ℝ) (π / 2)) : 0 < cos w :=
  cos_pos_of_mem_Ioo ⟨by linarith [hw.1, pi_pos], hw.2⟩

private lemma left_mem {u v : ℝ} (hu : u ≤ π / 2) (hv : v ∈ Ico (0 : ℝ) u) :
    (u + v) / π ∈ Ioo (0 : ℝ) 1 := by
  rw [mem_Ioo, div_lt_iff₀ pi_pos]
  exact ⟨div_pos (by linarith [hv.1, hv.2]) pi_pos, by linarith [hv.2]⟩

private lemma right_mem {u v : ℝ} (hu : u ≤ π / 2) (hv : v ∈ Ico (0 : ℝ) u) :
    (u - v) / π ∈ Ioo (0 : ℝ) 1 := by
  rw [mem_Ioo, div_lt_iff₀ pi_pos]
  exact ⟨div_pos (sub_pos.mpr hv.2) pi_pos, by linarith [hv.1, pi_pos]⟩

theorem slice_deriv {u v : ℝ} (K : ℝ) (hu : u ∈ Ioo (0 : ℝ) (π / 2))
    (hv : v ∈ Ico (0 : ℝ) u) : HasDerivAt (slice u K)
      ((slope ((u + v) / π) - slope ((u - v) / π)) / π +
       (K * sin v - v * (1 + cos u * cos v)) / (cos u + cos v) ^ 2) v := by
  have hp := add_pos (cos_half_pos ⟨hu.1.le, hu.2⟩) (cos_half_pos ⟨hv.1, hv.2.trans hu.2⟩)
  have h := hasDerivAt_id' v
  have ha := (f_deriv (left_mem hu.2.le hv)).comp v ((h.const_add u).div_const π)
  have hb := (f_deriv (right_mem hu.2.le hv)).comp v ((h.const_sub u).div_const π)
  have hd := (hasDerivAt_cos v).const_add (cos u)
  have hn := (h.mul (hasDerivAt_sin v)).const_sub K
  convert! (((ha.add hb).sub (hd.log hp.ne')).add (hn.div hd hp.ne')) using 1
  simp only [Pi.mul_apply]
  field_simp
  linear_combination π * v * sin_sq_add_cos_sq v

private lemma centered_slope {v : ℝ} (hv : v ∈ Ico (0 : ℝ) (π / 2)) :
    (slope ((π / 2 + v) / π) - slope ((π / 2 - v) / π)) / π = v / cos v ^ 2 := by
  have h := tri_reflect (left_mem le_rfl hv)
  rw [show 1 - (π / 2 + v) / π = (π / 2 - v) / π by field_simp; ring,
    mul_div_cancel₀ _ pi_ne_zero, sin_add, sin_pi_div_two, cos_pi_div_two, one_mul, zero_mul,
    add_zero] at h
  unfold slope
  rw [show (π / 2 + v) / π - 1 / 2 = v / π by field_simp; ring,
    show (π / 2 - v) / π - 1 / 2 = -(v / π) by field_simp; ring,
    neg_mul, sub_neg_eq_add, ← mul_add, h]
  have hp := cos_half_pos hv
  field_simp

private lemma slope_bound {u v : ℝ} (hu : u < π / 2) (hv : v ∈ Ico (0 : ℝ) u) :
    v / cos v ^ 2 ≤ (slope ((u + v) / π) - slope ((u - v) / π)) / π := by
  have h : v ∈ Ico (0 : ℝ) (π / 2) := ⟨hv.1, hv.2.trans hu⟩
  have ha := (left_mem le_rfl h).2
  have he : (u + v) / π + (π / 2 - u) / π = (π / 2 + v) / π := by ring
  have hd := slope_shift (right_mem hu.le hv).1
    (show (u - v) / π ≤ (u + v) / π from
      div_le_div_of_nonneg_right (by linarith [hv.1]) pi_pos.le)
    (div_pos (sub_pos.mpr hu) pi_pos).le (he.trans_lt ha)
  rw [he, show (u - v) / π + (π / 2 - u) / π = (π / 2 - v) / π by ring] at hd
  rw [← centered_slope h]
  exact div_le_div_of_nonneg_right hd pi_pos.le

private lemma trig_bound {X Y v : ℝ} (hX : 0 < X) (hY : 0 < Y) (hY' : Y ^ 2 ≤ 1)
    (hv : 0 < v) : v * (1 + X * Y) / (X + Y) ^ 2 < v / Y ^ 2 := by
  rw [mul_div_assoc, ← mul_one_div v, mul_lt_mul_iff_right₀ hv,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have h := mul_nonneg (mul_pos hX hY).le (sub_nonneg.mpr hY')
  nlinarith only [h, sq_pos_of_pos hX, mul_pos hX hY]

/-- The derivative is strictly positive away from the isosceles endpoint. -/
theorem slice_strictMono {u K : ℝ} (hu : u ∈ Ioo (0 : ℝ) (π / 2)) (hK : 0 < K) :
    StrictMonoOn (slice u K) (Ico (0 : ℝ) u) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico 0 u)
    (fun _ hv => (slice_deriv K hu hv).continuousAt.continuousWithinAt)
  intro v hv
  rw [interior_Ico] at hv
  have hv' : v ∈ Ico (0 : ℝ) u := ⟨hv.1.le, hv.2⟩
  have hX := cos_half_pos ⟨hu.1.le, hu.2⟩
  have hY := cos_half_pos ⟨hv.1.le, hv.2.trans hu.2⟩
  have hs := sin_pos_of_pos_of_lt_pi hv.1 (by linarith [hu.2, hv.2, pi_pos])
  have hb := (trig_bound hX hY (by nlinarith [sin_sq_add_cos_sq v]) hv.1).trans_le
    (slope_bound hu.2 hv')
  rw [(slice_deriv K hu hv').deriv, sub_div (K * sin v)]
  linarith only [hb, show 0 < K * sin v / (cos u + cos v) ^ 2 by positivity]

end TriangleTrace
