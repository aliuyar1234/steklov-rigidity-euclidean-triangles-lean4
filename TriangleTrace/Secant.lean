module

public import TriangleTrace.Margin
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Cancellation in the derivative of log|(s(x)-s(y))/(x-y)|. The local
estimate uses the logarithmic derivative of the weight. Farther away we
truncate the interval and use monotonicity of arclength. -/

@[expose] public section
noncomputable section
open Filter Set Real Metric

namespace TriangleTrace.Angles

variable {a b c x y : ℝ} (h : Angles a b c)

private lemma interior_ball (hg : 0 < gap x) (hy : y ∈ closedBall x (gap x / 4)) :
    gap x / 2 ≤ |y| ∧ gap x / 2 ≤ |y - 1| := by
  rw [mem_closedBall, Real.dist_eq, abs_sub_comm] at hy
  have hx : gap x ≤ |x| := min_le_left ..
  have hx' : gap x ≤ |x - 1| := min_le_right ..
  have hh := abs_sub_le x y 0
  rw [sub_zero, sub_zero] at hh
  constructor <;> linarith [abs_sub_le x y 1]

private lemma regular (hg : 0 < gap x) (hy : y ∈ closedBall x (gap x / 4)) : y ≠ 0 ∧ y ≠ 1 := by
  obtain ⟨hs, ht⟩ := interior_ball hg hy
  exact ⟨abs_pos.mp (lt_of_lt_of_le (half_pos hg) hs),
    sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le (half_pos hg) ht))⟩

include h

private lemma weight_ratio (hg : 0 < gap x) (hy : |x - y| ≤ gap x / 4) :
    |scWeight a b c x / scWeight a b c y - 1| ≤ 8 / gap x * |x - y| := by
  let D := closedBall x (gap x / 4)
  have hd (z : ℝ) (hz : z ∈ D) : HasDerivWithinAt (fun t => log (scWeight a b c t))
      (rate a b z) D z :=
    (log_weight_deriv a b c (regular hg hz).1 (regular hg hz).2).hasDerivWithinAt
  have hb (z : ℝ) (hz : z ∈ D) : ‖rate a b z‖ ≤ 4 / gap x := by
    obtain ⟨hs, ht⟩ := interior_ball hg hz
    have hu {u v : ℝ} (h₀ : u ∈ Ioo (0 : ℝ) 1) (hv : gap x / 2 ≤ |v|) :
        |(u - 1) / v| ≤ 2 / gap x := by
      rw [abs_div, abs_of_neg (sub_neg.mpr h₀.2)]
      refine (div_le_div₀ zero_le_one (show -(u - 1) ≤ 1 by linarith [h₀.1])
        (half_pos hg) hv).trans_eq ?_
      ring
    rw [rate, Real.norm_eq_abs]
    exact ((abs_add_le _ _).trans (add_le_add (hu h.first hs) (hu h.swap.first ht))).trans_eq (by ring)
  have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_closedBall x _)
    (show y ∈ D by rwa [mem_closedBall, Real.dist_eq, abs_sub_comm])
    (mem_closedBall_self (by positivity))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hl
  have ht := abs_exp_sub_one_le (hl.trans
    ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq (by field_simp)))
  rw [exp_sub, exp_log (weight_pos ..), exp_log (weight_pos ..)] at ht
  exact (ht.trans (mul_le_mul_of_nonneg_left hl two_pos.le)).trans_eq (by ring)

private lemma local_secant (hg : 0 < gap x) (hne : x ≠ y) (hy : |x - y| ≤ gap x / 4) :
    |scWeight a b c x / (position a b c x - position a b c y) - 1 / (x - y)| ≤ 8 / gap x := by
  have aux (u v : ℝ) (huv : u < v) (hu : x = u ∨ x = v) (hv : v - u ≤ gap x / 4) :
      ∃ z, |x - z| ≤ |v - u| ∧ scWeight a b c z =
        (position a b c v - position a b c u) / (v - u) := by
    have bound (z : ℝ) (hz : z ∈ Ioo u v) : |x - z| ≤ v - u := by
      rw [abs_sub_le_iff]; rcases hu with hu | hu <;> constructor <;> linarith [hz.1, hz.2]
    have hd (z : ℝ) (hz : z ∈ Ioo u v) : HasDerivAt (position a b c) (scWeight a b c z) z := by
      have hm : z ∈ closedBall x (gap x / 4) := by
        rw [mem_closedBall, Real.dist_eq, abs_sub_comm]; exact (bound z hz).trans hv
      exact h.pos_deriv (regular hg hm).1 (regular hg hm).2
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope _ _ huv h.pos_cont.continuousOn hd
    exact ⟨z, (bound z hz).trans (le_abs_self _), he⟩
  have he : ∃ z, |x - z| ≤ |x - y| ∧ scWeight a b c z =
      (position a b c x - position a b c y) / (x - y) := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · obtain ⟨z, hz, he⟩ := aux x y hl (.inl rfl) (by rwa [abs_of_neg (sub_neg.mpr hl), neg_sub] at hy)
      rw [abs_sub_comm]
      refine ⟨z, hz, ?_⟩
      rw [← neg_sub y x, ← neg_sub (position a b c y), neg_div_neg_eq, he]
    exact aux y x hl (.inr rfl) (le_trans (le_abs_self _) hy)
  obtain ⟨z, hz, he⟩ := he
  have hb := (h.weight_ratio hg (hz.trans hy)).trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have hd := sub_ne_zero.mpr hne
  have hw := sub_ne_zero.mpr (h.pos_mono.injective.ne hne)
  rw [show scWeight a b c x / (position a b c x - position a b c y) - 1 / (x - y) =
    (scWeight a b c x / scWeight a b c z - 1) / (x - y) by rw [he]; field_simp,
    abs_div, div_le_iff₀ (abs_pos.mpr hd)]
  exact hb

lemma secant_bound (hg : 0 < gap x) (hne : x ≠ y) :
    |scWeight a b c x / (position a b c x - position a b c y) - 1 / (x - y)| ≤ 16 / gap x := by
  rcases le_total |x - y| (gap x / 4) with hy | hy
  · exact (h.local_secant hg hne hy).trans (by gcongr; norm_num)
  obtain ⟨z, hz, hz'⟩ : ∃ z, |x - z| = gap x / 4 ∧
      |position a b c x - position a b c z| ≤ |position a b c x - position a b c y| := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · rw [abs_of_neg (sub_neg.mpr hl)] at hy
      have h₁ : x < x + gap x / 4 := by linarith
      have h₂ : x + gap x / 4 ≤ y := by linarith
      refine ⟨_, show |x - (x + gap x / 4)| = _ by rw [abs_of_neg (sub_neg.mpr h₁)]; ring, ?_⟩
      rw [abs_of_neg (sub_neg.mpr (h.pos_mono h₁)), abs_of_neg (sub_neg.mpr (h.pos_mono hl))]
      linarith [h.pos_mono.monotone h₂]
    rw [abs_of_pos (sub_pos.mpr hl)] at hy
    have h₁ : x - gap x / 4 < x := by linarith
    have h₂ : y ≤ x - gap x / 4 := by linarith
    refine ⟨_, show |x - (x - gap x / 4)| = _ by rw [abs_of_pos (sub_pos.mpr h₁)]; ring, ?_⟩
    rw [abs_of_pos (sub_pos.mpr (h.pos_mono h₁)), abs_of_pos (sub_pos.mpr (h.pos_mono hl))]
    linarith [h.pos_mono.monotone h₂]
  have hz₀ := sub_ne_zero.mp (abs_pos.mp (hz.symm ▸ (show 0 < gap x / 4 by positivity)))
  have hb := h.local_secant hg hz₀ hz.le
  have hu : |scWeight a b c x / (position a b c x - position a b c z)| ≤ 8 / gap x + 4 / gap x := by
    have he := abs_sub_le (scWeight a b c x / (position a b c x - position a b c z)) (1 / (x - z)) 0
    rw [sub_zero, sub_zero, abs_div 1, abs_one, hz] at he
    exact he.trans (add_le_add hb (le_of_eq (by ring)))
  refine (abs_sub _ _).trans ((add_le_add (le_trans ?_ hu) ?_).trans_eq (show
    8 / gap x + 4 / gap x + 4 / gap x = 16 / gap x by ring))
  · rw [abs_div, abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _)
      (abs_pos.mpr (sub_ne_zero.mpr (h.pos_mono.injective.ne hz₀))) hz'
  · rw [abs_div, abs_one]
    exact (one_div_le_one_div_of_le (by positivity) hy).trans_eq (by ring)

end TriangleTrace.Angles
