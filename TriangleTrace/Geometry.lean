module

public import TriangleTrace.Score

/-! Injectivity of the score on the two kinds of families left by the polynomial. -/

@[expose] public section
noncomputable section
open Real Set

namespace TriangleTrace

/-- Length of the side opposite the first angle at perimeter one. -/
def side (a b c : ℝ) := sin (π * a) / sineSum a b c

variable {a b c d e g : ℝ}

theorem fixed_angle (h : Angles a b c) (h' : Angles d e c) (hba : b ≤ a) (hed : e ≤ d)
    (hs : score a b c = score d e c) : a = d ∧ b = e := by
  rcases lt_trichotomy a d with hl | he | hl
  · exact (score_spread h h' hba hl).ne hs |>.elim
  · exact ⟨he, by linarith [h.sum, h'.sum]⟩
  · exact (score_spread h' h hed hl).ne hs.symm |>.elim

private def ratio (a c : ℝ) := sin (π * a / 2 + π * c) / sin (π * a / 2)

private lemma half_angle_mem (ha : a ∈ Ioo (0 : ℝ) 1) :
    π * a / 2 ∈ Ioo (0 : ℝ) (π / 2) :=
  ⟨half_pos (mul_pos pi_pos ha.1),
   div_lt_div_of_pos_right (mul_lt_of_lt_one_right pi_pos ha.2) zero_lt_two⟩

private lemma sin_half_pos (ha : a ∈ Ioo (0 : ℝ) 1) : 0 < sin (π * a / 2) :=
  sin_pos_of_pos_of_lt_pi (half_angle_mem ha).1 (by linarith [(half_angle_mem ha).2, pi_pos])

private lemma side_ratio (h : Angles a b c) : 1 / side a b c - 1 = ratio a c := by
  let x := π * a / 2
  have hx : x ∈ Ioo (0 : ℝ) (π / 2) := half_angle_mem h.first
  have hs : 0 < sin x := sin_half_pos h.first
  have hc : 0 < cos x := cos_half_pos ⟨hx.1.le, hx.2⟩
  have ha : sin (π * a) = 2 * sin x * cos x := by
    rw [← sin_two_mul, show 2 * x = π * a by unfold x; ring]
  have hb : sin (π * b) + sin (π * c) = 2 * sin (x + π * c) * cos x := by
    have he : π * b = π - (x + π * c + x) := by
      unfold x
      linear_combination π * h.sum
    rw [he, sin_pi_sub, sin_add (x + π * c),
      show sin (π * c) = sin (x + π * c - x) by rw [add_sub_cancel_left], sin_sub]
    ring
  rw [side, one_div, inv_div, sineSum, add_assoc, ha, hb]
  change _ = sin (x + π * c) / sin x
  field_simp
  ring

private lemma ratio_strict {a d c : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hda : d < a) : ratio a c < ratio d c := by
  have hs : 0 < sin (π * a / 2 - π * d / 2) := by
    apply sin_pos_of_pos_of_lt_pi
    · linarith [mul_lt_mul_of_pos_left hda pi_pos]
    · linarith [(half_angle_mem ha).2, (half_angle_mem hd).1, pi_pos]
  rw [ratio, ratio, div_lt_div_iff₀ (sin_half_pos ha) (sin_half_pos hd)]
  have hp := mul_pos (sin_angle_pos hc) hs
  rw [sin_add, sin_add]
  rw [sin_sub] at hp
  linear_combination hp

private lemma small_angle_lt (h : Angles a b c) (h' : Angles d e g) (hge : g ≤ e)
    (hr : side a b c = side d e g) (hda : d < a) : g < c := by
  by_contra! hcg
  have hh := ratio_strict h.first h'.first h.flip.swap.first hda
  have hw : ratio d c ≤ ratio d g := by
    exact div_le_div_of_nonneg_right (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [(half_angle_mem h'.first).1, mul_pos pi_pos h.hc, pi_pos])
      (by nlinarith [mul_nonneg pi_pos.le (show 0 ≤ 1 - d - 2 * g by linarith [h'.sum])])
      (add_le_add_right (mul_le_mul_of_nonneg_left hcg pi_pos.le) _)) (sin_half_pos h'.first).le
  have he := hh.trans_le hw
  rw [← side_ratio h, ← side_ratio h', hr] at he
  exact (lt_irrefl _ he)

private lemma fixed_side_lt (h : Angles a b c) (h' : Angles d e g)
    (hcb : c ≤ b) (hge : g ≤ e) (ha : a ≤ 1 / 3) (hr : side a b c = side d e g)
    (hda : d < a) : score a b c < score d e g := by
  have hgc := small_angle_lt h h' hge hr hda
  have hab : a ≤ b := by linarith [h.sum]
  let m := b + (a - d)
  have hbm : b < m := lt_add_of_pos_right _ (sub_pos.mpr hda)
  have hm : Angles m d c := ⟨h.hb.trans hbm, h'.ha, h.hc, by unfold m; linarith [h.sum]⟩
  rw [score_swap a b c, score_swap d e g]
  apply (score_spread h.swap hm hab hbm).trans
  rw [score_flip m d c, score_flip e d g]
  exact score_spread hm.flip h'.swap.flip (hcb.trans hbm.le) (by linarith [hm.sum, h'.sum])

/-- For a common side opposite an angle at most π/3 in each triangle, the score
recovers both remaining angles, with the larger one listed first. -/
theorem fixed_side (h : Angles a b c) (h' : Angles d e g)
    (hcb : c ≤ b) (hge : g ≤ e) (ha : a ≤ 1 / 3) (hd : d ≤ 1 / 3)
    (hr : side a b c = side d e g) (hs : score a b c = score d e g) :
    a = d ∧ b = e ∧ c = g := by
  rcases lt_trichotomy a d with hl | he | hl
  · exact (fixed_side_lt h' h hge hcb hd hr.symm hl).ne hs.symm |>.elim
  · subst d
    rw [score_swap a b c, score_flip b a c, score_swap a e g, score_flip e a g] at hs
    exact ⟨rfl, fixed_angle h.swap.flip h'.swap.flip hcb hge hs⟩
  · exact (fixed_side_lt h h' hcb hge ha hr hl).ne hs |>.elim

end TriangleTrace
