module

public import TriangleTrace.Polynomial

/-! The smallest visible side is opposite an angle at most π/3. If no side is
visible we use the constant term instead. This includes equal lengths and zero
coefficients, without a genericity hypothesis. -/

@[expose] public section
noncomputable section
open Real

namespace TriangleTrace

variable {a b c d e g r : ℝ}

private lemma side_lt (h : Angles a b c) (hab : a < b) : side a b c < side b a c := by
  have hsum : π * a + π * b + π * c = π := by linear_combination π * h.sum
  have h₁ := mul_pos pi_pos h.ha
  have h₂ := mul_pos pi_pos h.hc
  have h₃ := mul_lt_mul_of_pos_left hab pi_pos
  have he : sineSum b a c = sineSum a b c := by rw [sineSum, sineSum, add_comm (sin (π * b))]
  rw [side, side, he, div_lt_div_iff_of_pos_right h.sum_pos, ← sub_pos, sin_sub_sin]
  exact mul_pos (mul_pos zero_lt_two (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    (cos_half_pos ⟨by linarith, by linarith⟩)

private lemma side_le (h : Angles a b c) (hab : a ≤ b) : side a b c ≤ side b a c := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  · exact (side_lt h hab).le

private lemma equal_angles (h : Angles a b c) (he : side b a c = side a b c) : a = b := by
  rcases lt_trichotomy a b with hl | eq | hl
  · exact ((side_lt h hl).ne he.symm).elim
  · exact eq
  · exact ((side_lt h.swap hl).ne he).elim

private lemma visible (h : Angles a b c) (hb : C b ≠ 0) (hc : C c ≠ 0) :
    coeff a b c (side a b c) ≠ 0 := by
  have h₁ (he : side b a c = side a b c) : C a * C c = C b * C c := by
    rw [equal_angles h he]
  have h₂ (he : side c a b = side a b c) : C a * C b = C b * C c := by
    rw [equal_angles h.flip (he.trans (side_flip a b c)), mul_comm]
  intro hz
  simp only [coeff, ite_true] at hz
  apply mul_ne_zero hb hc
  split_ifs at hz with hba hca hca
  · rw [h₁ hba, h₂ hca] at hz; linarith
  · rw [h₁ hba] at hz; linarith
  · rw [h₂ hca] at hz; linarith
  · simpa using hz

private lemma below (h : Angles a b c) (hcb : c ≤ b) (ha : C a = 0 ∨ a ≤ c)
    (hr : r < side a b c) : coeff a b c r = 0 := by
  rcases ha with ha | ha
  · simp [coeff, hr.ne', ha]
  · have hb := hr.trans_le (side_le h (ha.trans hcb))
    rw [side_flip a b c] at hr
    have hc := hr.trans_le (side_le h.flip ha)
    rw [side_flip a c b] at hr
    simp [coeff, hr.ne', hb.ne', hc.ne']

private lemma small (h : Angles a b c) (hcb : c ≤ b) (ha : C a = 0 ∨ a ≤ c) : a ≤ 1 / 3 := by
  rcases ha with ha | ha
  · exact odd_small h.first ha
  · linarith [h.sum]

private def Ordered (a b c : ℝ) :=
  (C a = 0 ∧ C b = 0 ∧ b ≤ a) ∨ (C b ≠ 0 ∧ C c ≠ 0 ∧ c ≤ b ∧ (C a = 0 ∨ a ≤ c))

private def CanOrder (a b c : ℝ) :=
  ∃ x y z, Angles x y z ∧ Ordered x y z ∧ [a, b, c].Perm [x, y, z] ∧
    characteristic a b c = characteristic x y z ∧ score a b c = score x y z

private lemma already (h : Angles a b c) (ho : Ordered a b c) : CanOrder a b c :=
  ⟨_, _, _, h, ho, List.Perm.refl _, rfl, rfl⟩

private lemma swap (h : CanOrder b a c) : CanOrder a b c := by
  obtain ⟨x, y, z, hx, ho, hp, hf, hs⟩ := h
  refine ⟨x, y, z, hx, ho, (List.Perm.swap ..).trans hp, Eq.trans ?_ hf,
    (score_swap a b c).trans hs⟩
  funext t
  rw [characteristic, characteristic, side_flip c a b]
  ring

private lemma flip (h : CanOrder a c b) : CanOrder a b c := by
  obtain ⟨x, y, z, hx, ho, hp, hf, hs⟩ := h
  refine ⟨x, y, z, hx, ho, (List.Perm.cons a (List.Perm.swap ..)).trans hp, Eq.trans ?_ hf,
    (score_flip a b c).trans hs⟩
  funext t
  rw [characteristic, characteristic, side_flip a b c]
  ring

private lemma two_odd (h : Angles a b c) (ha : C a = 0) (hb : C b = 0) : CanOrder a b c := by
  rcases le_total b a with hba | hab
  · exact already h (.inl ⟨ha, hb, hba⟩)
  · exact swap (already h.swap (.inl ⟨hb, ha, hab⟩))

private lemma first_side (h : Angles a b c) (hb : C b ≠ 0) (hc : C c ≠ 0)
    (ha : C a = 0 ∨ a ≤ b ∧ a ≤ c) : CanOrder a b c := by
  rcases le_total c b with hcb | hbc
  · exact already h (.inr ⟨hb, hc, hcb, ha.imp_right And.right⟩)
  · exact flip (already h.flip (.inr ⟨hc, hb, hbc, ha.imp_right And.left⟩))

private lemma order (h : Angles a b c) : CanOrder a b c := by
  by_cases ha : C a = 0
  · by_cases hb : C b = 0
    · exact two_odd h ha hb
    by_cases hc : C c = 0
    · exact flip (two_odd h.flip ha hc)
    exact first_side h hb hc (.inl ha)
  by_cases hb : C b = 0
  · by_cases hc : C c = 0
    · exact swap (flip (two_odd h.swap.flip hb hc))
    exact swap (first_side h.swap ha hc (.inl hb))
  by_cases hc : C c = 0
  · exact flip (swap (first_side h.flip.swap ha hb (.inl hc)))
  rcases le_total a b with hab | hba
  · rcases le_total a c with hac | hca
    · exact first_side h hb hc (.inr ⟨hab, hac⟩)
    · exact flip (swap (first_side h.flip.swap ha hb (.inr ⟨hca, hca.trans hab⟩)))
  · rcases le_total b c with hbc | hcb
    · exact swap (first_side h.swap ha hc (.inr ⟨hba, hbc⟩))
    · exact flip (swap (first_side h.flip.swap ha hb (.inr ⟨hcb.trans hba, hcb⟩)))

private lemma unique_order (h : Angles a b c) (h' : Angles d e g)
    (ho : Ordered a b c) (ho' : Ordered d e g)
    (hp : characteristic a b c = characteristic d e g) (hs : score a b c = score d e g) :
    a = d ∧ b = e ∧ c = g := by
  rcases ho with ⟨ha, hb, hba⟩ | ⟨hb, hc, hcb, ha⟩ <;>
    rcases ho' with ⟨hd, he, hed⟩ | ⟨he, hg, hge, hd⟩
  · have eq := third_angle h h' ha hb hd he (constant_eq h h' hp)
    subst g
    obtain ⟨rfl, rfl⟩ := fixed_angle h h' hba hed hs
    exact ⟨rfl, rfl, rfl⟩
  · exfalso
    apply visible h' he hg
    rw [← coeff_eq h h' hp h'.side_mem]
    simp [coeff, ha, hb]
  · exfalso
    apply visible h hb hc
    rw [coeff_eq h h' hp h.side_mem]
    simp [coeff, hd, he]
  · refine fixed_side h h' hcb hge (small h hcb ha) (small h' hge hd) ?_ hs
    rcases lt_trichotomy (side a b c) (side d e g) with hl | eq | hl
    · exact (visible h hb hc ((coeff_eq h h' hp h.side_mem).trans (below h' hge hd hl))).elim
    · exact eq
    · exact (visible h' he hg ((coeff_eq h' h hp.symm h'.side_mem).trans (below h hcb ha hl))).elim

/-- Proposition 3. The two explicit angle functions recover the angle multiset,
including all coincidences of the characteristic polynomial. -/
theorem recovery (h : Angles a b c) (h' : Angles d e g)
    (hp : characteristic a b c = characteristic d e g) (hs : score a b c = score d e g) :
    [a, b, c].Perm [d, e, g] := by
  obtain ⟨x, y, z, hx, ho, hl, hf, ht⟩ := order h
  obtain ⟨u, v, w, hu, ho', hl', hf', ht'⟩ := order h'
  obtain ⟨rfl, rfl, rfl⟩ := unique_order hx hu ho ho' (hf.symm.trans (hp.trans hf'))
    (ht.symm.trans (hs.trans ht'))
  exact hl.trans hl'.symm

end TriangleTrace
