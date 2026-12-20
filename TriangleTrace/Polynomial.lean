module

public import TriangleTrace.Odd

/-! Extract coefficients of the perimeter-one characteristic polynomial. The shift
`t ↦ t ± 1` separates distinct frequencies, so coincident side lengths are collected. -/

@[expose] public section
noncomputable section
open Real Set

namespace TriangleTrace

def wave (r t : ℝ) := cos ((1 - 2 * r) * t)

/-- Equation (3) of Dryden et al., with each side indexed by its opposite angle. -/
def characteristic (a b c t : ℝ) := cos t +
  C b * C c * wave (side a b c) t + C a * C c * wave (side b a c) t +
  C a * C b * wave (side c a b) t - S a * S b * S c

def coeff (a b c r : ℝ) :=
  (if side a b c = r then C b * C c else 0) +
  (if side b a c = r then C a * C c else 0) +
  (if side c a b = r then C a * C b else 0)

variable {a b c d e g r : ℝ}

lemma side_flip (a b c : ℝ) : side a b c = side a c b := by
  rw [side, side, sineSum, sineSum, add_right_comm]

lemma Angles.side_mem (h : Angles a b c) : side a b c ∈ Ioo (0 : ℝ) (1 / 2) := by
  refine ⟨div_pos (sin_angle_pos h.first) h.sum_pos, (div_lt_iff₀ h.sum_pos).mpr ?_⟩
  have hc (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : cos (π * x) < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
      (mul_lt_of_lt_one_right pi_pos hx.2).le (mul_pos pi_pos hx.1)
  have he : sin (π * a) = sin (π * b + π * c) := by
    rw [show π * a = π - (π * b + π * c) by linear_combination π * h.sum, sin_pi_sub]
  rw [sineSum, he, sin_add]
  linarith [mul_lt_of_lt_one_right (sin_angle_pos h.swap.first) (hc c h.flip.swap.first),
    mul_lt_of_lt_one_left (sin_angle_pos h.flip.swap.first) (hc b h.swap.first)]

private lemma shift (x t : ℝ) : wave x (t + 1) + wave x (t - 1) = 2 * wave x 1 * wave x t := by
  unfold wave
  rw [mul_add, mul_sub, cos_add, cos_sub]
  ring

private lemma one_inj {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2))
    (hy : y ∈ Icc (0 : ℝ) (1 / 2)) (h : wave x 1 = wave y 1) : x = y := by
  simp only [wave, mul_one] at h
  have j {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 2)) : 1 - 2 * z ∈ Icc 0 π :=
    ⟨by linarith [hz.2], by linarith [hz.1, two_le_pi]⟩
  linarith [injOn_cos (j hx) (j hy) h]

private lemma separate (s : Finset ℝ) (hr : r ∈ Icc (0 : ℝ) (1 / 2))
    (hs : ∀ x ∈ s, x ∈ Icc (0 : ℝ) (1 / 2)) (hn : r ∉ s) (z : ℝ) (w : ℝ → ℝ)
    (hw : ∀ t, z * wave r t + ∑ x ∈ s, w x * wave x t = 0) : z = 0 := by
  induction s using Finset.induction_on generalizing z w with
  | empty => simpa [wave] using hw 0
  | @insert x s hx ih =>
    obtain ⟨hrx, hrs⟩ := not_or.mp (mt Finset.mem_insert.mpr hn)
    have hm := hs x (Finset.mem_insert_self x s)
    have hne : 2 * (wave r 1 - wave x 1) ≠ 0 :=
      mul_ne_zero two_ne_zero (sub_ne_zero.mpr fun he => hrx (one_inj hr hm he))
    refine (mul_eq_zero.mp ?_).resolve_right hne
    apply ih (fun y hy => hs y (Finset.mem_insert_of_mem hy)) hrs _
      (fun y => w y * (2 * (wave y 1 - wave x 1)))
    intro t
    have he (y u : ℝ) : u * (2 * (wave y 1 - wave x 1)) * wave y t =
        u * wave y (t + 1) + u * wave y (t - 1) - 2 * wave x 1 * (u * wave y t) := by
      rw [← mul_add, shift]
      ring
    simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_insert hx] at hw
    linear_combination hw (t + 1) + hw (t - 1) - 2 * wave x 1 * hw t - w x * shift x t

private def indices (a b c : ℝ) : Finset ℝ :=
  {side a b c, side b a c, side c a b, 1 / 2}

private lemma indices_mem (h : Angles a b c) (hr : r ∈ indices a b c) :
    r ∈ Ioc (0 : ℝ) (1 / 2) := by
  simp only [indices, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Ioo_subset_Ioc_self h.side_mem
  · exact Ioo_subset_Ioc_self h.swap.side_mem
  · exact Ioo_subset_Ioc_self h.flip.swap.side_mem
  · exact right_mem_Ioc.mpr (by norm_num)

private def amplitude (a b c r : ℝ) :=
  coeff a b c r - if (1 / 2 : ℝ) = r then S a * S b * S c else 0

private lemma expand {s : Finset ℝ} (hs : indices a b c ⊆ s) (t : ℝ) :
    ∑ x ∈ s, amplitude a b c x * wave x t = characteristic a b c t - cos t := by
  have h₁ := hs (show side a b c ∈ indices a b c by simp [indices])
  have h₂ := hs (show side b a c ∈ indices a b c by simp [indices])
  have h₃ := hs (show side c a b ∈ indices a b c by simp [indices])
  have h₄ := hs (show (1 / 2 : ℝ) ∈ indices a b c by simp [indices])
  have hw : wave (1 / 2) t = 1 := by norm_num [wave]
  simp only [amplitude, coeff, sub_mul, add_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq, h₁, h₂, h₃, h₄, ite_true, hw, characteristic]
  ring

theorem difference_expansion (h : Angles a b c) (h' : Angles d e g)
    (hne : characteristic a b c ≠ characteristic d e g) :
    ∃ (s : Finset ℝ) (w : ℝ → ℝ), s.Nonempty ∧ (∀ r ∈ s, r ∈ Ioc (0 : ℝ) (1/2) ∧ w r ≠ 0) ∧
      ∀ t, (characteristic a b c - characteristic d e g) t = ∑ r ∈ s, w r * wave r t := by
  let w := fun r => amplitude a b c r - amplitude d e g r
  let s := indices a b c ∪ indices d e g
  let u := s.filter (fun r => w r ≠ 0)
  have he (t : ℝ) : (characteristic a b c - characteristic d e g) t =
      ∑ r ∈ u, w r * wave r t := by
    rw [show u = _ from rfl, Finset.sum_filter]
    have hw (r : ℝ) : (if w r ≠ 0 then w r * wave r t else 0) = w r * wave r t := by
      by_cases hh : w r = 0 <;> simp [hh]
    simp only [hw]
    simp only [w, sub_mul, Finset.sum_sub_distrib, Pi.sub_apply,
      expand (show indices a b c ⊆ s from Finset.subset_union_left),
      expand (show indices d e g ⊆ s from Finset.subset_union_right), sub_sub_sub_cancel_right]
  refine ⟨u, w, ?_, fun x hx => ?_, he⟩
  · by_contra hn
    apply hne
    funext t
    simpa [Finset.not_nonempty_iff_eq_empty.mp hn, sub_eq_zero] using he t
  · obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_union.mp hm).elim (indices_mem h) (indices_mem h'), hn⟩

private lemma amplitude_eq (h : Angles a b c) (h' : Angles d e g)
    (hp : characteristic a b c = characteristic d e g) (hr : r ∈ Icc (0 : ℝ) (1 / 2)) :
    amplitude a b c r = amplitude d e g r := by
  let s := insert r (indices a b c ∪ indices d e g)
  have hrs : r ∈ s := Finset.mem_insert_self _ _
  have hs : ∀ x ∈ s, x ∈ Icc (0 : ℝ) (1 / 2) := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | h₁ | h₂
    · exact hr
    · exact Ioc_subset_Icc_self (indices_mem h h₁)
    · exact Ioc_subset_Icc_self (indices_mem h' h₂)
  have h₁ : indices a b c ⊆ s := Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert ..)
  have h₂ : indices d e g ⊆ s := Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert ..)
  apply sub_eq_zero.mp
  apply separate (s.erase r) hr (fun x hx => hs x (Finset.mem_of_mem_erase hx))
    (Finset.notMem_erase _ _) _ (fun x => amplitude a b c x - amplitude d e g x)
  intro t
  rw [Finset.add_sum_erase _ (fun x => (amplitude a b c x - amplitude d e g x) * wave x t) hrs]
  simp only [sub_mul, Finset.sum_sub_distrib, expand h₁, expand h₂, hp, sub_self]

theorem coeff_eq (h : Angles a b c) (h' : Angles d e g)
    (hp : characteristic a b c = characteristic d e g) (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) :
    coeff a b c r = coeff d e g r := by
  simpa only [amplitude, ite_eq_right hr.2.ne', sub_zero] using
    amplitude_eq h h' hp (Ioo_subset_Icc_self hr)

theorem constant_eq (h : Angles a b c) (h' : Angles d e g)
    (hp : characteristic a b c = characteristic d e g) : S a * S b * S c = S d * S e * S g := by
  have hx : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := right_mem_Icc.mpr (by norm_num)
  simpa [-one_div, amplitude, coeff, h.side_mem.2.ne, h.swap.side_mem.2.ne, h.flip.swap.side_mem.2.ne,
    h'.side_mem.2.ne, h'.swap.side_mem.2.ne, h'.flip.swap.side_mem.2.ne] using
      amplitude_eq h h' hp hx

private lemma top_frequency (h : Angles a b c) (h' : Angles d e g) {k : ℝ}
    (hk : 0 < k) (hp : ∀ t, characteristic a b c t = characteristic d e g (k * t)) : 1 ≤ k := by
  by_contra! hl
  let R (x : ℝ) := (1 - k * (1 - 2 * x)) / 2
  have hw (x t : ℝ) : wave (R x) t = wave x (k * t) := by unfold wave R; congr 1; ring
  have hs (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : R x ∈ Ioc (0 : ℝ) (1 / 2) := by
    unfold R
    constructor <;> nlinarith [hx.1, hx.2]
  let s := indices a b c ∪ {R 0, R (side d e g), R (side e d g), R (side g d e)}
  have hsub : indices a b c ⊆ s := Finset.subset_union_left
  have good : ∀ x ∈ s, x ∈ Ioc (0 : ℝ) (1 / 2) := by
    intro x hx
    simp only [s, indices, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl
    · exact Ioo_subset_Ioc_self h.side_mem
    · exact Ioo_subset_Ioc_self h.swap.side_mem
    · exact Ioo_subset_Ioc_self h.flip.swap.side_mem
    · exact ⟨by norm_num, le_rfl⟩
    · exact hs _ ⟨le_rfl, by norm_num⟩
    · exact hs _ (Ioo_subset_Icc_self h'.side_mem)
    · exact hs _ (Ioo_subset_Icc_self h'.swap.side_mem)
    · exact hs _ (Ioo_subset_Icc_self h'.flip.swap.side_mem)
  let delta (x w r : ℝ) := if x = r then w else 0
  have extract (x w t : ℝ) (hx : x ∈ s) : (∑ r ∈ s, delta x w r * wave r t) = w * wave x t := by
    simp only [delta, ite_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left hx]
  apply one_ne_zero (α := ℝ)
  apply separate (r := 0) s ⟨le_rfl, by norm_num⟩ (fun x hx => Ioc_subset_Icc_self (good x hx))
    (fun hx => (lt_irrefl _) (good _ hx).1) _ (fun x => amplitude a b c x -
      delta (R 0) 1 x - delta (R (side d e g)) (C e * C g) x -
      delta (R (side e d g)) (C d * C g) x - delta (R (side g d e)) (C d * C e) x +
      delta (1 / 2) (S d * S e * S g) x)
  intro t
  simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [expand hsub, hp, extract _ _ _ (by simp [s]), extract _ _ _ (by simp [s]),
    extract _ _ _ (by simp [s]), extract _ _ _ (by simp [s]), extract _ _ _ (by simp [s, indices]),
    hw, hw, hw, hw, characteristic, show wave (1 / 2) t = 1 by norm_num [wave],
    show wave 0 = cos by ext; simp [wave]]
  ring

/-- The unnormalized polynomial from the spectral reconstruction fixes scale
as well as the perimeter-one polynomial. -/
theorem normalize (h : Angles a b c) (h' : Angles d e g) {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hp : ∀ t, characteristic a b c (L * t) = characteristic d e g (M * t)) :
    L = M ∧ characteristic a b c = characteristic d e g := by
  have h₁ := top_frequency h h' (div_pos hM hL) fun t => by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← hp, mul_div_cancel₀ _ hL.ne']
  have h₂ := top_frequency h' h (div_pos hL hM) fun t => by
    rw [div_mul_eq_mul_div, mul_div_assoc, hp, mul_div_cancel₀ _ hM.ne']
  obtain rfl := ((one_le_div hL).mp h₁).antisymm ((one_le_div hM).mp h₂)
  exact ⟨rfl, funext fun t => by simpa only [mul_div_cancel₀ _ hL.ne'] using hp (t / L)⟩

end TriangleTrace
