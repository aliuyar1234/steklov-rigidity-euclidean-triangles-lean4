module

public import TriangleTrace.Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! The constant coefficient for triangles with at least two odd angles. -/

@[expose] public section
noncomputable section
open Real Set

namespace TriangleTrace

def C (x : ℝ) := cos (π / (2 * x))
def S (x : ℝ) := sin (π / (2 * x))

variable {a b c d e g : ℝ}

private lemma odd_values (ha : a ∈ Ioo (0 : ℝ) 1) (h : C a = 0) :
    a = 1 / 3 ∨ a = 1 / 5 ∨ a = 1 / 7 ∨ a ≤ 1 / 9 := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h
  have hp := ha.1
  have he : (2 * (k : ℝ) + 1) * a = 1 := by
    field_simp at hk
    linarith
  have hk₀ : 0 < k := by
    by_contra! hn
    have : (k : ℝ) ≤ 0 := by exact_mod_cast hn
    nlinarith [ha.2]
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k := by omega
  rcases this with rfl | rfl | rfl | h4
  · left; norm_num at he; linarith
  · right; left; norm_num at he; linarith
  · right; right; left; norm_num at he; linarith
  · have : (4 : ℝ) ≤ k := by exact_mod_cast h4
    right; right; right; nlinarith

lemma odd_small (ha : a ∈ Ioo (0 : ℝ) 1) (h : C a = 0) : a ≤ 1 / 3 := by
  rcases odd_values ha h with h | h | h | h <;> linarith

private lemma third_values (h : Angles a b c) (ha : C a = 0) (hb : C b = 0) :
    c = 1 / 3 ∨ c = 7 / 15 ∨ (1 / 2 < c ∧ c ≠ 7 / 13) := by
  have hs := h.sum
  rcases odd_values h.first ha with x | x | x | x <;>
    rcases odd_values h.swap.first hb with y | y | y | y <;>
      first | (left; linarith) | (right; left; linarith) |
        (right; right; exact ⟨by linarith, by intro he; linarith⟩)

private lemma odd_sq (ha : C a = 0) : S a ^ 2 = 1 := by
  simpa [C, S, show cos (π / (2 * a)) = 0 from ha] using sin_sq_add_cos_sq (π / (2 * a))

private lemma phase_mem (hc : c ∈ Ioo (0 : ℝ) 1) (hc' : 1 / 3 ≤ c) :
    π / (2 * c) - π ∈ Icc (-(π / 2)) (π / 2) := by
  have hp := hc.1
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    nlinarith [mul_lt_of_lt_one_right pi_pos hc.2]
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr hc')]

private lemma reflected (hc : c ∈ Ioo (0 : ℝ) 1) (hg : g ∈ Ioo (0 : ℝ) 1)
    (hc' : 1 / 3 ≤ c) (hg' : 1 / 3 ≤ g) (he : S c ^ 2 = S g ^ 2) :
    c = g ∨ c + g = 4 * c * g := by
  have h₁ := phase_mem hc hc'
  have h₂ := phase_mem hg hg'
  have pc := hc.1
  have pg := hg.1
  unfold S at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · have hh := injOn_sin h₁ h₂ (by rw [sin_sub_pi, sin_sub_pi, he])
    left
    rw [sub_left_inj] at hh
    field_simp at hh
    linarith
  · have hh := injOn_sin h₁ (show -(π / (2 * g) - π) ∈ Icc (-(π / 2)) (π / 2) from
      ⟨by linarith [h₂.2], by linarith [h₂.1]⟩) (by rw [sin_neg, sin_sub_pi, sin_sub_pi, he])
    right
    field_simp at hh
    linarith

/-- Counterpart of the needed direction of Dryden et al., Theorem 3.2(d). The
equilateral case can be included without a separate spectral test. -/
theorem third_angle (h : Angles a b c) (h' : Angles d e g)
    (ha : C a = 0) (hb : C b = 0) (hd : C d = 0) (he : C e = 0)
    (hs : S a * S b * S c = S d * S e * S g) : c = g := by
  have hh := congrArg (· ^ 2) hs
  simp only [mul_pow, odd_sq ha, odd_sq hb, odd_sq hd, odd_sq he, one_mul] at hh
  have hc := h.flip.swap.first
  have hg := h'.flip.swap.first
  have hc' : 1 / 3 ≤ c := by linarith [h.sum, odd_small h.first ha, odd_small h.swap.first hb]
  have hg' : 1 / 3 ≤ g := by linarith [h'.sum, odd_small h'.first hd, odd_small h'.swap.first he]
  rcases reflected hc hg hc' hg' hh with eq | hr
  · exact eq
  rcases third_values h ha hb with rfl | rfl | ⟨lc, nc⟩
  · linarith [hg.2]
  · rcases third_values h' hd he with hg | hg | ⟨_, ng⟩
    · linarith
    · exact hg.symm
    · exact (ng (by linarith)).elim
  · rcases third_values h' hd he with rfl | rfl | ⟨lg, _⟩
    · linarith [hc.2]
    · exact (nc (by linarith)).elim
    · nlinarith [mul_pos (sub_pos.mpr lc) (sub_pos.mpr lg)]

end TriangleTrace
