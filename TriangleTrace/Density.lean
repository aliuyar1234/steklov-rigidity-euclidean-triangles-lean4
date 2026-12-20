module

public import TriangleTrace.Slots
import Mathlib.Analysis.PSeries

/-! A lower density bound without a Weyl law. The first N pairs of slots
lose bounded mass upon centering. Each slot beyond the spectral cutoff
contributes at most the first omitted inverse eigenvalue. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter ContinuousLinearMap Finset
open scoped RealInnerProductSpace lp Topology

namespace TriangleTrace

def freq (L : ℝ) (σ : ℕ → ℝ) (j : ℕ) := L * σ (j+1)

namespace Triangle.Spectrum

variable {T : Triangle} {σ : ℕ → ℝ} (hs : T.Spectrum σ)
include hs

lemma positive (j : ℕ) : 0 < freq T.L σ j :=
  mul_pos T.pos (hs.2.1.trans_le (hs.2.2.1 (by omega)))

lemma increasing : Monotone (freq T.L σ) := fun _ _ h =>
  mul_le_mul_of_nonneg_left (hs.2.2.1 (Nat.succ_le_succ h)) T.pos.le

private lemma inverse_pos (j : ℕ) : 0 ≤ inverted T.L σ j := (div_pos pi_pos (hs.positive j)).le

private lemma data : ∃ (S : Harmonics →L[ℝ] BoundarySpace) (e : HilbertBasis ℕ ℝ BoundarySpace),
    (∀ n z, S (lp.single 2 n z) = T.X n z) ∧ (∀ᵐ s ∂ds, e 0 s = 1) ∧
    (∀ j, gram S (e (j+1)) = inverted T.L σ j • e (j+1)) ∧ Antitone (inverted T.L σ) := by
  obtain ⟨S, e, ht, hc, he, ha⟩ := hs.harmonic.invert T.pos
  refine ⟨S, e, fun n z => Lp.ext ?_, hc, he, ha⟩
  filter_upwards [ht n z, T.X_ae n z] with s h₁ h₂ using h₁.trans h₂.symm

theorem unbounded : Tendsto (freq T.L σ) atTop atTop := by
  obtain ⟨S, e, hS, hc, he, -⟩ := hs.data
  apply hs.increasing.tendsto_atTop_atTop
  intro b
  by_contra! h
  have hb := (hs.positive 0).trans (h 0)
  have hd (j : ℕ) : π / b ≤ inverted T.L σ j :=
    div_le_div_of_nonneg_left pi_pos.le (hs.positive _) (h j).le
  obtain ⟨n, hn⟩ := exists_nat_gt (b / π)
  have hmin := slot_min hS hc he hs.inverse_pos hd n
  rw [div_le_div_iff₀ hb (by positivity)] at hmin
  linarith [(div_lt_iff₀ pi_pos).mp hn, pi_pos]

private lemma cutoff : ∃ C, ∀ N : ℕ, (∑ n ∈ range N, 1 / ((n : ℝ) + 1)) ≤
    (∑ j ∈ range N, inverted T.L σ j) + 2 * N * inverted T.L σ N + C := by
  obtain ⟨S, e, hS, hc, he, ha⟩ := hs.data
  refine ⟨‖adjoint S T.offset‖ ^ 2, fun N => ?_⟩
  have hrow (j : ℕ) : ∑ n ∈ range N, T.slots (e (j+1)) n ≤ inverted T.L σ j := by
    refine (slots_bound hS _ _).trans_eq ?_
    rw [← real_inner_self_eq_norm_sq, adjoint_inner_left]
    change ⟪e (j+1), gram S (e (j+1))⟫ = _
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one,
      one_pow, mul_one]
  have hcol (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ (∑ j ∈ range N, T.slots (e (j+1)) n) +
      2 * inverted T.L σ N + T.slots T.offset n := by
    have h := slot_cutoff hS hc he hs.inverse_pos ha N n
    rw [← T.slot_mass]
    simp only [slots, sum_add_distrib]
    linarith [h 1 norm_one, h Complex.I Complex.norm_I]
  refine (sum_le_sum (s := range N) (fun n _ => hcol n)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_left_comm,
    ← mul_assoc, sum_comm]
  exact add_le_add (add_le_add_left (sum_le_sum fun j _ => hrow j) _) (slots_bound hS _ _)

theorem divergent : Tendsto (fun N => ∑ j ∈ range N, inverted T.L σ j) atTop atTop := by
  obtain ⟨C, h⟩ := hs.cutoff
  obtain ⟨_, _, _, _, _, ha⟩ := hs.data
  have hh (N : ℕ) : (N : ℝ) * inverted T.L σ N ≤ ∑ j ∈ range N, inverted T.L σ j := by
    simpa using sum_le_sum (s := range N) (fun j hj => ha (mem_range.mp hj).le)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_ge_atTop
    (3*b+C))] with N hN
  linarith [h N, hh N]

private lemma often {d : ℝ} (hd : π < d) :
    ∃ᶠ j in atTop, freq T.L σ j < d * (j + 1 : ℝ) := by
  by_contra hn
  obtain ⟨k, hk⟩ := eventually_atTop.1 (not_frequently.mp hn)
  obtain ⟨C, h⟩ := hs.cutoff
  have hd₀ := pi_pos.trans hd
  let r := π / d
  have hr : r < 1 := (div_lt_one hd₀).2 hd
  have hr₀ : 0 < r := div_pos pi_pos hd₀
  have hl (j : ℕ) (hj : k ≤ j) : inverted T.L σ j ≤ r * (1 / ((j : ℝ) + 1)) := by
    unfold r
    rw [one_div, ← div_eq_mul_inv, ← div_mul_eq_div_div]
    exact div_le_div_of_nonneg_left pi_pos.le (by positivity) (le_of_not_gt (hk j hj))
  let H (N : ℕ) := ∑ j ∈ range N, 1 / ((j : ℝ) + 1)
  let A := ∑ j ∈ range k, inverted T.L σ j
  have ht : Tendsto H atTop atTop := tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hkN, hN⟩ := ((eventually_ge_atTop k).and
    (ht.eventually (eventually_gt_atTop ((A + 2*r+C) / (1-r))))).exists
  have hs₁ : (∑ j ∈ range N, inverted T.L σ j) ≤ A + r * H N := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkN
    unfold H A
    rw [sum_range_add, sum_range_add, mul_add, mul_sum, mul_sum]
    apply add_le_add_right
    exact (sum_le_sum fun i _ => hl _ (Nat.le_add_right k i)).trans
      (le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity))
  have hs₂ : (N : ℝ) * inverted T.L σ N ≤ r := by
    apply (mul_le_mul_of_nonneg_left (hl N hkN) (Nat.cast_nonneg _)).trans
    rw [mul_left_comm, ← mul_div_assoc, mul_one]
    exact mul_le_of_le_one_right hr₀.le ((div_le_one (by positivity)).2 (by linarith))
  have hh := (div_lt_iff₀ (sub_pos.mpr hr)).mp hN
  have hN' : H N ≤ _ := h N
  linarith

theorem blocks {d : ℝ} (hd : π < d) (N : ℕ) :
    ∃ᶠ j in atTop, freq T.L σ (j + N) - freq T.L σ j ≤ d * N := by
  obtain ⟨r, hπ, hrd⟩ := exists_between hd
  by_contra hn
  obtain ⟨k, hk⟩ := eventually_atTop.1 (not_frequently.mp hn)
  have hd₀ := pi_pos.trans hd
  have h (j : ℕ) : d * ((j : ℝ) - (k + N : ℝ)) ≤ freq T.L σ j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hj : j < k+N
      · exact (mul_nonpos_of_nonneg_of_nonpos hd₀.le (sub_nonpos.2
          (by exact_mod_cast hj.le))).trans (hs.positive j).le
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
      rw [add_comm k N, add_assoc, add_comm N] at hi
      subst j
      have hi' := lt_of_not_ge (hk (k+i) (by omega))
      by_cases hN : N = 0
      · simp [hN] at hi'
      have hl := ih (k+i) (by omega)
      push_cast at hl ⊢
      linarith
  obtain ⟨j, hj, hj'⟩ := ((hs.often hπ).and_eventually (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((d * (k + N : ℝ) + r) / (d-r))))).exists
  linarith [(div_lt_iff₀ (sub_pos.mpr hrd)).mp hj', h j]

end Triangle.Spectrum
end TriangleTrace
