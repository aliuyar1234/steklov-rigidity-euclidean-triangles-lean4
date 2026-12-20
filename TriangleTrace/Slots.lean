module

public import TriangleTrace.Bridge

/-! Two real slots per frequency. The squared norms before centering sum to
the harmonic series. A single boundary vector accounts for all lost means. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter ContinuousLinearMap Finset
open Complex (I)
open scoped RealInnerProductSpace lp

namespace TriangleTrace.Triangle

variable (T : Triangle)

lemma angular_mem : MemLp T.angles.turn 2 ds := by
  have := ds_probability
  exact T.turn_mem.mono_exponent (by simp)

def offset : BoundarySpace := (-(2 * π)⁻¹) • T.angular_mem.toLp _

private lemma offset_inner (n : ℕ) (z : ℂ) :
    ⟪T.X n z, T.offset⟫ = ∫ s, ⟪z, mode T.angles.circlePoint n s⟫ ∂ds := by
  have := ds_probability
  let c := ∫ s, T.wave n z s ∂ds
  have hm : (∫ s, T.angles.turn s * T.wave n z s - T.angles.turn s * c ∂ds) = -(2 * π) * c := by
    rw [integral_sub ((T.wave_turn_mem n z).integrable (by norm_num)) (T.angles.turn_int.mul_const _),
      T.mean_turn_wave, integral_mul_const, T.angles.mass, zero_sub, neg_mul]
  have he : ⟪T.X n z, T.angular_mem.toLp _⟫ = (√((n : ℝ) + 1))⁻¹ * (-(2 * π) * c) := by
    rw [L2.inner_def, ← hm, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(T.X_mem n z).coeFn_toLp, T.angular_mem.coeFn_toLp] with s hs ht
    rw [Real.inner_apply, X, hs, ht]; unfold c; ring
  rw [offset, real_inner_smul_right, he]
  simp only [mode, real_inner_smul_right, integral_const_mul]
  change _ = _ * c
  have := pi_pos
  field_simp

private lemma variance (n : ℕ) (z : ℂ) :
    ‖T.X n z‖ ^ 2 + ⟪T.X n z, T.offset⟫ ^ 2 =
      ∫ s, (T.X n z s * T.X n z s + 2 * ⟪T.X n z, T.offset⟫ * T.X n z s +
        ⟪T.X n z, T.offset⟫ ^ 2) ∂ds := by
  have := ds_probability
  let x := T.X n z
  have hi : Integrable (fun s => x s * x s) ds := (Lp.memLp x).integrable_mul (Lp.memLp x)
  have hi' := ((Lp.memLp x).integrable (by norm_num)).const_mul (2 * ⟪x, T.offset⟫)
  have hi₂ : Integrable (fun s => x s * x s + 2 * ⟪x, T.offset⟫ * x s) ds := hi.add hi'
  rw [integral_add hi₂ (integrable_const _), integral_add hi hi', integral_const_mul,
    integral_const, probReal_univ, one_smul, T.X_zero, mul_zero, add_zero, ← real_inner_self_eq_norm_sq,
    L2.inner_def]
  simp only [Real.inner_apply, x]

def slots (x : BoundarySpace) (n : ℕ) := ⟪T.X n 1, x⟫ ^ 2 + ⟪T.X n I, x⟫ ^ 2

private lemma axes (z : ℂ) : ⟪(1 : ℂ), z⟫ ^ 2 + ⟪I, z⟫ ^ 2 = ‖z‖ ^ 2 := by
  simp only [Complex.inner, map_one, mul_one, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  ring

theorem slot_mass (n : ℕ) : ‖T.X n 1‖ ^ 2 + ‖T.X n I‖ ^ 2 + T.slots T.offset n =
    1 / ((n : ℝ) + 1) := by
  have := ds_probability
  let f (x : BoundarySpace) (s : ℝ) := x s * x s + 2 * ⟪x, T.offset⟫ * x s + ⟪x, T.offset⟫ ^ 2
  have hi (x : BoundarySpace) : Integrable (f x) ds :=
    (((Lp.memLp x).integrable_mul (Lp.memLp x)).add
      (((Lp.memLp x).integrable (by norm_num)).const_mul _)).add (integrable_const _)
  rw [slots, add_add_add_comm, T.variance, T.variance, ← integral_add (hi _) (hi _)]
  have he (z : ℂ) : ∀ᵐ s ∂ds, f (T.X n z) s = ⟪z, mode T.angles.circlePoint n s⟫ ^ 2 := by
    filter_upwards [T.X_ae n z] with s hs
    unfold f
    rw [hs, T.offset_inner]; ring
  have h : ∀ᵐ s ∂ds, f (T.X n 1) s + f (T.X n I) s = 1 / ((n : ℝ) + 1) := by
    filter_upwards [he 1, he I] with s h₁ h₂
    rw [h₁, h₂, axes, mode, norm_smul, norm_pow, T.angles.circle_norm, one_pow, mul_one,
      norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, sq_sqrt (by positivity), one_div]
  rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]

variable {T} {S : Harmonics →L[ℝ] BoundarySpace} {e : HilbertBasis ℕ ℝ BoundarySpace}
  {μ : ℕ → ℝ}

lemma slots_bound (hS : ∀ n z, S (lp.single 2 n z) = T.X n z) (x : BoundarySpace) (N : ℕ) :
    ∑ n ∈ range N, T.slots x n ≤ ‖adjoint S x‖ ^ 2 := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (adjoint S x) (adjoint S x)
  simp only [real_inner_self_eq_norm_sq] at h
  simp only [slots, ← hS, ← adjoint_inner_right, lp.inner_single_left, axes]
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)

private lemma sums (hS : ∀ n z, S (lp.single 2 n z) = T.X n z)
    (hc : ∀ᵐ s ∂ds, e 0 s = 1) (he : ∀ j, gram S (e (j + 1)) = μ j • e (j + 1))
    (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    let v (j : ℕ) := ⟪T.Y n z, e (j + 1)⟫ * ⟪e (j + 1), T.X n z⟫
    HasSum v 1 ∧ (∀ j, 0 ≤ μ j → 0 ≤ v j) ∧
      (∀ j, ⟪T.X n z, e (j + 1)⟫ ^ 2 = μ j * v j) ∧
      HasSum (fun j => ⟪T.X n z, e (j + 1)⟫ ^ 2) (‖T.X n z‖ ^ 2) := by
  have hy : gram S (T.Y n z) = T.X n z := by
    change S (adjoint S _) = _
    rw [adjoint_Y hS, hS]
  have hl (j : ℕ) : ⟪e (j+1), T.X n z⟫ = μ j * ⟪T.Y n z, e (j+1)⟫ := by
    rw [← hy, ← gram_symmetric S (e (j+1)), he, real_inner_smul_left, real_inner_comm]
  refine ⟨?_, fun j hj => ?_, fun j => ?_, ?_⟩
  · have h := (hasSum_nat_add_iff' 1).mpr (e.hasSum_inner_mul_inner (T.Y n z) (T.X n z))
    simpa only [sum_range_one, inner_one hc, T.Y_zero, zero_mul, sub_zero, T.dual,
      real_inner_self_eq_norm_sq, lp.norm_single (by norm_num : (0 : ENNReal) < 2), hz, one_pow]
      using h
  · dsimp only; rw [hl, mul_left_comm, ← sq]; positivity
  · dsimp only; rw [real_inner_comm (e (j+1)), hl]; ring
  · have h := (hasSum_nat_add_iff' 1).mpr (e.hasSum_inner_mul_inner (T.X n z) (T.X n z))
    simpa only [sum_range_one, inner_one hc, T.X_zero, zero_mul, sub_zero,
      real_inner_self_eq_norm_sq, real_inner_comm (T.X n z) (e (_ + 1)), ← sq] using h

lemma slot_cutoff (hS : ∀ n z, S (lp.single 2 n z) = T.X n z)
    (hc : ∀ᵐ s ∂ds, e 0 s = 1) (he : ∀ j, gram S (e (j + 1)) = μ j • e (j + 1))
    (hp : ∀ j, 0 ≤ μ j) (hm : Antitone μ) (N n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖T.X n z‖ ^ 2 ≤ (∑ j ∈ range N, ⟪T.X n z, e (j + 1)⟫ ^ 2) + μ N := by
  obtain ⟨hv, hv₀, heq, hx⟩ := sums hS hc he n z hz
  have h := hx.sub (hv.mul_left (μ N))
  rw [mul_one] at h
  rw [← sub_le_iff_le_add, ← h.tsum_eq, ← h.summable.sum_add_tsum_nat_add N]
  apply add_le_of_le_of_nonpos
  · exact sum_le_sum fun j _ => sub_le_self _ (mul_nonneg (hp N) (hv₀ j (hp j)))
  apply tsum_nonpos
  intro j
  rw [heq]
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (hm (Nat.le_add_left N j)) (hv₀ _ (hp _)))

lemma slot_min (hS : ∀ n z, S (lp.single 2 n z) = T.X n z)
    (hc : ∀ᵐ s ∂ds, e 0 s = 1) (he : ∀ j, gram S (e (j + 1)) = μ j • e (j + 1))
    (hp : ∀ j, 0 ≤ μ j) {d : ℝ} (hd : ∀ j, d ≤ μ j) (n : ℕ) : d ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨hv, hv₀, heq, hx⟩ := sums hS hc he n 1 norm_one
  have h := hasSum_le (fun j => by
    rw [heq]; exact mul_le_mul_of_nonneg_right (hd j) (hv₀ j (hp j))) (hv.mul_left d) hx
  rw [mul_one] at h
  rw [← T.slot_mass n, slots]
  exact (h.trans (le_add_of_nonneg_right (sq_nonneg _))).trans (le_add_of_nonneg_right (by positivity))

end TriangleTrace.Triangle
