module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Relative trace after omitting a common unit vector (the constants).
The operators need not be trace class separately. We integrate a family of
rank-one forms on the orthogonal complement, as in the half-side formula. -/

@[expose] public section
noncomputable section
open Filter Finset MeasureTheory
open scoped RealInnerProductSpace Topology

namespace TriangleTrace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma tail_inner (e : HilbertBasis ℕ ℝ E) (x y : E) :
    HasSum (fun j : ℕ => ⟪x, e (j + 1)⟫ * ⟪e (j + 1), y⟫)
      (⟪x, y⟫ - ⟪x, e 0⟫ * ⟪e 0, y⟫) := by
  simpa using (hasSum_nat_add_iff' 1).mpr (e.hasSum_inner_mul_inner x y)

private lemma bessel (e : HilbertBasis ℕ ℝ E) (x : E) (N : ℕ) :
    ∑ j ∈ range N, ⟪e (j + 1), x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa only [Function.comp_apply, Real.norm_eq_abs, sq_abs] using
    (e.orthonormal.comp Nat.succ Nat.succ_injective).sum_inner_products_le x (s := range N)

private lemma orthogonal_zero (e : HilbertBasis ℕ ℝ E) (j : ℕ) : ⟪e (j + 1), e 0⟫ = 0 := by
  simp [orthonormal_iff_ite.mp e.orthonormal]

private lemma rank_one_bound (e : HilbertBasis ℕ ℝ E) (x y : E) (N : ℕ) :
    ‖∑ j ∈ range N, ⟪x, e (j + 1)⟫ * ⟪e (j + 1), y⟫‖ ≤ ‖x‖ * ‖y‖ := by
  rw [Real.norm_eq_abs]
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (sum_mul_sq_le_sq_mul_sq (range N) (fun j => ⟪x, e (j + 1)⟫)
    (fun j => ⟪e (j + 1), y⟫)).trans ?_
  simp_rw [real_inner_comm _ x]
  exact mul_le_mul (bessel e x N) (bessel e y N) (sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _)

variable {A B : E →ₗ[ℝ] E} {a b : ℕ → ℝ} [MeasurableSpace ι] {ν : Measure ι}
  {u v : ι → E} {w : ι → ℝ}

lemma trace_along (e : HilbertBasis ℕ ℝ E) (Q : E → ℝ)
    (hw : Integrable w ν) (hs : ∀ᵐ i ∂ν, ‖u i‖ * ‖v i‖ ≤ w i)
    (hd : ∀ x, Integrable (fun i => ⟪u i, x⟫ * ⟪x, v i⟫) ν ∧
      (∫ i, ⟪u i, x⟫ * ⟪x, v i⟫ ∂ν) = Q x) :
    Tendsto (fun N => ∑ j ∈ range N, Q (e (j + 1))) atTop
      (𝓝 (∫ i, ⟪u i, v i⟫ - ⟪u i, e 0⟫ * ⟪e 0, v i⟫ ∂ν)) := by
  let F (j : ℕ) (i : ι) := ⟪u i, e (j + 1)⟫ * ⟪e (j + 1), v i⟫
  have hi (j : ℕ) : Integrable (F j) ν := (hd _).1
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun N i => ∑ j ∈ range N, F j i) w
    (fun N => (integrable_finsetSum _ (fun j _ => hi j)).aestronglyMeasurable) hw
    (fun N => hs.mono fun i h => (rank_one_bound e (u i) (v i) N).trans h)
    (Eventually.of_forall fun i => (tail_inner e (u i) (v i)).tendsto_sum_nat)
  refine ht.congr' (Eventually.of_forall fun N => ?_)
  rw [integral_finsetSum _ (fun j _ => hi j)]
  exact sum_congr rfl fun j _ => (hd _).2

private lemma cutoff (e : HilbertBasis ℕ ℝ E) (hA : A.IsSymmetric)
    (he : ∀ j, A (e (j + 1)) = a j • e (j + 1)) (ha : Antitone a)
    (x : E) (hx : ‖x‖ = 1) (hz : ⟪x, e 0⟫ = 0) (N : ℕ) :
    ⟪x, A x⟫ - a N ≤ ∑ k ∈ range N, (a k - a N) * ⟪x, e (k + 1)⟫ ^ 2 := by
  let t (k : ℕ) := (a k - a N) * ⟪x, e (k + 1)⟫ ^ 2
  have ht : HasSum t (⟪x, A x⟫ - a N) := by
    have h := (tail_inner e x (A x)).sub ((tail_inner e x x).mul_left (a N))
    simp only [hz, zero_mul, sub_zero, real_inner_self_eq_norm_sq, hx, one_pow, mul_one] at h
    convert! h using 1
    funext k
    rw [← hA (e (k + 1)) x, he, real_inner_smul_left, real_inner_comm x (e (k + 1))]
    unfold t
    ring
  rw [← ht.tsum_eq, ← ht.summable.sum_add_tsum_nat_add N]
  apply add_le_of_nonpos_right
  exact tsum_nonpos fun k => mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (ha (Nat.le_add_left N k))) (sq_nonneg _)

/-- The Ky Fan bound on the orthogonal complement of the common first basis vector. -/
private lemma maximal (e f : HilbertBasis ℕ ℝ E) (h₀ : e 0 = f 0) (hA : A.IsSymmetric)
    (he : ∀ j, A (e (j + 1)) = a j • e (j + 1)) (ha : Antitone a) (N : ℕ) :
    ∑ j ∈ range N, ⟪f (j + 1), A (f (j + 1))⟫ ≤ ∑ j ∈ range N, a j := by
  suffices ∑ j ∈ range N, (⟪f (j + 1), A (f (j + 1))⟫ - a N) ≤
      ∑ j ∈ range N, (a j - a N) by simpa only [sum_sub_distrib, sub_le_sub_iff_right] using this
  refine (sum_le_sum (s := range N) fun j _ => cutoff e hA he ha _
    (f.orthonormal.norm_eq_one (j + 1)) (by rw [h₀]; exact orthogonal_zero f j) N).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  rw [← mul_sum]
  apply mul_le_of_le_one_right (sub_nonneg.mpr (ha (mem_range.mp hk).le))
  simpa only [e.orthonormal.norm_eq_one, one_pow] using bessel f (e (k + 1)) N

/-- The two ordered eigenvalue lists start at index zero, acting on basis vectors
`1, 2, ...`. Basis vector `0` is omitted. A basis-independent trace for the
difference gives the same limit for the partial sums of eigenvalue differences. -/
theorem relative_trace {Z : ℝ} (e f : HilbertBasis ℕ ℝ E) (h₀ : e 0 = f 0)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (he : ∀ j, A (e (j + 1)) = a j • e (j + 1)) (ha : Antitone a)
    (hf : ∀ j, B (f (j + 1)) = b j • f (j + 1)) (hb : Antitone b)
    (hd : ∀ g : HilbertBasis ℕ ℝ E, g 0 = e 0 →
      Tendsto (fun N => ∑ j ∈ range N, (⟪g (j + 1), A (g (j + 1))⟫ -
        ⟪g (j + 1), B (g (j + 1))⟫)) atTop (𝓝 Z)) :
    Tendsto (fun N => ∑ j ∈ range N, (a j - b j)) atTop (𝓝 Z) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hd f h₀.symm) (hd e rfl) ?_ ?_
  · intro N
    simp only [sum_sub_distrib, hf, real_inner_smul_right, real_inner_self_eq_norm_sq,
      f.orthonormal.norm_eq_one, one_pow, mul_one, sub_le_sub_iff_right]
    exact maximal e f h₀ hA he ha N
  · intro N
    simp only [sum_sub_distrib, he, real_inner_smul_right, real_inner_self_eq_norm_sq,
      e.orthonormal.norm_eq_one, one_pow, mul_one, sub_le_sub_iff_left]
    exact maximal f e h₀.symm hB hf hb N

end TriangleTrace
