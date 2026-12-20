module

public import TriangleTrace.Resonance

/-! A cluster of orthonormal traces retains its full dimension in the
six limiting amplitudes, including when some vertex coefficients vanish. -/

@[expose] public section
noncomputable section
open Filter Real
open scoped Topology ComplexConjugate RealInnerProductSpace
open Complex (I)

namespace TriangleTrace
open Strip

variable {T : Triangle} {u : Ultrafilter ℕ} {J : Type} [Fintype J]
  {R : J → ℕ → ℝ} {X : ℕ → ℝ} {e : J → ℕ → BoundarySpace} {H : J → Ray → ℂ → ℂ}

lemma amplitude_real (hp : ∀ j n, Packet T (R j n) (T.transform (e j n) (R j n)))
    (hr : ∀ j, Tendsto (R j) (u : Filter ℕ) atTop)
    (hx : ∀ j, Tendsto (fun n => R j n - X n) (u : Filter ℕ) (𝓝 0))
    (ht : ∀ j i, Limit (u : Filter ℕ) (fun n => zoom (T.transform (e j n) (R j n) i) 0 1) (H j i))
    (ho : ∀ n, Orthonormal ℝ (fun j => e j n))
    (hf : ∀ j r, Tendsto (fun n => sample (e j n) r) (u : Filter ℕ) (𝓝 0))
    (c : J → ℝ) (hc : ∀ i, ∑ j, (c j:ℂ) * amplitude T (H j) i = 0) : ∀ j, c j = 0 := by
  obtain ⟨K,ρ,θ,hK,hρ,hθ,hne⟩ := mesh u X
  obtain ⟨B,hB,h⟩ := envelope T
  have hd (j) : Tendsto (fun n => R j n - 2*π*K n) (u : Filter ℕ) (𝓝 ρ) := by
    simpa only [zero_add,sub_add_sub_cancel] using (hx j).add hK
  let v (n) := ∑ j, c j • e j n
  let f (n) (k) := ‖sample (v n) (grid θ k)‖^2
  let b := (∑ j, ‖(c j:ℂ)‖) * max 4 (totalCost T B)
  have hs (n) : HasSum (f n) (∑ j, c j ^ 2) := by
    have hs' := parseval (v n) θ
    simpa only [v, ← real_inner_self_eq_norm_sq (v n),(ho n).inner_sum,conj_trivial,← sq] using hs'
  have hb : ∀ᶠ n in (u : Filter ℕ), ∀ k,
      f n k ≤ (b * tail (max 4 (distanceIndex k (K n))))^2 := by
    filter_upwards [eventually_all.mpr (fun j => (hr j).eventually (eventually_ge_atTop B)),
      eventually_all.mpr (fun j => (hr j).eventually (eventually_ge_atTop 1)),
      eventually_all.mpr (fun j => (hd j).abs.eventually (gt_mem_nhds hρ))] with n hn hn' hn''
    intro k
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold v b
    rw [sample_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [mul_assoc, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (mesh_bound hB (hn' j) hθ (le_of_lt (hn'' j))
      ((ho n).norm_eq_one j) (hp j n) (h _ _ (hn j) (hp j n)) k) (norm_nonneg _)
  have h₀ (k) : Tendsto (fun n => f n k) (u : Filter ℕ) (𝓝 0) := by
    have h₁ := tendsto_finsetSum Finset.univ (fun j _ => (hf j (grid θ k)).const_mul (c j:ℂ))
    simpa [f,v,sample_sum] using h₁.norm.pow 2
  have h₁ (k) : Tendsto (fun n => f n (k+K n)) (u : Filter ℕ) (𝓝 0) := by
    have hg (j) : Tendsto (fun n => grid θ (k+K n) - R j n) (u : Filter ℕ) (𝓝 (grid θ k - ρ)) := by
      refine ((hd j).const_sub _).congr' (Eventually.of_forall fun n => ?_)
      unfold grid; push_cast; ring
    simpa [f,v] using (moving_sample hp hr ht hc hg (sub_ne_zero.mpr (hne k).1)).norm.pow 2
  have h₂ (k) : Tendsto (fun n => f n (k + -K n)) (u : Filter ℕ) (𝓝 0) := by
    have hg (j) : Tendsto (fun n => -grid θ (k + -K n) - R j n) (u : Filter ℕ) (𝓝 (-grid θ k - ρ)) := by
      refine ((hd j).const_sub _).congr' (Eventually.of_forall fun n => ?_)
      unfold grid; push_cast; ring
    simpa [f,v,sample_neg] using (moving_sample hp hr ht hc hg (sub_ne_zero.mpr (hne k).2)).norm.pow 2
  have hz := three_centres hs (fun _ _ => sq_nonneg _) hb h₀ h₁ h₂
  intro j
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz j
    (Finset.mem_univ j))

theorem amplitude_independent {a : J → Ray → ℂ} {d : Ray → ℂ}
    (h : ∀ j i, a j i + d i * conj (a j (back i)) = 0)
    (hr : ∀ c : J → ℝ, (∀ i, ∑ j, (c j:ℂ) * a j i = 0) → ∀ j, c j = 0) :
    LinearIndependent ℂ a := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h₁ (i) : ∑ j, c j * a j i = 0 := by
    simpa [Finset.sum_apply] using congrFun hc i
  have h₂ (i) : ∑ j, conj (c j) * a j i = 0 := by
    have hh := congrArg (starRingEnd ℂ) (h₁ (back i))
    simp only [map_sum,map_mul,map_zero] at hh
    simp_rw [fun j => eq_neg_of_add_eq_zero_left (h j i),mul_neg,mul_left_comm (conj (c _)) (d i)]
    rw [Finset.sum_neg_distrib,← Finset.mul_sum,hh,mul_zero,neg_zero]
  have hre (i) : ∑ j, ((c j).re:ℂ) * a j i = 0 := by
    apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
    rw [Finset.mul_sum,mul_zero]
    have he (x : ℂ) : 2 * (x.re:ℂ) = x + conj x := by apply Complex.ext <;> simp; ring
    simp only [← mul_assoc,he,add_mul,Finset.sum_add_distrib,h₁,h₂,add_zero]
  have him (i) : ∑ j, ((c j).im:ℂ) * a j i = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    rw [Finset.mul_sum,mul_zero]
    have he (x : ℂ) : 2 * I * (x.im:ℂ) = x - conj x := by apply Complex.ext <;> simp; ring
    simp only [← mul_assoc,he,sub_mul,Finset.sum_sub_distrib,h₁,h₂,sub_self]
  exact fun j => Complex.ext (hr _ hre j) (hr _ him j)

end TriangleTrace
