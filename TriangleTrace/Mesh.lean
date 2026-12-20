module

public import TriangleTrace.OffPeak
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! Choose either the integral or the half-integral grid, so no sample
converges to resonance. A dominated convergence argument handles the two
moving centres of the bounds as well as the fixed centre. -/

@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology

namespace TriangleTrace

lemma mesh (u : Ultrafilter ℕ) (X : ℕ → ℝ) :
    ∃ (K : ℕ → ℤ) (ρ θ : ℝ), Tendsto (fun n => X n - 2*π*K n) (u : Filter ℕ) (𝓝 ρ) ∧
      |ρ| < 3*π ∧ |θ| ≤ π ∧ ∀ k, grid θ k ≠ ρ ∧ -grid θ k ≠ ρ := by
  let K (n) := ⌊X n / (2*π)⌋
  have hp : 0 < 2*π := by positivity
  obtain ⟨ρ,hρ,ht⟩ := ultra_limit (u := u) (f := fun n => X n - 2*π*K n)
    (isCompact_Icc (a := 0) (b := 2*π)) (Eventually.of_forall fun n => by
      have hl : (K n : ℝ) ≤ X n / (2*π) := Int.floor_le _
      have hr : X n / (2*π) < K n + 1 := Int.lt_floor_add_one _
      constructor <;> linarith [(le_div_iff₀ hp).mp hl,(div_lt_iff₀ hp).mp hr])
  have h₀ : |ρ| < 3*π := by rw [abs_of_nonneg hρ.1]; linarith [hρ.2]
  by_cases he : ρ = π
  · refine ⟨K,ρ,0,ht,h₀,by simp [pi_pos.le],fun k => ?_⟩
    unfold grid
    constructor <;> intro h
    · have hh : 2*(k:ℝ) = 1 := by apply mul_left_cancel₀ pi_pos.ne'; linarith
      have hh' : 2*k = 1 := by exact_mod_cast hh
      omega
    have hh : 2*(k:ℝ) = -1 := by apply mul_left_cancel₀ pi_pos.ne'; linarith
    have hh' : 2*k = -1 := by exact_mod_cast hh
    omega
  refine ⟨K,ρ,π,ht,h₀,by simp,fun k => ?_⟩
  unfold grid
  have h (m : ℤ) (hm : 2*π*m + π = ρ) : False := by
    rcases lt_trichotomy m 0 with h|h|h
    · linarith [mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ -1 by exact_mod_cast (show m ≤ -1 by omega)) hp.le,hρ.1]
    · subst m; simp at hm; exact he hm.symm
    linarith [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ m by exact_mod_cast h) hp.le,hρ.2]
  exact ⟨h k,fun hn => h (-k-1) (by push_cast; linarith)⟩

def distanceIndex (k K : ℤ) := min |(k:ℝ)| (min |((k-K:ℤ):ℝ)| |((k+K:ℤ):ℝ)|)

private lemma mesh_gap {θ R d : ℝ} {k K : ℤ} (ht : |θ| ≤ π) (hR : |R - 2*π*K| ≤ 3*π)
    (hd : 4 ≤ d) (hk : d ≤ distanceIndex k K) : d ≤ |grid θ k| ∧ d ≤ abs (|grid θ k|-R) := by
  obtain ⟨h₁,h₂,h₃⟩ := (le_min_iff.mp hk).imp_right le_min_iff.mp
  have h (v a : ℝ) (hv : d ≤ |v|) (ha : |a| ≤ 4*π) : d ≤ |2*π*v+a| := by
    have he := abs_sub_abs_le_abs_sub (2*π*v) (-a)
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π),abs_neg,sub_neg_eq_add] at he
    nlinarith [two_le_pi]
  refine ⟨h _ _ h₁ (by linarith [pi_pos]),?_⟩
  rcases le_total 0 (grid θ k) with hb|hb
  · rw [abs_of_nonneg hb,show grid θ k - R = 2*π*((k-K:ℤ):ℝ)+(θ + -(R-2*π*K)) by
      unfold grid; push_cast; ring]
    exact h _ _ h₂ ((abs_add_le _ _).trans (by rw [abs_neg]; linarith))
  rw [abs_of_nonpos hb,← abs_neg,show -(-grid θ k - R) = 2*π*((k+K:ℤ):ℝ)+(θ + (R-2*π*K)) by
    unfold grid; push_cast; ring]
  exact h _ _ h₃ ((abs_add_le _ _).trans (by linarith))

lemma mesh_bound {T : Triangle} {B R θ : ℝ} {K : ℤ} (hB : 0 < B) (hR : 1 ≤ R) (ht : |θ| ≤ π)
    (hK : |R - 2*π*K| ≤ 3*π) {e : BoundarySpace} (he : ‖e‖ = 1)
    (hp : Packet T R (T.transform e R)) (h : Envelope B (T.transform e R)) (k) :
    ‖sample e (grid θ k)‖ ≤ max 4 (totalCost T B) * tail (max 4 (distanceIndex k K)) := by
  rcases le_total (distanceIndex k K) 4 with hd|hd
  · rw [max_eq_left hd]
    exact (sample_le _ _).trans (he.trans_le ((tail_lower (by norm_num : (1:ℝ) ≤ 4)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (tail_pos _).le)))
  rw [max_eq_right hd]
  obtain ⟨hr,hg⟩ := mesh_gap ht hK hd (le_refl (distanceIndex k K))
  exact (sample_bound hB hR (by linarith) hr hg hp h).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (tail_pos _).le)

private def cap (b : ℝ) (k : ℤ) := (b * tail (max 4 |(k:ℝ)|))^2

private lemma cap_sum (b) : Summable (cap b) := by
  apply ((Real.summable_abs_int_rpow (by norm_num : (1:ℝ) < 3/2)).mul_left (b^2)).congr_cofinite
  filter_upwards [(finite_Icc (-4:ℤ) 4).eventually_cofinite_notMem] with k hk
  have h : 4 ≤ |(k:ℝ)| := by
    have h' : 4 ≤ |k| := by simp at hk; rw [le_abs]; omega
    exact_mod_cast h'
  rw [cap,max_eq_right h,tail,mul_pow,Real.rpow_def_of_pos (by linarith : 0 < |(k:ℝ)|),
    sq (exp _),← exp_add]
  congr 2; ring

private def cut (f : ℕ → ℤ → ℝ) (b : ℝ) (K : ℕ → ℤ) (n : ℕ) (k : ℤ) :=
  min (f n k) (cap b (k-K n))

private lemma cut_limit {l : Filter ℕ} {f : ℕ → ℤ → ℝ} {K : ℕ → ℤ} (b)
    (hf : ∀ n k, 0 ≤ f n k) (h : ∀ k, Tendsto (fun n => f n (k+K n)) l (𝓝 0)) :
    Tendsto (fun n => ∑' k, cut f b K n k) l (𝓝 0) := by
  have hh : Tendsto (fun n => ∑' k, min (f n (k+K n)) (cap b k)) l (𝓝 (∑' _k : ℤ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (cap_sum b)
    · intro k
      simpa [min_eq_left (show 0 ≤ cap b k from sq_nonneg _)] using
        (h k).min (tendsto_const_nhds (x := cap b k))
    exact Eventually.of_forall fun n k => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hf _ _) (show 0 ≤ cap b k from sq_nonneg _))]
      exact min_le_right _ _
  rw [tsum_zero] at hh
  exact hh.congr' (Eventually.of_forall fun n => by
    simpa [cut] using (Equiv.addRight (K n)).tsum_eq (cut f b K n))

theorem three_centres {l : Filter ℕ} [l.NeBot] {f : ℕ → ℤ → ℝ} {K : ℕ → ℤ} {b a : ℝ}
    (hs : ∀ n, HasSum (f n) a) (hf : ∀ n k, 0 ≤ f n k)
    (hb : ∀ᶠ n in l, ∀ k, f n k ≤ (b * tail (max 4 (distanceIndex k (K n))))^2)
    (h₀ : ∀ k, Tendsto (fun n => f n k) l (𝓝 0))
    (h₁ : ∀ k, Tendsto (fun n => f n (k+K n)) l (𝓝 0))
    (h₂ : ∀ k, Tendsto (fun n => f n (k + -K n)) l (𝓝 0)) : a = 0 := by
  have hi (L : ℕ → ℤ) (n) : Summable (cut f b L n) :=
    (hs n).summable.of_nonneg_of_le (fun k => le_min (hf n k) (sq_nonneg _)) (fun _ => min_le_left _ _)
  have h := ((cut_limit (K := 0) b hf (by simpa using h₀)).add (cut_limit b hf h₁)).add
    (cut_limit (K := -K) b hf h₂)
  rw [add_zero,add_zero] at h
  refine le_antisymm (ge_of_tendsto h ?_) ((hs 0).nonneg (hf 0))
  filter_upwards [hb] with n hn
  rw [← (hs n).tsum_eq, ← (hi _ n).tsum_add (hi _ n), ← ((hi _ n).add (hi _ n)).tsum_add (hi _ n)]
  apply (hs n).summable.tsum_le_tsum _ (((hi _ n).add (hi _ n)).add (hi _ n))
  intro k
  have ht := hn k
  simp only [cut,Pi.zero_apply,sub_zero,Pi.neg_apply,sub_neg_eq_add]
  have hpos (j) : 0 ≤ min (f n k) (cap b j) := le_min (hf _ _) (sq_nonneg _)
  rcases min_choice |(k:ℝ)| (min |((k-K n:ℤ):ℝ)| |((k+K n:ℤ):ℝ)|) with hx|hx
  · rw [distanceIndex,hx] at ht
    rw [min_eq_left (show f n k ≤ cap b k from ht)]
    linarith [hpos (k-K n),hpos (k+K n)]
  rw [distanceIndex,hx] at ht
  rcases min_choice |((k-K n:ℤ):ℝ)| |((k+K n:ℤ):ℝ)| with hy|hy <;> rw [hy] at ht
  · rw [min_eq_left (show f n k ≤ cap b (k-K n) from ht)]
    linarith [hpos k,hpos (k+K n)]
  rw [min_eq_left (show f n k ≤ cap b (k+K n) from ht)]
  linarith [hpos k,hpos (k-K n)]

end TriangleTrace
