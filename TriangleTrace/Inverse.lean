module

public import TriangleTrace.Spacing
public import TriangleTrace.Density

/-! The high-frequency implication needed for triangles. A necessary
cluster condition for each triangle suffices. No enumeration of the
zeros of either characteristic polynomial is needed. -/

@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology ContDiff

namespace TriangleTrace.WaveSum

variable {T U : Triangle} {σ : ℕ → ℝ} {P : ℝ → ℝ}

private theorem short_block (hs : T.Spectrum σ) (hc : Clusters (freq T.L σ) P)
    (N : ℕ) {d : ℝ} (hd : π < d) :
    ∃ (u : Ultrafilter ℕ) (t : ℕ → ℝ) (f : ℝ → ℝ), ContDiff ℝ ∞ f ∧
      (∀ x, Tendsto (fun n => P (t n + x)) (u : Filter ℕ) (𝓝 (f x))) ∧
      Zeros f 0 N (d * N) := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let R := freq T.L σ
  choose j hj hb using frequently_atTop.1 (hs.blocks hd N)
  let t n := R (j n)
  obtain ⟨f, hf, ht, hz⟩ := hc u t
  have hx (i : ℕ) (hi : i ≤ N) : ∃ x ∈ Icc 0 (d*N),
      Tendsto (fun n => R (j n+i) - t n) (u : Filter ℕ) (𝓝 x) := by
    apply ultra_limit isCompact_Icc
    exact Eventually.of_forall fun n => ⟨sub_nonneg.mpr (hs.increasing (Nat.le_add_right _ _)),
      (sub_le_sub (hs.increasing (Nat.add_le_add_left hi (j n))) le_rfl).trans (hb n)⟩
  choose! x hx ht' using hx
  refine ⟨u, t, f, hf, ht, x, hx, fun i l hil hl => ?_, fun i l hil hl he => ?_⟩
  · exact le_of_tendsto_of_tendsto' (ht' i (hil.trans hl)) (ht' l hl) fun n =>
      sub_le_sub (hs.increasing (Nat.add_le_add_left hil (j n))) le_rfl
  · rw [zero_add]
    apply hz (fun n => j n + i) _ _ _ (ht' i (hil.trans hl))
    · simp only [add_assoc, Nat.add_sub_of_le hil]; rw [he]; exact ht' l hl
    · exact tendsto_atTop_mono (fun n => (hj n).trans (Nat.le_add_right _ i))
        (tendsto_id.mono_left (Ultrafilter.of_le _))

private lemma packet_limit (s : Finset ℝ) (w : ℝ → ℝ) (u : Ultrafilter ℕ) (t : ℕ → ℝ) :
    ∃ φ : ℝ → ℝ, ∀ x, Tendsto (fun n => ∑ r ∈ s, w r * wave r (t n + x)) (u : Filter ℕ)
      (𝓝 (packet s w φ x)) := by
  choose φ h using fun r => cos_limit u (fun n => rate r * t n)
  refine ⟨φ, fun x => tendsto_finsetSum _ fun i _ => ?_⟩
  simp only [wave, mul_add]
  exact (h i (x := fun _ => rate i * x) tendsto_const_nhds).const_mul _

theorem inverse (hs : T.Spectrum σ) (hL : T.L = U.L)
    (h : Clusters (freq T.L σ) (characteristic T.a T.b T.c))
    (h' : Clusters (freq U.L σ) (characteristic U.a U.b U.c)) :
    characteristic T.a T.b T.c = characteristic U.a U.b U.c := by
  rw [← hL] at h'
  by_contra he
  obtain ⟨s, w, hne, hw, hexp⟩ := difference_expansion T.angles U.angles he
  let r := s.min' hne
  have hr : r ∈ s := s.min'_mem hne
  have hmax (i : ℝ) (hi : i ∈ s.erase r) : rate i ∈ Ico 0 (rate r) := by
    obtain ⟨hne', hi⟩ := Finset.mem_erase.mp hi
    have hl : r < i := (s.min'_le i hi).lt_of_ne hne'.symm
    unfold rate
    constructor <;> linarith [(hw i hi).1.2]
  have hu : rate r < 1 := by unfold rate; linarith [(hw r hr).1.1]
  have hr₀ : 0 < rate r := by
    by_contra! hn
    have hs' : s = {r} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hr, fun i hi => by
      by_contra he'
      obtain ⟨ha, hb⟩ := hmax i (Finset.mem_erase.mpr ⟨he', hi⟩)
      exact (not_lt_of_ge hn) (ha.trans_lt hb)⟩
    obtain ⟨u, t, f, -, ht, x, hx, -, hz⟩ := short_block hs (h.sub h') 0 (lt_add_one π)
    have h₀ : f (x 0) = 0 := by simpa using hz 0 0 le_rfl le_rfl rfl
    have h₁ : 1 - 2*r = 0 := hn.antisymm (by unfold rate; linarith [(hw r hr).1.2])
    have h₂ := ht (x 0)
    simp only [hexp, hs', Finset.sum_singleton, wave, h₁, zero_mul, cos_zero, mul_one, h₀] at h₂
    exact (hw r hr).2 (tendsto_nhds_unique tendsto_const_nhds h₂)
  have hd : π < π / rate r := (lt_div_iff₀ hr₀).2 (mul_lt_of_lt_one_right pi_pos hu)
  obtain ⟨d', hπ, hd'⟩ := exists_between hd
  obtain ⟨d, hπ', hd⟩ := exists_between hπ
  obtain ⟨k, hk⟩ := spacing hr hr₀ (hw r hr).2 hmax
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ hr₀).mp hd'))
  obtain ⟨N, hN⟩ := exists_nat_gt (d*k / (d'-d))
  obtain ⟨u, t, f, hf, ht, hz⟩ := short_block hs (h.sub h') (N+k) hπ'
  obtain ⟨φ, hp⟩ := packet_limit s w u t
  have he' : f = packet s w φ := by
    funext x
    simp only [hexp] at ht
    exact tendsto_nhds_unique (ht x) (hp x)
  subst f
  have hh := (hz.iterate hf).length (hk φ) hf
  push_cast at hh
  linarith [(div_lt_iff₀ (sub_pos.mpr hd)).mp hN]

end TriangleTrace.WaveSum
