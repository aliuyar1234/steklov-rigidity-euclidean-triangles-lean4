module

public import TriangleTrace.Shift

/-! Split a pair of outgoing rays into the symmetric and antisymmetric
channels. At the physical scale this gives the scattering equation; at
either extreme scale it gives two constants. -/

@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology ComplexConjugate
open Complex (I)

namespace TriangleTrace
open Strip

def mix (H : Ray → ℂ → ℂ) (i : Ray) (ε : ℂ) (z : ℂ) := H i z + ε * H (other i) z

def amplitude (T : Triangle) (H : Ray → ℂ → ℂ) (i : Ray) :=
  (T.turnQ i + 1) * H (other i) (T.opening i * I)

variable {T : Triangle} {H : Ray → ℂ → ℂ} {ε : ℂ}

lemma Triangle.p_eq (T : Triangle) (i) : (T.part i)⁻¹ * T.opening i = π := by
  have h := (T.part_mem i).1.ne'
  unfold opening; field_simp

lemma Triangle.p_gt (T : Triangle) (i) : 1 < (T.part i)⁻¹ :=
  one_lt_inv₀ (T.part_mem i).1 |>.mpr (T.part_mem i).2

lemma mix_analytic (ha : ∀ i, AnalyticOnNhd ℂ (H i) (Band 0 π)) (i : Ray) (ε : ℂ) :
    AnalyticOnNhd ℂ (mix H i ε) (Band 0 π) := fun z hz =>
  (ha i z hz).add (analyticAt_const.mul (ha (other i) z hz))

lemma mix_norm (he : ε = 1 ∨ ε = -1) (H : Ray → ℂ → ℂ) (i) (z) :
    ‖mix H i ε z‖ ≤ ‖H i z‖ + ‖H (other i) z‖ := by
  have hn : ‖ε‖ = 1 := by rcases he with rfl|rfl <;> simp
  simpa [mix, norm_mul, hn] using norm_add_le (H i z) (ε * H (other i) z)

lemma mix_mild (hg : ∀ i, Mild (H i)) (i) (he : ε = 1 ∨ ε = -1) : Mild (mix H i ε) := by
  intro δ hδ
  obtain ⟨a,ha,hb⟩ := hg i δ hδ
  obtain ⟨b,hc,hd⟩ := hg (other i) δ hδ
  refine ⟨a+b, by positivity, fun z hz => ?_⟩
  rw [add_mul]; exact (mix_norm he H i z).trans (add_le_add (hb z hz) (hd z hz))

lemma Shift.scatter (hs : Shift T 1 1 H) (ha : ∀ i, AnalyticOnNhd ℂ (H i) (Band 0 π))
    (hg : ∀ i, Mild (H i)) (hr : ∀ i, ∀ z ∈ Band 0 π, H i (π*I + conj z) = conj (H i z))
    (i : Ray) :
    let a := amplitude T H;
    -conj (a i) = -I * C (T.part i) * a i + S (T.part i) * a (other i) ∧
      (a i = 0 → a (other i) = 0 → ∀ z ∈ Band 0 π, H i z = 0) := by
  let a := amplitude T H
  have h (ε : ℂ) (he : ε = 1 ∨ ε = -1) :
      conj (a i + ε * a (other i)) =
        (I * C (T.part i) - ε * S (T.part i)) * (a i + ε * a (other i)) ∧
      (a i + ε * a (other i) = 0 → ∀ z ∈ Band 0 π, mix H i ε z = 0) := by
    have hx : Scalar (T.opening i) ε (mix H i ε) := by
      refine ⟨T.opening_mem i, he, mix_analytic ha i ε, mix_mild hg i he, ?_, ?_⟩
      · intro z hz
        rcases he with rfl|rfl <;> simp [mix, hr _ z hz]
      intro z hz
      have h₁ := hs i z hz
      have h₂ := hs (other i) z (by simpa using hz)
      simp only [Complex.ofReal_one, one_mul, other_other, Triangle.opening_other] at h₁ h₂
      unfold mix
      rcases he with rfl|rfl
      · linear_combination h₁ + h₂
      · linear_combination h₁ - h₂
    have hw : continuation (T.opening i) ε (mix H i ε) 0 = a i + ε * a (other i) := by
      simp only [a, amplitude, other_other, Triangle.turnQ_other, Triangle.opening_other,
        continuation, Complex.zero_im, lt_self_iff_false, ite_false, zero_add, mix]
      unfold Triangle.turnQ cis
      rcases he with rfl|rfl <;> ring
    have hp := hx.phase (T.p_eq i) (T.p_gt i)
    simpa only [hw, C, S, show (T.part i)⁻¹*π/2 = π/(2*T.part i) by ring] using hp
  obtain ⟨hp,hp'⟩ := h 1 (.inl rfl)
  obtain ⟨hm,hm'⟩ := h (-1) (.inr rfl)
  simp only [map_add, map_mul, map_one, map_neg] at hp hm
  constructor
  · change -conj (a i) = -I * C _ * a i + S _ * a (other i)
    linear_combination - hp / 2 - hm / 2
  intro h₁ h₂ z hz
  have hp₀ := hp' (by simp [a,h₁,h₂]) z hz
  have hm₀ := hm' (by simp [a,h₁,h₂]) z hz
  unfold mix at hp₀ hm₀
  linear_combination hp₀ / 2 + hm₀ / 2

lemma mild_growth {f : ℂ → ℂ} (hg : Mild f) {a h : ℝ} (hh : 0 < h) (hk : h+a ≤ π-h) :
    Growth f h a 1 ∧ Growth (fun z => Complex.exp z * f z) h a 1 := by
  obtain ⟨b,hb,hf⟩ := hg h hh
  have hd (z : ℂ) (hz : z.im ∈ Icc h (h+a)) :
      (exp z.re + 1) * ‖f z‖ ≤ 4*b * exp (1*|z.re|) := by
    refine (mul_le_mul_of_nonneg_left (hf z ⟨hz.1,hz.2.trans hk⟩) (by positivity)).trans ?_
    rw [one_mul, mul_left_comm, show 4*b = b*4 by ring, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hb
    rw [add_mul, one_mul, mul_add, ← exp_add, ← exp_add, add_neg_cancel, exp_zero]
    have h₁ := le_abs_self z.re
    have h₂ := neg_le_abs z.re
    linarith [one_le_exp (abs_nonneg z.re), exp_le_exp.mpr h₂,
      exp_le_exp.mpr (show z.re + -z.re/2 ≤ |z.re| by linarith),
      exp_le_exp.mpr (show -z.re/2 ≤ |z.re| by linarith)]
  refine ⟨⟨4*b, fun z hz _ => ?_⟩,⟨4*b, fun z hz _ => ?_⟩⟩
  · exact (le_mul_of_one_le_left (norm_nonneg _) (by linarith [exp_pos z.re])).trans (hd z hz)
  rw [norm_mul, Complex.norm_exp]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans (hd z hz)

lemma extreme (ha : ∀ i, AnalyticOnNhd ℂ (H i) (Band 0 π))
    (hg : ∀ i h a, 0 < h → h+a ≤ π-h → Growth (H i) h a 1)
    (hs : ε = 1 ∨ ε = -1)
    (he : ∀ i, ∀ z ∈ Band 0 (π-T.opening i), H (other i) (z+T.opening i*I) = ε * H i z)
    (i : Ray) : ∃ c, ∀ z ∈ Band 0 π, H i z = c := by
  let a := T.opening i
  let h := (π-a)/2
  have hh : 0 < h := half_pos (sub_pos.mpr (T.opening_mem i).2)
  have hk : h+a ≤ π-h := by unfold h; linarith
  have one (δ : ℂ) (hd : δ = 1 ∨ δ = -1) : ∃ c, ∀ z ∈ Band 0 π, mix H i δ z = c := by
    refine small (T.opening_mem i).1 (T.p_eq i) (T.p_gt i) (mix_analytic ha i δ) hh
      (by linarith) ?_ ?_
    · have ht (x) : mix H i δ (liftPoint x (h+a)) = δ * ε * mix H i δ (liftPoint x h) := by
        have hz : liftPoint x h ∈ Band 0 (π-T.opening i) := by
          rw [Band, mem_ofPred_eq, lift_im]; exact ⟨hh,by change h < π-a; linarith⟩
        have h₁ := he i _ hz
        have h₂ := he (other i) _ (by simpa using hz : liftPoint x h ∈ _)
        rw [other_other, Triangle.opening_other] at h₂
        rw [show liftPoint x (h+a) = liftPoint x h + T.opening i*I by unfold liftPoint a; push_cast; ring]
        unfold mix
        rw [h₁,h₂]
        rcases hd with rfl|rfl <;> ring
      rcases hs with rfl|rfl <;> rcases hd with rfl|rfl <;> simp at ht <;> tauto
    obtain ⟨b,hb⟩ := hg i h a hh hk
    obtain ⟨c,hc⟩ := hg (other i) h a hh hk
    refine ⟨b+c, fun z hz hx => ?_⟩
    rw [add_mul]
    exact (mix_norm hd H i z).trans (add_le_add (hb z hz hx) (hc z hz hx))
  obtain ⟨b,hb⟩ := one 1 (.inl rfl)
  obtain ⟨c,hc⟩ := one (-1) (.inr rfl)
  refine ⟨(b+c)/2, fun z hz => ?_⟩
  rw [← hb z hz, ← hc z hz]; unfold mix; ring

end TriangleTrace
