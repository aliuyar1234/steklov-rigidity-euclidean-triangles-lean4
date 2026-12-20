module

public import TriangleTrace.Complete

/-! Biorthogonal systems on the actual triangle. X is the centered trace of
one disk mode; Y is its normal derivative with the energy normalization.
Fourier uniqueness makes Y total on the complement of the constants. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter
open scoped RealInnerProductSpace ComplexConjugate lp

namespace TriangleTrace

lemma inner_one {e : BoundarySpace} (he : ∀ᵐ s ∂ds, e s = 1) (u : BoundarySpace) :
    ⟪u, e⟫ = ∫ s, u s ∂ds := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with s hs
  rw [Real.inner_apply, hs, mul_one]

namespace Triangle

variable (T : Triangle) (n : ℕ) (z : ℂ)

def wave (s : ℝ) := ⟪z, T.angles.circlePoint s ^ (n + 1)⟫

private def fm (u : ℝ → ℝ) (k : ℕ) := ∫ s, (u s : ℂ) * T.angles.circlePoint s ^ k ∂ds

private lemma wave_mem : MemLp (T.wave n z) 2 ds := by
  have := ds_probability
  refine (memLp_const ‖z‖).mono' ?_ (Eventually.of_forall fun s => ?_)
  · exact ((continuous_inner (𝕜 := ℝ)).measurable.comp (measurable_const.prodMk
      (T.angles.circle_meas.pow_const (n + 1)))).aestronglyMeasurable
  · exact (norm_inner_le_norm z _).trans (by rw [norm_pow, T.angles.circle_norm, one_pow, mul_one])

lemma turn_mem : MemLp T.angles.turn ⊤ ds := by
  apply memLp_top_of_bound T.angles.turn_meas.aestronglyMeasurable (T.L * T.bound)
  filter_upwards [T.turn_bound] with s hs
  rwa [Real.norm_of_nonneg (T.angles.turn_pos s).le]

lemma wave_turn_mem : MemLp (fun s => T.angles.turn s * T.wave n z s) 2 ds :=
  T.turn_mem.mul (T.wave_mem n z)

private lemma fm_int {u : ℝ → ℝ} (hu : Integrable u ds) (k : ℕ) :
    Integrable (fun s => (u s : ℂ) * T.angles.circlePoint s ^ k) ds := by
  refine hu.norm.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable
    hu.aestronglyMeasurable).mul (T.angles.circle_meas.pow_const k).aestronglyMeasurable)
    (Eventually.of_forall fun s => ?_)
  rw [norm_mul, norm_pow, T.angles.circle_norm, one_pow, mul_one, Complex.norm_real]

private lemma pair {u : ℝ → ℝ} (hu : Integrable u ds) :
    (∫ s, u s * T.wave n z s ∂ds) = ⟪z, T.fm u (n + 1)⟫ := by
  rw [fm, ← integral_inner (T.fm_int hu _)]
  apply integral_congr_ae
  filter_upwards with s
  rw [← Complex.real_smul, real_inner_smul_right, wave]

lemma mean_turn_wave : (∫ s, T.angles.turn s * T.wave n z s ∂ds) = 0 := by
  rw [T.pair n z T.angles.turn_int, fm, T.angles.angular_zero, inner_zero_right]

private lemma fm_wave (m : ℕ) :
    T.fm (fun s => T.angles.turn s * T.wave n z s) (m + 1) = if m = n then π * z else 0 := by
  let A (s : ℝ) := ((T.angles.turn s : ℂ) * T.angles.circlePoint s ^ (m + n + 1 + 1)) * conj z
  let B (s : ℝ) := ((T.angles.turn s : ℂ) * (T.angles.circlePoint s ^ (m + 1) *
    conj (T.angles.circlePoint s ^ (n + 1)))) * z
  have ha : Integrable A ds := (T.fm_int T.angles.turn_int _).mul_const _
  have hb : Integrable B ds := by
    apply Integrable.mul_const
    have := T.angles.circle_meas
    have := T.angles.turn_meas
    refine T.angles.turn_int.norm.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with s
    simp only [norm_mul, norm_pow, Complex.norm_conj, T.angles.circle_norm, one_pow, mul_one,
      Complex.norm_real, le_refl]
  have he : T.fm (fun s => T.angles.turn s * T.wave n z s) (m + 1) =
      ∫ s, (A s + B s) / 2 ∂ds := by
    apply integral_congr_ae
    filter_upwards with s
    rw [wave, Complex.inner, Complex.ofReal_mul, Complex.re_eq_add_conj, map_mul, starRingEnd_self_apply]
    simp only [A, B, pow_add, pow_one]
    ring
  rw [he, integral_div, integral_add ha hb]
  unfold A B
  rw [integral_mul_const, integral_mul_const, T.angles.angular_zero, T.angles.cross]
  by_cases hc : m = n
  · rw [ite_eq_left hc, ite_eq_left (congrArg Nat.succ hc), Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  · rw [ite_eq_right hc, ite_eq_right (mt Nat.succ.inj hc), Complex.ofReal_zero]; ring

lemma X_mem : MemLp (fun s => (√((n : ℝ) + 1))⁻¹ *
    (T.wave n z s - ∫ t, T.wave n z t ∂ds)) 2 ds := by
  have := ds_probability
  exact ((T.wave_mem n z).sub (memLp_const _)).const_mul _

def X : BoundarySpace := (T.X_mem n z).toLp _

def Y : BoundarySpace := ((T.wave_turn_mem n z).const_mul (√((n : ℝ) + 1) / π)).toLp _

lemma X_ae : ∀ᵐ s ∂ds, T.X n z s = ⟪z, mode T.angles.circlePoint n s⟫ -
    ∫ t, ⟪z, mode T.angles.circlePoint n t⟫ ∂ds := by
  simp only [mode, real_inner_smul_right, integral_const_mul, ← mul_sub]
  exact (T.X_mem n z).coeFn_toLp

lemma X_zero : (∫ s, T.X n z s ∂ds) = 0 := by
  have := ds_probability
  have hi := (T.wave_mem n z).integrable (by norm_num)
  rw [X, integral_congr_ae (T.X_mem n z).coeFn_toLp, integral_const_mul,
    integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self, mul_zero]

private lemma Y_ae : ∀ᵐ s ∂ds, T.Y n z s =
    √((n : ℝ) + 1) / π * (T.angles.turn s * T.wave n z s) :=
  ((T.wave_turn_mem n z).const_mul _).coeFn_toLp

lemma Y_zero : (∫ s, T.Y n z s ∂ds) = 0 := by
  rw [integral_congr_ae (T.Y_ae n z), integral_const_mul, T.mean_turn_wave, mul_zero]

private lemma X_inner (u : BoundarySpace) (hu : (∫ s, u s ∂ds) = 0) :
    ⟪u, T.X n z⟫ = (√((n : ℝ) + 1))⁻¹ * ⟪z, T.fm u (n + 1)⟫ := by
  have := ds_probability
  have hi := (Lp.memLp u).integrable (by norm_num)
  rw [L2.inner_def, ← T.pair n z hi, ← sub_zero (∫ s, u s * T.wave n z s ∂ds)]
  let c := ∫ t, T.wave n z t ∂ds
  have he : (∫ s, u s * c ∂ds) = 0 := by rw [integral_mul_const, hu, zero_mul]
  have hw : Integrable (fun s => u s * T.wave n z s) ds :=
    (Lp.memLp u).integrable_mul (T.wave_mem n z)
  rw [← he, ← integral_sub hw (hi.mul_const c),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(T.X_mem n z).coeFn_toLp] with s hs
  rw [Real.inner_apply, X, hs]; unfold c; ring

private lemma Y_inner (u : BoundarySpace) :
    ⟪u, T.Y n z⟫ = √((n : ℝ) + 1) / π *
      ⟪z, T.fm (fun s => u s * T.angles.turn s) (n + 1)⟫ := by
  have := ds_probability
  have hi : MemLp (fun s => u s * T.angles.turn s) 2 ds := (Lp.memLp u).mul T.turn_mem
  rw [L2.inner_def, ← T.pair n z (hi.integrable (by norm_num)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [T.Y_ae n z] with s hs
  rw [Real.inner_apply, hs]; ring

lemma dual (m : ℕ) (w : ℂ) :
    ⟪T.Y n z, T.X m w⟫ = ⟪lp.single 2 n z, (lp.single 2 m w : Harmonics)⟫ := by
  have he : T.fm (T.Y n z) (m + 1) = (√((n : ℝ) + 1) / π) •
      T.fm (fun s => T.angles.turn s * T.wave n z s) (m + 1) := by
    rw [fm, fm, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [T.Y_ae n z] with s hs
    rw [hs, Complex.ofReal_mul, Complex.real_smul, mul_assoc]
  rw [T.X_inner m w _ (T.Y_zero n z), he, T.fm_wave, real_inner_smul_right,
    lp.inner_single_left, lp.single_apply]
  by_cases h : m = n
  · subst m
    rw [ite_eq_left rfl, Pi.single_eq_same, ← Complex.real_smul, real_inner_smul_right,
      real_inner_comm w z]
    have := pi_ne_zero
    have hs : 0 < √((n : ℝ) + 1) := by positivity
    field_simp
  · rw [ite_eq_right h, Pi.single_eq_of_ne (Ne.symm h)]; simp

lemma eigen {u : BoundarySpace} {σ : ℝ} (he : T.WeakMode σ u) (hu : (∫ s, u s ∂ds) = 0)
    (hσ : σ ≠ 0) : ⟪u, T.X n z⟫ = π / (T.L * σ) * ⟪u, T.Y n z⟫ := by
  have h := he.moment n
  have ha : (((n : ℝ) + 1)) • T.fm (fun s => u s * T.angles.turn s) (n + 1) =
      (T.L * σ) • T.fm u (n + 1) := by
    simpa only [Complex.real_smul, fm, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_natCast, mul_assoc] using h
  have hh := congrArg (fun v : ℂ => ⟪z, v⟫) ha
  simp only [real_inner_smul_right] at hh
  rw [T.X_inner n z _ hu, T.Y_inner]
  have hr : 0 < √((n : ℝ) + 1) := by positivity
  have := T.pos
  have hp := pi_pos
  field_simp
  rw [sq_sqrt (by positivity)]
  linear_combination -hh

lemma zero_flux {u : BoundarySpace} (he : T.WeakMode 0 u) : ⟪u,T.Y n z⟫ = 0 := by
  have h : T.fm (fun s => u s * T.angles.turn s) (n + 1) = 0 := by
    apply mul_left_cancel₀ (show (n:ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
    simpa [fm, mul_assoc] using he.moment n
  rw [T.Y_inner, h, inner_zero_right, mul_zero]

theorem Y_total (u : BoundarySpace) (hu : (∫ s, u s ∂ds) = 0)
    (h : ∀ k w, ⟪u, T.Y k w⟫ = 0) : u = 0 := by
  have := ds_probability
  let v (s : ℝ) := u s * T.angles.turn s
  let c := (∫ s, v s ∂ds) / (2 * π)
  have hi : MemLp v 2 ds := (Lp.memLp u).mul T.turn_mem
  have hi' := hi.integrable (by norm_num)
  have hc := T.angles.turn_int.const_mul c
  let f (s : ℝ) := v s - c * T.angles.turn s
  have hm : Measurable f := ((Lp.stronglyMeasurable u).measurable.mul T.angles.turn_meas).sub
    (measurable_const.mul T.angles.turn_meas)
  have h₂ : MemLp f 2 ds := hi.sub ((T.turn_mem.mono_exponent (by simp : (2 : ENNReal) ≤ ⊤)).const_mul c)
  have he (k : ℕ) : T.fm f k = 0 := by
    have he : T.fm f k = T.fm v k - (c : ℂ) * T.fm T.angles.turn k := by
      rw [fm, fm, fm, ← integral_const_mul, ← integral_sub (T.fm_int hi' k)
        ((T.fm_int T.angles.turn_int k).const_mul _)]
      apply integral_congr_ae
      filter_upwards with s
      simp only [f, Complex.ofReal_sub, Complex.ofReal_mul]; ring
    rw [he]
    cases k with
    | zero =>
      simp only [fm, pow_zero, mul_one, integral_complex_ofReal, T.angles.mass, ← Complex.ofReal_mul,
        c, div_mul_cancel₀ _ (mul_pos zero_lt_two pi_pos).ne', sub_self]
    | succ k =>
      have hi₀ : T.fm v (k + 1) = 0 := by
        apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
        have hz := h k (T.fm v (k + 1))
        rw [T.Y_inner] at hz
        exact (mul_eq_zero.mp hz).resolve_left (by positivity)
      rw [hi₀, fm, T.angles.angular_zero, mul_zero, sub_zero]
  have hz : ∀ᵐ s ∂ds, u s = c := by
    filter_upwards [T.angles.unique hm h₂ he] with s hs
    exact mul_right_cancel₀ (T.angles.turn_pos s).ne' (sub_eq_zero.mp hs)
  have hc₀ : c = 0 := by simpa using (integral_congr_ae hz).symm.trans hu
  apply Lp.ext
  filter_upwards [hz, Lp.coeFn_zero ℝ 2 ds] with s hs hs₀
  exact hs.trans (hc₀.trans hs₀.symm)

end Triangle
end TriangleTrace
