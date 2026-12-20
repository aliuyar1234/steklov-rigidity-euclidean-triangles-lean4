module

public import TriangleTrace.Rolle
public import TriangleTrace.Polynomial

/-! High derivatives isolate the top frequency, uniformly over translations.
A too-short interval containing two zeros, even coincident ones, would give
two zeros of the limiting cosine with a stationary point between them. -/

@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace TriangleTrace

def cis (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

lemma cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis, Complex.ofReal_add, add_mul, Complex.exp_add]; rfl

lemma cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

lemma cis_limit (u : Ultrafilter ℕ) (t : ℕ → ℝ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ Tendsto (fun n => cis (t n)) (u : Filter ℕ) (𝓝 z) := by
  simpa [Metric.mem_sphere] using ultra_limit (u := u) (f := fun n => cis (t n))
    (isCompact_sphere (0 : ℂ) 1) (Eventually.of_forall fun n => by simp [cis_norm])

lemma cos_limit (u : Ultrafilter ℕ) (t : ℕ → ℝ) : ∃ φ : ℝ, ∀ {x : ℕ → ℝ} {a : ℝ},
    Tendsto x (u : Filter ℕ) (𝓝 a) → Tendsto (fun n => cos (t n + x n)) (u : Filter ℕ)
      (𝓝 (cos (φ + a))) := by
  obtain ⟨z, hz, ht⟩ := cis_limit u t
  have he : cis z.arg = z := by simpa only [cis, hz, Complex.ofReal_one, one_mul] using
    Complex.norm_mul_exp_arg_mul_I z
  refine ⟨z.arg, fun {x a} hx => ?_⟩
  have hc : Continuous cis := by unfold cis; fun_prop
  have hre (x : ℝ) : cos x = (cis x).re := (Complex.exp_ofReal_mul_I_re x).symm
  simp only [hre, cis_add, he]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (ht.mul (hc.continuousAt.tendsto.comp hx))

namespace WaveSum

def rate (r : ℝ) := 1 - 2*r
def phase (φ : ℝ → ℝ) (k : ℕ) (x r : ℝ) := φ r + rate r * x + k * (π/2)
def packet (s : Finset ℝ) (w φ : ℝ → ℝ) (x : ℝ) := ∑ r ∈ s, w r * cos (φ r + rate r * x)

variable {s : Finset ℝ} {w : ℝ → ℝ} {r d : ℝ}

private lemma differentiate (s : Finset ℝ) (w φ : ℝ → ℝ) (k : ℕ) :
    iteratedDeriv k (packet s w φ) =
      fun x => ∑ i ∈ s, w i * rate i ^ k * cos (phase φ k x i) := by
  induction k with
  | zero => funext x; simp [packet, phase]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro i _
    have h : HasDerivAt (fun y => phase φ k y i) (rate i) x := by
      simpa [phase] using ((((hasDerivAt_id' x).const_mul (rate i)).const_add
        (φ i)).add_const (k * (π/2)))
    convert! h.cos.const_mul (w i * rate i ^ k) using 1
    rw [show phase φ (k+1) x i = phase φ k x i + π/2 by unfold phase; push_cast; ring,
      cos_add_pi_div_two, pow_succ]
    ring

private lemma dominant (hr : r ∈ s) (hr₀ : 0 < rate r) (hw : w r ≠ 0)
    (hmax : ∀ i ∈ s.erase r, rate i ∈ Ico 0 (rate r))
    (φ : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hz : ∀ n, iteratedDeriv (k n) (packet s w (φ n)) (x n) = 0) :
    Tendsto (fun n => cos (phase (φ n) (k n) (x n) r)) atTop (𝓝 0) := by
  let B i (n : ℕ) := |w i| * (rate i / rate r) ^ k n
  have hb : Tendsto (fun n => ∑ i ∈ s.erase r, B i n) atTop (𝓝 0) := by
    have h (i) (hi : i ∈ s.erase r) : Tendsto (B i) atTop (𝓝 0) := by
      obtain ⟨h₁,h₂⟩ := hmax i hi
      simpa only [B, Function.comp_def, mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg h₁ hr₀.le) ((div_lt_one hr₀).2 h₂)).comp hk).const_mul |w i|
    simpa using tendsto_finsetSum _ h
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto _ _ (𝓝 0) from by simpa using hb.div_const |w r|)
    (fun _ => abs_nonneg _) ?_
  intro n
  rw [le_div_iff₀ (abs_pos.mpr hw), mul_comm]
  have h := hz n
  rw [differentiate] at h
  let u i := w i * rate i ^ k n * cos (phase (φ n) (k n) (x n) i)
  change ∑ i ∈ s, u i = 0 at h
  have he : ∑ i ∈ s.erase r, u i = -u r := by rw [Finset.sum_erase_eq_sub hr, h, zero_sub]
  have hh := Finset.abs_sum_le_sum_abs u (s.erase r)
  rw [he, abs_neg] at hh
  apply le_of_mul_le_mul_right _ (pow_pos hr₀ (k n))
  rw [Finset.sum_mul]
  refine le_trans (b := |u r|) ?_ (hh.trans (Finset.sum_le_sum fun i hi => ?_))
  · simp only [u, Function.comp_apply, abs_mul, abs_pow, abs_of_pos hr₀]; exact le_of_eq (by ring)
  · have hi₀ := (hmax i hi).1
    simp only [B, u, abs_mul, abs_pow, abs_of_nonneg hi₀, div_pow, mul_assoc,
      div_mul_cancel₀ _ (pow_pos hr₀ (k n)).ne']
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hi₀ _)
      (abs_cos_le_one _)) (abs_nonneg _)

theorem spacing (hr : r ∈ s) (hr₀ : 0 < rate r) (hw : w r ≠ 0)
    (hmax : ∀ i ∈ s.erase r, rate i ∈ Ico 0 (rate r)) (hd : rate r * d < π) :
    ∃ k : ℕ, ∀ (φ : ℝ → ℝ) (x y z : ℝ), x ≤ z → z ≤ y → y-x ≤ d →
      iteratedDeriv k (packet s w φ) x = 0 → iteratedDeriv k (packet s w φ) y = 0 →
      iteratedDeriv (k+1) (packet s w φ) z = 0 → False := by
  by_contra! h
  choose φ x y z hx hy hd' h₁ h₂ h₃ using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let l : Filter ℕ := u
  have hu : l ≤ atTop := Ultrafilter.of_le _
  let t n := phase (φ n) n (x n) r
  obtain ⟨a, ha⟩ := cos_limit u t
  have hc : cos a = 0 := by
    have hb := ha (x := fun _ => 0) tendsto_const_nhds
    simp only [add_zero] at hb
    exact tendsto_nhds_unique hb ((dominant hr hr₀ hw hmax φ x id tendsto_id h₁).mono_left hu)
  have hs : sin a ≠ 0 := by intro he; simpa [he, hc] using sin_sq_add_cos_sq a
  obtain ⟨b, hb, ht⟩ := ultra_limit (u := u) (f := fun n => y n - x n)
    (isCompact_Icc (a := 0) (b := d)) (Eventually.of_forall fun n =>
      ⟨sub_nonneg.mpr ((hx n).trans (hy n)), hd' n⟩)
  have hy₀ : cos (a + rate r * b) = 0 := by
    have he := ha (ht.const_mul (rate r))
    have h₄ (n) : t n + rate r * (y n - x n) = phase (φ n) n (y n) r := by unfold t phase; ring
    simp only [h₄] at he
    exact tendsto_nhds_unique he ((dominant hr hr₀ hw hmax φ y id tendsto_id h₂).mono_left hu)
  have hb₀ : b = 0 := by
    by_contra hn
    have hh := sin_pos_of_pos_of_lt_pi (mul_pos hr₀ (hb.1.lt_of_ne (Ne.symm hn)))
      ((mul_le_mul_of_nonneg_left hb.2 hr₀.le).trans_lt hd)
    rw [cos_add, hc, zero_mul, zero_sub, neg_eq_zero] at hy₀
    exact mul_ne_zero hs hh.ne' hy₀
  subst b
  have hz : Tendsto (fun n => z n - x n) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => sub_nonneg.mpr (hx n)) (fun n => sub_le_sub (hy n) le_rfl)
  have he := ha ((hz.const_mul (rate r)).add_const (π/2))
  have h₄ (n) : t n + (rate r * (z n - x n) + π/2) = phase (φ n) (n+1) (z n) r := by
    unfold t phase; push_cast; ring
  simp only [h₄, mul_zero, zero_add, cos_add_pi_div_two] at he
  exact (neg_ne_zero.mpr hs) (tendsto_nhds_unique he
    ((dominant hr hr₀ hw hmax φ z (fun n => n+1) (tendsto_add_atTop_nat 1)
      (fun n => (h₃ n).1)).mono_left hu))

end WaveSum
end TriangleTrace
