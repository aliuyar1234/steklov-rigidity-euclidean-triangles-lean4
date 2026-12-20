module

public import TriangleTrace.Rays

/-! Away from the two rays of a corner the third edge term disappears.
It is enough to prove this in a small open sector; the identity theorem
then gives the full strip required by the scalar lemma. -/

@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology ComplexConjugate
open Complex (I)

namespace TriangleTrace
open Strip

def Shift (T : Triangle) (c d : ℝ) (H : Ray → ℂ → ℂ) : Prop :=
  ∀ i, ∀ z ∈ Band 0 (π-T.opening i),
    (c * Complex.exp z - d) * H i z =
      (c * Complex.exp (z + T.opening i * I) + d) * H (other i) (z + T.opening i * I)

variable {l : Filter ℕ} [l.NeBot] {T : Triangle} {F : ℕ → Ray → ℂ → ℂ}
  {H : Ray → ℂ → ℂ} {R X G : ℕ → ℝ}

lemma real_im (r : ℝ) (w : ℂ) : ((r:ℂ)*w).im = r*w.im := by simp

omit [l.NeBot] in
lemma far_vanish (hp : ∀ n, Packet T (R n) (F n)) (hR : Tendsto (fun n => R n * exp (X n)) l atTop)
    (hG : ∀ᶠ n in l, 1 ≤ G n * exp (X n)) (i : Ray) (w : ℂ) (hw : 0 < w.im)
    (hf : 0 < (T.farQ i * w).im) :
    Tendsto (fun n => travel (R n) (T.len i) (exp (X n) * w) *
      (F n (other (back i)) (T.farQ i * (exp (X n) * w)) / G n)) l (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ (mul_pos (T.len_pos i) hw)).comp hR
  simp only [Function.comp_def, Real.rpow_one] at hh
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hG] with n hn
  have h₀ := (hp n).pos
  have hg : 0 < G n := pos_of_mul_pos_left (zero_lt_one.trans_le hn) (exp_pos _).le
  have hm : 0 < (T.farQ i * (exp (X n) * w)).im := by
    rw [mul_left_comm, real_im]; exact mul_pos (exp_pos _) hf
  rw [norm_mul, travel_norm, real_im, norm_div, Complex.norm_of_nonneg hg.le,
    show -(R n * T.len i * (exp (X n) * w.im)) = -(T.len i * w.im)*(R n*exp (X n)) by ring,
    mul_comm (exp _)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [div_le_iff₀ hg, mul_assoc, mul_comm (exp _)]
  exact ((hp n).bounded _ _ hm.le).trans (le_mul_of_one_le_right h₀.le hn)

lemma sector (T : Triangle) (i) {z : ℂ} (hz : z ∈ Band 0 (π-T.opening i)) :
    z ∈ Band 0 π ∧ z + T.opening i * I ∈ Band 0 π := by
  simp only [Band, mem_ofPred_eq, Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
  exact ⟨⟨hz.1, by linarith [hz.2,(T.opening_mem i).1]⟩,
    add_pos hz.1 (T.opening_mem i).1, by linarith [hz.2]⟩

theorem limit_shift (hp : ∀ n, Packet T (R n) (F n))
    (hR : Tendsto (fun n => R n * exp (X n)) l atTop) (hG : ∀ᶠ n in l, 1 ≤ G n * exp (X n))
    (ht : ∀ i, Limit l (fun n => zoom (F n i) (X n) (G n)) (H i))
    {δ : ℕ → ℝ} {c d : ℝ} (hd : Tendsto δ l (𝓝 d))
    (hc : Tendsto (fun n => δ n * exp (X n)) l (𝓝 c)) : Shift T c d H := by
  intro i
  let a := T.opening i
  let b := T.opening (back i)
  have ha : a ∈ Ioo (0:ℝ) π := T.opening_mem i
  have hb : b ∈ Ioo (0:ℝ) π := T.opening_mem _
  let L (z : ℂ) := (c * Complex.exp z - d) * H i z
  let U (z : ℂ) := (c * Complex.exp (z+a*I) + d) * H (other i) (z+a*I)
  have hL : AnalyticOnNhd ℂ L (Band 0 (π-a)) := fun z hz =>
    (show AnalyticAt ℂ (fun z => (c:ℂ)*Complex.exp z - d) z by fun_prop).mul
      ((ht i).analytic _ (sector T i hz).1)
  have hU : AnalyticOnNhd ℂ U (Band 0 (π-a)) := fun z hz =>
    (show AnalyticAt ℂ (fun z => (c:ℂ)*Complex.exp (z+a*I) + d) z by fun_prop).mul
      (((ht (other i)).analytic _ (sector T i hz).2).comp (f := fun z => z+a*I) (by fun_prop))
  suffices EqOn L U (Band 0 (π-a)) from fun _ hz => this hz
  let e := min (π-a) b / 2
  have h₁ : e < π-a := by unfold e; linarith [min_le_left (π-a) b,ha.2]
  have h₂ : e < b := by unfold e; linarith [min_le_right (π-a) b,hb.1]
  apply extend_band hL hU (show 0 < e from half_pos (lt_min (sub_pos.mpr ha.2) hb.1))
    (h := 0) le_rfl (by linarith)
  intro z hz
  obtain ⟨hz',hw⟩ := sector T i (z := z) ⟨hz.1,by linarith [hz.2]⟩
  have hf : 0 < (T.farQ i * Complex.exp z).im := by
    rw [Triangle.farQ, Triangle.turnQ, ← cis_pi_sub, cis, ← Complex.exp_add]
    apply exp_im_pos
    simp only [Band, mem_ofPred_eq, Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
    change π-b + z.im ∈ _
    constructor <;> linarith [hz.1,hz.2,hb.2]
  have hfar := far_vanish hp hR hG i _ (exp_im_pos hz') hf
  have ht₁ := (ht i).at_point hz'
  have ht₂ := (ht (other i)).at_point hw
  have hd' := Complex.continuous_ofReal.continuousAt.tendsto.comp hd
  have hc' := Complex.continuous_ofReal.continuousAt.tendsto.comp hc
  have hleft := (((hc'.mul_const (Complex.exp z)).sub hd').mul ht₁).sub
    (((hc'.mul_const (Complex.exp (z+a*I))).add hd').mul ht₂)
  have hright := (hd'.sub (hc'.mul_const (T.farQ i * Complex.exp z))).mul hfar
  rw [mul_zero] at hright
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique hleft
  refine hright.congr' (Eventually.of_forall fun n => ?_)
  have he := (hp n).equation i (exp (X n) * Complex.exp z)
  simp only [mismatch, leg, mul_left_comm (T.turnQ i), T.q_exp] at he
  simp only [zoom, Function.comp_apply, Complex.ofReal_mul, a]
  linear_combination - (δ n : ℂ) / (G n : ℂ) * he

lemma zoom_real (hp : ∀ n, Packet T (R n) (F n))
    (ht : ∀ i, Limit l (fun n => zoom (F n i) (X n) (G n)) (H i))
    (i) (z : ℂ) (hz : z ∈ Band 0 π) : H i (π*I + conj z) = conj (H i z) := by
  have hw : (π:ℂ)*I + conj z ∈ Band 0 π := by
    simp [Band]; constructor <;> linarith [hz.1,hz.2]
  apply tendsto_nhds_unique ((ht i).at_point hw)
  refine (Complex.continuous_conj.continuousAt.tendsto.comp ((ht i).at_point hz)).congr'
    (Eventually.of_forall fun n => ?_)
  simp only [zoom, Function.comp_apply, map_div₀, Complex.conj_ofReal, ← (hp n).real,
    map_mul, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_conj, neg_one_mul, mul_neg]

end TriangleTrace
