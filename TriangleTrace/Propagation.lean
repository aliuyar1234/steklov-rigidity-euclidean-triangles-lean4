module

public import TriangleTrace.Channels

/-! The two endpoint terms are related by reversal and complex
conjugation. Testing at 1 and at 1+i/R separates them even though the
unscaled transforms need not converge at 1. -/

@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology ComplexConjugate
open Complex (I)

namespace TriangleTrace
open Strip

def incoming (T : Triangle) (F : Ray → ℂ → ℂ) (i : Ray) (w : ℂ) :=
  leg (F (other i)) (T.turnQ i * w)

variable {T : Triangle} {R : ℝ} {F : Ray → ℂ → ℂ}

lemma Packet.edge (hp : Packet T R F) (i : Ray) (w : ℂ) :
    (w-1)*F i w = incoming T F i w +
      travel R (T.len i) w * conj (incoming T F (back i) (conj w)) := by
  have he := hp.equation i w
  unfold mismatch at he
  unfold incoming leg
  rw [map_mul, ← hp.real, map_mul, starRingEnd_self_apply, map_add, map_one, map_mul,
    starRingEnd_self_apply]
  unfold Triangle.farQ at he
  rw [neg_mul, sub_neg_eq_add, add_comm (1:ℂ)] at he
  exact (sub_eq_iff_eq_add'.mp he)

lemma Packet.propagate (hp : Packet T R F) (i : Ray) :
    incoming T F i 1 + cis (R*T.len i) * conj (incoming T F (back i) 1) = 0 := by
  simpa [travel_one] using (hp.edge i 1).symm

lemma Triangle.q_log (T : Triangle) (i : Ray) : Complex.log (T.turnQ i) = T.opening i * I := by
  apply Complex.log_exp
  · simpa using (neg_lt_zero.mpr pi_pos).trans (T.opening_mem i).1
  simpa using (T.opening_mem i).2.le

variable {l : Filter ℕ} {F : ℕ → Ray → ℂ → ℂ} {H : Ray → ℂ → ℂ} {R G : ℕ → ℝ}

lemma input_limit (ht : ∀ i, Limit l (fun n => zoom (F n i) 0 (G n)) (H i))
    (i : Ray) {w : ℕ → ℂ} (hw : Tendsto w l (𝓝 1)) :
    Tendsto (fun n => incoming T (F n) i (w n) / G n) l (𝓝 (amplitude T H i)) := by
  have hw' := hw.const_mul (T.turnQ i)
  rw [mul_one] at hw'
  have hh := (ht (other i)).interior (T.q_im i) hw'
  rw [T.q_log] at hh
  simpa only [amplitude, incoming, leg, mul_div_assoc] using (hw'.add_const 1).mul hh

lemma input_limit_one (ht : ∀ i, Limit l (fun n => zoom (F n i) 0 1) (H i))
    (i : Ray) {w : ℕ → ℂ} (hw : Tendsto w l (𝓝 1)) :
    Tendsto (fun n => incoming T (F n) i (w n)) l (𝓝 (amplitude T H i)) := by
  simpa using input_limit (T := T) ht i hw

lemma response (hp : ∀ n, Packet T (R n) (F n))
    (ht : ∀ i, Limit l (fun n => zoom (F n i) 0 (G n)) (H i))
    (i : Ray) {w : ℕ → ℂ} (hw : Tendsto w l (𝓝 1)) {d : ℂ}
    (hd : Tendsto (fun n => travel (R n) (T.len i) (w n)) l (𝓝 d)) :
    Tendsto (fun n => (w n - 1) * F n i (w n) / G n) l
      (𝓝 (amplitude T H i + d * conj (amplitude T H (back i)))) := by
  have hw' := Complex.continuous_conj.continuousAt.tendsto.comp hw
  rw [map_one] at hw'
  have hb := Complex.continuous_conj.continuousAt.tendsto.comp (input_limit (T := T) ht (back i) hw')
  refine ((input_limit (T := T) ht i hw).add (hd.mul hb)).congr' (Eventually.of_forall fun n => ?_)
  simp only [(hp n).edge, Function.comp_apply, add_div, mul_div_assoc, map_div₀, Complex.conj_ofReal]

variable [l.NeBot]

lemma propagation (hp : ∀ n, Packet T (R n) (F n))
    (ht : ∀ i, Limit l (fun n => zoom (F n i) 0 (G n)) (H i))
    (i : Ray) {d : ℂ} (hd : Tendsto (fun n => cis (R n * T.len i)) l (𝓝 d)) :
    amplitude T H i + d * conj (amplitude T H (back i)) = 0 := by
  have h := response hp ht i tendsto_const_nhds (d := d) (by simpa only [travel_one] using hd)
  simp only [sub_self, zero_mul, zero_div] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

lemma physical (hp : ∀ n, Packet T (R n) (F n)) (hr : Tendsto R l atTop)
    (ht : ∀ i, Limit l (fun n => zoom (F n i) 0 (G n)) (H i)) (hg : ∀ᶠ n in l, 1 ≤ G n)
    (i : Ray) :
    let a := amplitude T H;
    -conj (a i) = -I * C (T.part i) * a i + S (T.part i) * a (other i) ∧
      (a i = 0 → a (other i) = 0 → ∀ z ∈ Band 0 π, H i z = 0) := by
  have hs : Shift T 1 1 H := limit_shift (X := fun _ => 0) hp (by simpa using hr)
    (by simpa using hg) ht tendsto_const_nhds (by simp)
  exact hs.scatter (fun j => (ht j).analytic) (fun j => (ht j).growth)
    (zoom_real (X := fun _ => 0) hp ht) i

lemma overload {u : Ultrafilter ℕ} (hp : ∀ n, Packet T (R n) (F n))
    (hr : Tendsto R (u : Filter ℕ) atTop) (hg : Tendsto G (u : Filter ℕ) atTop)
    (ht : ∀ i, Limit (u : Filter ℕ) (fun n => zoom (F n i) 0 (G n)) (H i))
    (i : Ray) : ∀ z ∈ Band 0 π, H i z = 0 := by
  have hz (j : Ray) : amplitude T H j = 0 := by
    let m := T.len j
    let w (n : ℕ) := 1 + I / R n
    have hw : Tendsto w (u : Filter ℕ) (𝓝 1) := by
      simpa [w,div_eq_mul_inv] using
        (((Complex.continuous_ofReal.continuousAt.tendsto.comp hr.inv_tendsto_atTop).const_mul I).const_add 1)
    obtain ⟨d,-,hd⟩ := cis_limit u (fun n => R n * m)
    have he := propagation hp ht j hd
    have hv : Tendsto (fun n => travel (R n) m (w n)) (u : Filter ℕ) (𝓝 (Complex.exp (-m) * d)) := by
      refine (hd.const_mul _).congr' (Eventually.of_forall fun n => ?_)
      have h := Complex.ofReal_ne_zero.mpr (hp n).pos.ne'
      change Complex.exp (-m) * cis (R n * m) = travel (R n) m (w n)
      simp only [travel, cis, ← Complex.exp_add, w, Complex.ofReal_mul]
      congr 1; field_simp; linear_combination - (m:ℂ) * Complex.I_sq
    have hl : Tendsto (fun n => (w n - 1) * F n j (w n) / G n) (u : Filter ℕ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg.inv_tendsto_atTop
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [hg.eventually (eventually_gt_atTop 0)] with n hn
      have h := (hp n).pos
      rw [norm_div, Complex.norm_of_nonneg hn.le, Pi.inv_apply, ← one_div, div_le_div_iff_of_pos_right hn, norm_mul,
        show w n - 1 = I / (R n : ℂ) by unfold w; ring, norm_div, Complex.norm_I,
        Complex.norm_of_nonneg h.le, div_mul_eq_mul_div, one_mul, div_le_one h]
      exact (hp n).bounded _ _ (by simp [w, Complex.div_im]; positivity)
    have hx := tendsto_nhds_unique (response hp ht j hw hv) hl
    have hne : 1 - Complex.exp (-(m:ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
      exact sub_ne_zero.mpr (by exact_mod_cast (exp_lt_one_iff.mpr (neg_lt_zero.mpr (T.len_pos j))).ne')
    apply mul_left_cancel₀ hne
    linear_combination hx - Complex.exp (-(m:ℂ)) * he
  exact (physical hp hr ht (hg.eventually (eventually_ge_atTop 1)) i).2 (hz i) (hz _)

end TriangleTrace
