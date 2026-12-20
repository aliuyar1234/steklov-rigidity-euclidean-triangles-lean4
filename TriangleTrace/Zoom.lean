module

public import TriangleTrace.Peak

/-! A peak cannot approach either horizontal edge of the strip. -/

@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology ComplexConjugate
open Complex (I)

namespace TriangleTrace
open Strip

variable {T : Triangle}

lemma Packet.edge_norm {R : ℝ} {F : Ray → ℂ → ℂ} (hp : Packet T R F)
    (i) {w : ℂ} (hw : 0 ≤ w.im) : ‖w-1‖ * ‖F i w‖ ≤
    (‖w‖+1) * (‖F (other i) (T.turnQ i*w)‖ + ‖F (other (back i)) (T.turnQ (back i)*conj w)‖) := by
  rw [← norm_mul, hp.edge, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [incoming, leg, norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using norm_add_le (T.turnQ i*w) 1) (norm_nonneg _)
  rw [norm_mul, Complex.norm_conj]
  refine (mul_le_of_le_one_left (norm_nonneg _) (travel_le hp.pos (T.len_pos _) hw)).trans ?_
  rw [incoming, leg, norm_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using norm_add_le (T.turnQ (back i)*conj w) 1)
    (norm_nonneg _)

lemma exp_lift (x y : ℝ) : Complex.exp (liftPoint x y) = exp x * cis y := by
  rw [liftPoint,Complex.exp_add,← Complex.ofReal_exp]; rfl

lemma lower_gap (x y : ℝ) : (exp x+1)*sin y ≤ 2*‖Complex.exp (liftPoint x y) - 1‖ := by
  let w := Complex.exp (liftPoint x y)
  have h₁ := Complex.im_le_norm (w-1)
  have h₂ := Complex.im_le_norm ((w-1)*conj (cis y))
  rw [Complex.sub_im,Complex.one_im, sub_zero, show w.im = exp x*sin y by
    rw [show w = _ from exp_lift x y, real_im, cis_sin]] at h₁
  rw [norm_mul, Complex.norm_conj, cis_norm,mul_one,sub_mul,one_mul,
    show w * conj (cis y) = exp x by rw [show w = _ from exp_lift x y, mul_assoc, cis_mul, mul_one],
    Complex.sub_im, Complex.ofReal_im, Complex.conj_im, cis_sin] at h₂
  change _ ≤ 2*‖w-1‖; linarith

namespace Peak

variable {n : ℕ} (p : Peak T (n+1))

def G := p.M * weight p.η p.X
def Z (i) := zoom (p.F i) p.X p.G

lemma mpos : 0 < p.M := lt_trans (by positivity) p.high
lemma gpos : 0 < p.G := mul_pos p.mpos (weight_pos' p.tilt.1.le _)
lemma ypos : p.Y ∈ Ioo (0:ℝ) π := ⟨p.lower.1,by linarith [pi_pos,p.lower.2]⟩

lemma scale : p.M ≤ p.G * exp p.X := by
  have h := weight_first p.tilt.1.le p.X
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)] at h
  rw [G, mul_assoc]; exact le_mul_of_one_le_right p.mpos.le h

lemma frequency : p.M/2 ≤ p.R * exp p.X := by
  have hy : liftPoint p.X p.Y ∈ Band 0 π := by simpa [Band] using p.ypos
  have hh := p.packet.bounded p.i _ (exp_im_pos hy).le
  have hs := Strip.sin_pos hy
  have ht := (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (n := 2) hs.le (sin_le_one _))).trans hh
  have hG : p.G ≤ 2*p.R := p.peak.trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  linarith [p.scale, mul_le_mul_of_nonneg_right hG (exp_pos p.X).le]

lemma lower_norm : 1 ≤ 2 * sin p.Y ^ 2 * ‖p.Z p.i (p.Y * I)‖ := by
  rw [Z,zoom,norm_div,Complex.norm_of_nonneg p.gpos.le,← mul_div_assoc,le_div_iff₀ p.gpos,
    one_mul, Complex.ofReal_exp, ← Complex.exp_add, mul_assoc]
  have h := p.peak
  rw [height,lift_im] at h
  exact h

lemma lower_near : 1 ≤ 4 * sin p.Y *
    (‖p.Z (other p.i) ((T.opening p.i+p.Y : ℝ)*I)‖ +
      ‖p.Z (other (back p.i)) ((T.opening (back p.i)-p.Y : ℝ)*I)‖) := by
  let w := Complex.exp (liftPoint p.X p.Y)
  let U := ‖p.F (other p.i) (T.turnQ p.i*w)‖ +
    ‖p.F (other (back p.i)) (T.turnQ (back p.i)*conj w)‖
  have hu : (exp p.X + 1)*sin p.Y * ‖p.F p.i w‖ ≤ 2*((exp p.X + 1)*U) := by
    have hw : 0 ≤ w.im := (exp_im_pos (z := liftPoint p.X p.Y) (by simpa [Band] using p.ypos)).le
    have hn := p.packet.edge_norm p.i hw
    rw [show ‖w‖ = exp p.X by simp [w, Complex.norm_exp]] at hn
    refine (mul_le_mul_of_nonneg_right (lower_gap _ _) (norm_nonneg _)).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn (by norm_num)
  have hs := sin_pos_of_pos_of_lt_pi p.ypos.1 p.ypos.2
  have ht : sin p.Y * ‖p.F p.i w‖ ≤ 2*U := by
    apply le_of_mul_le_mul_left _ (show 0 < exp p.X + 1 by positivity)
    linarith
  have h₁ : (exp p.X:ℂ) * cis (T.opening p.i+p.Y) = T.turnQ p.i*w := by
    rw [cis_add,mul_left_comm,Triangle.turnQ,← exp_lift]
  have h₂ : (exp p.X:ℂ) * cis (T.opening (back p.i)-p.Y) = T.turnQ (back p.i)*conj w := by
    rw [sub_eq_add_neg,cis_add,mul_left_comm,cis_neg,Triangle.turnQ, show w = _ from exp_lift _ _,
      map_mul, Complex.conj_ofReal]
  simp only [Z, zoom, ← cis.eq_def, h₁, h₂, norm_div, Complex.norm_of_nonneg p.gpos.le,
    ← add_div, ← mul_div_assoc]
  rw [le_div_iff₀ p.gpos,one_mul]
  have h := p.peak
  rw [height, lift_im] at h
  change p.G ≤ 2 * (sin p.Y ^ 2 * ‖p.F p.i w‖) at h
  change p.G ≤ 4 * sin p.Y * U
  linarith [mul_le_mul_of_nonneg_left ht hs.le]

lemma upper (i) (z) (hz : z ∈ Band 0 π) : sin z.im ^ 2 * ‖p.Z i z‖ ≤
    weight p.η (p.X+z.re) / weight p.η p.X := by
  have h := p.major i (p.X+z) (by simpa [Band] using hz)
  simp only [height, Complex.add_im, Complex.ofReal_im, zero_add, Complex.exp_add,
    ← Complex.ofReal_exp, Complex.add_re, Complex.ofReal_re] at h
  rw [Z, zoom, norm_div, Complex.norm_of_nonneg p.gpos.le, ← mul_div_assoc, div_le_iff₀ p.gpos,
    G, mul_left_comm, div_mul_cancel₀ _ (weight_pos' p.tilt.1.le _).ne']
  exact h

lemma limits (u : Ultrafilter ℕ) (P : ∀ n : ℕ, Peak T (n+1)) :
    ∃ H : Ray → ℂ → ℂ, ∀ i, Limit (u : Filter ℕ) (fun n => (P n).Z i) (H i) := by
  apply Classical.axiomOfChoice
  intro i
  apply compact u (C := 1) zero_le_one
  · intro n
    have hd := (P n).packet.entire i
    unfold Z zoom; fun_prop
  exact Eventually.of_forall fun n z hz => ((P n).upper i z hz).trans (by
    rw [one_mul,div_le_iff₀ (weight_pos' (P n).tilt.1.le _), mul_comm]
    exact weight_shift (P n).tilt.1.le _ _)

end Peak
end TriangleTrace
