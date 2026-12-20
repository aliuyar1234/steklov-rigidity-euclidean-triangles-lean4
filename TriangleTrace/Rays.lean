module

public import TriangleTrace.Normal
public import TriangleTrace.Density
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Index the outgoing rays by A+, A-, B+, B-, C+, C-. The other
ray at the same vertex and the reverse of the same edge are different
involutions. Lengths are fractions of the perimeter. -/

@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology ComplexConjugate
open Complex (I)

namespace TriangleTrace
open Strip

lemma cis_zero : cis 0 = 1 := by simp [cis]
lemma cis_neg (t : ℝ) : cis (-t) = conj (cis t) := by simp [cis, ← Complex.exp_conj]
lemma cis_pi_sub (t : ℝ) : cis (π-t) = -conj (cis t) := by
  rw [sub_eq_add_neg, cis_add, cis_neg, show cis π = -1 from Complex.exp_pi_mul_I, neg_one_mul]
lemma cis_ne (t : ℝ) : cis t ≠ 0 := Complex.exp_ne_zero _
lemma cis_mul (t : ℝ) : cis t * conj (cis t) = 1 := by
  rw [← cis_neg, ← cis_add, add_neg_cancel, cis_zero]
lemma cis_sin (t : ℝ) : (cis t).im = sin t := Complex.exp_ofReal_mul_I_im t
lemma cis_cont : Continuous cis := by unfold cis; fun_prop

abbrev Ray := Fin 6
def other : Ray → Ray := ![1,0,3,2,5,4]
def back : Ray → Ray := ![3,4,5,0,1,2]

@[simp] lemma other_other (i) : other (other i) = i := by fin_cases i <;> rfl
@[simp] lemma back_back (i) : back (back i) = i := by fin_cases i <;> rfl

namespace Triangle

variable (T : Triangle)

def len : Ray → ℝ := ![T.mC,T.mB,T.mA,T.mC,T.mB,T.mA]
def part : Ray → ℝ := ![T.a,T.a,T.b,T.b,T.c,T.c]
def opening (i : Ray) := π*T.part i
def turnQ (i : Ray) := cis (T.opening i)
def farQ (i : Ray) := -conj (T.turnQ (back i))

@[simp] lemma len_back (i) : T.len (back i) = T.len i := by fin_cases i <;> rfl
@[simp] lemma part_other (i) : T.part (other i) = T.part i := by fin_cases i <;> rfl
@[simp] lemma opening_other (i) : T.opening (other i) = T.opening i := by simp [opening]
@[simp] lemma turnQ_other (i) : T.turnQ (other i) = T.turnQ i := by simp [turnQ]
@[simp] lemma turnQ_norm (i) : ‖T.turnQ i‖ = 1 := cis_norm _
@[simp] lemma farQ_norm (i) : ‖T.farQ i‖ = 1 := by simp [farQ]

lemma len_pos (i) : 0 < T.len i := by
  fin_cases i <;> first | exact T.mA_pos | exact T.mB_pos | exact T.mC_pos

lemma part_mem (i) : T.part i ∈ Ioo (0:ℝ) 1 := by
  fin_cases i <;> first | exact T.angles.first | exact T.angles.swap.first | exact T.angles.flip.swap.first

lemma opening_mem (i) : T.opening i ∈ Ioo (0:ℝ) π :=
  ⟨mul_pos pi_pos (T.part_mem i).1, mul_lt_of_lt_one_right pi_pos (T.part_mem i).2⟩

lemma q_im (i) : 0 < (T.turnQ i).im := by
  rw [turnQ, cis_sin]; exact sin_pos_of_pos_of_lt_pi (T.opening_mem i).1 (T.opening_mem i).2

lemma far_im (i) : 0 < (T.farQ i).im := by simpa [farQ] using T.q_im (back i)

lemma q_exp (i) (z : ℂ) : T.turnQ i * Complex.exp z = Complex.exp (z+T.opening i*I) := by
  rw [Complex.exp_add, mul_comm]; rfl

end Triangle

def travel (R m : ℝ) (w : ℂ) := Complex.exp (I*R*m*w)

lemma travel_norm (R m : ℝ) (w : ℂ) : ‖travel R m w‖ = exp (-(R*m*w.im)) := by
  simp [travel, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma travel_one (R m : ℝ) : travel R m 1 = cis (R*m) := by
  unfold travel cis; push_cast; congr 1; ring

lemma travel_le {R m : ℝ} {w : ℂ} (hR : 0 < R) (hm : 0 < m) (hw : 0 ≤ w.im) :
    ‖travel R m w‖ ≤ 1 := by rw [travel_norm, exp_le_one_iff]; exact neg_nonpos.mpr (by positivity)

def leg (F : ℂ → ℂ) (w : ℂ) := (w+1) * F w

def mismatch (T : Triangle) (F : Ray → ℂ → ℂ) (i : Ray) (w : ℂ) :=
  (w-1)*F i w - leg (F (other i)) (T.turnQ i * w)

/-- Necessary equations for an edge transform. The two estimates are
just Cauchy-Schwarz against an exponential on a finite interval. -/
structure Packet (T : Triangle) (R : ℝ) (F : Ray → ℂ → ℂ) : Prop where
  pos : 0 < R
  entire : ∀ i, Differentiable ℂ (F i)
  real : ∀ i w, F i (-conj w) = conj (F i w)
  bounded : ∀ i (w : ℂ), 0 ≤ w.im → ‖F i w‖ ≤ R
  decay : ∀ i (w : ℂ), 0 < w.im → ‖F i w‖^2 * w.im ≤ R
  equation : ∀ i w, mismatch T F i w = travel R (T.len i) w *
    ((1 - T.farQ i * w) * F (other (back i)) (T.farQ i * w))

namespace Strip

lemma exp_im_pos {z : ℂ} (hz : z ∈ Band 0 π) : 0 < (Complex.exp z).im := by
  rw [Complex.exp_im]; exact mul_pos (exp_pos _) (sin_pos hz)

lemma log_mem {w : ℂ} (hw : 0 < w.im) : Complex.log w ∈ Band 0 π := by
  simp only [Band, mem_ofPred_eq, Complex.log_im]
  exact ⟨lt_of_le_of_ne' (Complex.arg_nonneg_iff.mpr hw.le)
    (fun he => hw.ne' (Complex.arg_eq_zero_iff.mp he).2), Complex.arg_lt_pi_iff.mpr (.inr hw.ne')⟩

def zoom (F : ℂ → ℂ) (X M : ℝ) (z : ℂ) := F (exp X * Complex.exp z) / M

lemma Limit.interior {l : Filter ℕ} {F : ℕ → ℂ → ℂ} {M : ℕ → ℝ} {H : ℂ → ℂ}
    (h : Limit l (fun n => zoom (F n) 0 (M n)) H) {w : ℂ} (hw : 0 < w.im)
    {v : ℕ → ℂ} (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun n => F n (v n) / M n) l (𝓝 (H (Complex.log w))) := by
  have ht := Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (.inr hw.ne'))
  refine (h.moving _ (log_mem hw) _ (ht.continuousAt.tendsto.comp hv)).congr' ?_
  filter_upwards [hv.eventually_ne (show w ≠ 0 by intro he; simp [he] at hw)] with n hn
  simp [zoom, Complex.exp_log hn]

end Strip
end TriangleTrace
