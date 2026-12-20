module

public import TriangleTrace.Rays
public import TriangleTrace.Vanishing

/-! The symmetric matrix D⁻¹ − S on the incoming amplitudes. Its six
coordinates are ordered by vertex, not by side. The determinant formula
is polynomial, so it includes vanishing reflection or transmission. -/

@[expose] public section
noncomputable section
open Filter Real
open scoped Topology ComplexConjugate Matrix
open Complex (I)

namespace TriangleTrace

def phaseAt (t m : ℝ) := cis (-(t*m))

lemma phaseAt_add (t a b : ℝ) : phaseAt t a * phaseAt t b = phaseAt t (a+b) := by
  rw [phaseAt,phaseAt,phaseAt,← cis_add,mul_add,neg_add]

private lemma phase_pair (t a b : ℝ) (h : a+b = 1) :
    phaseAt t a ^ 2 + phaseAt t b ^ 2 = 2 * cis (-t) * wave a t := by
  rw [wave, mul_comm (2:ℂ),mul_assoc,Complex.ofReal_cos,Complex.two_cos,← Complex.ofReal_neg,
    ← cis.eq_def,← cis.eq_def,mul_add,← cis_add,← cis_add,phaseAt,phaseAt,sq,sq,← cis_add,← cis_add]
  congr 2
  · ring
  linear_combination -2*t*h

private lemma vertex_det (a : ℝ) : (I * C a)^2 - (-(S a:ℂ))^2 = -1 := by
  rw [mul_pow,Complex.I_sq,neg_sq]
  have h : (C a:ℂ)^2 + (S a:ℂ)^2 = 1 := by exact_mod_cast cos_sq_add_sin_sq (π/(2*a))
  linear_combination -h

open Matrix in
set_option maxHeartbeats 1200000 in
private lemma expansion (a b c A B C x y z : ℂ) :
    Matrix.det !![a,A,0,z,0,0; A,a,0,0,y,0; 0,0,b,B,0,x;
                  z,0,B,b,0,0; 0,y,0,0,c,C; 0,0,x,0,C,c] =
    (a^2-A^2)*(b^2-B^2)*(c^2-C^2) - z^2*a*b*(c^2-C^2)
      - y^2*a*c*(b^2-B^2) - x^2*b*c*(a^2-A^2) + z^2*y^2*b*c
      + z^2*x^2*a*c + y^2*x^2*a*b - x^2*y^2*z^2 - 2*x*y*z*A*B*C := by
  simp [det_succ_row_zero (n:=5),Fin.sum_univ_six]
  simp [det_succ_row_zero (n:=4),Fin.sum_univ_five, Fin.succAbove]
  simp [det_succ_row_zero (n:=3),Fin.sum_univ_four, Fin.succAbove]
  simp [det_fin_three, Fin.succAbove]
  ring

namespace Triangle

variable (T : Triangle)

def graph (p : ℝ → ℂ) : Matrix Ray Ray ℂ := Matrix.of fun i j =>
  if j = i then I * C (T.part i) else if j = other i then -(S (T.part i):ℂ)
  else if j = back i then p (T.len i) else 0

lemma graph_action (p : ℝ → ℂ) (v : Ray → ℂ) (i : Ray) :
    (T.graph p *ᵥ v) i = I * C (T.part i) * v i - S (T.part i) * v (other i) +
      p (T.len i) * v (back i) := by
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_six,graph,other,back] <;> ring

lemma graph_det (p : ℝ → ℂ) :
    let x := p T.mA
    let y := p T.mB
    let z := p T.mC
    (T.graph p).det = -(1 + (x*y*z)^2 + C T.b * (C T.c:ℂ) * (x^2 + (y*z)^2) +
      C T.a * (C T.c:ℂ) * (y^2 + (x*z)^2) + C T.a * (C T.b:ℂ) * (z^2 + (x*y)^2) -
      2 * (x*y*z) * S T.a * S T.b * S T.c) := by
  let a := I * C T.a
  let b := I * C T.b
  let c := I * C T.c
  let A := -(S T.a:ℂ)
  let B := -(S T.b:ℂ)
  let D := -(S T.c:ℂ)
  let x := p T.mA
  let y := p T.mB
  let z := p T.mC
  have h : T.graph p = !![a,A,0,z,0,0; A,a,0,0,y,0; 0,0,b,B,0,x;
                          z,0,B,b,0,0; 0,y,0,0,c,D; 0,0,x,0,D,c] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  dsimp only
  rw [h,expansion,vertex_det T.a,vertex_det T.b,vertex_det T.c]
  have hp (r s : ℝ) : I * C r * (I * C s) = -(C r * (C s:ℂ)) := by
    linear_combination (C r:ℂ) * C s * Complex.I_sq
  dsimp only [a,b,c,A,B,D,x,y,z]
  simp only [mul_assoc _ (I * C _ : ℂ) (I * C _ : ℂ),hp]
  ring

theorem characteristic_det (t : ℝ) :
    (T.graph (phaseAt t)).det = -(2 * cis (-t) * characteristic T.a T.b T.c t) := by
  have ha : side T.a T.b T.c = T.mA := by linarith [SC.cut₁ T.angles,T.cut₁]
  have hb : side T.b T.a T.c = T.mB := (SC.cut₀ T.angles).symm.trans T.cut₀
  have hc : side T.c T.a T.b = T.mC := by
    have h : ¬Collinear ℝ {T.r, T.p, T.q} := by rw [Set.insert_comm,Set.pair_comm]; exact T.nondeg
    rw [mC, eq_div_iff T.pos.ne', mul_comm,
      show T.L = perimeter T.r T.p T.q by unfold L perimeter; ring]
    exact opposite_length h
  have hsum : T.mA + T.mB + T.mC = 1 := by linarith [T.full]
  have h₀ : 1 + phaseAt t 1 ^ 2 = 2 * cis (-t) * cos t := by
    simpa [TriangleTrace.wave,show phaseAt t 0 = 1 by simp [phaseAt,cis_zero]] using
      phase_pair t 0 1 (by norm_num)
  have h₁ : phaseAt t 1 = cis (-t) := by simp [phaseAt]
  simp only [graph_det,phaseAt_add,hsum,h₀,phase_pair t T.mA _ (by linarith : T.mA+(T.mB+T.mC)=1),
    phase_pair t T.mB _ (by linarith : T.mB+(T.mA+T.mC)=1),
    phase_pair t T.mC _ (by linarith : T.mC+(T.mA+T.mB)=1),characteristic,ha,hb,hc,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
  rw [h₁]
  ring

end Triangle
end TriangleTrace
