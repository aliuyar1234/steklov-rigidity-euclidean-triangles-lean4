module

public import TriangleTrace.Score
public import Mathlib.Basic.Complex.Basic

/-! Real and imaginary parts of the averaged contour equations. A single
same-side value and the three equations determine all six kernel means. -/

@[expose] public section
noncomputable section
open Real
open scoped ComplexConjugate

namespace TriangleTrace

def base (a b c : ℝ) := log π - log (sineSum a b c) + f a + f b + f c + psi 1 / 2

def ct (x : ℝ) := cos (π * x) / sin (π * x)

variable {a b c cc bc ca : ℝ}

def ray (a : ℝ) : ℂ := -((cos (π * a) : ℂ) + (sin (π * a) : ℂ) * Complex.I)

/-- The directed integral of F' over the negative real axis, multiplied by H. -/
def edge (a b : ℝ) : ℂ := (sin (π * b) : ℂ) * ray a

/-- Average of the three boundary values in the contour integral, scaled by H.
`cc, bc, ca` are the real kernel means for a second point on side c. -/
def balance (a b c cc bc ca : ℝ) : ℂ :=
  let p := ((π / 2 : ℝ) : ℂ) * Complex.I
  edge a b * (bc + p * (1 + a)) + (sin (π * c) : ℂ) * (cc + p) +
    conj (edge b a) * (ca + p * (1 - b))

lemma sin_last (h : Angles a b c) :
    sin (π * c) = sin (π * a) * cos (π * b) + cos (π * a) * sin (π * b) := by
  rw [show π * c = π - (π * a + π * b) by linear_combination π * h.sum, sin_pi_sub, sin_add]

lemma cos_last (h : Angles a b c) :
    cos (π * c) = sin (π * a) * sin (π * b) - cos (π * a) * cos (π * b) := by
  rw [show π * c = π - (π * a + π * b) by linear_combination π * h.sum, cos_pi_sub, cos_add,
    neg_sub]

lemma closure (h : Angles a b c) :
    edge a b + (sin (π * c) : ℂ) + conj (edge b a) = 0 := by
  apply Complex.ext <;> simp [edge, ray, sin_last h, -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring

private lemma cross (h : Angles a b c) :
    edge a b * edge b a = (sin (π * a) : ℂ) * sin (π * b) *
      (-(cos (π * c) : ℂ) + (sin (π * c) : ℂ) * Complex.I) := by
  apply Complex.ext <;>
    simp [edge, ray, sin_last h, cos_last h, -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring

private lemma norm_edge (a b : ℝ) :
    conj (edge b a) * edge b a = ((sin (π * a) ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [edge, ray, -Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_pow]
  · linear_combination sin (π * a) ^ 2 * sin_sq_add_cos_sq (π * b)
  · ring

private lemma projected (h : Angles a b c) (hz : balance a b c cc bc ca = 0) :
    sin (π * a) * sin (π * b) * sin (π * c) * (bc - cc) =
      π / 2 * (a * sin (π * a) * sin (π * b) * cos (π * c) + b * sin (π * a) ^ 2) := by
  let p := ((π / 2 : ℝ) : ℂ) * Complex.I
  have he : edge a b * edge b a * (bc - (cc : ℂ)) +
      (conj (edge b a) * edge b a) * (ca - (cc : ℂ)) +
      p * (a * (edge a b * edge b a) - b * (conj (edge b a) * edge b a)) = 0 := by
    change edge a b * (bc + p * (1 + a)) + (sin (π * c) : ℂ) * (cc + p) +
      conj (edge b a) * (ca + p * (1 - b)) = 0 at hz
    linear_combination edge b a * hz - edge b a * (cc + p) * closure h
  rw [cross h, norm_edge] at he
  have hi := congrArg Complex.im he
  simp [p, -Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_pow] at hi
  linear_combination hi

theorem mixed_closed (h : Angles a b c) (hz : balance a b c cc bc ca = 0) :
    bc = cc - π * (c - 1 / 2) * ct c + π / 2 * (b * ct b + c * ct c) := by
  have ha := sin_angle_pos h.first
  have hb := sin_angle_pos h.swap.first
  have hc := sin_angle_pos h.flip.swap.first
  have he : sin (π * b) * sin (π * c) * ((a + b) * ct c + b * ct b) =
      a * sin (π * b) * cos (π * c) + b * sin (π * a) := by
    rw [ct, ct, sin_last h.swap.flip]
    field_simp
    ring
  have hd : bc - cc = π / 2 * ((a + b) * ct c + b * ct b) := by
    apply mul_left_cancel₀ (show sin (π * a) * sin (π * b) * sin (π * c) ≠ 0 by positivity)
    rw [projected h hz]
    linear_combination -π / 2 * sin (π * a) * he
  linear_combination hd + π / 2 * ct c * h.sum

lemma reverse_balance (h : Angles a b c) (hz : balance a b c cc bc ca = 0) :
    balance b a c cc ca bc = 0 := by
  have hc := congrArg (conj : ℂ → ℂ) hz
  simp only [balance, map_zero, map_add, map_mul, map_sub, map_one, starRingEnd_self_apply,
    Complex.conj_ofReal, Complex.conj_I] at hc
  unfold balance
  linear_combination hc + 2 * (((π / 2 : ℝ) : ℂ) * Complex.I) * closure h.swap

end TriangleTrace
