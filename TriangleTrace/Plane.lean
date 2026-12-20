module

public import TriangleTrace.Recovery
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Geometry.Euclidean.Projection

/-! From equality of the geometric invariants to an affine isometry of the plane.
We construct it by successively matching the three vertices by reflections. -/

@[expose] public section
noncomputable section
open AffineSubspace EuclideanGeometry Real

namespace TriangleTrace

abbrev Plane := ℂ

def fraction (p q r : Plane) : ℝ := (∠ r p q) / π

def perimeter (p q r : Plane) := dist p q + dist q r + dist r p

variable {p q r s t u : Plane}

lemma plane_angles (h : ¬Collinear ℝ {p, q, r}) :
    Angles (fraction p q r) (fraction q r p) (fraction r p q) := by
  have h₁ : ¬Collinear ℝ {r, p, q} := by rwa [Set.insert_comm, Set.pair_comm]
  have h₂ : ¬Collinear ℝ {q, r, p} := by rwa [Set.pair_comm, Set.insert_comm]
  refine ⟨div_pos (angle_pos_of_not_collinear h₁) pi_pos,
    div_pos (angle_pos_of_not_collinear h) pi_pos, div_pos (angle_pos_of_not_collinear h₂) pi_pos,
    ?_⟩
  rw [fraction, fraction, fraction, ← add_div, ← add_div,
    angle_add_angle_add_angle_eq_pi q (ne₁₃_of_not_collinear h), div_self pi_ne_zero]

lemma opposite_length (h : ¬Collinear ℝ {p, q, r}) :
    perimeter p q r * side (fraction p q r) (fraction q r p) (fraction r p q) = dist q r := by
  have hs := (plane_angles h).sum_pos
  rw [side, ← mul_div_assoc, div_eq_iff hs.ne', perimeter, sineSum, fraction, fraction, fraction,
    mul_div_cancel₀ _ pi_ne_zero, mul_div_cancel₀ _ pi_ne_zero, mul_div_cancel₀ _ pi_ne_zero]
  linear_combination law_sin r p q - law_sin p q r

private lemma rotate (p q r : Plane) : perimeter q r p = perimeter p q r := by
  unfold perimeter
  ring

private lemma reverse (p q r : Plane) : fraction p r q = fraction p q r := by
  rw [fraction, fraction, angle_comm]

private lemma align {a b c : ℝ}
    (h : [a, b, c].Perm [fraction s t u, fraction t u s, fraction u s t]) :
    ∃ x y z, ({x, y, z} : Set Plane) = {s, t, u} ∧ perimeter x y z = perimeter s t u ∧
      a = fraction x y z ∧ b = fraction y z x ∧ c = fraction z x y := by
  have first : ∃ x y z, ({x, y, z} : Set Plane) = {s, t, u} ∧ perimeter x y z = perimeter s t u ∧
      a = fraction x y z ∧ [b, c].Perm [fraction y z x, fraction z x y] := by
    have hm := h.mem_iff.mp (show a ∈ [a, b, c] by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨s, t, u, rfl, rfl, rfl, h.cons_inv⟩
    · exact ⟨t, u, s, by rw [Set.pair_comm, Set.insert_comm], rotate .., rfl,
        (h.trans ((List.Perm.swap ..).trans (.cons _ (.swap ..)))).cons_inv⟩
    · exact ⟨u, s, t, by rw [Set.insert_comm, Set.pair_comm], (rotate t u s).trans (rotate ..),
        rfl, (h.trans ((List.Perm.cons _ (.swap ..)).trans (.swap ..))).cons_inv⟩
  obtain ⟨x, y, z, hset, hp, ha, hbc⟩ := first
  have hm := hbc.mem_iff.mp (show b ∈ [b, c] by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨x, y, z, hset, hp, ha, rfl, List.singleton_perm_singleton.mp hbc.cons_inv⟩
  · have hc : c = fraction y z x := List.singleton_perm_singleton.mp
      (hbc.trans (.swap ..)).cons_inv
    refine ⟨x, z, y, by rw [Set.pair_comm, hset], ?_, ha.trans (reverse ..).symm,
      reverse .., hc.trans (reverse ..).symm⟩
    rw [← hp, perimeter, perimeter, dist_comm x z, dist_comm z y, dist_comm y x]
    ring

private lemma fixes (F : Plane ≃ᵃⁱ[ℝ] Plane) (hd : dist p q = dist (F p) t) :
    reflection (perpBisector (F q) t) (F p) = F p := by
  rw [reflection_eq_self_iff, mem_perpBisector_iff_dist_eq, F.dist_map, hd]

private lemma match_vertices (hpq : dist p q = dist s t) (hqr : dist q r = dist t u)
    (hrp : dist r p = dist u s) : ∃ F : Plane ≃ᵃⁱ[ℝ] Plane, F p = s ∧ F q = t ∧ F r = u := by
  let F := reflection (perpBisector p s)
  have hF : F p = s := reflection_perpBisector_left p s
  let G := F.trans (reflection (perpBisector (F q) t))
  have hp : G p = s := by
    simp only [G, AffineIsometryEquiv.coe_trans, Function.comp_apply]
    rw [fixes F, hF]
    rw [hF, hpq]
  have hq : G q = t := by
    simp only [G, AffineIsometryEquiv.coe_trans, Function.comp_apply, reflection_perpBisector_left]
  refine ⟨G.trans (reflection (perpBisector (G r) u)), ?_⟩
  simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply, reflection_perpBisector_left,
    and_true]
  constructor
  · rw [fixes G, hp]
    rw [hp, dist_comm p r, hrp, dist_comm]
  · rw [fixes G, hq]
    rw [hq, hqr]

private lemma equal_opposite (h : ¬Collinear ℝ {p, q, r}) (h' : ¬Collinear ℝ {s, t, u})
    (hL : perimeter p q r = perimeter s t u) (ha : fraction p q r = fraction s t u)
    (hb : fraction q r p = fraction t u s) (hc : fraction r p q = fraction u s t) :
    dist q r = dist t u := by
  rw [← opposite_length h, ← opposite_length h', hL, ha, hb, hc]

/-- Geometric conclusion on actual open triangles. The hypotheses are equality of
perimeter, normalized characteristic polynomial and explicit angle score. -/
theorem triangle_rigidity (h : ¬Collinear ℝ {p, q, r}) (h' : ¬Collinear ℝ {s, t, u})
    (hL : perimeter p q r = perimeter s t u)
    (hp : characteristic (fraction p q r) (fraction q r p) (fraction r p q) =
      characteristic (fraction s t u) (fraction t u s) (fraction u s t))
    (hs : score (fraction p q r) (fraction q r p) (fraction r p q) =
      score (fraction s t u) (fraction t u s) (fraction u s t)) :
    ∃ F : Plane ≃ᵃⁱ[ℝ] Plane,
      F '' interior (convexHull ℝ {p, q, r}) = interior (convexHull ℝ {s, t, u}) := by
  obtain ⟨x, y, z, hset, hper, ha, hb, hc⟩ := align (recovery (plane_angles h) (plane_angles h') hp hs)
  have hx : ¬Collinear ℝ {x, y, z} := by rwa [hset]
  have hl := hL.trans hper.symm
  have hqr := equal_opposite h hx hl ha hb hc
  have hrp : dist r p = dist z x := equal_opposite (by rwa [Set.pair_comm, Set.insert_comm])
    (by rwa [Set.pair_comm, Set.insert_comm]) (by rw [rotate p, rotate x, hl]) hb hc ha
  have hpq : dist p q = dist x y := equal_opposite (by rwa [Set.insert_comm, Set.pair_comm])
    (by rwa [Set.insert_comm, Set.pair_comm]) (by rw [← rotate r, ← rotate z, hl]) hc ha hb
  obtain ⟨F, h₁, h₂, h₃⟩ := match_vertices hpq hqr hrp
  refine ⟨F, (F.toHomeomorph.image_interior _).trans ?_⟩
  congr 1
  refine (F.toAffineEquiv.toAffineMap.image_convexHull _).trans ?_
  change convexHull ℝ (F '' {p, q, r}) = _
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, h₁, h₂, h₃, hset]

end TriangleTrace
