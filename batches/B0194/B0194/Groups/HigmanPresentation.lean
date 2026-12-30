module

public import B0194.Groups.BaumslagSolitarAmalgam
public import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace B0194.BaumslagSolitar

open Monoid AmalgamatedProduct

variable {n : ℕ} {G : Type*} [Group G] {a b c d : G}

def segment (h : a⁻¹ * b * a = b ^ n) (k : b⁻¹ * c * b = c ^ n) :
    Amalgam n →* G :=
  PushoutI.lift (φ := cyclicMap n) (fun i => if i then lift k else lift h) (powers b) (by
    intro i
    apply MonoidHom.ext
    intro x
    cases i
    · change lift h (base n ^ x.toAdd) = b ^ x.toAdd
      rw [map_zpow, lift_base]
    change lift k (stable n ^ x.toAdd) = b ^ x.toAdd
    rw [map_zpow, lift_stable])

theorem segment_first (h : a⁻¹ * b * a = b ^ n) (k : b⁻¹ * c * b = c ^ n) :
    segment h k (endpoint n false) = a := by
  unfold endpoint factor segment
  rw [PushoutI.lift_of]
  exact lift_stable h

theorem segment_middle (h : a⁻¹ * b * a = b ^ n) (k : b⁻¹ * c * b = c ^ n) :
    segment h k (middle n) = b := by
  unfold middle factor segment
  rw [PushoutI.lift_of]
  exact lift_base h

theorem segment_last (h : a⁻¹ * b * a = b ^ n) (k : b⁻¹ * c * b = c ^ n) :
    segment h k (endpoint n true) = c := by
  unfold endpoint factor segment
  rw [PushoutI.lift_of]
  exact lift_base k

def cycleHom (h : a⁻¹ * b * a = b ^ n) (k : b⁻¹ * c * b = c ^ n)
    (l : c⁻¹ * d * c = d ^ n) (m : d⁻¹ * a * d = a ^ n) : Cycle n →* G :=
  PushoutI.lift (φ := edgeMap n) (fun i => if i then segment l m else segment h k)
    (CoprodI.lift fun j => powers (if j then c else a)) (by
      intro i
      apply CoprodI.ext_hom
      intro j
      apply MonoidHom.ext
      intro x
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, edgeMap_of, map_zpow,
        MonoidHom.comp_apply, CoprodI.lift_of]
      cases i <;> cases j <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ite_true, ite_false, segment_first, segment_last] <;> rfl)

def vertex (n : ℕ) : Fin 4 → Cycle n :=
  ![factor (edgeMap n) false (endpoint n false), factor (edgeMap n) false (middle n),
    factor (edgeMap n) true (endpoint n false), factor (edgeMap n) true (middle n)]

theorem cycleHom_vertex (h : a⁻¹ * b * a = b ^ n) (k : b⁻¹ * c * b = c ^ n)
    (l : c⁻¹ * d * c = d ^ n) (m : d⁻¹ * a * d = a ^ n) (i : Fin 4) :
    cycleHom h k l m (vertex n i) = ![a, b, c, d] i := by
  fin_cases i
  · change cycleHom h k l m (factor (edgeMap n) false (endpoint n false)) = a
    unfold cycleHom factor
    rw [PushoutI.lift_of]
    exact segment_first h k
  · change cycleHom h k l m (factor (edgeMap n) false (middle n)) = b
    unfold cycleHom factor
    rw [PushoutI.lift_of]
    exact segment_middle h k
  · change cycleHom h k l m (factor (edgeMap n) true (endpoint n false)) = c
    unfold cycleHom factor
    rw [PushoutI.lift_of]
    exact segment_first l m
  change cycleHom h k l m (factor (edgeMap n) true (middle n)) = d
  unfold cycleHom factor
  rw [PushoutI.lift_of]
  exact segment_middle l m

theorem endpoint_eq (n : ℕ) (b : Bool) :
    factor (edgeMap n) b (endpoint n true) =
      factor (edgeMap n) (!b) (endpoint n false) := by
  let x : Boundary := CoprodI.of (i := !b) (Multiplicative.ofAdd 1)
  have he := (PushoutI.of_apply_eq_base (edgeMap n) b x).trans
    (PushoutI.of_apply_eq_base (edgeMap n) (!b) x).symm
  have ht (i j : Bool) :
      edgeMap n i (CoprodI.of (i := j) (Multiplicative.ofAdd 1)) =
        endpoint n (if i then !j else j) := by
    rw [edgeMap_of]
    exact zpow_one _
  unfold x at he
  rw [ht, ht] at he
  cases b <;> exact he

theorem vertex_relation (n : ℕ) (i : Fin 4) :
    (vertex n i)⁻¹ * vertex n (i + 1) * vertex n i = vertex n (i + 1) ^ n := by
  let f := factor (edgeMap n)
  have h (b : Bool) :
      (f b (endpoint n false))⁻¹ * f b (middle n) * f b (endpoint n false) =
        f b (middle n) ^ n := by
    rw [← map_inv, ← map_mul, ← map_mul, first_relation, map_pow]
  have k (b : Bool) :
      (f b (middle n))⁻¹ * f (!b) (endpoint n false) * f b (middle n) =
        f (!b) (endpoint n false) ^ n := by
    unfold f
    rw [← endpoint_eq, ← map_inv, ← map_mul, ← map_mul, second_relation, map_pow]
  fin_cases i
  · exact h false
  · exact k false
  · exact h true
  exact k true

end B0194.BaumslagSolitar
