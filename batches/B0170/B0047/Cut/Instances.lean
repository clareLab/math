module

public import B0047.Cut.Closure
public import B0047.Cut.Contraction

@[expose] public section

namespace B0047

def mmiMap (x : Fin 3 → Bool) : Fin 4 → Bool :=
  ![x 0 && x 2 && !x 1, x 0 && x 1 && !x 2, x 1 && x 2 && !x 0, x 0 || x 1 || x 2]

section General

variable {L : Type} [Fintype L] [DecidableEq L]

theorem subadditive {t : Finset L → ℝ} (ht : IsMinCutTable t) (X Y : Finset L) :
    t (X ∪ Y) ≤ t X + t Y := by
  have hc : ∀ x x' : Fin 2 → Bool,
      ∑ j : Fin 1, 1 * (if (x 0 || x 1) = (x' 0 || x' 1) then 0 else 1) ≤
        ∑ i : Fin 2, 1 * (if x i = x' i then 0 else 1) := by
    decide +kernel
  have hbd : ∀ p, (fun (x : Fin 2 → Bool) (_ : Fin 1) => x 0 || x 1)
      (fun i => decide (p ∈ ![X, Y] i)) = fun j => decide (p ∈ ![X ∪ Y] j) := by
    intro p
    funext j
    fin_cases j
    by_cases hX : p ∈ X <;> by_cases hY : p ∈ Y <;> simp_all
  have h := le_of_contraction ![X, Y] ![X ∪ Y] (fun _ => 1) (fun _ => 1)
    (fun x _ => x 0 || x 1) hbd hc ht
  simpa [Fin.sum_univ_two] using h

theorem mmi {t : Finset L → ℝ} (ht : IsMinCutTable t) {X Y Z : Finset L} (hXY : Disjoint X Y)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    t X + t Y + t Z + t (X ∪ Y ∪ Z) ≤ t (X ∪ Y) + t (Y ∪ Z) + t (X ∪ Z) := by
  have hc : ∀ x x' : Fin 3 → Bool,
      ∑ j : Fin 4, 1 * (if mmiMap x j = mmiMap x' j then 0 else 1) ≤
        ∑ i : Fin 3, 1 * (if x i = x' i then 0 else 1) := by
    decide +kernel
  have hbd : ∀ p, mmiMap (fun i => decide (p ∈ ![X ∪ Y, Y ∪ Z, X ∪ Z] i)) =
      fun j => decide (p ∈ ![X, Y, Z, X ∪ Y ∪ Z] j) := by
    intro p
    have h1 : ¬ (p ∈ X ∧ p ∈ Y) := fun h => Finset.disjoint_left.mp hXY h.1 h.2
    have h2 : ¬ (p ∈ X ∧ p ∈ Z) := fun h => Finset.disjoint_left.mp hXZ h.1 h.2
    have h3 : ¬ (p ∈ Y ∧ p ∈ Z) := fun h => Finset.disjoint_left.mp hYZ h.1 h.2
    funext j
    fin_cases j <;> by_cases hX : p ∈ X <;> by_cases hY : p ∈ Y <;> by_cases hZ : p ∈ Z <;>
      simp_all [mmiMap]
  have h := le_of_contraction ![X ∪ Y, Y ∪ Z, X ∪ Z] ![X, Y, Z, X ∪ Y ∪ Z] (fun _ => 1)
    (fun _ => 1) mmiMap hbd hc ht
  simp [Fin.sum_univ_four, Fin.sum_univ_three] at h
  rw [Finset.union_assoc]
  linarith

end General

theorem isHEI_ineq4 : IsHolographicEntropyInequality ineq4 := by
  refine ⟨⟨fun s t => ?_, fun c t => ?_⟩, fun t ht => ?_⟩
  · simp only [ineq4, mutualInfo, tripartiteInfo, Pi.add_apply]
    ring
  · simp only [ineq4, mutualInfo, tripartiteInfo, Pi.smul_apply, smul_eq_mul]
    ring
  · have d : ∀ a b : Party4, a ≠ b → Disjoint ({a} : Finset Party4) {b} :=
      fun a b h => Finset.disjoint_singleton.mpr h
    have s1 := subadditive ht {.B} {.C}
    have s2 := subadditive ht {.B} {.D}
    have s3 := subadditive ht {.B} {.E}
    have s4 := subadditive ht {.C} {.D}
    have s5 := subadditive ht {.C} {.E}
    have s6 := subadditive ht {.D} {.E}
    have s7 := subadditive ht {.A} {.B}
    have s8 := subadditive ht {.A} {.C}
    have s9 := subadditive ht {.A} {.D}
    have s10 := subadditive ht {.A} {.E}
    have m1 := mmi ht (d .B .C (by decide)) (d .B .D (by decide)) (d .C .D (by decide))
    have m2 := mmi ht (d .B .C (by decide)) (d .B .E (by decide)) (d .C .E (by decide))
    have m3 := mmi ht (d .B .D (by decide)) (d .B .E (by decide)) (d .D .E (by decide))
    have m4 := mmi ht (d .C .D (by decide)) (d .C .E (by decide)) (d .D .E (by decide))
    simp only [ineq4, mutualInfo, tripartiteInfo]
    linarith

def ineq5LeftSets : Fin 7 → Finset Party5 :=
  ![{.A, .B, .C}, {.A, .B, .D}, {.A, .B, .E}, {.A, .C, .D}, {.A, .D, .E}, {.B, .C, .E},
    {.B, .D, .E}]

def ineq5RightSets : Fin 9 → Finset Party5 :=
  ![{.A, .B}, {.A, .C}, {.A, .D}, {.B, .C}, {.B, .E}, {.D, .E}, {.A, .B, .C, .D},
    {.A, .B, .C, .E}, {.A, .B, .D, .E}]

def ineq5LeftCoeff (i : ℕ) : ℕ := if i = 0 then 2 else 1

def ineq5Contraction : List ℕ :=
  [0, 192, 64, 448, 128, 448, 192, 449, 64, 194, 320, 450, 192, 450, 448, 451,
    256, 448, 320, 450, 384, 449, 448, 451, 320, 450, 324, 454, 448, 451, 452, 455,
    128, 200, 192, 456, 384, 456, 448, 457, 192, 202, 448, 458, 448, 458, 449, 459,
    384, 192, 448, 448, 400, 448, 464, 449, 448, 194, 320, 450, 384, 450, 448, 451,
    256, 448, 320, 449, 384, 456, 448, 457, 320, 192, 324, 448, 448, 448, 452, 449,
    288, 320, 352, 448, 416, 448, 480, 449, 352, 448, 356, 452, 480, 449, 484, 453,
    384, 456, 448, 457, 400, 472, 464, 473, 448, 200, 320, 456, 384, 456, 448, 457,
    416, 448, 480, 449, 432, 464, 496, 465, 480, 192, 352, 448, 416, 448, 480, 449]

theorem ineq5Contraction_boundary : ∀ p : Party5, ∀ j : Fin 9,
    (ineq5Contraction.getD (enc fun i => decide (p ∈ ineq5LeftSets i)) 0).testBit j =
      decide (p ∈ ineq5RightSets j) := by
  decide +kernel

theorem ineq5Contraction_contracts : allBelow (fun m => allBelow (fun m' =>
    decide (wsum (fun _ => 1) (ineq5Contraction.getD m 0 ^^^ ineq5Contraction.getD m' 0) 9 ≤
      wsum ineq5LeftCoeff (m ^^^ m') 7)) (2 ^ 7)) (2 ^ 7) = true := by
  decide +kernel

theorem isHEI_ineq5 : IsHolographicEntropyInequality fun t => ineq5Left t - ineq5Right t := by
  refine ⟨⟨fun s t => ?_, fun c t => ?_⟩, fun t ht => ?_⟩
  · simp only [ineq5Left, ineq5Right, Pi.add_apply]
    ring
  · simp only [ineq5Left, ineq5Right, Pi.smul_apply, smul_eq_mul]
    ring
  · have h := le_of_contraction_bits ineq5LeftSets ineq5RightSets ineq5LeftCoeff (fun _ => 1)
      (fun m => ineq5Contraction.getD m 0) ineq5Contraction_boundary ineq5Contraction_contracts ht
    simp [Fin.sum_univ_succ, ineq5LeftSets, ineq5RightSets, ineq5LeftCoeff] at h
    simp only [ineq5Left, ineq5Right]
    linarith

end B0047
