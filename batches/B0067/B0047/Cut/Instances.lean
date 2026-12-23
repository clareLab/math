module

public import B0047.Cut.Contraction

@[expose] public section

namespace B0047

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
