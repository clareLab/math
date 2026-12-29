module

public import B0184.Cost.Uncertainty

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem uncertainty_terms (hP : IsLaw P) (r s : Extension P) :
    condMutualInfo (coupleWeight r s) (fun ω => r.X ω.1) (fun ω => r.Y ω.1)
        (fun ω => (r.C ω.1, s.C ω.2)) +
      condMutualInfo (coupleWeight r s) (fun ω => r.X ω.1) (fun ω => r.Y ω.1)
        (fun ω => (r.C ω.1, s.D ω.2)) +
      condMutualInfo (coupleWeight r s) (fun ω => s.C ω.2) (fun ω => s.D ω.2)
        (fun ω => r.C ω.1) +
      condMutualInfo (coupleWeight r s) (fun ω => r.C ω.1) (fun ω => (r.X ω.1, r.Y ω.1))
        (fun ω => (s.C ω.2, s.D ω.2)) +
      condMutualInfo (coupleWeight r s) (fun ω => r.C ω.1) (fun ω => s.C ω.2)
        (fun ω => r.X ω.1) +
      condMutualInfo (coupleWeight r s) (fun ω => r.C ω.1) (fun ω => s.C ω.2)
        (fun ω => r.Y ω.1) +
      condMutualInfo (coupleWeight r s) (fun ω => r.C ω.1) (fun ω => s.D ω.2)
        (fun ω => r.X ω.1) +
      condMutualInfo (coupleWeight r s) (fun ω => r.C ω.1) (fun ω => s.D ω.2)
        (fun ω => r.Y ω.1) = r.costE + s.costT - M P := by
  let ν := coupleWeight r s
  have hν : IsLaw ν := isLaw_coupleWeight r s
  let X' : r.Ω × s.Ω → A := fun ω => r.X ω.1
  let Y' : r.Ω × s.Ω → B := fun ω => r.Y ω.1
  let W' : r.Ω × s.Ω → ℕ := fun ω => r.C ω.1
  let C' : r.Ω × s.Ω → ℕ := fun ω => s.C ω.2
  let D' : r.Ω × s.Ω → ℕ := fun ω => s.D ω.2
  have eE : r.costE = costEOf ν X' Y' W' := by
    rw [Extension.costE_eq]
    simp only [costEOf]
    rw [condMutualInfo_couple_fst r s, condMutualInfo_couple_fst r s,
      condMutualInfo_couple_fst r s]
  have eT : s.costT = costTOf ν X' Y' C' D' := by
    have hsupp : ∀ ω, 0 < ν ω → X' ω = s.X ω.2 ∧ Y' ω = s.Y ω.2 := fun ω h => by
      have := coupleWeight_support r s h
      simp only [Prod.mk.injEq] at this
      exact this
    rw [Extension.costT_eq]
    simp only [costTOf]
    rw [condMutualInfo_congr_support hν.1 (fun ω h => (hsupp ω h).1) (fun ω h => (hsupp ω h).2)
        (fun _ _ => rfl) (h := C'),
      condMutualInfo_congr_support hν.1 (fun ω h => (hsupp ω h).1) (fun ω h => (hsupp ω h).2)
        (fun _ _ => rfl) (h := D'),
      condMutualInfo_couple_snd r s, condMutualInfo_couple_snd r s, mutualInfo_couple_snd r s]
  have eM : M P = mutualInfo ν X' Y' := by
    rw [mutualInfo_couple_fst r s, r.mutualInfo_source hP]
  let v : Fin 5 → r.Ω × s.Ω → ℕ := ![W', fun ω => code (X' ω), fun ω => code (Y' ω), C', D']
  have d0 : Determines v {0} W' := determines_eq fun _ => rfl
  have d1 : Determines v {1} X' := determines_code fun _ => rfl
  have d2 : Determines v {2} Y' := determines_code fun _ => rfl
  have d3 : Determines v {3} C' := determines_eq fun _ => rfl
  have d4 : Determines v {4} D' := determines_eq fun _ => rfl
  have d12 : Determines v {1, 2} (fun ω => (X' ω, Y' ω)) :=
    determines_congr (determines_pair d1 d2) (by decide)
  have d34 : Determines v {3, 4} (fun ω => (C' ω, D' ω)) :=
    determines_congr (determines_pair d3 d4) (by decide)
  have d03 : Determines v {0, 3} (fun ω => (W' ω, C' ω)) :=
    determines_congr (determines_pair d0 d3) (by decide)
  have d04 : Determines v {0, 4} (fun ω => (W' ω, D' ω)) :=
    determines_congr (determines_pair d0 d4) (by decide)
  simp only [costEOf] at eE
  simp only [costTOf] at eT
  rw [cmi_sets hν.1 d1 d2 d0 {0, 1} {0, 2} {0, 1, 2},
    cmi_sets hν.1 d0 d1 d2 {0, 2} {1, 2} {0, 1, 2},
    cmi_sets hν.1 d0 d2 d1 {0, 1} {1, 2} {0, 1, 2}] at eE
  rw [cmi_sets hν.1 d1 d2 d3 {1, 3} {2, 3} {1, 2, 3},
    cmi_sets hν.1 d1 d2 d4 {1, 4} {2, 4} {1, 2, 4},
    mi_sets hν.1 d3 d4 {3, 4}] at eT
  rw [mi_sets hν.1 d1 d2 {1, 2}] at eM
  have m1 := condMutualInfo_couple_markov r s r.C (fun j => (s.C j, s.D j))
  have m2 := condMutualInfo_couple_markov r s r.C s.C
  have m3 := condMutualInfo_couple_markov r s r.C s.D
  rw [cmi_sets hν.1 d0 d34 d12 {0, 1, 2} {1, 2, 3, 4} {0, 1, 2, 3, 4}] at m1
  rw [cmi_sets hν.1 d0 d3 d12 {0, 1, 2} {1, 2, 3} {0, 1, 2, 3}] at m2
  rw [cmi_sets hν.1 d0 d4 d12 {0, 1, 2} {1, 2, 4} {0, 1, 2, 4}] at m3
  change condMutualInfo ν X' Y' (fun ω => (W' ω, C' ω)) +
      condMutualInfo ν X' Y' (fun ω => (W' ω, D' ω)) + condMutualInfo ν C' D' W' +
      condMutualInfo ν W' (fun ω => (X' ω, Y' ω)) (fun ω => (C' ω, D' ω)) +
      condMutualInfo ν W' C' X' + condMutualInfo ν W' C' Y' + condMutualInfo ν W' D' X' +
      condMutualInfo ν W' D' Y' = r.costE + s.costT - M P
  rw [cmi_sets hν.1 d1 d2 d03 {0, 1, 3} {0, 2, 3} {0, 1, 2, 3},
    cmi_sets hν.1 d1 d2 d04 {0, 1, 4} {0, 2, 4} {0, 1, 2, 4},
    cmi_sets hν.1 d3 d4 d0 {0, 3} {0, 4} {0, 3, 4},
    cmi_sets hν.1 d0 d12 d34 {0, 3, 4} {1, 2, 3, 4} {0, 1, 2, 3, 4},
    cmi_sets hν.1 d0 d3 d1 {0, 1} {1, 3} {0, 1, 3},
    cmi_sets hν.1 d0 d3 d2 {0, 2} {2, 3} {0, 2, 3},
    cmi_sets hν.1 d0 d4 d1 {0, 1} {1, 4} {0, 1, 4},
    cmi_sets hν.1 d0 d4 d2 {0, 2} {2, 4} {0, 2, 4}]
  linarith

end B0184
