module

public import B0026.OneBlock
public import B0026.Doubling

@[expose] public section

namespace B0026

open Finset

def halves (m : ℕ) : Bool × Fin m ≃ Fin (2 * m) :=
  (finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv

theorem pairPartition (n : ℕ) (hn : 0 < n) : Nonempty (FamPartition Bool (Fin n) (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨C⟩ := ih m (by omega) (by omega)
    have D := ((C.double (by simp)).ofParts).points (halves m)
    exact ⟨D.mono (by simp; omega)⟩
  · have S := oddPartition (n := 2 * m + 1) (by omega)
    exact ⟨(S.pair S).mono (by omega)⟩

def appendTwo (b : ℕ) : Fin b ⊕ Bool ≃ Fin (b + 2) :=
  (Equiv.sumCongr (Equiv.refl _) finTwoEquiv.symm).trans finSumFinEquiv

theorem blockPartition {n : ℕ} (hn : 0 < n) (b : ℕ) :
    Nonempty (FamPartition (Fin b) (Fin n) (b * (n + 1) / 2)) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  match b, ih with
  | 0, _ => exact ⟨(IntervalPartition.trivial _ _).mono (by simp)⟩
  | 1, _ =>
    obtain ⟨S⟩ := oneBlock hn
    exact ⟨(IntervalPartition.single (I := Fin 1) S).mono (by simp)⟩
  | b + 2, ih =>
    obtain ⟨A⟩ := ih b (by omega)
    obtain ⟨B⟩ := pairPartition n hn
    refine ⟨((A.sum B).blocks (appendTwo b)).mono ?_⟩
    have e : (b + 2) * (n + 1) = b * (n + 1) + 2 * (n + 1) := by ring
    rw [e]
    generalize b * (n + 1) = k
    omega

end B0026
