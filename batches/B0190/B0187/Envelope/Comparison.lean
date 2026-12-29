module

public import B0187.Envelope.Expressions
public import B0187.Rank.Entry

@[expose] public section

namespace B0187

noncomputable section

open Finsupp Statements

universe u

variable {A : Type u} [Ring A]

theorem rank_le_card_of_columns {ρ : RankFunction A} (hρ : IsSylvesterRank ρ) {n : ℕ}
    (Δ : Matrix (Fin n) (Fin n) A) (B : Finset (Fin n)) (h : ∀ i j, j ∉ B → Δ i j = 0) :
    ρ n n Δ ≤ B.card := by
  classical
  set R : Matrix B (Fin n) A := Matrix.of fun b k => if (b : Fin n) = k then 1 else 0
  have hfac : Δ = (Matrix.of fun i (b : B) => Δ i b) * R := by
    ext i k
    rw [Matrix.mul_apply]
    by_cases hk : k ∈ B
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp [R]
      · intro b _ hb
        have : (b : Fin n) ≠ k := fun e => hb (Subtype.ext e)
        simp [R, this]
      · simp
    · rw [h i k hk]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      have : (b : Fin n) ≠ k := fun e => hk (e ▸ b.2)
      simp [R, this]
  rw [← hρ.rankOn_fin, hfac]
  refine (hρ.rankOn_mul_le_right _ _).trans ?_
  have := hρ.rank_le_rows (R.submatrix (Fintype.equivFin B).symm (Fintype.equivFin (Fin n)).symm)
  simpa [rankOn] using this

theorem column_eq_of_unitMap_eq {m : ℕ} {Y Y' : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A} {x : ℤ}
    {j : Fin (2 ^ m)} (hx : (2 : ℤ) ^ m ∣ 3 * (x - j) + 1)
    (h : unitMap (levelUnit m) (scalar : A →+* Operator A) Y (single x 1) =
      unitMap (levelUnit m) (scalar : A →+* Operator A) Y' (single x 1)) (i : Fin (2 ^ m)) :
    Y i j = Y' i j := by
  rw [unitMap_levelUnit_single m Y hx, unitMap_levelUnit_single m Y' hx] at h
  have h₂ := congrArg (fun v : ℤ →₀ A => v (x + ((i : ℤ) - j))) h
  simp only [Finsupp.finsetSum_apply, single_apply, mul_one] at h₂
  rw [Finset.sum_eq_single i (fun k _ hk => ite_eq_right fun h' => hk (Fin.ext (by omega)))
    (fun h' => absurd (Finset.mem_univ i) h'), Finset.sum_eq_single i
    (fun k _ hk => ite_eq_right fun h' => hk (Fin.ext (by omega)))
    (fun h' => absurd (Finset.mem_univ i) h'), ite_eq_left rfl, ite_eq_left rfl] at h₂
  exact h₂

theorem column_eq_of_agreeOnResidueClass {m : ℕ} {F : Operator A}
    {Y Y' : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A} {j : Fin (2 ^ m)}
    (h : AgreeOnResidueClass m F Y j) (h' : AgreeOnResidueClass m F Y' j) (i : Fin (2 ^ m)) :
    Y i j = Y' i j :=
  column_eq_of_unitMap_eq (classRep_spec m _)
    ((h _ (classRep_spec m _)).symm.trans (h' _ (classRep_spec m _))) i

def parentClass (m : ℕ) (j : Fin (2 ^ (m + 1))) : Fin (2 ^ m) :=
  ⟨(j : ℕ) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩

theorem dvd_parentClass {m : ℕ} {y : ℤ} {j : Fin (2 ^ (m + 1))}
    (h : (2 : ℤ) ^ (m + 1) ∣ 3 * (y - j) + 1) :
    (2 : ℤ) ^ m ∣ 3 * (y - (parentClass m j : ℕ)) + 1 := by
  have h₁ : (2 : ℤ) ^ m ∣ 3 * (y - j) + 1 := (pow_dvd_pow 2 (Nat.le_succ m)).trans h
  have h₂ : (2 : ℤ) ^ m ∣ ((j : ℕ) : ℤ) - ((parentClass m j : ℕ) : ℤ) := by
    simp only [parentClass]
    have := Nat.mod_add_div (j : ℕ) (2 ^ m)
    refine ⟨((j : ℕ) / 2 ^ m : ℕ), ?_⟩
    have e : ((j : ℕ) : ℤ) = (((j : ℕ) % 2 ^ m : ℕ) : ℤ) + 2 ^ m * (((j : ℕ) / 2 ^ m : ℕ) : ℤ) := by
      exact_mod_cast this.symm
    rw [e]
    ring
  have e : 3 * (y - (parentClass m j : ℕ)) + 1 =
      (3 * (y - j) + 1) + 3 * (((j : ℕ) : ℤ) - ((parentClass m j : ℕ) : ℤ)) := by ring
  rw [e]
  exact dvd_add h₁ (dvd_mul_of_dvd_right h₂ 3)

theorem agreeOnResidueClass_doubleDiagonal {m : ℕ} {F : Operator A}
    {Y : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A} {j : Fin (2 ^ (m + 1))}
    (h : AgreeOnResidueClass m F Y (parentClass m j)) :
    AgreeOnResidueClass (m + 1) F (doubleDiagonal Y) j := by
  intro y hy
  rw [unitMap_doubleDiagonal]
  exact h y (dvd_parentClass hy)

end

end B0187
