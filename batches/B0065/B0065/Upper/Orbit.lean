module

public import B0041.Action.Word
public import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0065

open Finset B0041 B0041.Statements

variable {X : Type*} {D : ℕ} (s : Fin D → Equiv.Perm X)

def residue (o : Fin D → ℕ) (c : Fin D → ℤ) : Fin D → ℤ := fun j => c j % o j

theorem residue_zero (o : Fin D → ℕ) : residue o 0 = 0 := by
  funext j
  simp [residue]

theorem wordPerm_flatMap {ι : Type*} (L : List ι) (f : ι → List (Fin D × Bool)) :
    wordPerm s (L.flatMap f) = (L.map fun i => wordPerm s (f i)).prod := by
  induction L with
  | nil => simp
  | cons i L ih => rw [List.flatMap_cons, wordPerm_append, ih, List.map_cons, List.prod_cons]

theorem orbitMap_eq_prod (y : X) (w : Fin D → ℤ) :
    orbitMap s y w = ((List.finRange D).map fun k => s k ^ w k).prod y := by
  rw [orbitMap, canon, wordPerm_flatMap]
  simp only [wordPerm_blk]

theorem reach_prod_zpow (y : X) (w : Fin D → ℤ) (B : List (Fin D)) :
    Reach s y ((B.map fun j => s j ^ w j).prod y) (B.map fun j => (w j).natAbs).sum := by
  refine ⟨B.flatMap fun j => blk j (w j), ?_, ?_⟩
  · rw [List.length_flatMap]
    simp [blk_length]
  · rw [wordPerm_flatMap]
    simp only [wordPerm_blk]

theorem list_prod_apply_congr {ι : Type*} (f g : ι → Equiv.Perm X) (y : X) :
    ∀ L : List ι, (∀ A B k, L = A ++ k :: B → f k ((B.map f).prod y) = g k ((B.map f).prod y)) →
      (L.map f).prod y = (L.map g).prod y
  | [], _ => rfl
  | k :: B, h => by
    have ih := list_prod_apply_congr f g y B fun A B' k' hB =>
      h (k :: A) B' k' (by rw [hB, List.cons_append])
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, ← ih, h [] B k rfl]

theorem zpow_apply_eq_of_dvd {f : Equiv.Perm X} {o : ℕ} {z : X} (hz : (f ^ o) z = z) {a b : ℤ}
    (h : (o : ℤ) ∣ a - b) : (f ^ a) z = (f ^ b) z := by
  obtain ⟨j, hj⟩ := h
  have e : a = b + o * j := by rw [← hj]; ring
  rw [e, zpow_add, zpow_mul, zpow_natCast, Equiv.Perm.mul_apply,
    Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hz]

theorem orbitMap_eq_of_dvd (o : Fin D → ℕ) {y : X} {w v : Fin D → ℤ}
    (hdvd : ∀ k, (o k : ℤ) ∣ w k - v k)
    (hfix : ∀ k z, w k ≠ v k → Reach s y z (l1 w - (w k).natAbs) → (s k ^ o k) z = z) :
    orbitMap s y w = orbitMap s y v := by
  rw [orbitMap_eq_prod, orbitMap_eq_prod]
  refine list_prod_apply_congr _ _ y _ fun A B k hL => ?_
  by_cases hk : w k = v k
  · simp only [hk]
  · have hsum : (B.map fun j => (w j).natAbs).sum + (w k).natAbs ≤ l1 w := by
      have e : l1 w = ((List.finRange D).map fun j => (w j).natAbs).sum := by
        rw [l1, Fin.sum_univ_def]
      rw [e, hL, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega
    exact zpow_apply_eq_of_dvd (hfix k _ hk ((reach_prod_zpow s y w B).mono s (by omega)))
      (hdvd k)

theorem l1_residue_le {o : Fin D → ℕ} (ho : ∀ k, 1 ≤ o k) (c : Fin D → ℤ) :
    l1 (residue o c) + D ≤ ∑ k, o k := by
  have h : ∀ k, (c k % o k).natAbs + 1 ≤ o k := by
    intro k
    have h1 := Int.emod_nonneg (c k) (b := (o k : ℤ)) (by have := ho k; omega)
    have h2 := Int.emod_lt_of_pos (c k) (b := (o k : ℤ)) (by have := ho k; omega)
    have h3 := Int.natAbs_of_nonneg h1
    omega
  calc l1 (residue o c) + D = ∑ k, ((c k % o k).natAbs + 1) := by
        rw [sum_add_distrib, l1]
        simp [residue]
    _ ≤ ∑ k, o k := sum_le_sum fun k _ => h k

theorem defectFree_of_pairwiseCommuting {u : Fin D → Equiv.Perm X} (hu : PairwiseCommuting u)
    (y : X) (l : ℕ) : DefectFree u y l := by
  intro ℓ _ hdef
  obtain ⟨k, k', _, b, b', hne⟩ := hdef
  apply hne
  have hc : Commute (letter u (k, b)) (letter u (k', b')) := by
    have h := (show Commute (u k) (u k') from hu k k')
    cases b <;> cases b'
    · rw [letter_false, letter_false]
      exact h.inv_inv
    · rw [letter_false, letter_true]
      exact h.inv_left
    · rw [letter_true, letter_false]
      exact h.inv_right
    · rw [letter_true, letter_true]
      exact h
  have := Equiv.congr_fun hc.eq (wordPerm u ℓ y)
  rwa [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at this

theorem orbitMap_add_of_pairwiseCommuting {u : Fin D → Equiv.Perm X} (hu : PairwiseCommuting u)
    (y : X) (a b : Fin D → ℤ) : orbitMap u (orbitMap u y a) b = orbitMap u y (a + b) :=
  orbitMap_orbitMap u (defectFree_of_pairwiseCommuting hu y _)

theorem orbitMap_single_of_pairwiseCommuting {u : Fin D → Equiv.Perm X} (hu : PairwiseCommuting u)
    (y : X) (k : Fin D) : orbitMap u y (Pi.single k 1) = u k y := by
  have := orbitMap_step u (v := 0) (defectFree_of_pairwiseCommuting hu y _) k true
  rw [letter_true, lvec_true, orbitMap_zero, zero_add] at this
  exact this.symm

theorem orbitMap_eq_of_dvd_of_pow_eq_one {u : Fin D → Equiv.Perm X} {o : Fin D → ℕ}
    (hu : ∀ k, u k ^ o k = 1) (y : X) {c c' : Fin D → ℤ} (h : ∀ k, (o k : ℤ) ∣ c k - c' k) :
    orbitMap u y c = orbitMap u y c' :=
  orbitMap_eq_of_dvd u o h fun k z _ _ => by rw [hu k, Equiv.Perm.one_apply]

end B0065
