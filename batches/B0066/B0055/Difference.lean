module

public import B0055.Statements.Main
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace B0055

open Finset Function Statements

variable {V V' G G' : Type*} [AddCommGroup V] [AddCommGroup V'] [AddCommGroup G]
  [AddCommGroup G']

def mixedDiff {k : ℕ} (P : V → G) (h : Fin k → V) (A : Finset (Fin k)) (x : V) : G :=
  ∑ S ∈ A.powerset, ((-1 : ℤ) ^ (A.card - S.card)) • P (x + ∑ i ∈ S, h i)

variable {k : ℕ}

theorem cubeDiff_eq_mixedDiff (P : V → G) (h : Fin k → V) (x : V) :
    cubeDiff P h x = mixedDiff P h univ x := by
  simp only [cubeDiff, mixedDiff, powerset_univ, card_univ, Fintype.card_fin]

theorem mixedDiff_empty (P : V → G) (h : Fin k → V) (x : V) : mixedDiff P h ∅ x = P x := by
  simp [mixedDiff]

theorem mixedDiff_insert (P : V → G) (h : Fin k → V) {i : Fin k} {A : Finset (Fin k)}
    (hi : i ∉ A) (x : V) :
    mixedDiff P h (insert i A) x = mixedDiff P h A (x + h i) - mixedDiff P h A x := by
  have h1 : ∑ S ∈ A.powerset, ((-1 : ℤ) ^ (A.card + 1 - S.card)) • P (x + ∑ j ∈ S, h j) =
      -mixedDiff P h A x := by
    rw [mixedDiff, ← sum_neg_distrib]
    refine sum_congr rfl fun S hS => ?_
    have := card_le_card (mem_powerset.1 hS)
    rw [show A.card + 1 - S.card = A.card - S.card + 1 by omega, pow_succ, mul_neg_one, neg_smul]
  have h2 : ∑ S ∈ A.powerset, ((-1 : ℤ) ^ (A.card + 1 - (insert i S).card)) •
      P (x + ∑ j ∈ insert i S, h j) = mixedDiff P h A (x + h i) := by
    rw [mixedDiff]
    refine sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := fun h' => hi (mem_powerset.1 hS h')
    rw [card_insert_of_notMem hiS, sum_insert hiS, Nat.add_sub_add_right, add_assoc]
  rw [mixedDiff, sum_powerset_insert hi, card_insert_of_notMem hi]
  simp only [h1, h2]
  abel

theorem mixedDiff_congr (P : V → G) {h h' : Fin k → V} {A : Finset (Fin k)}
    (hh : ∀ i ∈ A, h i = h' i) (x : V) : mixedDiff P h A x = mixedDiff P h' A x := by
  refine sum_congr rfl fun S hS => ?_
  rw [sum_congr rfl fun i hi => hh i (mem_powerset.1 hS hi)]

theorem mixedDiff_map {k' : ℕ} (P : V → G) (h : Fin k' → V) (e : Fin k ↪ Fin k')
    (A : Finset (Fin k)) (x : V) : mixedDiff P (h ∘ e) A x = mixedDiff P h (A.map e) x := by
  induction A using Finset.induction_on generalizing x with
  | empty => rw [map_empty, mixedDiff_empty, mixedDiff_empty]
  | insert i A hi ih =>
    have hi' : e i ∉ A.map e := by rw [mem_map' e]; exact hi
    rw [map_insert, mixedDiff_insert _ _ hi, mixedDiff_insert _ _ hi', ih, ih]
    rfl

theorem mixedDiff_comp_hom (φ : G →+ G') (P : V → G) (h : Fin k → V) (A : Finset (Fin k))
    (x : V) : mixedDiff (fun y => φ (P y)) h A x = φ (mixedDiff P h A x) := by
  simp only [mixedDiff, map_sum, map_zsmul]

theorem mixedDiff_sub (P Q : V → G) (h : Fin k → V) (A : Finset (Fin k)) (x : V) :
    mixedDiff (fun y => P y - Q y) h A x = mixedDiff P h A x - mixedDiff Q h A x := by
  simp only [mixedDiff, smul_sub, sum_sub_distrib]

theorem mixedDiff_sum {ι : Type*} (s : Finset ι) (P : ι → V → G) (h : Fin k → V)
    (A : Finset (Fin k)) (x : V) :
    mixedDiff (fun y => ∑ a ∈ s, P a y) h A x = ∑ a ∈ s, mixedDiff (P a) h A x := by
  simp only [mixedDiff, smul_sum]
  exact sum_comm

theorem mixedDiff_const (c : G) (h : Fin k → V) {A : Finset (Fin k)} (hA : A.Nonempty)
    (x : V) : mixedDiff (fun _ => c) h A x = 0 := by
  obtain ⟨i, hi⟩ := hA
  rw [← insert_erase hi, mixedDiff_insert _ _ (notMem_erase i A)]
  simp only [mixedDiff]
  exact sub_self _

theorem mixedDiff_comp_add (L : V →+ V') (c : V') (P : V' → G) (h : Fin k → V)
    (A : Finset (Fin k)) (x : V) :
    mixedDiff (fun y => P (L y + c)) h A x = mixedDiff P (fun i => L (h i)) A (L x + c) := by
  refine sum_congr rfl fun S _ => ?_
  beta_reduce
  rw [map_add, map_sum]
  congr 2
  abel

theorem mixedDiff_union (P : V → G) (h : Fin k → V) {A B : Finset (Fin k)} (hAB : Disjoint A B)
    (x : V) : mixedDiff P h (A ∪ B) x = mixedDiff (mixedDiff P h A) h B x := by
  induction B using Finset.induction_on generalizing x with
  | empty => rw [union_empty, mixedDiff_empty]
  | insert j B hj ih =>
    have hjA : j ∉ A := fun h' => disjoint_left.1 hAB h' (mem_insert_self j B)
    have hAB' : Disjoint A B := hAB.mono_right (subset_insert j B)
    have hjAB : j ∉ A ∪ B := by simp [hjA, hj]
    rw [union_insert, mixedDiff_insert _ _ hjAB, mixedDiff_insert _ _ hj, ih hAB', ih hAB']

theorem Statements.IsNonclassicalPoly.mixedDiff_eq_zero {D : ℕ} {P : V → G}
    (hP : IsNonclassicalPoly D P) {A : Finset (Fin k)} (hA : D < A.card) (h : Fin k → V)
    (x : V) : mixedDiff P h A x = 0 := by
  obtain ⟨A', hA'A, hcard⟩ := exists_subset_card_eq (show D + 1 ≤ A.card by omega)
  have h0 : mixedDiff P h A' = fun _ => (0 : G) := funext fun y => by
    rw [← map_orderEmbOfFin_univ A' hcard, ← mixedDiff_map, ← cubeDiff_eq_mixedDiff]
    exact hP _ y
  rw [← union_sdiff_of_subset hA'A, mixedDiff_union _ _ disjoint_sdiff, h0]
  simp [mixedDiff]

theorem Statements.IsNonclassicalPoly.mono {D D' : ℕ} {P : V → G} (hP : IsNonclassicalPoly D P)
    (hD : D ≤ D') : IsNonclassicalPoly D' P := fun h x => by
  rw [cubeDiff_eq_mixedDiff]
  exact hP.mixedDiff_eq_zero (by rw [card_univ, Fintype.card_fin]; omega) h x

theorem disjoint_castAdd_natAdd {a b : ℕ} (A : Finset (Fin a)) (B : Finset (Fin b)) :
    Disjoint (A.map (Fin.castAddEmb b)) (B.map (Fin.natAddEmb a)) := by
  rw [disjoint_left]
  intro i hi hi'
  obtain ⟨j, -, rfl⟩ := mem_map.1 hi
  obtain ⟨j', -, hj'⟩ := mem_map.1 hi'
  have := congrArg Fin.val hj'
  simp at this
  omega

theorem mixedDiff_append {a b : ℕ} (P : V → G) (u : Fin a → V) (w : Fin b → V)
    (A : Finset (Fin a)) (B : Finset (Fin b)) (x : V) :
    mixedDiff (mixedDiff P u A) w B x =
      mixedDiff P (Fin.append u w) (A.map (Fin.castAddEmb b) ∪ B.map (Fin.natAddEmb a)) x := by
  have hu : u = Fin.append u w ∘ Fin.castAddEmb b := funext fun i => (Fin.append_left u w i).symm
  have hw : w = Fin.append u w ∘ Fin.natAddEmb a := funext fun i => (Fin.append_right u w i).symm
  rw [mixedDiff_union _ _ (disjoint_castAdd_natAdd A B), ← mixedDiff_map, ← hw]
  congr 1
  funext y
  rw [← mixedDiff_map, ← hu]

theorem Statements.IsNonclassicalPoly.diff {D : ℕ} {P : V → G} (hP : IsNonclassicalPoly D P)
    (h : Fin k → V) (A : Finset (Fin k)) : IsNonclassicalPoly (D - A.card) (mixedDiff P h A) :=
  fun w x => by
  rw [cubeDiff_eq_mixedDiff, mixedDiff_append]
  refine hP.mixedDiff_eq_zero ?_ _ x
  rw [card_union_of_disjoint (disjoint_castAdd_natAdd _ _), card_map, card_map, card_univ,
    Fintype.card_fin]
  omega

theorem mixedDiff_single (P : V → G) (v : V) (x : V) :
    mixedDiff P (fun _ : Fin 1 => v) univ x = P (x + v) - P x := by
  rw [show (univ : Finset (Fin 1)) = insert 0 ∅ by decide, mixedDiff_insert _ _ (notMem_empty 0),
    mixedDiff_empty, mixedDiff_empty]

theorem Statements.IsNonclassicalPoly.fwdDiff {D : ℕ} {P : V → G} (hP : IsNonclassicalPoly D P)
    (v : V) : IsNonclassicalPoly (D - 1) (fwdDiff v P) := by
  have := hP.diff (fun _ : Fin 1 => v) univ
  rw [card_univ, Fintype.card_fin] at this
  convert this using 1
  funext x
  rw [mixedDiff_single]
  rfl

theorem cubeDiff_comp_equiv {k' : ℕ} (P : V → G) (h : Fin k' → V) (e : Fin k ≃ Fin k')
    (x : V) : cubeDiff P (h ∘ e) x = cubeDiff P h x := by
  rw [cubeDiff_eq_mixedDiff, cubeDiff_eq_mixedDiff,
    show (h ∘ e) = h ∘ e.toEmbedding from rfl, mixedDiff_map, map_univ_equiv]

theorem cubeDiff_update_add (P : V → G) (h : Fin k → V) (i : Fin k) (a b x : V) :
    cubeDiff P (update h i (a + b)) x =
      cubeDiff P (update h i a) (x + b) + cubeDiff P (update h i b) x := by
  have hc : ∀ c y, cubeDiff P (update h i c) y =
      mixedDiff P h (univ.erase i) (y + c) - mixedDiff P h (univ.erase i) y := by
    intro c y
    have hcg : ∀ z, mixedDiff P (update h i c) (univ.erase i) z =
        mixedDiff P h (univ.erase i) z :=
      fun z => mixedDiff_congr P (fun j hj => update_of_ne (ne_of_mem_erase hj) c h) z
    conv_lhs => rw [cubeDiff_eq_mixedDiff, ← insert_erase (mem_univ i)]
    rw [mixedDiff_insert _ _ (notMem_erase i univ), update_self, hcg, hcg]
  rw [hc, hc, hc, show x + b + a = x + (a + b) by abel]
  abel

end B0055
