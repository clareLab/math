module

public import B0102.BranchAndBound.Checker
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0102.BranchAndBound

open Finset

variable {n : ℕ} (A B : ℕ → ℕ → Bool)

def mismatchCount (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ x : Fin n, ∑ x' : Fin n, if A x x' = B (π x) (π x') then 0 else 1

def Extends (π : Equiv.Perm (Fin n)) (L : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ L, ∃ h : p.1 < n, ((π ⟨p.1, h⟩ : Fin n) : ℕ) = p.2

structure Valid (n : ℕ) (L : List (ℕ × ℕ)) : Prop where
  nodup_fst : (L.map Prod.fst).Nodup
  nodup_snd : (L.map Prod.snd).Nodup
  lt_fst : ∀ p ∈ L, p.1 < n
  lt_snd : ∀ p ∈ L, p.2 < n

def assignedRows (n : ℕ) (L : List (ℕ × ℕ)) : Finset (Fin n) :=
  univ.filter fun x => (x : ℕ) ∈ L.map Prod.fst

def freeRows (n : ℕ) (L : List (ℕ × ℕ)) : Finset (Fin n) :=
  univ.filter fun x => (x : ℕ) ∉ L.map Prod.fst

def freeCols (n : ℕ) (L : List (ℕ × ℕ)) : Finset (Fin n) :=
  univ.filter fun y => (y : ℕ) ∉ L.map Prod.snd

def mismatch (L : List (ℕ × ℕ)) (x y : ℕ) : ℕ :=
  (L.map fun p => if A x p.1 = B y p.2 then 0 else 1).sum

def pathCost (L : List (ℕ × ℕ)) : ℕ :=
  (L.map fun p => mismatch A B L p.1 p.2).sum

def freeDegree (n : ℕ) (L : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  ∑ x' : Fin n, if A x x' = true ∧ (x' : ℕ) ∉ L.map Prod.fst then 1 else 0

def freeDegreeCol (n : ℕ) (L : List (ℕ × ℕ)) (y : ℕ) : ℕ :=
  ∑ y' : Fin n, if B y y' = true ∧ (y' : ℕ) ∉ L.map Prod.snd then 1 else 0

def entryCost (n : ℕ) (L : List (ℕ × ℕ)) (x y : ℕ) : ℕ :=
  2 * mismatch A B L x y + Nat.dist (freeDegree A n L x) (freeDegreeCol B n L y)

variable {A B}

theorem sum_assignedRows {L : List (ℕ × ℕ)} (hL : Valid n L) {π : Equiv.Perm (Fin n)}
    (hπ : Extends π L) (F : ℕ → ℕ → ℕ) :
    ∑ x ∈ assignedRows n L, F x (π x) = (L.map fun p => F p.1 p.2).sum := by
  induction L with
  | nil => simp [assignedRows]
  | cons p L ih =>
    have hL' : Valid n L := ⟨(List.nodup_cons.1 hL.nodup_fst).2,
      (List.nodup_cons.1 hL.nodup_snd).2, fun q hq => hL.lt_fst q (List.mem_cons_of_mem _ hq),
      fun q hq => hL.lt_snd q (List.mem_cons_of_mem _ hq)⟩
    have hπ' : Extends π L := fun q hq => hπ q (List.mem_cons_of_mem _ hq)
    obtain ⟨h1, h2⟩ := hπ p List.mem_cons_self
    have hnot : p.1 ∉ L.map Prod.fst := by
      have := (List.nodup_cons.1 hL.nodup_fst).1
      simpa using this
    have hset : assignedRows n (p :: L) = insert ⟨p.1, h1⟩ (assignedRows n L) := by
      ext x
      simp only [assignedRows, mem_filter, mem_univ, true_and, mem_insert, List.map_cons,
        List.mem_cons, Fin.ext_iff]
    have hmem : (⟨p.1, h1⟩ : Fin n) ∉ assignedRows n L := by
      simp only [assignedRows, mem_filter, mem_univ, true_and]
      exact hnot
    rw [hset, sum_insert hmem, ih hL' hπ', h2, List.map_cons, List.sum_cons]

theorem card_assignedRows {L : List (ℕ × ℕ)} (hL : Valid n L) {π : Equiv.Perm (Fin n)}
    (hπ : Extends π L) : (assignedRows n L).card = L.length := by
  have h := sum_assignedRows hL hπ fun _ _ => 1
  simpa using h

theorem card_freeRows {L : List (ℕ × ℕ)} (hL : Valid n L) {π : Equiv.Perm (Fin n)}
    (hπ : Extends π L) : (freeRows n L).card = n - L.length := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun x : Fin n => (x : ℕ) ∈ L.map Prod.fst)
  change (assignedRows n L).card + (freeRows n L).card = _ at h
  rw [card_univ, Fintype.card_fin] at h
  have h2 := card_assignedRows hL hπ
  omega

theorem mem_snd_iff {L : List (ℕ × ℕ)} {π : Equiv.Perm (Fin n)}
    (hπ : Extends π L) (x : Fin n) :
    (x : ℕ) ∈ L.map Prod.fst ↔ ((π x : Fin n) : ℕ) ∈ L.map Prod.snd := by
  constructor
  · intro hx
    obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := hπ p hp
    have hx' : x = ⟨p.1, h1⟩ := Fin.ext hpx.symm
    exact List.mem_map.2 ⟨p, hp, by rw [hx', h2]⟩
  · intro hy
    obtain ⟨p, hp, hpy⟩ := List.mem_map.1 hy
    obtain ⟨h1, h2⟩ := hπ p hp
    have : π ⟨p.1, h1⟩ = π x := Fin.ext (by rw [h2, hpy])
    rw [← π.injective this]
    exact List.mem_map.2 ⟨p, hp, rfl⟩

theorem sum_freeRows_comp {L : List (ℕ × ℕ)} {π : Equiv.Perm (Fin n)}
    (hπ : Extends π L) (g : Fin n → ℕ) :
    ∑ x ∈ freeRows n L, g (π x) = ∑ y ∈ freeCols n L, g y := by
  unfold freeRows freeCols
  rw [sum_filter, sum_filter]
  rw [← Equiv.sum_comp π (fun y => if (y : ℕ) ∉ L.map Prod.snd then g y else 0)]
  refine sum_congr rfl fun x _ => ?_
  simp only [mem_snd_iff hπ x]

theorem dist_sum_le (s : Finset (Fin n)) (a b : Fin n → Bool) :
    Nat.dist (∑ x ∈ s, if a x = true then 1 else 0) (∑ x ∈ s, if b x = true then 1 else 0) ≤
      ∑ x ∈ s, if a x = b x then 0 else 1 := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.dist]
  | @insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx, sum_insert hx]
    have key : ∀ p q r t : ℕ, Nat.dist (p + q) (r + t) ≤ Nat.dist p r + Nat.dist q t := by
      intro p q r t; unfold Nat.dist; omega
    refine le_trans (key _ _ _ _) (Nat.add_le_add ?_ ih)
    rcases Bool.eq_false_or_eq_true (a x) with h | h <;>
      rcases Bool.eq_false_or_eq_true (b x) with h' | h' <;> simp [h, h', Nat.dist]

theorem mismatchCount_ge (hA : ∀ x y, A x y = A y x) (hB : ∀ x y, B x y = B y x)
    {L : List (ℕ × ℕ)} (hL : Valid n L) {π : Equiv.Perm (Fin n)} (hπ : Extends π L) :
    pathCost A B L + ∑ x ∈ freeRows n L, entryCost A B n L x (π x) ≤ mismatchCount A B π := by
  set d : Fin n → Fin n → ℕ := fun x x' => if A x x' = B (π x) (π x') then 0 else 1 with hd
  have hsym : ∀ x x', d x x' = d x' x := by
    intro x x'
    simp only [hd, hA x x', hB (π x) (π x')]
  have hsplit : ∀ g : Fin n → ℕ,
      ∑ x, g x = ∑ x ∈ assignedRows n L, g x + ∑ x ∈ freeRows n L, g x :=
    fun g => (sum_filter_add_sum_filter_not univ _ g).symm
  have hcost : mismatchCount A B π = ∑ x, ∑ x', d x x' := rfl
  have h1 : ∑ x ∈ assignedRows n L, ∑ x' ∈ assignedRows n L, d x x' = pathCost A B L := by
    have : ∀ x : Fin n, ∑ x' ∈ assignedRows n L, d x x' = mismatch A B L x (π x) := by
      intro x
      exact sum_assignedRows hL hπ fun x' y' => if A x x' = B (π x) y' then 0 else 1
    simp only [this]
    exact sum_assignedRows hL hπ fun x y => mismatch A B L x y
  have h2 : ∀ x : Fin n, ∑ x' ∈ assignedRows n L, d x x' = mismatch A B L x (π x) := by
    intro x
    exact sum_assignedRows hL hπ fun x' y' => if A x x' = B (π x) y' then 0 else 1
  have h3 : ∑ x ∈ assignedRows n L, ∑ x' ∈ freeRows n L, d x x' =
      ∑ x ∈ freeRows n L, mismatch A B L x (π x) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← h2 x]
    exact sum_congr rfl fun x' _ => hsym x' x
  have h4 : ∀ x : Fin n, Nat.dist (freeDegree A n L x) (freeDegreeCol B n L (π x)) ≤
      ∑ x' ∈ freeRows n L, d x x' := by
    intro x
    have e1 : freeDegree A n L x = ∑ x' ∈ freeRows n L, if A x x' = true then 1 else 0 := by
      unfold freeDegree freeRows
      rw [sum_filter]
      refine sum_congr rfl fun x' _ => ?_
      by_cases h : (x' : ℕ) ∈ L.map Prod.fst <;> simp [h]
    have e2 : freeDegreeCol B n L (π x) =
        ∑ x' ∈ freeRows n L, if B (π x) (π x') = true then 1 else 0 := by
      rw [sum_freeRows_comp hπ (fun y => if B (π x) y = true then 1 else 0)]
      unfold freeDegreeCol freeCols
      rw [sum_filter]
      refine sum_congr rfl fun y' _ => ?_
      by_cases h : (y' : ℕ) ∈ L.map Prod.snd <;> simp [h]
    rw [e1, e2]
    exact dist_sum_le _ (fun x' => A x x') (fun x' => B (π x) (π x'))
  rw [hcost, hsplit]
  have hinner : ∀ x, ∑ x', d x x' =
      ∑ x' ∈ assignedRows n L, d x x' + ∑ x' ∈ freeRows n L, d x x' := fun x => hsplit (d x)
  simp only [hinner]
  rw [sum_add_distrib, sum_add_distrib, h1, h3]
  simp only [h2]
  unfold entryCost
  rw [sum_add_distrib, ← mul_sum]
  have h5 := sum_le_sum fun x (_ : x ∈ freeRows n L) => h4 x
  omega

theorem dual_bound (hA : ∀ x y, A x y = A y x) (hB : ∀ x y, B x y = B y x)
    {L : List (ℕ × ℕ)} (hL : Valid n L) {π : Equiv.Perm (Fin n)} (hπ : Extends π L)
    (α β : ℕ → ℕ) (K : ℕ)
    (hfeas : ∀ x ∈ freeRows n L, ∀ y ∈ freeCols n L, α x + β y ≤ entryCost A B n L x y + K) :
    pathCost A B L + ∑ x ∈ freeRows n L, α x + ∑ y ∈ freeCols n L, β y +
        ∑ x ∈ freeRows n L, (entryCost A B n L x (π x) + K - α x - β (π x)) ≤
      mismatchCount A B π + (n - L.length) * K := by
  have hc := mismatchCount_ge hA hB hL hπ
  have hb := sum_freeRows_comp hπ fun y => β y
  have hmem : ∀ x ∈ freeRows n L, π x ∈ freeCols n L := by
    intro x hx
    simp only [freeRows, freeCols, mem_filter, mem_univ, true_and] at hx ⊢
    rwa [← mem_snd_iff hπ x]
  have e : ∑ x ∈ freeRows n L, (entryCost A B n L x (π x) + K) =
      ∑ x ∈ freeRows n L, α x + ∑ x ∈ freeRows n L, β (π x) +
        ∑ x ∈ freeRows n L, (entryCost A B n L x (π x) + K - α x - β (π x)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have := hfeas x hx (π x) (hmem x hx)
    omega
  rw [sum_add_distrib, sum_const, card_freeRows hL hπ, smul_eq_mul] at e
  rw [← hb]
  omega

theorem pathCost_le (hA : ∀ x y, A x y = A y x) (hB : ∀ x y, B x y = B y x)
    {L : List (ℕ × ℕ)} (hL : Valid n L) {π : Equiv.Perm (Fin n)} (hπ : Extends π L) :
    pathCost A B L ≤ mismatchCount A B π :=
  le_trans (Nat.le_add_right _ _) (mismatchCount_ge hA hB hL hπ)

end B0102.BranchAndBound
