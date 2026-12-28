module

public import B0041.Basic.Count
public import B0041.Basic.Vec
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0041

open Finset Statements

variable {X : Type*} {d : ℕ} (s : Fin d → Equiv.Perm X)

def letter (p : Fin d × Bool) : Equiv.Perm X := if p.2 then s p.1 else (s p.1)⁻¹

def wordPerm (ℓ : List (Fin d × Bool)) : Equiv.Perm X := (ℓ.map (letter s)).prod

def lvec (p : Fin d × Bool) : Fin d → ℤ := if p.2 then Pi.single p.1 1 else -Pi.single p.1 1

def wsum (ℓ : List (Fin d × Bool)) : Fin d → ℤ := (ℓ.map lvec).sum

def blk (k : Fin d) (m : ℤ) : List (Fin d × Bool) := List.replicate m.natAbs (k, decide (0 ≤ m))

def canon (v : Fin d → ℤ) : List (Fin d × Bool) := (List.finRange d).flatMap fun k => blk k (v k)

def orbitMap (y : X) (v : Fin d → ℤ) : X := wordPerm s (canon v) y

def IsDefect (y : X) : Prop :=
  ∃ k k' : Fin d, k < k' ∧ ∃ b b' : Bool,
    letter s (k, b) (letter s (k', b') y) ≠ letter s (k', b') (letter s (k, b) y)

def DefectFree (y : X) (l : ℕ) : Prop :=
  ∀ ℓ : List (Fin d × Bool), ℓ.length ≤ l → ¬ IsDefect s (wordPerm s ℓ y)

def Reach (y z : X) (l : ℕ) : Prop :=
  ∃ ℓ : List (Fin d × Bool), ℓ.length ≤ l ∧ wordPerm s ℓ y = z

@[simp] theorem letter_true (k : Fin d) : letter s (k, true) = s k := rfl

@[simp] theorem letter_false (k : Fin d) : letter s (k, false) = (s k)⁻¹ := rfl

@[simp] theorem lvec_true (k : Fin d) : lvec (k, true) = Pi.single k 1 := rfl

@[simp] theorem lvec_false (k : Fin d) : lvec (k, false) = -Pi.single k 1 := rfl

theorem perm_apply_inv (f : Equiv.Perm X) (x : X) : f (f⁻¹ x) = x := Equiv.apply_symm_apply f x

theorem perm_inv_apply (f : Equiv.Perm X) (x : X) : f⁻¹ (f x) = x := Equiv.symm_apply_apply f x

@[simp] theorem wordPerm_nil : wordPerm s [] = 1 := rfl

theorem wordPerm_cons (p : Fin d × Bool) (ℓ : List (Fin d × Bool)) :
    wordPerm s (p :: ℓ) = letter s p * wordPerm s ℓ := by
  simp [wordPerm]

theorem wordPerm_append (ℓ₁ ℓ₂ : List (Fin d × Bool)) :
    wordPerm s (ℓ₁ ++ ℓ₂) = wordPerm s ℓ₁ * wordPerm s ℓ₂ := by
  simp [wordPerm, List.prod_append]

theorem wordPerm_append_apply (ℓ₁ ℓ₂ : List (Fin d × Bool)) (y : X) :
    wordPerm s (ℓ₁ ++ ℓ₂) y = wordPerm s ℓ₁ (wordPerm s ℓ₂ y) := by
  rw [wordPerm_append, Equiv.Perm.mul_apply]

@[simp] theorem wsum_nil : wsum ([] : List (Fin d × Bool)) = 0 := rfl

theorem wsum_cons (p : Fin d × Bool) (ℓ : List (Fin d × Bool)) :
    wsum (p :: ℓ) = lvec p + wsum ℓ := by
  simp [wsum]

theorem wsum_append (ℓ₁ ℓ₂ : List (Fin d × Bool)) : wsum (ℓ₁ ++ ℓ₂) = wsum ℓ₁ + wsum ℓ₂ := by
  simp [wsum]

theorem l1_lvec (p : Fin d × Bool) : l1 (lvec p) = 1 := by
  obtain ⟨k, b⟩ := p
  cases b
  · rw [lvec_false, l1_neg, l1_single]; rfl
  · rw [lvec_true, l1_single]; rfl

theorem l1_wsum_le (ℓ : List (Fin d × Bool)) : l1 (wsum ℓ) ≤ ℓ.length := by
  induction ℓ with
  | nil => simp
  | cons p ℓ ih =>
    rw [wsum_cons, List.length_cons]
    exact (l1_add_le _ _).trans (by rw [l1_lvec]; omega)

theorem blk_length (k : Fin d) (m : ℤ) : (blk k m).length = m.natAbs := List.length_replicate

theorem wordPerm_blk (k : Fin d) (m : ℤ) : wordPerm s (blk k m) = s k ^ m := by
  have e : wordPerm s (blk k m) = letter s (k, decide (0 ≤ m)) ^ m.natAbs := by
    simp [wordPerm, blk, List.prod_replicate]
  rw [e]
  rcases le_or_gt 0 m with h | h
  · rw [decide_eq_true h, letter_true, ← zpow_natCast, Int.natAbs_of_nonneg h]
  · rw [decide_eq_false (not_le.mpr h), letter_false, inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1
    omega

theorem wsum_blk (k : Fin d) (m : ℤ) : wsum (blk k m) = Pi.single k m := by
  have e : wsum (blk k m) = m.natAbs • lvec (k, decide (0 ≤ m)) := by
    simp [wsum, blk, List.sum_replicate]
  rw [e]
  funext j
  rcases le_or_gt 0 m with h | h
  · rw [decide_eq_true h, lvec_true]
    by_cases hj : j = k
    · subst hj
      simp only [Pi.smul_apply, Pi.single_eq_same, Int.nsmul_eq_mul, mul_one]
      omega
    · simp [hj]
  · rw [decide_eq_false (not_le.mpr h), lvec_false]
    by_cases hj : j = k
    · subst hj
      simp only [Pi.smul_apply, Pi.neg_apply, Pi.single_eq_same, Int.nsmul_eq_mul, mul_neg, mul_one]
      omega
    · simp [hj]

theorem mem_blk {k : Fin d} {m : ℤ} {p : Fin d × Bool} (h : p ∈ blk k m) : p.1 = k := by
  rw [blk, List.mem_replicate] at h
  rw [h.2]

theorem wsum_flatMap (l : List (Fin d)) (f : Fin d → List (Fin d × Bool)) :
    wsum (l.flatMap f) = (l.map fun k => wsum (f k)).sum := by
  induction l with
  | nil => simp
  | cons k l ih => rw [List.flatMap_cons, wsum_append, ih, List.map_cons, List.sum_cons]

theorem canon_length (v : Fin d → ℤ) : (canon v).length = l1 v := by
  rw [canon, List.length_flatMap, l1, Fin.sum_univ_def]
  simp [blk_length]

theorem wsum_canon (v : Fin d → ℤ) : wsum (canon v) = v := by
  rw [canon, wsum_flatMap]
  simp only [wsum_blk]
  rw [← Fin.sum_univ_def, Finset.univ_sum_single]

@[simp] theorem canon_zero : canon (0 : Fin d → ℤ) = [] := by
  rw [← List.length_eq_zero_iff, canon_length, l1_zero]

@[simp] theorem orbitMap_zero (y : X) : orbitMap s y 0 = y := by
  simp [orbitMap]

theorem canon_split (v v' : Fin d → ℤ) (k : Fin d) (h : ∀ j, j ≠ k → v j = v' j) :
    ∃ A C : List (Fin d × Bool), (∀ p ∈ A, p.1 ≠ k) ∧
      canon v = A ++ (blk k (v k) ++ C) ∧ canon v' = A ++ (blk k (v' k) ++ C) := by
  obtain ⟨L1, L2, hL⟩ := List.append_of_mem (List.mem_finRange k)
  have hnd := List.nodup_finRange d
  rw [hL, List.nodup_middle, List.nodup_cons, List.mem_append] at hnd
  have hk1 : k ∉ L1 := fun h' => hnd.1 (Or.inl h')
  have hk2 : k ∉ L2 := fun h' => hnd.1 (Or.inr h')
  have e1 : (L1.flatMap fun j => blk j (v j)) = L1.flatMap fun j => blk j (v' j) :=
    List.flatMap_congr fun j hj => by rw [h j (fun e => hk1 (e ▸ hj))]
  have e2 : (L2.flatMap fun j => blk j (v j)) = L2.flatMap fun j => blk j (v' j) :=
    List.flatMap_congr fun j hj => by rw [h j (fun e => hk2 (e ▸ hj))]
  refine ⟨L1.flatMap fun j => blk j (v j), L2.flatMap fun j => blk j (v j), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj, hp'⟩ := List.mem_flatMap.1 hp
    rw [mem_blk hp']
    exact fun e => hk1 (e ▸ hj)
  · rw [canon, hL, List.flatMap_append, List.flatMap_cons]
  · rw [canon, hL, List.flatMap_append, List.flatMap_cons, e1, e2]

theorem letter_comm {z : X} (hz : ¬ IsDefect s z) {k k' : Fin d} (hkk : k ≠ k') (b b' : Bool) :
    letter s (k, b) (letter s (k', b') z) = letter s (k', b') (letter s (k, b) z) := by
  by_contra hne
  rcases lt_or_gt_of_ne hkk with h | h
  · exact hz ⟨k, k', h, b, b', hne⟩
  · exact hz ⟨k', k, h, b', b, Ne.symm hne⟩

theorem letter_comm_word (k : Fin d) (b : Bool) :
    ∀ (A : List (Fin d × Bool)) (y : X), (∀ p ∈ A, p.1 ≠ k) →
      (∀ j, 1 ≤ j → j ≤ A.length → ¬ IsDefect s (wordPerm s (A.drop j) y)) →
      letter s (k, b) (wordPerm s A y) = wordPerm s A (letter s (k, b) y)
  | [], _, _, _ => rfl
  | (k', b') :: A, y, hA, hy => by
    rw [wordPerm_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have h1 : ¬ IsDefect s (wordPerm s A y) := by
      simpa using hy 1 le_rfl (by simp)
    have hk' : k ≠ k' := fun e => hA (k', b') (by simp) e.symm
    rw [letter_comm s h1 hk' b b', letter_comm_word k b A y
      (fun p hp => hA p (List.mem_cons_of_mem _ hp))
      (fun j hj1 hj2 => by simpa using hy (j + 1) (by omega) (by simp; omega))]

theorem letter_mul_zpow (k : Fin d) (b : Bool) (m : ℤ) :
    letter s (k, b) * s k ^ m = s k ^ (m + lvec (k, b) k) := by
  cases b
  · rw [letter_false, lvec_false, Pi.neg_apply, Pi.single_eq_same,
      show m + -1 = -1 + m by ring, zpow_add, zpow_neg_one]
  · rw [letter_true, lvec_true, Pi.single_eq_same, show m + 1 = 1 + m by ring, zpow_add, zpow_one]

theorem DefectFree.mono {y : X} {l l' : ℕ} (h : DefectFree s y l)
    (hl : l' ≤ l) : DefectFree s y l' :=
  fun ℓ hℓ => h ℓ (hℓ.trans hl)

theorem orbitMap_step {y : X} {v : Fin d → ℤ} (hy : DefectFree s y (l1 v)) (k : Fin d) (b : Bool) :
    letter s (k, b) (orbitMap s y v) = orbitMap s y (v + lvec (k, b)) := by
  obtain ⟨A, C, hA, hv, hv'⟩ := canon_split v (v + lvec (k, b)) k (fun j hj => by
    cases b <;> simp [hj])
  have hlen := canon_length v
  rw [hv] at hlen
  simp only [List.length_append] at hlen
  unfold orbitMap
  rw [hv, hv']
  simp only [wordPerm_append_apply]
  rw [letter_comm_word s k b A _ hA (fun j hj1 hj2 => by
    have := hy (A.drop j ++ (blk k (v k) ++ C)) (by
      simp only [List.length_append, List.length_drop]; omega)
    rwa [wordPerm_append_apply, wordPerm_append_apply] at this)]
  congr 1
  rw [wordPerm_blk s k (v k), wordPerm_blk s k ((v + lvec (k, b)) k), Pi.add_apply,
    ← letter_mul_zpow s k b (v k), Equiv.Perm.mul_apply]

theorem wordPerm_eq_orbitMap {y : X} {m : ℕ} (hy : DefectFree s y m) :
    ∀ ℓ : List (Fin d × Bool), ℓ.length ≤ m + 1 → wordPerm s ℓ y = orbitMap s y (wsum ℓ)
  | [], _ => by simp
  | (k, b) :: ℓ, h => by
    simp only [List.length_cons] at h
    rw [wordPerm_cons, Equiv.Perm.mul_apply, wordPerm_eq_orbitMap hy ℓ (by omega),
      orbitMap_step s (DefectFree.mono s hy ((l1_wsum_le ℓ).trans (by omega))) k b,
          wsum_cons, add_comm]

theorem orbitMap_orbitMap {y : X} {a b : Fin d → ℤ} (hy : DefectFree s y (l1 a + l1 b)) :
    orbitMap s (orbitMap s y a) b = orbitMap s y (a + b) := by
  have := wordPerm_eq_orbitMap s hy (canon b ++ canon a)
    (by simp only [List.length_append, canon_length]; omega)
  rw [wordPerm_append_apply, wsum_append, wsum_canon, wsum_canon] at this
  rw [add_comm a b]
  exact this

theorem reach_orbitMap (y : X) (w : Fin d → ℤ) : Reach s y (orbitMap s y w) (l1 w) :=
  ⟨canon w, (canon_length w).le, rfl⟩

theorem reach_refl (y : X) (l : ℕ) : Reach s y y l := ⟨[], Nat.zero_le _, rfl⟩

theorem Reach.mono {y z : X} {l l' : ℕ} (h : Reach s y z l) (hl : l ≤ l') : Reach s y z l' := by
  obtain ⟨ℓ, h1, h2⟩ := h
  exact ⟨ℓ, h1.trans hl, h2⟩

theorem Reach.trans {x y z : X} {a b : ℕ} (h1 : Reach s x y a) (h2 : Reach s y z b) :
    Reach s x z (a + b) := by
  obtain ⟨ℓ₁, hl₁, rfl⟩ := h1
  obtain ⟨ℓ₂, hl₂, rfl⟩ := h2
  exact ⟨ℓ₂ ++ ℓ₁, by simp only [List.length_append]; omega, wordPerm_append_apply s _ _ _⟩

theorem letter_flip (p : Fin d × Bool) : letter s (p.1, !p.2) = (letter s p)⁻¹ := by
  obtain ⟨k, b⟩ := p
  cases b
  · rw [Bool.not_false, letter_true, letter_false, inv_inv]
  · rw [Bool.not_true, letter_true, letter_false]

theorem wordPerm_flip (ℓ : List (Fin d × Bool)) :
    wordPerm s (ℓ.map (fun p => (p.1, !p.2))).reverse = (wordPerm s ℓ)⁻¹ := by
  induction ℓ with
  | nil => simp
  | cons p ℓ ih =>
    simp only [List.map_cons, List.reverse_cons, wordPerm_append, ih, wordPerm_cons, mul_inv_rev,
      wordPerm_nil, mul_one, letter_flip]

theorem Reach.symm {y z : X} {l : ℕ} (h : Reach s y z l) : Reach s z y l := by
  obtain ⟨ℓ, hl, rfl⟩ := h
  refine ⟨(ℓ.map (fun p => (p.1, !p.2))).reverse, by simpa using hl, ?_⟩
  rw [wordPerm_flip, perm_inv_apply]

theorem exists_orbitMap_of_reach {y z : X} {m : ℕ} (hy : DefectFree s y m)
    (h : Reach s y z (m + 1)) :
    ∃ w, l1 w ≤ m + 1 ∧ z = orbitMap s y w := by
  obtain ⟨ℓ, hl, rfl⟩ := h
  exact ⟨wsum ℓ, (l1_wsum_le ℓ).trans hl, wordPerm_eq_orbitMap s hy ℓ hl⟩

theorem reach_orbitMap_orbitMap {y : X} {u v : Fin d → ℤ}
    (hy : DefectFree s y (l1 u + l1 (v - u))) :
    Reach s (orbitMap s y u) (orbitMap s y v) (l1 (v - u)) := by
  have := orbitMap_orbitMap s hy
  rw [add_sub_cancel] at this
  rw [← this]
  exact reach_orbitMap s _ _

variable [DecidableEq X]

instance : DecidablePred (IsDefect s) := fun y => by
  unfold IsDefect
  infer_instance

theorem card_defect_le [Fintype X] : (univ.filter (IsDefect s)).card ≤ 4 * defectCount s := by
  set B : Fin d → Fin d → Finset X := fun i j => univ.filter fun x => s i (s j x) ≠ s j (s i x)
    with hB
  have hsub : univ.filter (IsDefect s) ⊆ univ.biUnion fun i => univ.biUnion fun j =>
      if i < j then (B i j ∪ (B i j).image (s i)) ∪ ((B i j).image (s j) ∪
        (B i j).image (s i * s j)) else ∅ := by
    intro y hy
    obtain ⟨k, k', hlt, b, b', hne⟩ := (mem_filter.1 hy).2
    simp only [mem_biUnion, mem_univ, true_and]
    refine ⟨k, k', ?_⟩
    rw [ite_eq_left hlt]
    simp only [mem_union, mem_image]
    cases b <;> cases b' <;> simp only [letter_true, letter_false] at hne
    · obtain ⟨u, rfl⟩ : ∃ u, y = s k (s k' u) :=
        ⟨(s k')⁻¹ ((s k)⁻¹ y), by rw [perm_apply_inv, perm_apply_inv]⟩
      rw [perm_inv_apply, perm_inv_apply] at hne
      refine Or.inr (Or.inr ⟨u, mem_filter.2 ⟨mem_univ _, fun hc => hne ?_⟩, rfl⟩)
      rw [hc, perm_inv_apply, perm_inv_apply]
    · obtain ⟨u, rfl⟩ : ∃ u, y = s k u := ⟨(s k)⁻¹ y, by rw [perm_apply_inv]⟩
      rw [perm_inv_apply] at hne
      refine Or.inl (Or.inr ⟨u, mem_filter.2 ⟨mem_univ _, fun hc => hne ?_⟩, rfl⟩)
      rw [← hc, perm_inv_apply]
    · obtain ⟨u, rfl⟩ : ∃ u, y = s k' u := ⟨(s k')⁻¹ y, by rw [perm_apply_inv]⟩
      rw [perm_inv_apply] at hne
      refine Or.inr (Or.inl ⟨u, mem_filter.2 ⟨mem_univ _, fun hc => hne ?_⟩, rfl⟩)
      rw [hc, perm_inv_apply]
    · exact Or.inl (Or.inl (mem_filter.2 ⟨mem_univ _, hne⟩))
  calc (univ.filter (IsDefect s)).card ≤ _ := card_le_card hsub
    _ ≤ ∑ i, (univ.biUnion fun j => if i < j then (B i j ∪ (B i j).image (s i)) ∪
          ((B i j).image (s j) ∪ (B i j).image (s i * s j)) else ∅).card := card_biUnion_le
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, if i < j then 4 * (B i j).card else 0 := by
        refine sum_le_sum fun i _ => card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
        split_ifs
        · refine (card_union_le _ _).trans ?_
          refine (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)).trans ?_
          have h1 := card_image_le (s := B i j) (f := s i)
          have h2 := card_image_le (s := B i j) (f := s j)
          have h3 := card_image_le (s := B i j) (f := s i * s j)
          omega
        · simp
    _ = 4 * defectCount s := by
        rw [defectCount_eq_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        split_ifs <;> simp [hB]

theorem pairwiseCommuting_of_defect_zero [Fintype X] (h : defectCount s = 0) :
    PairwiseCommuting s := by
  have hb : univ.filter (IsDefect s) = ∅ := by
    have := card_defect_le s
    rw [h, mul_zero] at this
    exact card_eq_zero.1 (Nat.le_zero.1 this)
  intro i j
  ext x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · by_contra hne
    have : x ∈ univ.filter (IsDefect s) := mem_filter.2 ⟨mem_univ _, ⟨i, j, hij, true, true, hne⟩⟩
    rw [hb] at this
    simp at this
  · rfl
  · by_contra hne
    have : x ∈ univ.filter (IsDefect s) :=
      mem_filter.2 ⟨mem_univ _, ⟨j, i, hij, true, true, Ne.symm hne⟩⟩
    rw [hb] at this
    simp at this

def ball (y : X) (l : ℕ) : Finset X :=
  (range (l + 1)).biUnion fun j =>
    (univ : Finset (Fin j → Fin d × Bool)).image fun f => wordPerm s (List.ofFn f) y

theorem mem_ball {y z : X} {l : ℕ} : z ∈ ball s y l ↔ Reach s y z l := by
  simp only [ball, mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, f, rfl⟩
    exact ⟨List.ofFn f, by rw [List.length_ofFn]; omega, rfl⟩
  · rintro ⟨ℓ, hl, rfl⟩
    exact ⟨ℓ.length, by omega, ℓ.get, by rw [List.ofFn_get]⟩

variable [Fintype X]

theorem card_reach_defect_le (l : ℕ) :
    ((univ.filter (IsDefect s)).biUnion fun β => ball s β l).card ≤
      (univ.filter (IsDefect s)).card * (2 * l + 1) ^ d := by
  classical
  have hsub : ((univ.filter (IsDefect s)).biUnion fun β => ball s β l) ⊆
      ((univ.filter (IsDefect s)) ×ˢ (box l : Finset (Fin d → ℤ))).image
        fun q => (wordPerm s (canon q.2))⁻¹ q.1 := by
    intro y hy
    obtain ⟨β₀, hβ₀, hyβ₀⟩ := mem_biUnion.1 hy
    have hP : ∃ t, ∃ β, IsDefect s β ∧ Reach s y β t :=
      ⟨l, β₀, (mem_filter.1 hβ₀).2, Reach.symm s ((mem_ball s).1 hyβ₀)⟩
    obtain ⟨β, hβ, hdist⟩ := Nat.find_spec hP
    have hmin : ∀ t < Nat.find hP, ¬ ∃ β, IsDefect s β ∧ Reach s y β t :=
        fun t ht => Nat.find_min hP ht
    have hle : Nat.find hP ≤ l :=
      Nat.find_min' hP ⟨β₀, (mem_filter.1 hβ₀).2, Reach.symm s ((mem_ball s).1 hyβ₀)⟩
    obtain ⟨w, hw, hβw⟩ : ∃ w : Fin d → ℤ, l1 w ≤ Nat.find hP ∧ β = orbitMap s y w := by
      rcases Nat.eq_zero_or_pos (Nat.find hP) with h0 | hpos
      · obtain ⟨ℓ, hl, hℓ⟩ := hdist
        rw [h0] at hl
        rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)] at hℓ
        exact ⟨0, by simp, by rw [orbitMap_zero, ← hℓ]; rfl⟩
      · have hdf : DefectFree s y (Nat.find hP - 1) := by
          intro ℓ hl hfail
          exact hmin (Nat.find hP - 1) (by omega) ⟨_, hfail, ℓ, hl, rfl⟩
        have := exists_orbitMap_of_reach s hdf (by rwa [Nat.sub_add_cancel hpos])
        obtain ⟨w, hw, hβw⟩ := this
        exact ⟨w, by omega, hβw⟩
    rw [mem_image]
    refine ⟨(β, w), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hβ⟩,
      mem_box.2 ((nrm_le_l1 w).trans (hw.trans hle))⟩, ?_⟩
    show (wordPerm s (canon w))⁻¹ β = y
    rw [hβw, orbitMap, perm_inv_apply]
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = _ := by rw [card_product, card_box]

end B0041
