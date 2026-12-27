module

public import B0155.Prism.Lower
public import B0155.Prism.OrbitData
public import Mathlib.Data.List.Sort

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

def lehmerRank (prev : List (Fin 6)) (a : Fin 6) : ℕ :=
  a.val - (prev.filter fun b => decide (b < a)).length

def prismClassIndex (x : Fin 6 → Fin 6) : ℕ :=
  ((((prismClassTable.getD (x 0).val []).getD (lehmerRank [x 0] (x 1)) []).getD
    (lehmerRank [x 0, x 1] (x 2)) []).getD (lehmerRank [x 0, x 1, x 2] (x 3)) []).getD
      (lehmerRank [x 0, x 1, x 2, x 3] (x 4)) 0

def prismEdgeList : List (Fin 6 × Fin 6) :=
  [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)]

def orderedInsertNat (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: orderedInsertNat a l

def insertionSortNat : List ℕ → List ℕ
  | [] => []
  | a :: l => orderedInsertNat a (insertionSortNat l)

theorem perm_orderedInsertNat (a : ℕ) : ∀ l : List ℕ, (orderedInsertNat a l).Perm (a :: l)
  | [] => List.Perm.refl _
  | b :: l => by
    unfold orderedInsertNat
    split_ifs
    · exact List.Perm.refl _
    · exact ((perm_orderedInsertNat a l).cons b).trans (List.Perm.swap a b l)

theorem perm_insertionSortNat : ∀ l : List ℕ, (insertionSortNat l).Perm l
  | [] => List.Perm.refl _
  | a :: l => (perm_orderedInsertNat a _).trans ((perm_insertionSortNat l).cons a)

def distinctList : List (Fin 6) → Bool
  | [] => true
  | a :: l => !(l.contains a) && distinctList l

theorem distinctList_of_nodup : ∀ {l : List (Fin 6)}, l.Nodup → distinctList l = true
  | [], _ => rfl
  | a :: l, h => by
    rw [List.nodup_cons] at h
    simp [distinctList, h.1, distinctList_of_nodup h.2]

def prismNeighbourIndices (x : Fin 6 → Fin 6) : List ℕ :=
  insertionSortNat (prismEdgeList.map fun e => prismClassIndex (Equiv.swap e.1 e.2 ∘ x))

def prismStateCheck (x : Fin 6 → Fin 6) : Bool :=
  decide (prismClassIndex x < 84) &&
    (prismNeighbourIndices x == prismNeighbourClasses.getD (prismClassIndex x) []) &&
      (layerClassValue 3 1 1 (x 0) (x 2) (x 4) == prismClassLayer.getD (prismClassIndex x) 0) &&
        (prismClassIndex x != 0 || (List.finRange 6).all fun i => x i == i)

def prismStateCheckAll : Bool :=
  (List.finRange 6).all fun a₀ => (List.finRange 6).all fun a₁ => (List.finRange 6).all fun a₂ =>
    (List.finRange 6).all fun a₃ => (List.finRange 6).all fun a₄ => (List.finRange 6).all fun a₅ =>
      !distinctList [a₀, a₁, a₂, a₃, a₄, a₅] || prismStateCheck ![a₀, a₁, a₂, a₃, a₄, a₅]

theorem prismStateCheckAll_eq : prismStateCheckAll = true := by
  decide +kernel

theorem prismStateCheck_all (a₀ a₁ a₂ a₃ a₄ a₅ : Fin 6) (h : [a₀, a₁, a₂, a₃, a₄, a₅].Nodup) :
    prismStateCheck ![a₀, a₁, a₂, a₃, a₄, a₅] = true := by
  have hc := prismStateCheckAll_eq
  simp only [prismStateCheckAll, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.or_eq_true, Bool.not_eq_true'] at hc
  refine (hc a₀ a₁ a₂ a₃ a₄ a₅).resolve_left ?_
  simp [distinctList_of_nodup h]

theorem prismStateCheck_of_injective {x : Fin 6 → Fin 6} (hx : Function.Injective x) :
    prismStateCheck x = true := by
  have hl : [x 0, x 1, x 2, x 3, x 4, x 5] = List.ofFn x := rfl
  have h := prismStateCheck_all (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    (hl ▸ List.nodup_ofFn.2 hx)
  have e : ![x 0, x 1, x 2, x 3, x 4, x 5] = x := by
    funext i
    fin_cases i <;> rfl
  rwa [e] at h

theorem prismStateCheck_spec {x : Fin 6 → Fin 6} (h : prismStateCheck x = true) :
    prismClassIndex x < 84 ∧
      prismNeighbourIndices x = prismNeighbourClasses.getD (prismClassIndex x) [] ∧
        layerClassValue 3 1 1 (x 0) (x 2) (x 4) = prismClassLayer.getD (prismClassIndex x) 0 ∧
          (prismClassIndex x = 0 → x = id) := by
  simp only [prismStateCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange, forall_const] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, fun h0 => funext (h4.resolve_left (not_not.2 h0))⟩

theorem prismStateCheck_embedding (x : Fin 6 ↪ Fin 6) :
    prismClassIndex x < 84 ∧
      prismNeighbourIndices x = prismNeighbourClasses.getD (prismClassIndex x) [] ∧
        layerClassValue 3 1 1 (x 0) (x 2) (x 4) = prismClassLayer.getD (prismClassIndex x) 0 ∧
          (prismClassIndex x = 0 → (x : Fin 6 → Fin 6) = id) :=
  prismStateCheck_spec (prismStateCheck_of_injective x.injective)

def prismClass (x : Fin 6 ↪ Fin 6) : Fin 84 :=
  ⟨prismClassIndex x % 84, Nat.mod_lt _ (by norm_num)⟩

theorem prismClass_val (x : Fin 6 ↪ Fin 6) : (prismClass x).val = prismClassIndex x :=
  Nat.mod_eq_of_lt (prismStateCheck_embedding x).1

def neighbourClasses (i : Fin 84) : List ℕ := prismNeighbourClasses.getD i []

def classSize (i : Fin 84) : ℕ := prismClassSize.getD i 0

def classLayer (i : Fin 84) : ℤ := prismClassLayer.getD i 0

def liftClass (c : Fin 84 → ℝ) (n : ℕ) : ℝ := if h : n < 84 then c ⟨n, h⟩ else 0

theorem liftClass_prismClass (c : Fin 84 → ℝ) (x : Fin 6 ↪ Fin 6) :
    liftClass c (prismClassIndex x) = c (prismClass x) := by
  have h := (prismStateCheck_embedding x).1
  rw [liftClass, dite_eq_left h]
  congr 1
  exact Fin.ext (prismClass_val x).symm

theorem layerFunction_eq_classLayer (x : Fin 6 ↪ Fin 6) :
    layerFunction 3 1 1 x = classLayer (prismClass x) := by
  rw [layerFunction, (prismStateCheck_embedding x).2.2.1, classLayer, prismClass_val]

theorem prismClass_eq_zero_iff (x : Fin 6 ↪ Fin 6) :
    prismClass x = 0 ↔ x = Function.Embedding.refl _ := by
  constructor
  · intro h
    have h0 : prismClassIndex x = 0 := by
      rw [← prismClass_val, h]
      rfl
    exact DFunLike.coe_injective ((prismStateCheck_embedding x).2.2.2 h0)
  · rintro rfl
    have h : prismClassIndex id = 0 := by decide +kernel
    exact Fin.ext ((prismClass_val _).trans h)

theorem sum_prismEdges (H : Fin 6 → Fin 6 → ℝ) :
    ∑ a, ∑ b, (if a < b ∧ triangularPrism.Adj a b then H a b else 0) =
      (prismEdgeList.map fun e => H e.1 e.2).sum := by
  have hc : ∀ a b : Fin 6,
      (a < b ∧ triangularPrism.Adj a b) ↔ (a, b) ∈ prismEdgeList.toFinset := by
    decide +kernel
  have hn : prismEdgeList.Nodup := by decide
  calc _ = ∑ p : Fin 6 × Fin 6,
        (if p.1 < p.2 ∧ triangularPrism.Adj p.1 p.2 then H p.1 p.2 else 0) :=
          (Fintype.sum_prod_type' _).symm
    _ = ∑ p : Fin 6 × Fin 6, (if p ∈ prismEdgeList.toFinset then H p.1 p.2 else 0) :=
          Finset.sum_congr rfl fun p _ => if_congr (hc p.1 p.2) rfl rfl
    _ = ∑ p ∈ prismEdgeList.toFinset, H p.1 p.2 := Fintype.sum_ite_mem _ _
    _ = _ := List.sum_toFinset _ hn

theorem coe_trans_swap_six (x : Fin 6 ↪ Fin 6) (a b : Fin 6) :
    ((x.trans (Equiv.swap a b).toEmbedding : Fin 6 ↪ Fin 6) : Fin 6 → Fin 6) =
      Equiv.swap a b ∘ x :=
  rfl

theorem sum_edges_prismClass (x : Fin 6 ↪ Fin 6) (F : ℕ → ℝ) :
    ∑ a, ∑ b, (if a < b ∧ triangularPrism.Adj a b then
      F (prismClassIndex (Equiv.swap a b ∘ x)) else 0) =
      ((neighbourClasses (prismClass x)).map F).sum := by
  rw [sum_prismEdges (fun a b => F (prismClassIndex (Equiv.swap a b ∘ x)))]
  have hT : neighbourClasses (prismClass x) = prismNeighbourIndices x := by
    rw [neighbourClasses, prismClass_val, (prismStateCheck_embedding x).2.1]
  rw [hT, prismNeighbourIndices]
  have hp := perm_insertionSortNat
    (prismEdgeList.map fun e => prismClassIndex (Equiv.swap e.1 e.2 ∘ x))
  rw [(hp.map F).sum_eq, List.map_map]
  rfl

theorem generator_mulVec_classFunction (c : Fin 84 → ℝ) (x : Fin 6 ↪ Fin 6) :
    (generator (interchangeRates 6 prismRates) *ᵥ fun y => c (prismClass y)) x =
      9 * c (prismClass x) - ((neighbourClasses (prismClass x)).map (liftClass c)).sum := by
  rw [generator_interchangeRates_mulVec]
  have h1 : ∀ a b : Fin 6, (if a < b then prismRates a b *
      (c (prismClass x) - c (prismClass (x.trans (Equiv.swap a b).toEmbedding))) else 0) =
      (if a < b ∧ triangularPrism.Adj a b then (1 : ℝ) else 0) * c (prismClass x) -
        (if a < b ∧ triangularPrism.Adj a b then
          liftClass c (prismClassIndex (Equiv.swap a b ∘ x)) else 0) := by
    intro a b
    have hl : liftClass c (prismClassIndex (Equiv.swap a b ∘ x)) =
        c (prismClass (x.trans (Equiv.swap a b).toEmbedding)) :=
      liftClass_prismClass c (x.trans (Equiv.swap a b).toEmbedding)
    rw [prismRates, unitRates_apply, hl]
    by_cases hab : a < b <;> by_cases hG : triangularPrism.Adj a b <;> simp [hab, hG]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 a b) ?_
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [sum_edges_prismClass x (liftClass c)]
  have h9 : ∑ a : Fin 6, ∑ b : Fin 6,
      (if a < b ∧ triangularPrism.Adj a b then (1 : ℝ) else 0) = 9 := by
    rw [sum_prismEdges (fun _ _ => 1)]
    simp [prismEdgeList]
    norm_num
  rw [h9]

def classCount (i : Fin 84) : ℕ :=
  (univ.filter fun x : Fin 6 ↪ Fin 6 => prismClass x = i).card

theorem sum_classFunction_count (Ψ : Fin 84 → ℝ) :
    ∑ x : Fin 6 ↪ Fin 6, Ψ (prismClass x) = ∑ i, (classCount i : ℝ) * Ψ i := by
  rw [← Finset.sum_fiberwise' univ prismClass Ψ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

theorem sum_map_indicator (l : List ℕ) (m : ℕ) :
    (l.map fun n => if n = m then (1 : ℝ) else 0).sum = (l.count m : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases h : a = m <;> simp [h, add_comm]

def swapEquiv (a b : Fin 6) : (Fin 6 ↪ Fin 6) ≃ (Fin 6 ↪ Fin 6) where
  toFun x := x.trans (Equiv.swap a b).toEmbedding
  invFun x := x.trans (Equiv.swap a b).toEmbedding
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

def edgeCount (x : Fin 6 ↪ Fin 6) (j : Fin 84) : ℝ :=
  ∑ a, ∑ b, if a < b ∧ triangularPrism.Adj a b then
    (if prismClass (x.trans (Equiv.swap a b).toEmbedding) = j then (1 : ℝ) else 0) else 0

theorem edgeCount_eq (x : Fin 6 ↪ Fin 6) (j : Fin 84) :
    edgeCount x j = ((neighbourClasses (prismClass x)).count j.val : ℝ) := by
  unfold edgeCount
  rw [← sum_map_indicator, ← sum_edges_prismClass x (fun n => if n = j.val then 1 else 0)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h : prismClass (x.trans (Equiv.swap a b).toEmbedding) = j ↔
      prismClassIndex (Equiv.swap a b ∘ x) = j.val := by
    rw [← coe_trans_swap_six, ← prismClass_val, Fin.val_inj]
  simp only [h]

theorem classCount_balance (i j : Fin 84) :
    (classCount i : ℝ) * ((neighbourClasses i).count j.val : ℝ) =
      classCount j * ((neighbourClasses j).count i.val : ℝ) := by
  have key : ∀ i j : Fin 84, (classCount i : ℝ) * ((neighbourClasses i).count j.val : ℝ) =
      ∑ a, ∑ b, ∑ x : Fin 6 ↪ Fin 6, (if a < b ∧ triangularPrism.Adj a b then
        (if prismClass x = i ∧ prismClass (x.trans (Equiv.swap a b).toEmbedding) = j then
          (1 : ℝ) else 0) else 0) := by
    intro i j
    have h1 : (classCount i : ℝ) * ((neighbourClasses i).count j.val : ℝ) =
        ∑ x : Fin 6 ↪ Fin 6, if prismClass x = i then edgeCount x j else 0 := by
      have := sum_classFunction_count
        (fun k => if k = i then ((neighbourClasses k).count j.val : ℝ) else 0)
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
      rw [← this]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rw [edgeCount_eq, hx]
      · rfl
    have h2 : ∀ x : Fin 6 ↪ Fin 6, (if prismClass x = i then edgeCount x j else 0) =
        ∑ a, ∑ b, (if a < b ∧ triangularPrism.Adj a b then
          (if prismClass x = i ∧ prismClass (x.trans (Equiv.swap a b).toEmbedding) = j then
            (1 : ℝ) else 0) else 0) := by
      intro x
      unfold edgeCount
      by_cases hx : prismClass x = i <;> simp [hx]
    rw [h1, Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [key i j, key j i]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← (swapEquiv a b).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [swapEquiv, Equiv.coe_fn_mk]
  have hx : (x.trans (Equiv.swap a b).toEmbedding).trans (Equiv.swap a b).toEmbedding = x := by
    ext i
    simp
  simp only [hx, and_comm]

theorem classSize_spec : ∀ n, n < 84 → n ≠ 0 →
    prismClassParent.getD n 0 < n ∧
      0 < (prismNeighbourClasses.getD n []).count (prismClassParent.getD n 0) ∧
        prismClassSize.getD n 0 *
            (prismNeighbourClasses.getD n []).count (prismClassParent.getD n 0) =
          prismClassSize.getD (prismClassParent.getD n 0) 0 *
            (prismNeighbourClasses.getD (prismClassParent.getD n 0) []).count n := by
  decide +kernel

theorem classCount_zero : classCount 0 = 1 := by
  rw [classCount, Finset.card_eq_one]
  refine ⟨Function.Embedding.refl _, ?_⟩
  ext x
  simp [prismClass_eq_zero_iff]

theorem classCount_eq_classSize (i : Fin 84) : classCount i = classSize i := by
  obtain ⟨n, hn⟩ := i
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      rw [show (⟨0, hn⟩ : Fin 84) = 0 from rfl, classCount_zero]
      rfl
    · obtain ⟨hp, hc, hs⟩ := classSize_spec n hn (Nat.pos_iff_ne_zero.1 hpos)
      set p := prismClassParent.getD n 0 with hpdef
      have hp84 : p < 84 := hp.trans hn
      have hIH := ih p hp hp84
      have hb := classCount_balance ⟨n, hn⟩ ⟨p, hp84⟩
      rw [hIH] at hb
      have hs' : (classSize ⟨n, hn⟩ : ℝ) * ((neighbourClasses ⟨n, hn⟩).count p : ℝ) =
          (classSize ⟨p, hp84⟩ : ℝ) * ((neighbourClasses ⟨p, hp84⟩).count n : ℝ) := by
        have := hs
        exact_mod_cast this
      have hc' : (0 : ℝ) < ((neighbourClasses ⟨n, hn⟩).count p : ℝ) := by
        have := hc
        exact_mod_cast this
      have : (classCount ⟨n, hn⟩ : ℝ) = classSize ⟨n, hn⟩ := by
        have := hb.trans hs'.symm
        exact mul_right_cancel₀ hc'.ne' this
      exact_mod_cast this

theorem sum_classFunction (Ψ : Fin 84 → ℝ) :
    ∑ x : Fin 6 ↪ Fin 6, Ψ (prismClass x) = ∑ i, (classSize i : ℝ) * Ψ i := by
  rw [sum_classFunction_count]
  simp only [classCount_eq_classSize]

end

end B0155
