module

public import B0191.Thompson.BinaryGraphs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs

@[expose] public section

namespace B0191

noncomputable section

def wordCode (w : List Bool) : ℕ := w.foldl (fun c b => 2 * c + b.toNat) 1

theorem wordCode_nil : wordCode [] = 1 := rfl

theorem wordCode_append_singleton (w : List Bool) (b : Bool) :
    wordCode (w ++ [b]) = 2 * wordCode w + b.toNat := by
  simp [wordCode, List.foldl_append]

theorem wordCode_pos (w : List Bool) : 0 < wordCode w := by
  induction w using List.reverseRecOn with
  | nil => rw [wordCode_nil]; omega
  | append_singleton w b ih => rw [wordCode_append_singleton]; omega

theorem wordCode_lt_append_singleton (w : List Bool) (b : Bool) :
    wordCode w < wordCode (w ++ [b]) := by
  have := wordCode_pos w
  rw [wordCode_append_singleton]
  omega

theorem wordCode_lt_pow (w : List Bool) : wordCode w < 2 ^ (w.length + 1) := by
  induction w using List.reverseRecOn with
  | nil => rw [wordCode_nil]; simp
  | append_singleton w b ih =>
    have hb := Bool.toNat_le b
    rw [wordCode_append_singleton, List.length_append, List.length_singleton, pow_succ]
    omega

theorem wordCode_le_of_prefix {x y : List Bool} (h : x <+: y) : wordCode x ≤ wordCode y := by
  obtain ⟨u, rfl⟩ := h
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    rw [← List.append_assoc]
    exact ih.trans (wordCode_lt_append_singleton _ b).le

theorem wordCode_injective : Function.Injective wordCode := by
  intro x
  induction x using List.reverseRecOn with
  | nil =>
    intro y hy
    induction y using List.reverseRecOn with
    | nil => rfl
    | append_singleton y b _ =>
      have := wordCode_pos y
      rw [wordCode_nil, wordCode_append_singleton] at hy
      exact absurd hy (by omega)
  | append_singleton x a ih =>
    intro y hy
    induction y using List.reverseRecOn with
    | nil =>
      have := wordCode_pos x
      rw [wordCode_nil, wordCode_append_singleton] at hy
      exact absurd hy (by omega)
    | append_singleton y b _ =>
      rw [wordCode_append_singleton, wordCode_append_singleton] at hy
      have hab : a = b := by
        cases a <;> cases b <;> simp at hy ⊢ <;> omega
      subst hab
      rw [ih (by omega : wordCode x = wordCode y)]

def wordsBelow (N : ℕ) : Finset (List Bool) :=
  ((Set.finite_lt_nat N).preimage wordCode_injective.injOn).toFinset

theorem mem_wordsBelow {N : ℕ} {w : List Bool} : w ∈ wordsBelow N ↔ wordCode w < N := by
  simp [wordsBelow]

theorem card_wordsBelow_le (N : ℕ) : (wordsBelow N).card ≤ N := by
  have h := Finset.card_le_card_of_injOn wordCode (s := wordsBelow N) (t := Finset.range N)
    (fun w hw => by
      rw [Finset.mem_coe, mem_wordsBelow] at hw
      rw [Finset.mem_coe, Finset.mem_range]
      exact hw)
    wordCode_injective.injOn
  rwa [Finset.card_range] at h

variable {n : ℕ}

def IsInjectiveBelow (z : BinaryGraph n) (N : ℕ) : Prop :=
  ∀ x y : List Bool, wordCode x < N → wordCode y < N → walk z x = walk z y → x = y

theorem isInjectiveToDepth_of_below {z : BinaryGraph n} {r : ℕ}
    (h : IsInjectiveBelow z (2 ^ (r + 1))) : IsInjectiveToDepth z r := by
  intro x y hx hy hxy
  have h1 := wordCode_lt_pow x
  have h2 := wordCode_lt_pow y
  have h3 : 2 ^ (x.length + 1) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 ^ (y.length + 1) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h x y (by omega) (by omega) hxy

theorem walk_update {z : BinaryGraph n} {e : Fin (n + 1) × Bool} (t : Fin (n + 1))
    {x : List Bool} (h : ∀ (q : List Bool) (c : Bool), q ++ [c] <+: x → (walk z q, c) ≠ e) :
    walk (Function.update z e t) x = walk z x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x c ih =>
    rw [walk_append_singleton, walk_append_singleton,
      ih fun q c' hq => h q c' (hq.trans (List.prefix_append _ _)),
      Function.update_of_ne (h x c (List.prefix_refl _))]

theorem card_filter_update_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α) (A : Finset (α → β)) (S : (α → β) → Finset β) (s : ℕ)
    (hA : ∀ z ∈ A, ∀ t, Function.update z e t ∈ A)
    (hS : ∀ z ∈ A, ∀ t, S (Function.update z e t) = S z) (hs : ∀ z ∈ A, (S z).card ≤ s) :
    (A.filter fun z => z e ∈ S z).card * Fintype.card β ≤ s * A.card := by
  have h1 : ((A.filter fun z => z e ∈ S z) ×ˢ (Finset.univ : Finset β)).card ≤
      (A.sigma S).card := by
    refine Finset.card_le_card_of_injOn
      (fun q => (⟨Function.update q.1 e q.2, q.1 e⟩ : Σ _ : α → β, β)) ?_ ?_
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hq
      rw [Finset.mem_coe, Finset.mem_sigma]
      refine ⟨hA _ hq.1.1 _, ?_⟩
      rw [hS _ hq.1.1]
      exact hq.1.2
    · intro q₁ _ q₂ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      obtain ⟨hu, he⟩ := h
      have h2 : q₁.2 = q₂.2 := by
        have := congrFun hu e
        rwa [Function.update_self, Function.update_self] at this
      refine Prod.ext (funext fun a => ?_) h2
      by_cases ha : a = e
      · rw [ha, he]
      · have := congrFun hu a
        rwa [Function.update_of_ne ha, Function.update_of_ne ha] at this
  rw [Finset.card_product, Finset.card_univ, Finset.card_sigma] at h1
  calc (A.filter fun z => z e ∈ S z).card * Fintype.card β ≤ ∑ z ∈ A, (S z).card := h1
    _ ≤ A.card • s := Finset.sum_le_card_nsmul _ _ _ hs
    _ = s * A.card := by rw [smul_eq_mul, mul_comm]

open Classical in
def collisionSet (n : ℕ) (y : List Bool) : Finset (BinaryGraph n) :=
  Finset.univ.filter fun z => IsInjectiveBelow z (wordCode y) ∧
    ∃ x : List Bool, wordCode x < wordCode y ∧ walk z x = walk z y

theorem walk_update_of_injectiveBelow {z : BinaryGraph n} {p : List Bool} {b : Bool}
    (hz : IsInjectiveBelow z (wordCode (p ++ [b]))) (t : Fin (n + 1)) {x : List Bool}
    (hx : wordCode x < wordCode (p ++ [b])) :
    walk (Function.update z (walk z p, b) t) x = walk z x := by
  refine walk_update t fun q c hq h => ?_
  have h1 : walk z q = walk z p := congrArg Prod.fst h
  have hcb : c = b := congrArg Prod.snd h
  have hqx := wordCode_le_of_prefix hq
  have hq1 := wordCode_lt_append_singleton q c
  have hp := wordCode_lt_append_singleton p b
  have hqp : q = p := hz q p (by omega) hp h1
  rw [hqp, hcb] at hqx
  omega

theorem card_collisionSet_le (y : List Bool) :
    (collisionSet n y).card * (n + 1) ≤ wordCode y * Fintype.card (BinaryGraph n) := by
  classical
  induction y using List.reverseRecOn with
  | nil =>
    have : collisionSet n [] = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      simp only [collisionSet, Finset.mem_filter] at hz
      obtain ⟨-, -, x, hx, -⟩ := hz
      have := wordCode_pos x
      rw [wordCode_nil] at hx
      omega
    rw [this, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  | append_singleton p b _ =>
    have hN : ∀ x : List Bool, x ∈ wordsBelow (wordCode (p ++ [b])) ↔
        wordCode x < wordCode (p ++ [b]) := fun x => mem_wordsBelow
    let A : Finset (BinaryGraph n) :=
      Finset.univ.filter fun z : BinaryGraph n => IsInjectiveBelow z (wordCode (p ++ [b]))
    let P : Fin (n + 1) → Finset (BinaryGraph n) := fun v => A.filter fun z => walk z p = v
    let S : BinaryGraph n → Finset (Fin (n + 1)) := fun z =>
      (wordsBelow (wordCode (p ++ [b]))).image (walk z)
    let Q : Fin (n + 1) → Finset (BinaryGraph n) := fun v =>
      (P v).filter fun z => z (v, b) ∈ S z
    have hsub : collisionSet n (p ++ [b]) ⊆ Finset.univ.biUnion Q := by
      intro z hz
      simp only [collisionSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨hinj, x, hx, hxy⟩ := hz
      refine Finset.mem_biUnion.2 ⟨walk z p, Finset.mem_univ _, ?_⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_univ _, hinj⟩, rfl⟩, Finset.mem_image.2 ⟨x, (hN x).2 hx, ?_⟩⟩
      rw [hxy, walk_append_singleton]
    have hQ : ∀ v, (Q v).card * (n + 1) ≤ wordCode (p ++ [b]) * (P v).card := by
      intro v
      have := card_filter_update_le (v, b) (P v) S (wordCode (p ++ [b])) ?_ ?_ ?_
      · rw [Fintype.card_fin] at this
        exact this
      · intro z hz t
        simp only [P, A, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        obtain ⟨hinj, rfl⟩ := hz
        have hw : ∀ x, wordCode x < wordCode (p ++ [b]) →
            walk (Function.update z (walk z p, b) t) x = walk z x :=
          fun x hx => walk_update_of_injectiveBelow hinj t hx
        refine ⟨fun x y hx hy hxy => hinj x y hx hy ?_, hw p (wordCode_lt_append_singleton p b)⟩
        rwa [hw x hx, hw y hy] at hxy
      · intro z hz t
        simp only [P, A, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        obtain ⟨hinj, rfl⟩ := hz
        refine Finset.image_congr fun x hx => ?_
        rw [Finset.mem_coe, hN] at hx
        exact walk_update_of_injectiveBelow hinj t hx
      · intro z _
        exact Finset.card_image_le.trans (card_wordsBelow_le _)
    have hP : ∑ v, (P v).card ≤ Fintype.card (BinaryGraph n) := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun z => walk z p) (s := A)
        (t := Finset.univ) (fun z _ => Finset.mem_coe.2 (Finset.mem_univ _))
      rw [← h]
      exact Finset.card_le_univ _
    calc (collisionSet n (p ++ [b])).card * (n + 1)
        ≤ (∑ v, (Q v).card) * (n + 1) := by
          gcongr
          exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ v, (Q v).card * (n + 1) := by rw [Finset.sum_mul]
      _ ≤ ∑ v, wordCode (p ++ [b]) * (P v).card := Finset.sum_le_sum fun v _ => hQ v
      _ = wordCode (p ++ [b]) * ∑ v, (P v).card := by rw [Finset.mul_sum]
      _ ≤ wordCode (p ++ [b]) * Fintype.card (BinaryGraph n) := Nat.mul_le_mul_left _ hP

theorem exists_collision {z : BinaryGraph n} {M : ℕ} (h : ¬ IsInjectiveBelow z M) :
    ∃ y : List Bool, wordCode y < M ∧ IsInjectiveBelow z (wordCode y) ∧
      ∃ x : List Bool, wordCode x < wordCode y ∧ walk z x = walk z y := by
  induction M with
  | zero => exact (h fun x _ hx => absurd hx (Nat.not_lt_zero _)).elim
  | succ M ih =>
    by_cases hM : IsInjectiveBelow z M
    · simp only [IsInjectiveBelow, not_forall] at h
      obtain ⟨x, y, hx, hy, hxy, hne⟩ := h
      have key : ∀ x y : List Bool, wordCode x < M + 1 → wordCode y = M →
          walk z x = walk z y → x ≠ y → ∃ y : List Bool, wordCode y < M + 1 ∧
            IsInjectiveBelow z (wordCode y) ∧
            ∃ x : List Bool, wordCode x < wordCode y ∧ walk z x = walk z y := by
        intro x y hx hy hxy hne
        refine ⟨y, by omega, hy ▸ hM, x, ?_, hxy⟩
        rcases Nat.lt_or_ge (wordCode x) M with h1 | h1
        · omega
        · have hc : wordCode x = wordCode y := by omega
          exact absurd (wordCode_injective hc) hne
      rcases Nat.lt_or_ge (wordCode y) M with h1 | h1
      · rcases Nat.lt_or_ge (wordCode x) M with h2 | h2
        · exact absurd (hM x y h2 h1 hxy) hne
        · exact key y x hy (by omega) hxy.symm (Ne.symm hne)
      · exact key x y hx (by omega) hxy hne
    · obtain ⟨y, hy, h1, h2⟩ := ih hM
      exact ⟨y, by omega, h1, h2⟩

open Classical in
theorem card_not_injectiveBelow_le (M : ℕ) :
    (Finset.univ.filter fun z : BinaryGraph n => ¬ IsInjectiveBelow z M).card * (n + 1) ≤
      M * M * Fintype.card (BinaryGraph n) := by
  have hsub : (Finset.univ.filter fun z : BinaryGraph n => ¬ IsInjectiveBelow z M) ⊆
      (wordsBelow M).biUnion (collisionSet n) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨y, hy, h1, h2⟩ := exists_collision hz.2
    refine Finset.mem_biUnion.2 ⟨y, mem_wordsBelow.2 hy, ?_⟩
    simp only [collisionSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h1, h2⟩
  calc (Finset.univ.filter fun z : BinaryGraph n => ¬ IsInjectiveBelow z M).card * (n + 1)
      ≤ (∑ y ∈ wordsBelow M, (collisionSet n y).card) * (n + 1) := by
        gcongr
        exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ y ∈ wordsBelow M, (collisionSet n y).card * (n + 1) := by rw [Finset.sum_mul]
    _ ≤ ∑ y ∈ wordsBelow M, M * Fintype.card (BinaryGraph n) := by
        refine Finset.sum_le_sum fun y hy => (card_collisionSet_le y).trans ?_
        rw [mem_wordsBelow] at hy
        exact Nat.mul_le_mul_right _ hy.le
    _ = (wordsBelow M).card * (M * Fintype.card (BinaryGraph n)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ M * (M * Fintype.card (BinaryGraph n)) := Nat.mul_le_mul_right _ (card_wordsBelow_le M)
    _ = M * M * Fintype.card (BinaryGraph n) := (Nat.mul_assoc _ _ _).symm

open Classical in
theorem card_not_injectiveToDepth_le (r : ℕ) :
    (Finset.univ.filter fun z : BinaryGraph n => ¬ IsInjectiveToDepth z r).card * (n + 1) ≤
      2 ^ (r + 1) * 2 ^ (r + 1) * Fintype.card (BinaryGraph n) := by
  refine le_trans ?_ (card_not_injectiveBelow_le (2 ^ (r + 1)))
  refine Nat.mul_le_mul_right _ (Finset.card_le_card fun z hz => ?_)
  rw [Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, fun h => hz.2 (isInjectiveToDepth_of_below h)⟩

end

end B0191
