module

public import B0127.Groups.Sofic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.List.Infix

@[expose] public section

namespace B0127.Groups

open scoped Classical

variable {G : Type*} [Group G] {α : Type*}

theorem leftPerm_symm_apply_of_mem (A : Finset G) (g : G) (b : A) (h : g⁻¹ * (b : G) ∈ A) :
    ((leftPerm A g).symm b : G) = g⁻¹ * b := by
  have e := leftPerm_apply_of_mem A g ⟨g⁻¹ * b, h⟩ (by simp)
  have e2 : leftPerm A g ⟨g⁻¹ * b, h⟩ = b := Subtype.ext (by rw [e]; simp)
  calc ((leftPerm A g).symm b : G) = ((leftPerm A g).symm (leftPerm A g ⟨g⁻¹ * b, h⟩) : G) := by
        rw [e2]
    _ = g⁻¹ * b := by rw [Equiv.symm_apply_apply]

def wordVal {M : Type*} [Group M] (φ : α → M) (L : List (α × Bool)) : M :=
  (L.map fun x => cond x.2 (φ x.1) (φ x.1)⁻¹).prod

theorem wordVal_nil {M : Type*} [Group M] (φ : α → M) : wordVal φ [] = 1 := rfl

theorem wordVal_cons {M : Type*} [Group M] (φ : α → M) (x : α × Bool) (L : List (α × Bool)) :
    wordVal φ (x :: L) = cond x.2 (φ x.1) (φ x.1)⁻¹ * wordVal φ L := by
  simp only [wordVal, List.map_cons, List.prod_cons]

theorem map_wordVal {M N : Type*} [Group M] [Group N] (f : M →* N) (φ : α → M)
    (L : List (α × Bool)) : f (wordVal φ L) = wordVal (fun x => f (φ x)) L := by
  induction L with
  | nil => simp [wordVal_nil]
  | cons x L ih =>
    rcases x with ⟨y, _ | _⟩ <;> simp [wordVal_cons, ih]

noncomputable def wordPerm (A : Finset G) (φ : α → G) (L : List (α × Bool)) : Equiv.Perm A :=
  wordVal (fun x => leftPerm A (φ x)) L

theorem wordPerm_apply_of_forall (A : Finset G) (φ : α → G) :
    ∀ (L : List (α × Bool)) (a : A), (∀ s ∈ L.tails, wordVal φ s * (a : G) ∈ A) →
      (wordPerm A φ L a : G) = wordVal φ L * a
  | [], a, _ => by simp [wordPerm, wordVal_nil]
  | x :: L, a, h => by
    have hL : ∀ s ∈ L.tails, wordVal φ s * (a : G) ∈ A := fun s hs =>
      h s (by rw [List.tails_cons]; exact List.mem_cons_of_mem _ hs)
    have ih : (wordVal (fun x => leftPerm A (φ x)) L a : G) = wordVal φ L * a :=
      wordPerm_apply_of_forall A φ L a hL
    have hx : wordVal φ (x :: L) * (a : G) ∈ A :=
      h _ (by rw [List.tails_cons]; exact List.mem_cons_self)
    rcases x with ⟨y, _ | _⟩
    · simp only [wordVal_cons, Bool.cond_false] at hx
      have hc : (φ y)⁻¹ * ((wordVal (fun x => leftPerm A (φ x)) L a : A) : G) ∈ A := by
        rw [ih, ← mul_assoc]
        exact hx
      simp only [wordPerm, wordVal_cons, Bool.cond_false, Equiv.Perm.mul_apply]
      rw [Equiv.Perm.inv_def, leftPerm_symm_apply_of_mem A _ _ hc, ih, mul_assoc]
    · simp only [wordVal_cons, Bool.cond_true] at hx
      have hc : φ y * ((wordVal (fun x => leftPerm A (φ x)) L a : A) : G) ∈ A := by
        rw [ih, ← mul_assoc]
        exact hx
      simp only [wordPerm, wordVal_cons, Bool.cond_true, Equiv.Perm.mul_apply]
      rw [leftPerm_apply_of_mem A _ _ hc, ih, mul_assoc]

theorem card_filter_exists_le {β γ : Type*} (S : Finset β) (P : γ → β → Prop) :
    ∀ l : List γ, (S.filter fun b => ∃ c ∈ l, P c b).card ≤
      (l.map fun c => (S.filter (P c)).card).sum
  | [] => by simp
  | c :: l => by
    have hsub : (S.filter fun b => ∃ c' ∈ c :: l, P c' b) ⊆
        S.filter (P c) ∪ S.filter fun b => ∃ c' ∈ l, P c' b := by
      intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨c', hc', hP⟩ := hb.2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases List.mem_cons.mp hc' with rfl | hl
      · exact Or.inl ⟨hb.1, hP⟩
      · exact Or.inr ⟨hb.1, c', hl, hP⟩
    rw [List.map_cons, List.sum_cons]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (card_filter_exists_le S P l) _))

theorem card_wordPerm_ne_le (A : Finset G) (φ : α → G) (L : List (α × Bool)) :
    ((Finset.univ : Finset A).filter fun a => (wordPerm A φ L a : G) ≠ wordVal φ L * a).card ≤
      (L.tails.map fun s => (A.filter fun x => wordVal φ s * x ∉ A).card).sum := by
  have hsub : ((Finset.univ : Finset A).filter fun a =>
      (wordPerm A φ L a : G) ≠ wordVal φ L * a) ⊆
      (Finset.univ : Finset A).filter fun a => ∃ s ∈ L.tails, wordVal φ s * (a : G) ∉ A := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hc
    exact ha.2 (wordPerm_apply_of_forall A φ L a fun s hs => not_not.mp fun hn => hc ⟨s, hs, hn⟩)
  refine (Finset.card_le_card hsub).trans ?_
  refine le_trans ?_ (List.sum_le_sum fun s _ => card_filter_univ_le A
    (fun x => wordVal φ s * x ∉ A))
  convert card_filter_exists_le (Finset.univ : Finset A)
    (fun s (a : A) => wordVal φ s * (a : G) ∉ A) L.tails

theorem FolnerCondition.exists_wordPerm (hG : FolnerCondition G) (φ : α → G)
    (W : List (List (α × Bool))) {ε : ℝ} (hε : 0 < ε) : ∃ A : Finset G, A.Nonempty ∧
      ∀ L ∈ W, (((Finset.univ : Finset A).filter fun a =>
        (wordPerm A φ L a : G) ≠ wordVal φ L * a).card : ℝ) ≤ (L.length + 1) * ε * A.card := by
  obtain ⟨A, hA0, hA⟩ := hG ((W.flatMap fun L => L.tails.map (wordVal φ)).toFinset) ε hε
  refine ⟨A, hA0, fun L hL => ?_⟩
  have h1 := card_wordPerm_ne_le A φ L
  have h2 := List.sum_le_length_nsmul
    (L.tails.map fun s => ((A.filter fun x => wordVal φ s * x ∉ A).card : ℝ)) (ε * A.card)
    (by
      intro r hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      exact hA _ (List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨L, hL, List.mem_map.mpr ⟨s, hs, rfl⟩⟩)))
  rw [List.length_map, List.length_tails, nsmul_eq_mul] at h2
  have h3 : (((L.tails.map fun s => (A.filter fun x => wordVal φ s * x ∉ A).card).sum : ℕ) : ℝ) =
      (L.tails.map fun s => ((A.filter fun x => wordVal φ s * x ∉ A).card : ℝ)).sum := by
    simp only [Nat.cast_list_sum, List.map_map, Function.comp_def]
  have h4 : ((((Finset.univ : Finset A).filter fun a =>
      (wordPerm A φ L a : G) ≠ wordVal φ L * a).card : ℕ) : ℝ) ≤
      (((L.tails.map fun s => (A.filter fun x => wordVal φ s * x ∉ A).card).sum : ℕ) : ℝ) := by
    exact_mod_cast h1
  push_cast at h2
  rw [h3] at h4
  linarith

theorem card_moved_le_of_wordVal_eq_one (A : Finset G) (φ : α → G) {L : List (α × Bool)}
    (h : wordVal φ L = 1) : ((Finset.univ : Finset A).filter fun a => wordPerm A φ L a ≠ a).card ≤
      ((Finset.univ : Finset A).filter fun a =>
        (wordPerm A φ L a : G) ≠ wordVal φ L * a).card := by
  refine Finset.card_le_card fun a ha => ?_
  rw [Finset.mem_filter] at ha ⊢
  refine ⟨ha.1, fun he => ha.2 (Subtype.ext ?_)⟩
  rw [he, h, one_mul]

theorem card_fixed_le_of_wordVal_ne_one (A : Finset G) (φ : α → G) {L : List (α × Bool)}
    (h : wordVal φ L ≠ 1) : ((Finset.univ : Finset A).filter fun a => wordPerm A φ L a = a).card ≤
      ((Finset.univ : Finset A).filter fun a =>
        (wordPerm A φ L a : G) ≠ wordVal φ L * a).card := by
  refine Finset.card_le_card fun a ha => ?_
  rw [Finset.mem_filter] at ha ⊢
  refine ⟨ha.1, fun he => h ?_⟩
  have e : (a : G) = wordVal φ L * a := by rw [← he, ha.2]
  exact (mul_eq_right.mp e.symm)

end B0127.Groups
