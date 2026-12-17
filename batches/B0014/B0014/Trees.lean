module

public import B0014.Counting
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace B0014

open Finset Statements

private def layer {n b m : ℕ} (S : Scopes n b m) (J : Finset (Fin m)) (r : Fin m) :
    ℕ → Finset (Fin m)
  | 0 => {r}
  | t + 1 => layer S J r t ∪
      J.filter fun i => ∃ k ∈ layer S J r t, ((S i).1 ∩ (S k).1).Nonempty

theorem card_filter_and_update_le {β : Type} [Fintype β] {m : ℕ} (l : Fin m)
    (P Q : (Fin m → β) → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ x v, P (Function.update x l v) ↔ P x) (c : ℝ)
    (hQ : ∀ x, ((univ.filter fun v => Q (Function.update x l v)).card : ℝ) ≤ c) :
    ((univ.filter fun x => P x ∧ Q x).card : ℝ) * Fintype.card β ≤
      c * (univ.filter P).card := by
  let e : (Fin m → β) × β → (Fin m → β) × β := fun p => (Function.update p.1 l p.2, p.1 l)
  have he : ∀ p, e (e p) = p := by
    rintro ⟨x, v⟩
    simp [e]
  let eq : (Fin m → β) × β ≃ (Fin m → β) × β := ⟨e, e, he, he⟩
  have h1 : ∑ p : (Fin m → β) × β,
      (if P (Function.update p.1 l p.2) ∧ Q (Function.update p.1 l p.2) then (1 : ℝ) else 0) =
      ∑ p : (Fin m → β) × β, (if P p.1 ∧ Q p.1 then (1 : ℝ) else 0) :=
    Fintype.sum_equiv eq _ _ fun p => rfl
  have h2 : ∑ p : (Fin m → β) × β, (if P p.1 ∧ Q p.1 then (1 : ℝ) else 0) =
      ((univ.filter fun x => P x ∧ Q x).card : ℝ) * Fintype.card β := by
    calc ∑ p : (Fin m → β) × β, (if P p.1 ∧ Q p.1 then (1 : ℝ) else 0)
        = ∑ x, ∑ _v : β, (if P x ∧ Q x then (1 : ℝ) else 0) := Fintype.sum_prod_type _
      _ = ∑ x, (Fintype.card β : ℝ) * (if P x ∧ Q x then (1 : ℝ) else 0) := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
      _ = ((univ.filter fun x => P x ∧ Q x).card : ℝ) * Fintype.card β := by
          rw [← mul_sum, sum_boole]
          ring
  have h3 : ∑ p : (Fin m → β) × β,
      (if P (Function.update p.1 l p.2) ∧ Q (Function.update p.1 l p.2) then (1 : ℝ) else 0) ≤
      c * (univ.filter P).card := by
    rw [Fintype.sum_prod_type]
    calc ∑ x, ∑ v,
          (if P (Function.update x l v) ∧ Q (Function.update x l v) then (1 : ℝ) else 0)
        ≤ ∑ x, if P x then c else 0 := by
          refine sum_le_sum fun x _ => ?_
          by_cases hx : P x
          · rw [ite_eq_left hx]
            calc ∑ v,
                  (if P (Function.update x l v) ∧ Q (Function.update x l v) then (1 : ℝ)
                    else 0)
                = ∑ v, (if Q (Function.update x l v) then (1 : ℝ) else 0) := by
                  refine sum_congr rfl fun v _ => ?_
                  simp [hP, hx]
              _ ≤ c := by
                  rw [sum_boole]
                  exact hQ x
          · rw [ite_eq_right hx]
            refine (sum_eq_zero fun v _ => ?_).le
            simp [hP, hx]
      _ = c * (univ.filter P).card := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [← h2, ← h1]
  exact h3

open Classical

theorem card_scope_type (n b : ℕ) :
    Fintype.card {s : Finset (Fin n) // s.card = b} = n.choose b := by
  have h := card_scope_subset (n := n) (b := b) (univ : Finset (Fin n))
  have h4 : ((univ : Finset {s : Finset (Fin n) // s.card = b}).filter fun s =>
      s.1 ⊆ (univ : Finset (Fin n))) = univ := filter_true_of_mem fun s _ => subset_univ _
  rw [h4, card_univ, card_univ, Fintype.card_fin] at h
  exact h

theorem card_tree_le {n b m : ℕ} (D : Finset (Fin m)) (f : Fin m → Fin m) (h : Fin m → ℕ)
    (hf : ∀ i ∈ D, h (f i) < h i) :
    ((univ.filter fun S : Scopes n b m =>
      ∀ i ∈ D, ((S i).1 ∩ (S (f i)).1).Nonempty).card : ℝ) ≤
        ((b : ℝ) ^ 2 / n) ^ D.card * Fintype.card (Scopes n b m) := by
  induction D using Finset.strongInduction with
  | H D ih =>
    rcases D.eq_empty_or_nonempty with hD | hD
    · subst hD
      simp
    obtain ⟨l, hl, hmax⟩ := D.exists_max_image h hD
    have hfl : f l ≠ l := by
      intro e
      have := hf l hl
      rw [e] at this
      exact lt_irrefl _ this
    have hne : ∀ i ∈ D.erase l, i ≠ l ∧ f i ≠ l := by
      intro i hi
      refine ⟨ne_of_mem_erase hi, fun e => ?_⟩
      have h1 := hf i (mem_of_mem_erase hi)
      have h2 := hmax i (mem_of_mem_erase hi)
      rw [e] at h1
      omega
    have ih' := ih (D.erase l) (erase_ssubset hl) fun i hi => hf i (mem_of_mem_erase hi)
    have hcard : D.card = (D.erase l).card + 1 := (card_erase_add_one hl).symm
    have hsplit : (univ.filter fun S : Scopes n b m =>
        ∀ i ∈ D, ((S i).1 ∩ (S (f i)).1).Nonempty) =
        univ.filter fun S : Scopes n b m =>
          (∀ i ∈ D.erase l, ((S i).1 ∩ (S (f i)).1).Nonempty) ∧
            ((S l).1 ∩ (S (f l)).1).Nonempty := by
      refine filter_congr fun S _ => ⟨fun H => ⟨fun i hi => H i (mem_of_mem_erase hi), H l hl⟩,
        fun H i hi => ?_⟩
      by_cases e : i = l
      · subst e
        exact H.2
      · exact H.1 i (mem_erase.2 ⟨e, hi⟩)
    rw [hsplit, hcard]
    rcases Nat.eq_zero_or_pos (n.choose b) with hc0 | hcpos
    · have : IsEmpty {s : Finset (Fin n) // s.card = b} := by
        rw [← Fintype.card_eq_zero_iff, card_scope_type, hc0]
      have : IsEmpty (Scopes n b m) := ⟨fun S => isEmptyElim (S l)⟩
      rw [univ_eq_empty, filter_empty, card_empty, Nat.cast_zero]
      positivity
    have hcpos' : (0 : ℝ) < n.choose b := by exact_mod_cast hcpos
    have hP : ∀ (x : Scopes n b m) (v : {s : Finset (Fin n) // s.card = b}),
        (∀ i ∈ D.erase l, (((Function.update x l v) i).1 ∩
          ((Function.update x l v) (f i)).1).Nonempty) ↔
        (∀ i ∈ D.erase l, ((x i).1 ∩ (x (f i)).1).Nonempty) := by
      intro x v
      refine forall₂_congr fun i hi => ?_
      rw [Function.update_of_ne (hne i hi).1, Function.update_of_ne (hne i hi).2]
    have hQ : ∀ x : Scopes n b m,
        (((univ : Finset {s : Finset (Fin n) // s.card = b}).filter fun v =>
          (((Function.update x l v) l).1 ∩ ((Function.update x l v) (f l)).1).Nonempty).card :
            ℝ) ≤ (b : ℝ) * b / n * n.choose b := by
      intro x
      have hc := card_scope_meets (n := n) (b := b) (x (f l)).1
      rw [(x (f l)).2] at hc
      have heq : ((univ : Finset {s : Finset (Fin n) // s.card = b}).filter fun v =>
          (((Function.update x l v) l).1 ∩ ((Function.update x l v) (f l)).1).Nonempty) =
          univ.filter fun v => (v.1 ∩ (x (f l)).1).Nonempty := by
        refine filter_congr fun v _ => ?_
        rw [Function.update_self, Function.update_of_ne hfl]
      rw [heq]
      exact hc
    have key := card_filter_and_update_le (β := {s : Finset (Fin n) // s.card = b}) l
      (fun S => ∀ i ∈ D.erase l, ((S i).1 ∩ (S (f i)).1).Nonempty)
      (fun S => ((S l).1 ∩ (S (f l)).1).Nonempty) hP ((b : ℝ) * b / n * n.choose b) hQ
    rw [card_scope_type] at key
    refine le_of_mul_le_mul_right ?_ hcpos'
    calc _ ≤ _ := key
      _ ≤ ((b : ℝ) * b / n * n.choose b) *
          (((b : ℝ) ^ 2 / n) ^ (D.erase l).card * Fintype.card (Scopes n b m)) :=
          mul_le_mul_of_nonneg_left ih' (by positivity)
      _ = ((b : ℝ) ^ 2 / n) ^ ((D.erase l).card + 1) * Fintype.card (Scopes n b m) *
          n.choose b := by ring

private theorem layer_subset {n b m : ℕ} (S : Scopes n b m) {J : Finset (Fin m)} {r : Fin m}
    (hr : r ∈ J) (t : ℕ) : layer S J r t ⊆ J := by
  induction t with
  | zero =>
    show {r} ⊆ J
    exact singleton_subset_iff.2 hr
  | succ t ih =>
    show layer S J r t ∪ _ ⊆ J
    exact union_subset ih (filter_subset _ _)

private theorem mem_layer_succ {n b m : ℕ} (S : Scopes n b m) (J : Finset (Fin m)) (r : Fin m)
    (t : ℕ) (i : Fin m) :
    i ∈ layer S J r (t + 1) ↔
      i ∈ layer S J r t ∨ (i ∈ J ∧ ∃ k ∈ layer S J r t, ((S i).1 ∩ (S k).1).Nonempty) := by
  show i ∈ layer S J r t ∪ _ ↔ _
  rw [mem_union, mem_filter]

private theorem layer_covers {n b m : ℕ} (S : Scopes n b m) {J : Finset (Fin m)}
    (hJ : Connected S J) {r : Fin m} (hr : r ∈ J) :
    ∀ i ∈ J, ∃ t, i ∈ layer S J r t := by
  intro i₀ hi₀J
  by_contra hi₀
  let R : Finset (Fin m) := J.filter fun i => ∃ t, i ∈ layer S J r t
  have hRJ : R ⊆ J := filter_subset _ _
  have hr0 : r ∈ layer S J r 0 := by
    show r ∈ ({r} : Finset (Fin m))
    exact mem_singleton_self r
  have hRne : R.Nonempty := ⟨r, mem_filter.2 ⟨hr, 0, hr0⟩⟩
  have hR : R ≠ J := by
    intro e
    have : i₀ ∈ R := e ▸ hi₀J
    exact hi₀ (mem_filter.1 this).2
  obtain ⟨i, hiR, k, hk, hik⟩ := hJ.2 R hRJ hRne hR
  obtain ⟨hkJ, hkR⟩ := mem_sdiff.1 hk
  obtain ⟨t, ht⟩ := (mem_filter.1 hiR).2
  apply hkR
  refine mem_filter.2 ⟨hkJ, t + 1, (mem_layer_succ S J r t k).2 (Or.inr ⟨hkJ, i, ht, ?_⟩)⟩
  rw [inter_comm]
  exact hik

private theorem exists_tree {n b m : ℕ} (S : Scopes n b m) {J : Finset (Fin m)}
    (hJ : Connected S J) {r : Fin m} (hr : r ∈ J) :
    ∃ (f : Fin m → Fin m) (h : Fin m → ℕ), ∀ i ∈ J.erase r,
      f i ∈ J ∧ h (f i) < h i ∧ ((S i).1 ∩ (S (f i)).1).Nonempty := by
  have hc := layer_covers S hJ hr
  let h : Fin m → ℕ := fun i => if hi : ∃ t, i ∈ layer S J r t then Nat.find hi else 0
  have key : ∀ i, ∃ k, i ∈ J.erase r →
      k ∈ J ∧ h k < h i ∧ ((S i).1 ∩ (S k).1).Nonempty := by
    intro i
    by_cases hi : i ∈ J.erase r
    swap
    · exact ⟨i, fun H => absurd H hi⟩
    obtain ⟨hir, hiJ⟩ := mem_erase.1 hi
    have hex := hc i hiJ
    have hhi : h i = Nat.find hex := dite_eq_left hex
    obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => hir ?_
      have h1 := Nat.find_spec hex
      rw [h0] at h1
      have h2 : i ∈ ({r} : Finset (Fin m)) := h1
      exact mem_singleton.1 h2
    have hmem := Nat.find_spec hex
    rw [ht] at hmem
    have hnot : i ∉ layer S J r t := Nat.find_min hex (by omega)
    rcases (mem_layer_succ S J r t i).1 hmem with H | ⟨_, k, hk, hik⟩
    · exact absurd H hnot
    refine ⟨k, fun _ => ⟨layer_subset S hr t hk, ?_, hik⟩⟩
    have hk' : ∃ t, k ∈ layer S J r t := ⟨t, hk⟩
    have hhk : h k = Nat.find hk' := dite_eq_left hk'
    rw [hhk, hhi, ht]
    exact Nat.lt_succ_of_le (Nat.find_min' hk' hk)
  choose f hf using key
  exact ⟨f, h, fun i hi => hf i hi⟩

theorem card_connected_le {n b m : ℕ} (J : Finset (Fin m)) (hJ : 1 ≤ J.card) :
    ((univ.filter fun S : Scopes n b m => Connected S J).card : ℝ) ≤
      (J.card : ℝ) ^ (J.card - 1) * ((b : ℝ) ^ 2 / n) ^ (J.card - 1) *
        Fintype.card (Scopes n b m) := by
  obtain ⟨r, hr⟩ := card_pos.1 hJ
  let T : Finset (Fin m → Fin m) :=
    Fintype.piFinset fun i => if i ∈ J.erase r then J else {i}
  let V : Finset (Fin m → Fin m) :=
    T.filter fun f => ∃ h : Fin m → ℕ, ∀ i ∈ J.erase r, h (f i) < h i
  have hsub : (univ.filter fun S : Scopes n b m => Connected S J) ⊆
      V.biUnion fun f => univ.filter fun S : Scopes n b m =>
        ∀ i ∈ J.erase r, ((S i).1 ∩ (S (f i)).1).Nonempty := by
    intro S hS
    obtain ⟨f, h, hf⟩ := exists_tree S (mem_filter.1 hS).2 hr
    let f' : Fin m → Fin m := fun i => if i ∈ J.erase r then f i else i
    have hf' : ∀ i ∈ J.erase r, f' i = f i := fun i hi => ite_eq_left hi
    have hf'' : ∀ i ∉ J.erase r, f' i = i := fun i hi => ite_eq_right hi
    refine mem_biUnion.2 ⟨f', mem_filter.2 ⟨?_, h, fun i hi => ?_⟩,
      mem_filter.2 ⟨mem_univ _, fun i hi => ?_⟩⟩
    · rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ J.erase r
      · rw [ite_eq_left hi, hf' i hi]
        exact (hf i hi).1
      · rw [ite_eq_right hi, hf'' i hi]
        exact mem_singleton_self i
    · rw [hf' i hi]
      exact (hf i hi).2.1
    · rw [hf' i hi]
      exact (hf i hi).2.2
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hE : ∀ f ∈ V, ((univ.filter fun S : Scopes n b m =>
      ∀ i ∈ J.erase r, ((S i).1 ∩ (S (f i)).1).Nonempty).card : ℝ) ≤
        ((b : ℝ) ^ 2 / n) ^ (J.card - 1) * Fintype.card (Scopes n b m) := by
    intro f hf
    obtain ⟨h, hh⟩ := (mem_filter.1 hf).2
    have := card_tree_le (n := n) (b := b) (J.erase r) f h hh
    rwa [card_erase_of_mem hr] at this
  have hT : T.card = J.card ^ (J.card - 1) := by
    have hc : ∀ i, (if i ∈ J.erase r then J else {i}).card =
        if i ∈ J.erase r then J.card else 1 := by
      intro i
      by_cases hi : i ∈ J.erase r
      · rw [ite_eq_left hi, ite_eq_left hi]
      · rw [ite_eq_right hi, ite_eq_right hi, card_singleton]
    rw [Fintype.card_piFinset]
    simp only [hc]
    rw [prod_ite_mem, univ_inter, prod_const, card_erase_of_mem hr]
  have hV : (V.card : ℝ) ≤ (J.card : ℝ) ^ (J.card - 1) := by
    have := card_filter_le T fun f => ∃ h : Fin m → ℕ, ∀ i ∈ J.erase r, h (f i) < h i
    rw [hT] at this
    exact_mod_cast this
  calc ((univ.filter fun S : Scopes n b m => Connected S J).card : ℝ)
      ≤ ∑ f ∈ V, ((univ.filter fun S : Scopes n b m =>
          ∀ i ∈ J.erase r, ((S i).1 ∩ (S (f i)).1).Nonempty).card : ℝ) := by
        exact_mod_cast hcard
    _ ≤ ∑ f ∈ V, ((b : ℝ) ^ 2 / n) ^ (J.card - 1) * Fintype.card (Scopes n b m) :=
        sum_le_sum hE
    _ = V.card * (((b : ℝ) ^ 2 / n) ^ (J.card - 1) * Fintype.card (Scopes n b m)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (J.card : ℝ) ^ (J.card - 1) *
          (((b : ℝ) ^ 2 / n) ^ (J.card - 1) * Fintype.card (Scopes n b m)) :=
        mul_le_mul_of_nonneg_right hV (by positivity)
    _ = (J.card : ℝ) ^ (J.card - 1) * ((b : ℝ) ^ 2 / n) ^ (J.card - 1) *
          Fintype.card (Scopes n b m) := by ring

theorem choose_tree_le {n m j b : ℕ} (M : ℝ) (hM : 1 ≤ M) (hm : (m : ℝ) ≤ M * n)
    (hj : 1 ≤ j) (hb : 1 ≤ b) :
    (m.choose j : ℝ) * ((j : ℝ) ^ (j - 1) * ((b : ℝ) ^ 2 / n) ^ (j - 1)) ≤
      n * (Real.exp 1 * M * b ^ 2) ^ j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hm0 : m = 0 := by
      have : (m : ℝ) ≤ 0 := by simpa using hm
      exact_mod_cast le_antisymm this (Nat.cast_nonneg m)
    subst hm0
    simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hF : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have hj1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
  have hC : (m.choose (k + 1) : ℝ) ≤ (M * n) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
    (Nat.choose_le_pow_div (k + 1) m).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg m) hm _) hF.le)
  have hR : ((k + 1 : ℕ) : ℝ) ^ k * ((b : ℝ) ^ 2 / n) ^ k ≤
      ((k + 1 : ℕ) : ℝ) ^ (k + 1) * ((b : ℝ) ^ 2 / n) ^ k :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hj1 (Nat.le_succ k)) (by positivity)
  have hexp : ((k + 1 : ℕ) : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp 1 ^ (k + 1) := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (x := ((k + 1 : ℕ) : ℝ)) (hx := Nat.cast_nonneg _)
      (n := k + 1)
  have hβ : ((b : ℝ) ^ 2) ^ k ≤ ((b : ℝ) ^ 2) ^ (k + 1) := pow_le_pow_right₀ hb1 (Nat.le_succ k)
  have hM0 : (0 : ℝ) ≤ M := by linarith
  calc (m.choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ k * ((b : ℝ) ^ 2 / n) ^ k)
      ≤ (M * n) ^ (k + 1) / ((k + 1).factorial : ℝ) *
          (((k + 1 : ℕ) : ℝ) ^ (k + 1) * ((b : ℝ) ^ 2 / n) ^ k) :=
        mul_le_mul hC hR (by positivity) (by positivity)
    _ = ((k + 1 : ℕ) : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) *
          (M ^ (k + 1) * n * ((b : ℝ) ^ 2) ^ k) := by
        have hnk : (n : ℝ) ^ k ≠ 0 := pow_ne_zero _ hn'.ne'
        rw [div_pow, mul_pow, pow_succ (n : ℝ) k]
        field_simp
    _ ≤ Real.exp 1 ^ (k + 1) * (M ^ (k + 1) * n * ((b : ℝ) ^ 2) ^ (k + 1)) :=
        mul_le_mul hexp (mul_le_mul_of_nonneg_left hβ (by positivity)) (by positivity)
          (by positivity)
    _ = n * (Real.exp 1 * M * b ^ 2) ^ (k + 1) := by ring

theorem sum_connectedCount_le {n b m : ℕ} (M : ℝ) (hM : 1 ≤ M) (hm : (m : ℝ) ≤ M * n)
    (j : ℕ) (hj : 1 ≤ j) (hb : 1 ≤ b) :
    ∑ S : Scopes n b m, (connectedCount S j : ℝ) ≤
      n * (Real.exp 1 * M * b ^ 2) ^ j * Fintype.card (Scopes n b m) := by
  have h1 : ∀ S : Scopes n b m, (connectedCount S j : ℝ) =
      ∑ J ∈ (univ : Finset (Finset (Fin m))).filter (fun J => J.card = j),
        if Connected S J then (1 : ℝ) else 0 := by
    intro S
    rw [connectedCount, sum_boole, filter_filter]
  have hFc : ((univ : Finset (Finset (Fin m))).filter fun J => J.card = j).card =
      m.choose j := by
    have : ((univ : Finset (Finset (Fin m))).filter fun J => J.card = j) =
        powersetCard j univ := by
      ext J
      simp [mem_powersetCard]
    rw [this, card_powersetCard, card_univ, Fintype.card_fin]
  calc ∑ S : Scopes n b m, (connectedCount S j : ℝ)
      = ∑ J ∈ (univ : Finset (Finset (Fin m))).filter (fun J => J.card = j),
          ((univ.filter fun S : Scopes n b m => Connected S J).card : ℝ) := by
        rw [sum_congr rfl fun S _ => h1 S, sum_comm]
        refine sum_congr rfl fun J _ => ?_
        rw [sum_boole]
    _ ≤ ∑ J ∈ (univ : Finset (Finset (Fin m))).filter (fun J => J.card = j),
          (j : ℝ) ^ (j - 1) * ((b : ℝ) ^ 2 / n) ^ (j - 1) * Fintype.card (Scopes n b m) := by
        refine sum_le_sum fun J hJ => ?_
        have hJj : J.card = j := (mem_filter.1 hJ).2
        have := card_connected_le (n := n) (b := b) J (by omega)
        rwa [hJj] at this
    _ = (m.choose j : ℝ) * ((j : ℝ) ^ (j - 1) * ((b : ℝ) ^ 2 / n) ^ (j - 1)) *
          Fintype.card (Scopes n b m) := by
        rw [sum_const, hFc, nsmul_eq_mul]
        ring
    _ ≤ n * (Real.exp 1 * M * b ^ 2) ^ j * Fintype.card (Scopes n b m) :=
        mul_le_mul_of_nonneg_right (choose_tree_le M hM hm hj hb) (Nat.cast_nonneg _)

end B0014
