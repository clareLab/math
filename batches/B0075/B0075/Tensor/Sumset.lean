module

public import B0075.Tensor.System
public import B0075.Tensor.Bogolyubov
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0075

open Finset Module

variable {α : Type*} [LinearOrder α] [Fintype α]

theorem sum_card_slice {V : Type*} [Fintype V] [DecidableEq V] (a : α) (B : Finset (α → V)) :
    ∑ x : V, #(univ.filter fun t : α → V => Function.update t a x ∈ B) =
      B.card * Fintype.card V := by
  rw [← card_update_mem a B, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => (card_filter _ _)

theorem exists_isSubspaceSystem_inBoundedSpan (n : ℕ) : ∀ S : Finset α, S.card = n → ∀ q L : ℕ,
    ∃ σ c : ℕ, ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
      ∀ (V : Type) [AddCommGroup V] [Module F V] [Fintype V] (B : Finset (α → V)),
        Fintype.card (α → V) ≤ L * B.card →
          ∃ U : α → (α → V) → Submodule F V, IsSubspaceSystem S σ U ∧
            ∀ u ∈ admissible S U, InBoundedSpan (F := F) S (↑B) c u := by
  induction n with
  | zero =>
    intro S hS q L
    refine ⟨0, 1, fun F _ _ _ V _ _ _ B hB => ⟨fun _ _ => ⊤, isSubspaceSystem_top, fun u _ => ?_⟩⟩
    obtain rfl := card_eq_zero.1 hS
    have hB0 : B.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      simp only [card_empty, mul_zero, Nat.le_zero, Fintype.card_eq_zero_iff] at hB
      exact hB.false 0
    obtain ⟨b, hb⟩ := hB0
    refine ⟨{b}, fun x hx => by rw [mem_singleton.1 hx]; exact hb, (card_singleton b).le,
      fun _ => 1, fun r hr => ?_⟩
    rw [sum_singleton, one_mul]
    exact forms_apply_eq hr fun i hi => absurd hi (notMem_empty i)
  | succ n ih =>
    intro S hS q L
    have hne : S.Nonempty := by
      rw [← card_pos, hS]
      exact Nat.succ_pos n
    set s₁ := S.min' hne with hs₁
    have hS' : (S.erase s₁).card = n := by
      rw [card_erase_of_mem (min'_mem S hne), hS, Nat.add_sub_cancel]
    obtain ⟨σ', c', h'⟩ := ih (S.erase s₁) hS' q (2 * L)
    refine ⟨max (q * (2 * (2 * L) ^ 2)) (4 * σ'), 4 * c', ?_⟩
    intro F _ _ hq V _ _ _ B hB
    classical
    let Bx : V → Finset (α → V) := fun x => univ.filter fun t => Function.update t s₁ x ∈ B
    let T : Finset V := univ.filter fun x => Fintype.card (α → V) ≤ 2 * L * (Bx x).card
    have hT : Fintype.card V ≤ 2 * L * T.card := by
      refine card_le_two_mul_card_filter (fun x => (Bx x).card) Fintype.card_pos
        (fun x => card_le_univ _) ?_
      rw [sum_card_slice s₁ B]
      calc Fintype.card V * Fintype.card (α → V) ≤ Fintype.card V * (L * B.card) :=
            Nat.mul_le_mul_left _ hB
        _ = L * (B.card * Fintype.card V) := by ring
    obtain ⟨U₀, hU₀, hU₀T⟩ := exists_subspace_subset_sumset (F := F) T hT
    have hrep : ∀ x : V, ∃ t : Fin 4 → V, x ∈ U₀ →
        (∀ j, t j ∈ T) ∧ x = ∑ j, (![1, 1, -1, -1] j : F) • t j := by
      intro x
      by_cases hx : x ∈ U₀
      · obtain ⟨a, ha, b, hb, c, hc, d, hd, h⟩ := hU₀T x hx
        refine ⟨![a, b, c, d], fun _ => ⟨fun j => ?_, ?_⟩⟩
        · fin_cases j <;> simp [ha, hb, hc, hd]
        · rw [← h, Fin.sum_univ_four]
          simp [sub_eq_add_neg, add_assoc]
      · exact ⟨0, fun h => absurd h hx⟩
    choose t ht using hrep
    have hsys : ∀ y : V, ∃ P : α → (α → V) → Submodule F V, IsSubspaceSystem (S.erase s₁) σ' P ∧
        (y ∈ T → ∀ u ∈ admissible (S.erase s₁) P,
          InBoundedSpan (F := F) (S.erase s₁) (↑(Bx y)) c' u) := by
      intro y
      by_cases hy : y ∈ T
      · obtain ⟨P, hP, hPc⟩ := h' F hq V (Bx y) (mem_filter.1 hy).2
        exact ⟨P, hP, fun _ => hPc⟩
      · exact ⟨fun _ _ => ⊤, isSubspaceSystem_top.mono (Nat.zero_le _), fun h => absurd h hy⟩
    choose P hP hPc using hsys
    let U : α → (α → V) → Submodule F V := fun i u =>
      if i = s₁ then U₀ else ⨅ j ∈ (univ : Finset (Fin 4)), P (t (u s₁) j) i u
    have hlt : ∀ i ∈ S, i ≠ s₁ → s₁ < i := fun i hi his =>
      lt_of_le_of_ne (min'_le S i hi) (Ne.symm his)
    refine ⟨U, fun i hi => ?_, fun u hu => ?_⟩
    · by_cases his : i = s₁
      · subst his
        have e : ∀ u, U s₁ u = U₀ := fun u => by simp [U]
        refine ⟨fun u u' _ => by rw [e, e], fun u => ?_⟩
        rw [e]
        rw [hq] at hU₀
        exact hU₀.trans (Nat.add_le_add_left (le_max_left _ _) _)
      · have hi' : i ∈ S.erase s₁ := mem_erase.2 ⟨his, hi⟩
        have e : ∀ u, U i u = ⨅ j ∈ (univ : Finset (Fin 4)), P (t (u s₁) j) i u :=
          fun u => by simp [U, his]
        refine ⟨fun u u' hu => ?_, fun u => ?_⟩
        · rw [e, e, hu s₁ (min'_mem S hne) (hlt i hi his)]
          exact iInf_congr fun j => iInf_congr fun _ =>
            ((hP _) i hi').1 u u' fun k hk hki => hu k (mem_of_mem_erase hk) hki
        · rw [e]
          have h1 := finrank_le_finrank_iInf_add (univ : Finset (Fin 4))
            (fun j => P (t (u s₁) j) i u) (l := σ') fun j _ => ((hP _) i hi').2 u
          rw [card_univ, Fintype.card_fin] at h1
          exact h1.trans (Nat.add_le_add_left (le_max_right _ _) _)
    · have h1 : u s₁ ∈ U₀ := by
        have := hu s₁ (min'_mem S hne)
        simpa [U] using this
      obtain ⟨htT, hsum⟩ := ht (u s₁) h1
      refine inBoundedSpan_update (min'_mem S hne) (t (u s₁)) ![1, 1, -1, -1] hsum fun j => ?_
      have hu' : u ∈ admissible (S.erase s₁) (P (t (u s₁) j)) := fun i hi => by
        have h2 := hu i (mem_of_mem_erase hi)
        simp only [U, ne_of_mem_erase hi, ↓reduceIte] at h2
        exact (iInf₂_le j (mem_univ j) : (⨅ j ∈ (univ : Finset (Fin 4)),
          P (t (u s₁) j) i u) ≤ P (t (u s₁) j) i u) h2
      have h3 := hPc (t (u s₁) j) (htT j) u hu'
      have hset : (↑(Bx (t (u s₁) j)) : Set (α → V)) =
          {x | Function.update x s₁ (t (u s₁) j) ∈ (↑B : Set (α → V))} := by
        ext x
        simp [Bx]
      rwa [hset] at h3

end B0075
