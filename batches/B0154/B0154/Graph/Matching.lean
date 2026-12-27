module

public import B0154.Graph.Basic

@[expose] public section

namespace B0154

open Finset Classical

noncomputable section

variable {ι ι' κ : Type}

def IsMatching (M : Finset (ι × ι')) : Prop :=
  ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2

theorem exists_matching_of_sum_le [Fintype ι] [Fintype ι'] (W : ι × ι' → ℝ)
    (hW : ∀ e, 0 ≤ W e) {R₀ : ℝ} (hrow : ∀ i, ∑ j, W (i, j) ≤ R₀)
    (hcol : ∀ j, ∑ i, W (i, j) ≤ R₀) :
    ∃ M : Finset (ι × ι'), IsMatching M ∧ (∀ e ∈ M, 0 < W e) ∧
      ∑ e, W e ≤ 2 * R₀ * M.card := by
  set S := (univ : Finset (Finset (ι × ι'))).filter fun M => IsMatching M ∧ ∀ e ∈ M, 0 < W e
    with hSdef
  have hS : S.Nonempty := ⟨∅, by simp [hSdef, IsMatching]⟩
  obtain ⟨M, hM, hmax⟩ := exists_max_image S card hS
  simp only [hSdef, mem_filter, mem_univ, true_and] at hM hmax
  have hcover : ∀ e, 0 < W e → e.1 ∈ M.image Prod.fst ∨ e.2 ∈ M.image Prod.snd := by
    intro e he
    by_contra hc
    rw [not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    have heM : e ∉ M := fun h => h1 (mem_image_of_mem _ h)
    have hins : IsMatching (insert e M) ∧ ∀ e' ∈ insert e M, 0 < W e' := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        rw [mem_insert] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact absurd (ha.trans hb.symm) hab
        · refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
          · rw [← ha, h]
            exact mem_image_of_mem _ hb
          · rw [← ha, h]
            exact mem_image_of_mem _ hb
        · refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
          · rw [← hb, ← h]
            exact mem_image_of_mem _ ha
          · rw [← hb, ← h]
            exact mem_image_of_mem _ ha
        · exact hM.1 a ha b hb hab
      · intro a ha
        rw [mem_insert] at ha
        rcases ha with ha | ha
        · rw [ha]
          exact he
        · exact hM.2 a ha
    have := hmax _ hins
    rw [card_insert_of_notMem heM] at this
    omega
  set SL := M.image Prod.fst
  set SR := M.image Prod.snd
  have key : ∀ e, W e ≤ (if e.1 ∈ SL then W e else 0) + (if e.2 ∈ SR then W e else 0) := by
    intro e
    rcases (hW e).eq_or_lt with h | h
    · rw [← h]
      split_ifs <;> simp
    · rcases hcover e h with hc | hc
      · rw [ite_eq_left hc]
        have : 0 ≤ if e.2 ∈ SR then W e else 0 := by split_ifs <;> simp [hW e]
        linarith
      · rw [ite_eq_left hc]
        have : 0 ≤ if e.1 ∈ SL then W e else 0 := by split_ifs <;> simp [hW e]
        linarith
  have hR₀ : 0 ≤ R₀ ∨ M.card = 0 := by
    rcases Nat.eq_zero_or_pos M.card with h | h
    · exact Or.inr h
    · left
      obtain ⟨e, he⟩ := card_pos.1 h
      exact le_trans (le_of_lt (hM.2 e he)) ((single_le_sum (fun j _ => hW (e.1, j))
        (mem_univ e.2)).trans (hrow e.1))
  refine ⟨M, hM.1, hM.2, ?_⟩
  calc ∑ e, W e ≤ ∑ e, ((if e.1 ∈ SL then W e else 0) + (if e.2 ∈ SR then W e else 0)) :=
        sum_le_sum fun e _ => key e
    _ = ∑ i ∈ SL, ∑ j, W (i, j) + ∑ j ∈ SR, ∑ i, W (i, j) := by
        rw [sum_add_distrib, ← sum_filter, ← sum_filter]
        congr 1
        · rw [← sum_product]
          refine sum_congr ?_ fun _ _ => rfl
          ext e
          simp
        · rw [← sum_product_right]
          refine sum_congr ?_ fun _ _ => rfl
          ext e
          simp
    _ ≤ SL.card • R₀ + SR.card • R₀ :=
        add_le_add (sum_le_card_nsmul _ _ _ fun i _ => hrow i)
          (sum_le_card_nsmul _ _ _ fun j _ => hcol j)
    _ ≤ 2 * R₀ * M.card := by
        rw [nsmul_eq_mul, nsmul_eq_mul]
        have h1 : (SL.card : ℝ) ≤ M.card := by exact_mod_cast card_image_le
        have h2 : (SR.card : ℝ) ≤ M.card := by exact_mod_cast card_image_le
        rcases hR₀ with hR | hR
        · nlinarith
        · have hM0 : (M.card : ℝ) = 0 := by exact_mod_cast hR
          have hL : (SL.card : ℝ) = 0 := le_antisymm (by linarith) (Nat.cast_nonneg _)
          have hR' : (SR.card : ℝ) = 0 := le_antisymm (by linarith) (Nat.cast_nonneg _)
          rw [hL, hR', hM0]
          simp

theorem hasInducedMatchings_of_separated [Fintype κ] (M : κ → Finset (ι × ι'))
    (hM : ∀ k, IsMatching (M k)) (Φ : ι → κ → Prop) (Ψ : ι' → κ → Prop)
    (hsep : ∀ k, ∀ e ∈ M k, ∀ k', Φ e.1 k' ∧ Ψ e.2 k' ↔ k' = k) (G : Finset κ) {s : ℝ}
    (hs : 0 < s) (hcard : ∀ k ∈ G, s ≤ ((M k).card : ℝ)) :
    HasInducedMatchings ι ι' G.card s := by
  set c : κ → ℕ := fun k => (Fintype.equivFin κ k : ℕ) with hcdef
  have hc : Function.Injective c := fun a b h => (Fintype.equivFin κ).injective (Fin.ext h)
  have huniq : ∀ e k k', e ∈ M k → e ∈ M k' → k' = k := fun e k k' h h' =>
    (hsep k e h k').1 ((hsep k' e h' k').2 rfl)
  set E := G.biUnion M with hE
  set col : ι × ι' → ℕ := fun e => if h : ∃ k, k ∈ G ∧ e ∈ M k then c h.choose else 0
    with hcol
  have hcolk : ∀ k ∈ G, ∀ e ∈ M k, col e = c k := by
    intro k hk e he
    have h : ∃ k, k ∈ G ∧ e ∈ M k := ⟨k, hk, he⟩
    simp only [hcol, dite_eq_left h]
    rw [huniq e k h.choose he h.choose_spec.2]
  have hmemE : ∀ e, e ∈ E ↔ ∃ k ∈ G, e ∈ M k := fun e => by simp [hE]
  have hclass : ∀ k ∈ G, E.filter (fun e => col e = c k) = M k := by
    intro k hk
    ext e
    simp only [mem_filter, hmemE]
    constructor
    · rintro ⟨⟨k', hk', he⟩, hce⟩
      rw [hcolk k' hk' e he] at hce
      rw [← hc hce]
      exact he
    · intro he
      exact ⟨⟨k, hk, he⟩, hcolk k hk e he⟩
  have him : E.image col = G.image c := by
    ext i
    simp only [mem_image, hmemE]
    constructor
    · rintro ⟨e, ⟨k, hk, he⟩, rfl⟩
      exact ⟨k, hk, (hcolk k hk e he).symm⟩
    · rintro ⟨k, hk, rfl⟩
      have hpos : 0 < (M k).card := by
        have := hcard k hk
        exact_mod_cast lt_of_lt_of_le hs this
      obtain ⟨e, he⟩ := card_pos.1 hpos
      exact ⟨e, ⟨k, hk, he⟩, hcolk k hk e he⟩
  refine ⟨E, col, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro e he e' he' hce hne
    rw [hmemE] at he he'
    obtain ⟨k, hk, he⟩ := he
    obtain ⟨k', hk', he'⟩ := he'
    rw [hcolk k hk e he, hcolk k' hk' e' he'] at hce
    rw [hc hce] at he
    exact hM k' e he e' he' hne
  · intro x x' y y' hxy hxy' hx'y hce
    rw [hmemE] at hxy hxy' hx'y
    obtain ⟨k0, hk0, h0⟩ := hxy
    obtain ⟨k1, hk1, h1⟩ := hxy'
    obtain ⟨k2, hk2, h2⟩ := hx'y
    rw [hcolk k1 hk1 _ h1, hcolk k2 hk2 _ h2] at hce
    have h12 : k1 = k2 := hc hce
    have hΦ : Φ x k1 := ((hsep k1 _ h1 k1).2 rfl).1
    have hΨ : Ψ y k1 := by
      rw [h12]
      exact ((hsep k2 _ h2 k2).2 rfl).2
    have h01 : k1 = k0 := (hsep k0 _ h0 k1).1 ⟨hΦ, hΨ⟩
    rw [hcolk k0 hk0 _ h0, hcolk k1 hk1 _ h1, h01]
  · rw [him, card_image_of_injective _ hc]
  · intro i hi
    rw [him, mem_image] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    rw [hclass k hk]
    exact hcard k hk

end

end B0154
