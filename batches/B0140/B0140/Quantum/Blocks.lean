module

public import B0140.Quantum.ReedSolomon
public import B0140.Statements.Main

@[expose] public section

namespace B0140

open B0047

variable {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type} [∀ j, Fintype (β j)]
  [∀ j, DecidableEq (β j)]

def blockSubgroup {q : ℕ} (C : ∀ j, AddSubgroup (β j → ZMod q)) :
    AddSubgroup ((Σ j, β j) → ZMod q) where
  carrier := {c | ∀ j, (fun s => c ⟨j, s⟩) ∈ C j}
  add_mem' := fun hx hy j => (C j).add_mem (hx j) (hy j)
  zero_mem' := fun j => (C j).zero_mem
  neg_mem' := fun hx j => (C j).neg_mem (hx j)

theorem card_filter_sigma {q : ℕ} (R : ∀ j, (β j → Fin q) → Prop) [∀ j, DecidablePred (R j)] :
    (Finset.univ.filter fun x : (Σ j, β j) → Fin q => ∀ j, R j fun s => x ⟨j, s⟩).card =
      ∏ j, (Finset.univ.filter (R j)).card := by
  rw [← Fintype.card_subtype]
  let e : {x : (Σ j, β j) → Fin q // ∀ j, R j fun s => x ⟨j, s⟩} ≃
      ((j : ι) → {y : β j → Fin q // R j y}) :=
    { toFun := fun x j => ⟨fun s => x.1 ⟨j, s⟩, x.2 j⟩
      invFun := fun y => ⟨fun p => (y p.1).1 p.2, fun j => (y j).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl fun j _ => Fintype.card_subtype (R j)

theorem card_vanish_sigma {q : ℕ} [NeZero q] (R : ∀ j, (β j → Fin q) → Prop)
    [∀ j, DecidablePred (R j)] (Z : (Σ j, β j) → Prop) [DecidablePred Z]
    (p : ((Σ j, β j) → Fin q) → Prop) [DecidablePred p]
    (hp : ∀ x, p x ↔ (∀ j, R j fun s => x ⟨j, s⟩) ∧ ∀ i, Z i → x i = 0) :
    (Finset.univ.filter p).card =
      ∏ j, (Finset.univ.filter fun y : β j → Fin q => R j y ∧ ∀ s, Z ⟨j, s⟩ → y s = 0).card := by
  rw [← card_filter_sigma]
  refine card_filter_iff fun x => ?_
  rw [hp]
  constructor
  · rintro ⟨h1, h2⟩ j
    exact ⟨h1 j, fun s hs => h2 ⟨j, s⟩ hs⟩
  · intro h
    exact ⟨fun j => (h j).1, fun i hi => (h i.1).2 i.2 hi⟩

open scoped Classical in
theorem siteEntropy_blockSubgroup {n : ℕ} {V : Type} [DecidableEq V]
    (C : ∀ j, AddSubgroup (β j → ZMod (n + 1))) (place : (Σ j, β j) → V) (U : Finset V)
    (hn : 0 < n) (EN EIn EOut : ι → ℕ) (hN : ∀ j, Nat.card (C j) = (n + 1) ^ EN j)
    (hIn : ∀ j, (Finset.univ.filter fun y : β j → Fin (n + 1) =>
      subgroupCode (C j) y ∧ ∀ s, place ⟨j, s⟩ ∉ U → y s = 0).card = (n + 1) ^ EIn j)
    (hOut : ∀ j, (Finset.univ.filter fun y : β j → Fin (n + 1) =>
      subgroupCode (C j) y ∧ ∀ s, place ⟨j, s⟩ ∈ U → y s = 0).card = (n + 1) ^ EOut j) :
    siteEntropy place (subgroupState (blockSubgroup C)) U =
      ∑ j, ((EN j : ℝ) - EIn j - EOut j) := by
  have hcode : ∀ x, subgroupCode (blockSubgroup C) x ↔
      ∀ j, subgroupCode (C j) fun s => x ⟨j, s⟩ := fun _ => Iff.rfl
  rw [siteEntropy_subgroupState (blockSubgroup C) place U hn (EN := ∑ j, EN j)
    (EIn := ∑ j, EIn j) (EOut := ∑ j, EOut j)]
  · push_cast
    simp only [Finset.sum_sub_distrib]
  · rw [← card_filter_subgroupCode, ← Finset.prod_pow_eq_pow_sum]
    refine (card_filter_iff hcode).trans ((card_filter_sigma _).trans ?_)
    exact Finset.prod_congr rfl fun j _ => by rw [card_filter_subgroupCode, hN]
  · rw [← Finset.prod_pow_eq_pow_sum]
    refine (card_vanish_sigma (fun j => subgroupCode (C j)) (fun i => place i ∉ U) _
      fun x => and_congr (hcode x) (forall_congr' fun i => imp_congr_left (by simp))).trans
      (Finset.prod_congr rfl fun j _ => (card_filter_iff fun y => Iff.rfl).trans (hIn j))
  · rw [← Finset.prod_pow_eq_pow_sum]
    refine (card_vanish_sigma (fun j => subgroupCode (C j)) (fun i => place i ∈ U) _
      fun x => and_congr (hcode x) (forall_congr' fun i => imp_congr_left (by simp))).trans
      (Finset.prod_congr rfl fun j _ => (card_filter_iff fun y => Iff.rfl).trans (hOut j))

variable {n : ℕ} [Fact (n + 1).Prime]

noncomputable def evaluationCodes (m : ι → ℕ) (α : ∀ j, β j → ZMod (n + 1)) :
    AddSubgroup ((Σ j, β j) → ZMod (n + 1)) :=
  blockSubgroup fun j => (LinearMap.range (evaluationMap (m j) (α j))).toAddSubgroup

theorem siteEntropy_evaluationCodes {V : Type} [DecidableEq V] (m : ι → ℕ)
    (α : ∀ j, β j → ZMod (n + 1)) (hα : ∀ j, Function.Injective (α j))
    (hm : ∀ j, m j ≤ Fintype.card (β j)) (place : (Σ j, β j) → V) (U : Finset V) :
    siteEntropy place (subgroupState (evaluationCodes m α)) U =
      ∑ j, (((min (Finset.univ.filter fun s => place ⟨j, s⟩ ∈ U).card (m j) : ℕ) : ℝ) +
        (min (Finset.univ.filter fun s => place ⟨j, s⟩ ∉ U).card (m j) : ℕ) - m j) := by
  have hn : 0 < n := by
    have h := (Fact.out : (n + 1).Prime).two_le
    omega
  rw [evaluationCodes, siteEntropy_blockSubgroup _ place U hn m
    (fun j => m j - min (Finset.univ.filter fun s => place ⟨j, s⟩ ∉ U).card (m j))
    (fun j => m j - min (Finset.univ.filter fun s => place ⟨j, s⟩ ∈ U).card (m j))
    (fun j => natCard_evaluationCode (hα j) (hm j))
    (fun j => (card_filter_iff fun _ => Iff.rfl).trans
      (card_vanish_evaluationCode (hα j) (hm j) fun s => place ⟨j, s⟩ ∉ U))
    (fun j => (card_filter_iff fun _ => Iff.rfl).trans
      (card_vanish_evaluationCode (hα j) (hm j) fun s => place ⟨j, s⟩ ∈ U))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_sub (min_le_right _ _), Nat.cast_sub (min_le_right _ _)]
  ring

end B0140
