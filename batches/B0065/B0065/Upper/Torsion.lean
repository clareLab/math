module

public import B0065.Upper.Relators
public import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0065

open Finset B0041 B0041.Statements B0065.Statements

variable {X : Type*}

theorem pow_apply_mem {W : Finset X} {f : Equiv.Perm X} (hf : ∀ p ∈ W, f p ∈ W) {p : X}
    (hp : p ∈ W) (j : ℕ) : (f ^ j) p ∈ W := by
  induction j with
  | zero => simpa using hp
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hf _ ih

theorem pow_apply_eq_of_agree (s σ : Equiv.Perm X) (p : X) (n : ℕ)
    (h : ∀ c < n, s ((s ^ c) p) = σ ((s ^ c) p)) : ∀ c ≤ n, (σ ^ c) p = (s ^ c) p := by
  intro c hc
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), pow_succ', Equiv.Perm.mul_apply,
      h c (by omega)]

variable [DecidableEq X] [Fintype X]

noncomputable def restrictPerm (W : Finset X) (f : Equiv.Perm X) (hf : ∀ p ∈ W, f p ∈ W) :
    Equiv.Perm X :=
  Equiv.Perm.ofSubtype (f.subtypePermOfFintype (p := (· ∈ W)) hf)

variable {W : Finset X} {f : Equiv.Perm X} {hf : ∀ p ∈ W, f p ∈ W}

theorem restrictPerm_apply_of_mem {p : X} (hp : p ∈ W) : restrictPerm W f hf p = f p := by
  rw [restrictPerm, Equiv.Perm.ofSubtype_apply_of_mem (p := (· ∈ W)) _ hp,
    Equiv.Perm.subtypePermOfFintype_apply]

theorem restrictPerm_apply_of_notMem {p : X} (hp : p ∉ W) : restrictPerm W f hf p = p :=
  Equiv.Perm.ofSubtype_apply_of_not_mem (f.subtypePermOfFintype (p := (· ∈ W)) hf) hp

theorem restrictPerm_pow_apply_of_mem {p : X} (hp : p ∈ W) (j : ℕ) :
    (restrictPerm W f hf ^ j) p = (f ^ j) p := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, restrictPerm_apply_of_mem (pow_apply_mem hf hp j),
      pow_succ', Equiv.Perm.mul_apply]

theorem restrictPerm_pow_apply_of_notMem {p : X} (hp : p ∉ W) (j : ℕ) :
    (restrictPerm W f hf ^ j) p = p := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, restrictPerm_apply_of_notMem hp]

variable {D : ℕ}

theorem exists_relations_of_commuting (o : Fin D → ℕ) (s σ : Fin D → Equiv.Perm X)
    (hσ : PairwiseCommuting σ) :
    ∃ t : Fin D → Equiv.Perm X, PairwiseCommuting t ∧ (∀ k, t k ^ o k = 1) ∧
      changeCount s t ≤ (1 + D * ∑ k, o k) * changeCount s σ + D * torsionSum o s := by
  set W : Finset X := univ.filter fun p => ∀ k, (σ k ^ o k) p = p with hW
  set S : Finset X := univ.filter fun p => ∃ k, (σ k ^ o k) p ≠ p
  have hmemW : ∀ p, p ∈ W ↔ ∀ k, (σ k ^ o k) p = p := fun p => by simp [hW]
  have hWS : ∀ p, p ∉ W → p ∈ S := fun p hp => by
    rw [hmemW] at hp
    push Not at hp
    exact mem_filter.2 ⟨mem_univ p, hp⟩
  have hinv : ∀ k, ∀ p ∈ W, σ k p ∈ W := by
    intro k p hp
    rw [hmemW] at hp ⊢
    intro j
    have hc := Equiv.congr_fun
      ((show Commute (σ j) (σ k) from hσ j k).pow_left (o j)).eq p
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hp j] at hc
    exact hc
  set t : Fin D → Equiv.Perm X := fun k => restrictPerm W (σ k) (hinv k) with ht
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i j
    ext p
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    by_cases hp : p ∈ W
    · simp only [ht]
      rw [restrictPerm_apply_of_mem hp, restrictPerm_apply_of_mem hp,
        restrictPerm_apply_of_mem (hinv j p hp), restrictPerm_apply_of_mem (hinv i p hp)]
      have := Equiv.congr_fun (hσ i j) p
      rwa [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at this
    · simp only [ht]
      rw [restrictPerm_apply_of_notMem hp, restrictPerm_apply_of_notMem hp,
        restrictPerm_apply_of_notMem hp]
  · intro k
    ext p
    rw [Equiv.Perm.one_apply]
    by_cases hp : p ∈ W
    · simp only [ht]
      rw [restrictPerm_pow_apply_of_mem hp]
      exact (hmemW p).1 hp k
    · simp only [ht]
      rw [restrictPerm_pow_apply_of_notMem hp]
  · set Dev : Fin D → Finset X := fun k => univ.filter fun x => s k x ≠ σ k x with hDev
    have hE : changeCount s σ = ∑ k, (Dev k).card := changeCount_eq_sum s σ
    have h1 : changeCount s t ≤ changeCount s σ + D * S.card := by
      rw [changeCount_eq_sum, hE]
      have : ∀ k, (univ.filter fun x => s k x ≠ t k x).card ≤ (Dev k).card + S.card := by
        intro k
        refine (card_le_card ?_).trans (card_union_le _ _)
        intro p hp
        rw [mem_filter] at hp
        rw [mem_union]
        by_cases hpW : p ∈ W
        · left
          refine mem_filter.2 ⟨mem_univ p, ?_⟩
          have e : t k p = σ k p := restrictPerm_apply_of_mem hpW
          rw [← e]
          exact hp.2
        · exact Or.inr (hWS p hpW)
      calc ∑ k, (univ.filter fun x => s k x ≠ t k x).card ≤ ∑ k, ((Dev k).card + S.card) :=
            sum_le_sum fun k _ => this k
        _ = ∑ k, (Dev k).card + D * S.card := by
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have h2 : S.card ≤ torsionSum o s + (∑ k, o k) * changeCount s σ := by
      have hsub : S ⊆ (univ.biUnion fun k => univ.filter fun p => (s k ^ o k) p ≠ p) ∪
          univ.biUnion fun k => (range (o k)).biUnion fun c => (Dev k).image ⇑((s k ^ c)⁻¹) := by
        intro p hp
        obtain ⟨k, hk⟩ := (mem_filter.1 hp).2
        rw [mem_union]
        by_cases hc : ∃ c < o k, (s k ^ c) p ∈ Dev k
        · right
          obtain ⟨c, hc, hcD⟩ := hc
          refine mem_biUnion.2 ⟨k, mem_univ k, mem_biUnion.2 ⟨c, mem_range.2 hc, ?_⟩⟩
          exact mem_image.2 ⟨_, hcD, perm_inv_apply _ _⟩
        · left
          push Not at hc
          have hag : ∀ c < o k, s k ((s k ^ c) p) = σ k ((s k ^ c) p) := by
            intro c hc'
            have := hc c hc'
            simp only [hDev, mem_filter, mem_univ, true_and, not_not] at this
            exact this
          have := pow_apply_eq_of_agree (s k) (σ k) p (o k) hag (o k) le_rfl
          rw [this] at hk
          exact mem_biUnion.2 ⟨k, mem_univ k, mem_filter.2 ⟨mem_univ p, hk⟩⟩
      refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
      · exact card_biUnion_le
      · refine card_biUnion_le.trans ?_
        calc ∑ k, ((range (o k)).biUnion fun c => (Dev k).image ⇑((s k ^ c)⁻¹)).card
            ≤ ∑ k, o k * (Dev k).card := by
              refine sum_le_sum fun k _ => card_biUnion_le.trans ?_
              calc ∑ c ∈ range (o k), ((Dev k).image ⇑((s k ^ c)⁻¹)).card
                  ≤ ∑ _c ∈ range (o k), (Dev k).card := sum_le_sum fun c _ => card_image_le
                _ = o k * (Dev k).card := by rw [sum_const, card_range, smul_eq_mul]
          _ ≤ ∑ k, (∑ j, o j) * (Dev k).card := by
              refine sum_le_sum fun k _ => Nat.mul_le_mul_right _ ?_
              exact single_le_sum (f := o) (fun _ _ => Nat.zero_le _) (mem_univ k)
          _ = (∑ k, o k) * changeCount s σ := by rw [hE, mul_sum]
    calc changeCount s t ≤ changeCount s σ + D * S.card := h1
      _ ≤ changeCount s σ + D * (torsionSum o s + (∑ k, o k) * changeCount s σ) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _
      _ = (1 + D * ∑ k, o k) * changeCount s σ + D * torsionSum o s := by ring

end B0065
