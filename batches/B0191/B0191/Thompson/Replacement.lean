module

public import B0191.Thompson.Cylinder
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Equiv.List

@[expose] public section

namespace B0191

open Statements

noncomputable section

def ReplacesPrefixesOfLength (σ : Equiv.Perm (ℕ → Bool)) (L : ℕ) : Prop :=
  ∀ c : List Bool, c.length = L → ∃ c', ReplacesPrefix σ c c'

theorem incomparable_of_not_prefix {a c : List Bool} (hl : a.length ≤ c.length)
    (h : ¬ a <+: c) : Incomparable c a := by
  refine ⟨fun h' => h ?_, h⟩
  rw [h'.eq_of_length (Nat.le_antisymm h'.length_le hl)]

theorem ReplacesPrefixesOfLength.mono {σ : Equiv.Perm (ℕ → Bool)} {L L' : ℕ}
    (h : ReplacesPrefixesOfLength σ L) (hL : L ≤ L') : ReplacesPrefixesOfLength σ L' := by
  intro c hc
  obtain ⟨c', hc'⟩ := h (c.take L) (by simp; omega)
  refine ⟨c' ++ c.drop L, ?_⟩
  have := hc'.append (c.drop L)
  rwa [List.take_append_drop] at this

theorem length_le_sum_map {T : List (List Bool × List Bool)} {t : List Bool × List Bool}
    (h : t ∈ T) : t.1.length ≤ (T.map fun t => t.1.length).sum := by
  induction T with
  | nil => simp at h
  | cons s T ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

theorem isPrefixReplacement_iff (σ : Equiv.Perm (ℕ → Bool)) :
    IsPrefixReplacement σ ↔ ∃ L, ReplacesPrefixesOfLength σ L := by
  constructor
  · rintro ⟨T, hcov, hT⟩
    refine ⟨(T.map fun t => t.1.length).sum, fun c hc => ?_⟩
    obtain ⟨t, htT, y, hy⟩ := hcov (prefixAppend c fun _ => false)
    have hle : t.1.length ≤ c.length := by
      rw [hc]
      exact length_le_sum_map htT
    obtain ⟨r, rfl, -⟩ := exists_eq_append_of_prefixAppend_eq hy.symm hle
    exact ⟨t.2 ++ r, fun z => by rw [← prefixAppend_append, hT t htT, prefixAppend_append]⟩
  · rintro ⟨L, hL⟩
    choose! f hf using hL
    refine ⟨(Finset.univ : Finset (Fin L → Bool)).toList.map
      fun v => (List.ofFn v, f (List.ofFn v)), fun x => ?_, ?_⟩
    · refine ⟨(initialSegment L x, f (initialSegment L x)), ?_, tailSeq L x,
        (prefixAppend_initialSegment L x).symm⟩
      exact List.mem_map.2 ⟨fun i => x i, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
    · intro t ht y
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 ht
      exact hf _ (List.length_ofFn) y

theorem ReplacesPrefixesOfLength.mul {σ τ : Equiv.Perm (ℕ → Bool)} {L₁ L₂ : ℕ}
    (hσ : ReplacesPrefixesOfLength σ L₁) (hτ : ReplacesPrefixesOfLength τ L₂) :
    ReplacesPrefixesOfLength (σ * τ) (L₂ + L₁) := by
  intro c hc
  obtain ⟨r, hr⟩ := hτ (c.take L₂) (by simp; omega)
  have h1 : ReplacesPrefix τ c (r ++ c.drop L₂) := by
    have := hr.append (c.drop L₂)
    rwa [List.take_append_drop] at this
  have hlen : L₁ ≤ (r ++ c.drop L₂).length := by simp; omega
  obtain ⟨s, hs⟩ := hσ ((r ++ c.drop L₂).take L₁) (by simp; omega)
  have h2 : ReplacesPrefix σ (r ++ c.drop L₂) (s ++ (r ++ c.drop L₂).drop L₁) := by
    have := hs.append ((r ++ c.drop L₂).drop L₁)
    rwa [List.take_append_drop] at this
  exact ⟨_, h1.mul h2⟩

theorem ReplacesPrefixesOfLength.inv {σ : Equiv.Perm (ℕ → Bool)} {L : ℕ}
    (hσ : ReplacesPrefixesOfLength σ L) :
    ∃ L', ReplacesPrefixesOfLength σ⁻¹ L' := by
  choose! f hf using hσ
  refine ⟨(Finset.univ : Finset (Fin L → Bool)).sup fun v => (f (List.ofFn v)).length,
    fun c hc => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z, σ z = prefixAppend c fun _ => false :=
    ⟨σ⁻¹ _, perm_apply_inv_self _ _⟩
  have hd : (initialSegment L z).length = L := length_initialSegment L z
  have h2 : prefixAppend (f (initialSegment L z)) (tailSeq L z) =
      prefixAppend c fun _ => false := by
    rw [← hf _ hd, prefixAppend_initialSegment, hz]
  have hle : (f (initialSegment L z)).length ≤ c.length := by
    rw [hc]
    exact Finset.le_sup (f := fun v : Fin L → Bool => (f (List.ofFn v)).length)
      (Finset.mem_univ fun i : Fin L => z i)
  obtain ⟨m, hm, -⟩ := exists_eq_append_of_prefixAppend_eq h2 hle
  refine ⟨initialSegment L z ++ m, ?_⟩
  have := (hf _ hd).append m
  rw [← hm] at this
  exact this.inv

def prefixReplacements : Subgroup (Equiv.Perm (ℕ → Bool)) where
  carrier := {σ | IsPrefixReplacement σ}
  one_mem' := (isPrefixReplacement_iff 1).2 ⟨0, fun c _ => ⟨c, replacesPrefix_one c⟩⟩
  mul_mem' := by
    intro σ τ hσ hτ
    obtain ⟨L₁, h₁⟩ := (isPrefixReplacement_iff σ).1 hσ
    obtain ⟨L₂, h₂⟩ := (isPrefixReplacement_iff τ).1 hτ
    exact (isPrefixReplacement_iff _).2 ⟨_, h₁.mul h₂⟩
  inv_mem' := by
    intro σ hσ
    obtain ⟨L, h⟩ := (isPrefixReplacement_iff σ).1 hσ
    exact (isPrefixReplacement_iff _).2 h.inv

theorem thompsonV_eq : thompsonV = prefixReplacements :=
  le_antisymm ((Subgroup.closure_le _).2 fun _ h => h) fun _ h => Subgroup.subset_closure h

theorem isPrefixReplacement_of_mem {σ : Equiv.Perm (ℕ → Bool)} (h : σ ∈ thompsonV) :
    IsPrefixReplacement σ := by
  rw [thompsonV_eq] at h
  exact h

theorem isPrefixReplacement_cylinderSwap (a b : List Bool) :
    IsPrefixReplacement (cylinderSwap a b) := by
  by_cases h : Incomparable a b
  · refine (isPrefixReplacement_iff _).2 ⟨a.length + b.length, fun c hc => ?_⟩
    by_cases ha : a <+: c
    · obtain ⟨r, rfl⟩ := ha
      exact ⟨b ++ r, (replacesPrefix_cylinderSwap_left h).append r⟩
    · by_cases hb : b <+: c
      · obtain ⟨r, rfl⟩ := hb
        exact ⟨a ++ r, (replacesPrefix_cylinderSwap_right h).append r⟩
      · exact ⟨c, replacesPrefix_cylinderSwap_of_incomparable
          (incomparable_of_not_prefix (by omega) ha) (incomparable_of_not_prefix (by omega) hb)⟩
  · rw [cylinderSwap, dite_eq_right h]
    exact (isPrefixReplacement_iff 1).2 ⟨0, fun c _ => ⟨c, replacesPrefix_one c⟩⟩

theorem cylinderSwap_mem (a b : List Bool) : cylinderSwap a b ∈ thompsonV :=
  Subgroup.subset_closure (isPrefixReplacement_cylinderSwap a b)

theorem prefixEmbedding_mem (p : List Bool) {σ : Equiv.Perm (ℕ → Bool)} (h : σ ∈ thompsonV) :
    prefixEmbedding p σ ∈ thompsonV := by
  obtain ⟨L, hL⟩ := (isPrefixReplacement_iff σ).1 (isPrefixReplacement_of_mem h)
  refine Subgroup.subset_closure ((isPrefixReplacement_iff _).2 ⟨p.length + L, fun c hc => ?_⟩)
  by_cases hp : p <+: c
  · obtain ⟨d, rfl⟩ := hp
    obtain ⟨d', hd'⟩ := hL d (by simp at hc; omega)
    exact ⟨p ++ d', replacesPrefix_prefixEmbedding hd' p⟩
  · exact ⟨c, replacesPrefix_prefixEmbedding_of_incomparable
      (incomparable_of_not_prefix (by omega) hp).symm σ⟩

theorem eq_of_table {σ τ : Equiv.Perm (ℕ → Bool)} (T : List (List Bool × List Bool))
    (hcov : ∀ x, ∃ t ∈ T, ∃ y, x = prefixAppend t.1 y)
    (hσ : ∀ t ∈ T, ∀ y, σ (prefixAppend t.1 y) = prefixAppend t.2 y)
    (hτ : ∀ t ∈ T, ∀ y, τ (prefixAppend t.1 y) = prefixAppend t.2 y) : σ = τ := by
  refine Equiv.ext fun x => ?_
  obtain ⟨t, ht, y, rfl⟩ := hcov x
  rw [hσ t ht, hτ t ht]

instance countable_thompsonV : Countable thompsonV := by
  have h : ∀ σ : thompsonV, IsPrefixReplacement (σ : Equiv.Perm (ℕ → Bool)) :=
    fun σ => isPrefixReplacement_of_mem σ.2
  choose T hT using h
  refine Function.Injective.countable (f := T) fun σ τ hστ => Subtype.ext ?_
  refine eq_of_table (T σ) (hT σ).1 (hT σ).2 ?_
  rw [hστ]
  exact (hT τ).2

end

end B0191
