module

public import B0198.RamifiedCharacters.Core.PairReversal

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

def IsFirstPair {ι : Type} (key : ι → ℝ) (Bad : ι → ι → Prop) (i j : ι) : Prop :=
  key i < key j ∧ Bad i j ∧ ∀ i' j', key i' < key j' → Bad i' j' →
    toLex (key i, key j) ≤ toLex (key i', key j')

theorem isFirstPair_unique {ι : Type} {key : ι → ℝ} (hkey : Function.Injective key)
    {Bad : ι → ι → Prop} {i j i' j' : ι} (h : IsFirstPair key Bad i j)
    (h' : IsFirstPair key Bad i' j') : i = i' ∧ j = j' := by
  have e := le_antisymm (h.2.2 i' j' h'.1 h'.2.1) (h'.2.2 i j h.1 h.2.1)
  have e' : (key i, key j) = (key i', key j') := toLex.injective e
  exact ⟨hkey (Prod.mk.inj e').1, hkey (Prod.mk.inj e').2⟩

theorem exists_isFirstPair {ι : Type} [Finite ι] {key : ι → ℝ} (hkey : Function.Injective key)
    {Bad : ι → ι → Prop} (hsymm : ∀ i j, Bad i j → Bad j i) {i₀ j₀ : ι} (h₀ : Bad i₀ j₀)
    (hne : i₀ ≠ j₀) : ∃ i j, IsFirstPair key Bad i j := by
  set s : Set (ι × ι) := {x | key x.1 < key x.2 ∧ Bad x.1 x.2}
  have hs : s.Nonempty := by
    rcases lt_or_gt_of_ne (hkey.ne hne) with h | h
    · exact ⟨(i₀, j₀), h, h₀⟩
    · exact ⟨(j₀, i₀), h, hsymm _ _ h₀⟩
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image s (fun x => toLex (key x.1, key x.2))
    (Set.toFinite s) hs
  exact ⟨x.1, x.2, hx.1, hx.2, fun i' j' h1 h2 => hmin (i', j') ⟨h1, h2⟩⟩

theorem sum_eq_sum_firstPairs {ι α : Type} [Fintype ι] [DecidableEq ι] {key : ι → ℝ}
    (hkey : Function.Injective key) (Bad : α → ι → ι → Prop)
    [∀ x i j, Decidable (IsFirstPair key (Bad x) i j)] [∀ x, Decidable (∃ i j, Bad x i j)]
    (hsymm : ∀ x i j, Bad x i j → Bad x j i) (hirr : ∀ x i, ¬ Bad x i i) (s : Finset α)
    (f : α → ℝ) :
    ∑ x ∈ s with ∃ i j, Bad x i j, f x =
      ∑ i, ∑ j, ∑ x ∈ s with IsFirstPair key (Bad x) i j, f x := by
  have hcount : ∀ x ∈ s, (∑ i, ∑ j, if IsFirstPair key (Bad x) i j then f x else 0) =
      if ∃ i j, Bad x i j then f x else 0 := by
    intro x _
    by_cases hx : ∃ i j, Bad x i j
    · rw [ite_eq_left hx]
      obtain ⟨i₀, j₀, h₀⟩ := hx
      have hne : i₀ ≠ j₀ := fun e => hirr x i₀ (e ▸ h₀)
      obtain ⟨i, j, hij⟩ := exists_isFirstPair hkey (hsymm x) h₀ hne
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · rw [ite_eq_left hij]
        · intro j' _ hj'
          rw [ite_eq_right fun h => hj' (isFirstPair_unique hkey h hij).2]
        · intro h
          exact absurd (Finset.mem_univ j) h
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => ?_
        rw [ite_eq_right fun h => hi' (isFirstPair_unique hkey h hij).1]
      · intro h
        exact absurd (Finset.mem_univ i) h
    · rw [ite_eq_right hx]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right fun h => hx ⟨i, j, h.2.1⟩]
  rw [Finset.sum_filter]
  calc ∑ x ∈ s, (if ∃ i j, Bad x i j then f x else 0)
      = ∑ x ∈ s, ∑ i, ∑ j, (if IsFirstPair key (Bad x) i j then f x else 0) :=
        Finset.sum_congr rfl fun x hx => (hcount x hx).symm
    _ = ∑ i, ∑ x ∈ s, ∑ j, (if IsFirstPair key (Bad x) i j then f x else 0) :=
        Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ x ∈ s, (if IsFirstPair key (Bad x) i j then f x else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter]

variable {D : Datum}

def IsOffending (d : LowDatum D) (X : ℕ) (a : SquareClass D.F) (Dstar : ℝ)
    (m : oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2)
    (l : LargePosition D X a → (Residue D d.lattice 1 →+ ZMod 2))
    (i j : LargePosition D X a) : Prop :=
  IsFar X Dstar i.1.1 j.1.1 ∧ ∃ σ : Gal(D.L/D.F),
    dualLift d (m j.1).1 (l j) (extendedAction d σ (m i.1)) +
      dualLift d (m i.1).1 (l i) (extendedAction d σ⁻¹ (m j.1)) ≠ 0

theorem isOffending_symm {d : LowDatum D} {X : ℕ} {a : SquareClass D.F} {Dstar : ℝ}
    {m : oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2}
    {l : LargePosition D X a → (Residue D d.lattice 1 →+ ZMod 2)} {i j : LargePosition D X a}
    (h : IsOffending d X a Dstar m l i j) : IsOffending d X a Dstar m l j i := by
  obtain ⟨hf, σ, hσ⟩ := h
  refine ⟨?_, σ⁻¹, ?_⟩
  · unfold IsFar at hf ⊢
    rwa [abs_sub_comm]
  · rwa [inv_inv, add_comm]

theorem not_isOffending_self {d : LowDatum D} {X : ℕ} {a : SquareClass D.F} {Dstar : ℝ}
    (hD : 0 < Dstar) (m : oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2)
    (l : LargePosition D X a → (Residue D d.lattice 1 →+ ZMod 2)) (i : LargePosition D X a) :
    ¬ IsOffending d X a Dstar m l i i := by
  rintro ⟨hf, -⟩
  unfold IsFar at hf
  rw [sub_self, abs_zero] at hf
  linarith

open scoped Classical in
theorem offMatching_eq_sum_firstPairs (d : LowDatum D) (X : ℕ) (a : SquareClass D.F)
    {Dstar : ℝ} (hD : 0 < Dstar) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (hkey : Function.Injective fun i : LargePosition D X a => cellLogLog X i.1.1) :
    offMatching d X a Dstar zS =
      ∑ m ∈ (Set.toFinite (fullLabels d X a zS)).toFinset, ∑ i, ∑ j,
        ∑ l ∈ (dualTuples d X a).filter (fun l =>
          IsFirstPair (fun i : LargePosition D X a => cellLogLog X i.1.1)
            (IsOffending d X a Dstar m l) i j),
          if ∑ k, l k (secondValue d zS k.1 m) = 0 then (1 : ℝ) else -1 := by
  unfold offMatching
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : (dualTuples d X a).filter (fun l => l ∉ matchingSet d X a Dstar m) =
      (dualTuples d X a).filter (fun l => ∃ i j, IsOffending d X a Dstar m l i j) := by
    refine Finset.filter_congr fun l _ => ?_
    rw [not_mem_matchingSet_iff]
    rfl
  rw [e]
  exact sum_eq_sum_firstPairs hkey (fun l => IsOffending d X a Dstar m l)
    (fun l i j h => isOffending_symm h) (fun l i => not_isOffending_self hD m l i) _ _

end B0198.Moment
