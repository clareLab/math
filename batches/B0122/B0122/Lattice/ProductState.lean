module

public import B0122.Lattice.QubitBlocks
public import B0122.States.RegionFactor

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix

variable {L N : ℕ}

theorem copy_lt_of_isSiteQubit {x : Qubit (2 * N) (box L)} (_hx : IsSiteQubit L N x) :
    (x.2 : ℕ) / 2 < N := by
  have := x.2.2
  omega

theorem blockMap_self_of_isBondQubit {x : Qubit (2 * N) (box L)} (hx : IsBondQubit L N x) :
    blockMap L N x = x :=
  (blockMap_eq_bond_iff hx x).2 (Or.inl rfl)

theorem blockMap_pairedQubit {x : Qubit (2 * N) (box L)} (hx : IsBondQubit L N x) :
    blockMap L N (pairedQubit x hx) = x :=
  (blockMap_eq_bond_iff hx _).2 (Or.inr rfl)

theorem blockMap_copyQubit {x : Qubit (2 * N) (box L)} (hx : IsSiteQubit L N x) (m : Fin 6) :
    blockMap L N (copyQubit (one_le_of_mem_box x.1.2) (copy_lt_of_isSiteQubit hx) m) = x :=
  (blockMap_eq_site_iff hx _).2 ⟨m, rfl⟩

theorem not_isBondQubit_of_isSiteQubit {x : Qubit (2 * N) (box L)} (hx : IsSiteQubit L N x) :
    ¬ IsBondQubit L N x := by
  have hL : (1 : ℤ) ≤ L := by exact_mod_cast one_le_of_mem_box x.1.2
  rintro ⟨-, h | h⟩ <;> simp only [IsTopInner, IsBottomInner, hx.1] at h <;> omega

noncomputable def copyEquiv {x : Qubit (2 * N) (box L)} (hx : IsSiteQubit L N x) :
    Fin 6 ≃ {q // blockMap L N q = x} :=
  Equiv.ofBijective
    (fun m => ⟨copyQubit (one_le_of_mem_box x.1.2) (copy_lt_of_isSiteQubit hx) m,
      blockMap_copyQubit hx m⟩)
    ⟨fun m m' h => copyQubit_injective (one_le_of_mem_box x.1.2) (copy_lt_of_isSiteQubit hx)
      (congrArg Subtype.val h), fun q => by
      obtain ⟨m, hm⟩ := (blockMap_eq_site_iff hx q.1).1 q.2
      exact ⟨m, Subtype.ext hm⟩⟩

theorem copyEquiv_apply {x : Qubit (2 * N) (box L)} (hx : IsSiteQubit L N x) (m : Fin 6) :
    (copyEquiv hx m).1 = copyQubit (one_le_of_mem_box x.1.2) (copy_lt_of_isSiteQubit hx) m :=
  rfl

noncomputable def latticeFactor (L N : ℕ) (bond : Site → Prop) [DecidablePred bond]
    (p : Qubit (2 * N) (box L) → Fin 2) (F : (Fin 6 → Fin 2) → ℂ)
    (x : Qubit (2 * N) (box L)) (c : Configuration (2 * N) (box L)) : ℂ :=
  if hb : IsBondQubit L N x ∧ bond x.1.1 then
    (if c x = c (pairedQubit x hb.1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0)
  else if hd : IsSiteQubit L N x then
    F (fun m => c (copyQubit (one_le_of_mem_box x.1.2) (copy_lt_of_isSiteQubit hd) m))
  else if ∀ q, blockMap L N q = x → c q = p q then 1 else 0

noncomputable def latticeVector (L N : ℕ) (bond : Site → Prop) [DecidablePred bond]
    (p : Qubit (2 * N) (box L) → Fin 2) (F : (Fin 6 → Fin 2) → ℂ) :
    Configuration (2 * N) (box L) → ℂ :=
  fun c => ∏ x, latticeFactor L N bond p F x c

variable (bond : Site → Prop) [DecidablePred bond] (p : Qubit (2 * N) (box L) → Fin 2)
  (F : (Fin 6 → Fin 2) → ℂ)

theorem dependsOnBlocks_latticeFactor :
    DependsOnBlocks (blockMap L N) (latticeFactor L N bond p F) := by
  intro x c c' h
  unfold latticeFactor
  by_cases hb : IsBondQubit L N x ∧ bond x.1.1
  · rw [dite_eq_left hb, dite_eq_left hb, h x (blockMap_self_of_isBondQubit hb.1),
      h _ (blockMap_pairedQubit hb.1)]
  rw [dite_eq_right hb, dite_eq_right hb]
  by_cases hd : IsSiteQubit L N x
  · rw [dite_eq_left hd, dite_eq_left hd]
    congr 1
    funext m
    exact h _ (blockMap_copyQubit hd m)
  rw [dite_eq_right hd, dite_eq_right hd]
  refine if_congr ⟨fun H q hq => ?_, fun H q hq => ?_⟩ rfl rfl
  · rw [← h q hq]
    exact H q hq
  · rw [h q hq]
    exact H q hq

theorem blockFactor_latticeFactor_of_basis {x : Qubit (2 * N) (box L)}
    (hb : ¬ (IsBondQubit L N x ∧ bond x.1.1)) (hd : ¬ IsSiteQubit L N x) :
    blockFactor (blockMap L N) (latticeFactor L N bond p F) x =
      basisVector (fun j => p j.1) := by
  funext d
  simp only [blockFactor, latticeFactor, dite_eq_right hb, dite_eq_right hd, basisVector]
  refine if_congr ⟨fun H => ?_, fun H q hq => ?_⟩ rfl rfl
  · funext j
    have := H j.1 j.2
    simpa [blockFill, j.2] using this
  · subst H
    simp [blockFill, hq]

theorem blockFactor_latticeFactor_of_bond {x : Qubit (2 * N) (box L)}
    (hb : IsBondQubit L N x ∧ bond x.1.1) :
    blockFactor (blockMap L N) (latticeFactor L N bond p F) x =
      bellVector (⟨x, blockMap_self_of_isBondQubit hb.1⟩ : {q // blockMap L N q = x})
        ⟨pairedQubit x hb.1, blockMap_pairedQubit hb.1⟩ := by
  funext d
  simp only [blockFactor, latticeFactor, dite_eq_left hb, bellVector]
  have h1 : blockFill (blockMap L N) x d x = d ⟨x, blockMap_self_of_isBondQubit hb.1⟩ := by
    simp [blockFill, blockMap_self_of_isBondQubit hb.1]
  have h2 : blockFill (blockMap L N) x d (pairedQubit x hb.1) =
      d ⟨pairedQubit x hb.1, blockMap_pairedQubit hb.1⟩ := by
    simp [blockFill, blockMap_pairedQubit hb.1]
  rw [h1, h2]

theorem latticeFactor_of_site {x : Qubit (2 * N) (box L)} (hd : IsSiteQubit L N x)
    (c : Configuration (2 * N) (box L)) :
    latticeFactor L N bond p F x c = F (fun m => c (copyEquiv hd m).1) := by
  have hb : ¬ (IsBondQubit L N x ∧ bond x.1.1) := fun h => not_isBondQubit_of_isSiteQubit hd h.1
  simp only [latticeFactor, dite_eq_right hb, dite_eq_left hd, copyEquiv_apply]

theorem bond_cover {x : Qubit (2 * N) (box L)} (hb : IsBondQubit L N x)
    (i : {q // blockMap L N q = x}) :
    i = ⟨x, blockMap_self_of_isBondQubit hb⟩ ∨
      i = ⟨pairedQubit x hb, blockMap_pairedQubit hb⟩ := by
  rcases (blockMap_eq_bond_iff hb i.1).1 i.2 with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

theorem bond_ne {x : Qubit (2 * N) (box L)} (hb : IsBondQubit L N x) :
    (⟨x, blockMap_self_of_isBondQubit hb⟩ : {q // blockMap L N q = x}) ≠
      ⟨pairedQubit x hb, blockMap_pairedQubit hb⟩ := fun h =>
  pairedQubit_ne hb (congrArg Subtype.val h).symm

theorem replicaOverlap_blockFactor_of_bond {x : Qubit (2 * N) (box L)}
    (hb : IsBondQubit L N x ∧ bond x.1.1) {S T : Finset (Qubit (2 * N) (box L))}
    (hS : pairedQubit x hb.1 ∉ S) (hT : pairedQubit x hb.1 ∉ T) (a b : ℝ) :
    replicaOverlap (blockFactor (blockMap L N) (latticeFactor L N bond p F) x)
        (blockSet (blockMap L N) S x) (blockSet (blockMap L N) T x) a b =
      ((((if x ∈ S then (1 / 2 : ℝ) else 1) ^ a *
        (if x ∈ T then (1 / 2 : ℝ) else 1) ^ b) : ℝ) : ℂ) := by
  rw [blockFactor_latticeFactor_of_bond bond p F hb,
    replicaOverlap_bellVector (bond_ne hb.1) (bond_cover hb.1)
      (by simpa [blockSet] using hS) (by simpa [blockSet] using hT)]
  simp [blockSet]

theorem replicaOverlap_blockFactor_of_site {x : Qubit (2 * N) (box L)}
    (hd : IsSiteQubit L N x) (S T : Finset (Qubit (2 * N) (box L))) (a b : ℝ) :
    replicaOverlap (blockFactor (blockMap L N) (latticeFactor L N bond p F) x)
        (blockSet (blockMap L N) S x) (blockSet (blockMap L N) T x) a b =
      replicaOverlap F (Finset.univ.filter fun m => (copyEquiv hd m).1 ∈ S)
        (Finset.univ.filter fun m => (copyEquiv hd m).1 ∈ T) a b :=
  replicaOverlap_blockFactor_eq (copyEquiv hd) F (latticeFactor_of_site bond p F hd) S T a b

theorem replicaOverlap_blockFactor_of_basis {x : Qubit (2 * N) (box L)}
    (hb : ¬ (IsBondQubit L N x ∧ bond x.1.1)) (hd : ¬ IsSiteQubit L N x)
    (S T : Finset (Qubit (2 * N) (box L))) (a b : ℝ) :
    replicaOverlap (blockFactor (blockMap L N) (latticeFactor L N bond p F) x)
        (blockSet (blockMap L N) S x) (blockSet (blockMap L N) T x) a b = 1 := by
  rw [blockFactor_latticeFactor_of_basis bond p F hb hd, replicaOverlap_basisVector]

theorem replicaOverlap_latticeVector (S T : Finset (Qubit (2 * N) (box L))) (a b : ℝ) :
    replicaOverlap (latticeVector L N bond p F) S T a b =
      ∏ x, replicaOverlap (blockFactor (blockMap L N) (latticeFactor L N bond p F) x)
        (blockSet (blockMap L N) S x) (blockSet (blockMap L N) T x) a b :=
  replicaOverlap_prod_of_dependsOnBlocks (dependsOnBlocks_latticeFactor bond p F) S T a b

end B0122
