module

public import B0199.Moment.Cube.GlobalLiftEvaluation

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius)

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem cocycle_eq_zero_of_separating (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec)
    (hL : Main.LowLatticesSpec) (Q : CubeData D d m) {E : Set Gal(D.L/D.F)}
    (hE : IsSeparatingSet d ↑Q.inactive E) (δ : Gal(D.L/D.F) → Residue D d.lattice 1)
    (hlc : IsLocallyConstant δ) (hEδ : ∀ g ∈ E, δ g = 0)
    (hI : ∀ q, q ∉ enlargedSet D → q ∉ Q.inactive → (∀ s ν, q ≠ Q.cand s ν) →
      ∀ g ∈ inertiaAt D q, δ g = 0)
    (hτ : ∀ s ν, δ (selTau D (Q.cand s ν)) = 0)
    (hc : ∀ g h, δ (g * h) = δ g + residueAct D d.lattice 1 g (δ h)) : δ = 0 := by
  refine hE.1 δ hlc hc (fun q hq hqZ g hg => ?_) hEδ
  by_cases hx : ∃ s ν, q = Q.cand s ν
  · obtain ⟨s, ν, rfl⟩ := hx
    exact tame_vanish_inertia hT hS hL D d _ hq δ hlc hc (hτ s ν) g hg
  · simp only [not_exists] at hx
    exact hI q hq hqZ hx g hg

theorem coeff_eq_zero {K : ControlData D d m} {g : Gal(D.L/D.F)} {J : Finset (Position m)}
    (hJ : ¬(posA m ∈ J ∧ posB m ∈ J)) (hne : J.Nonempty) (hF : ∀ I, I ≠ ∅ → K.F g I = 0)
    (hY : K.Y g = 0) (hZ : K.Z g = 0) : K.coeff g J = 0 := by
  by_cases hA : posA m ∈ J
  · have hB : posB m ∉ J := fun hB => hJ ⟨hA, hB⟩
    rw [eq_insertA_emb hA hB, Local.coeff_insertA, hY]
    rfl
  · by_cases hB : posB m ∈ J
    · rw [eq_insertB_emb hA hB, Local.coeff_insertB, hZ]
      rfl
    · have hJe := eq_emb_prefixPart hA hB
      have hI : prefixPart J ≠ ∅ := by
        intro h
        rw [h] at hJe
        rw [hJe] at hne
        simp [Local.emb] at hne
      rw [hJe, Local.coeff_emb, hF _ hI]

theorem coeff_locallyConstant {Q : CubeData D d m} {E : Set Gal(D.L/D.F)}
    {K : ControlData D d m} (hK : IsControlP Q E K) {J : Finset (Position m)}
    (hJ : ¬(posA m ∈ J ∧ posB m ∈ J)) : IsLocallyConstant fun g => K.coeff g J := by
  by_cases hA : posA m ∈ J
  · have hB : posB m ∉ J := fun hB => hJ ⟨hA, hB⟩
    have e : (fun g => K.coeff g J) = fun g => K.Y g (prefixPart J) := funext fun g => by
      conv_lhs => rw [eq_insertA_emb hA hB]
      rw [Local.coeff_insertA]
    rw [e]
    exact hK.2.2.2.2.2.1.comp fun f => f (prefixPart J)
  · by_cases hB : posB m ∈ J
    · have e : (fun g => K.coeff g J) = fun g => K.Z g (prefixPart J) := funext fun g => by
        conv_lhs => rw [eq_insertB_emb hA hB]
        rw [Local.coeff_insertB]
      rw [e]
      exact hK.2.2.2.2.2.2.1.comp fun f => f (prefixPart J)
    · have e : (fun g => K.coeff g J) = fun g => K.F g (prefixPart J) := funext fun g => by
        conv_lhs => rw [eq_emb_prefixPart hA hB]
        rw [Local.coeff_emb]
      rw [e]
      exact hK.1.1.comp fun f => f (prefixPart J)

end B0199.Moment.Cube
