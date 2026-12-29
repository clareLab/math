module

public import B0188.ProP.BorderedKernel

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Matrix Module IsLocalRing LinearMap

universe u v

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
  {ι κ γ : Type v} [Fintype γ] [Fintype κ] [DecidableEq κ]
  (s : R) (D : Matrix ι γ R) (P : Matrix ι κ R) (Q : Matrix κ γ R)
  (hs : ∀ a ∈ maximalIdeal R, s ∣ a) (hm : s ∈ maximalIdeal R) (hn : s ≠ 0)

include hs hm hn in
theorem congruenceRank_border [Fintype ι] {h : ℕ} (hh : 0 < h) :
    let F := s • D + P * Q
    let B := fromBlocks D P (-Q) (s • 1)
    let r := Fintype.card κ
    let t := congruenceRank s F 1
    congruenceRank s F (h + 1) + 2 * t ≤ congruenceRank s B h + r ∧
      congruenceRank s B h + t ≤ congruenceRank s F (h + 1) + 2 * r := by
  intro F B r t
  let k := ResidueField R
  let U := congruenceKernel s F (h + 1)
  let V := congruenceKernel s B h
  let W := ker (P.map (residue R)).mulVecLin
  let L : V →ₗ[k] (γ → k) :=
    (LinearMap.pi fun i => LinearMap.proj (.inl i : γ ⊕ κ)).comp V.subtype
  let E := extendedKernel s P F h
  let X := (LinearMap.fst k (γ → k) (κ → k)).comp E.subtype
  let Y := (LinearMap.snd k (γ → k) (κ → k)).comp E.subtype
  have hl : LinearMap.range L ≤ LinearMap.range X := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨b, hb⟩ := congruenceKernel_border_left s D P Q v.property
    exact ⟨⟨_, hb⟩, rfl⟩
  have hx : LinearMap.range (Q.map (residue R)).mulVecLin ≤
      LinearMap.range (Y.comp (ker X).subtype) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨⟨⟨_, extendedKernel_right s D P Q hm hh v⟩, mem_ker.mpr rfl⟩, rfl⟩
  have hx' : (Q.map (residue R)).rank ≤ finrank k (ker X) :=
    (Submodule.finrank_mono hx).trans (finrank_range_le _)
  have hy : LinearMap.range (X.comp (ker Y).subtype) ≤ U := by
    rintro _ ⟨v, rfl⟩
    exact extendedKernel_left s P hs F v.val.property (mem_ker.mp v.property)
  have hyi : Function.Injective (X.comp (ker Y).subtype) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    exact Subtype.ext (Subtype.ext (Prod.ext hv (mem_ker.mp v.property)))
  have hy' : finrank k (ker Y) ≤ finrank k U := by
    rw [← LinearMap.finrank_range_of_inj hyi]
    exact Submodule.finrank_mono hy
  have hY : finrank k (LinearMap.range Y) ≤ Fintype.card κ :=
    (Submodule.finrank_le _).trans (Module.finrank_pi _).le
  have hE : finrank k (LinearMap.range X) + finrank k (ker X) =
      finrank k (LinearMap.range Y) + finrank k (ker Y) :=
    X.finrank_range_add_finrank_ker.trans Y.finrank_range_add_finrank_ker.symm
  let J : V →ₗ[k] (κ → k) :=
    (LinearMap.pi fun i => LinearMap.proj (.inr i : γ ⊕ κ)).comp V.subtype
  let T := J.comp (ker L).subtype
  have ht : LinearMap.range T ≤ W := by
    rintro _ ⟨v, rfl⟩
    exact congruenceKernel_border_right s D P Q hm hh v.val.property (mem_ker.mp v.property)
  have hi : Function.Injective T := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact congrFun (mem_ker.mp v.property) i
    | inr i => exact congrFun hv i
  have h₁ : finrank k V ≤ finrank k (LinearMap.range X) + finrank k W := by
    rw [← L.finrank_range_add_finrank_ker]
    refine Nat.add_le_add (Submodule.finrank_mono hl) ?_
    rw [← LinearMap.finrank_range_of_inj hi]
    exact Submodule.finrank_mono ht
  let M := (Q.map (residue R)).mulVecLin.comp U.subtype
  have hM : LinearMap.range M ≤ W := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨x, hx, y, he⟩ := v.property
    change (s • D + P * Q) *ᵥ x = _ at he
    rw [add_mulVec, smul_mulVec, ← mulVec_mulVec] at he
    change (P.map (residue R)).mulVecLin _ = 0
    change P.map (residue R) *ᵥ (Q.map (residue R) *ᵥ v.val) = 0
    rw [← hx, residue_mulVec, residue_mulVec,
      show P *ᵥ (Q *ᵥ x) = s ^ (h + 1) • y - s • (D *ᵥ x) by rw [← he]; abel]
    ext i
    simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
      map_pow, (residue_eq_zero_iff s).mpr hm, pow_succ, mul_zero, zero_mul, sub_zero,
      Pi.zero_apply]
  have hk : LinearMap.range (U.subtype.comp (ker M).subtype) ≤ LinearMap.range L := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw, he⟩ := congruenceKernel_border_lift s D P Q hs hn v.val.property
      (mem_ker.mp v.property)
    exact ⟨⟨w, hw⟩, he⟩
  have h₂ : finrank k U ≤ finrank k W + finrank k V := by
    rw [← M.finrank_range_add_finrank_ker]
    refine Nat.add_le_add (Submodule.finrank_mono hM) ?_
    have hj : Function.Injective (U.subtype.comp (ker M).subtype) :=
      U.subtype_injective.comp (ker M).subtype_injective
    rw [← LinearMap.finrank_range_of_inj hj]
    exact (Submodule.finrank_mono hk).trans L.finrank_range_le
  have ht' : t = (P.map (residue R) * Q.map (residue R)).rank := by
    have he : F.map (residue R) = P.map (residue R) * Q.map (residue R) := by
      rw [← Matrix.map_mul]
      ext i j
      simp [F, (residue_eq_zero_iff s).mpr hm]
    exact (congruenceRank_one s hs hm F).trans (congrArg Matrix.rank he)
  have hp := ht'.le.trans (rank_mul_le_left _ _)
  have hq := ht'.le.trans (rank_mul_le_right _ _)
  have hw : (P.map (residue R)).rank + finrank k W = Fintype.card κ :=
    (P.map (residue R)).mulVecLin.finrank_range_add_finrank_ker.trans (Module.finrank_pi _)
  have hu : finrank k U ≤ Fintype.card γ :=
    (Submodule.finrank_le U).trans (Module.finrank_pi _).le
  change Fintype.card γ - finrank k U + 2 * t ≤ Fintype.card (γ ⊕ κ) - finrank k V + r ∧
    Fintype.card (γ ⊕ κ) - finrank k V + t ≤ Fintype.card γ - finrank k U + 2 * r
  rw [Fintype.card_sum]
  unfold r
  have hv : finrank k V ≤ Fintype.card γ + Fintype.card κ :=
    (Submodule.finrank_le V).trans ((Module.finrank_pi _).trans Fintype.card_sum).le
  omega

end B0188
