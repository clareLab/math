module

public import B0194.Rank.CyclicDirections
public import B0194.Rank.CyclicIndependence
public import B0194.Rank.MatrixModels

@[expose] public noncomputable section

namespace B0194

universe u v w

variable {G : Type u} {E : Type v} {U : Type w} [Group G] [DivisionRing E] [Ring U]
  (φ : MonoidAlgebra E G →+* U) (p : SylvesterRank U)

theorem exists_hughesFree_of_cyclicInvariant (hi : Function.Injective φ)
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (hc : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant (p.comap φ) χ) :
    ∃ (D : Type w) (_ : DivisionRing D) (ψ : MonoidAlgebra E G →+* D),
      IsHughesFree E G D ψ ∧
        ∀ m n (A : Mat (MonoidAlgebra E G) m n), p.rank (A.map φ) = rowRank (A.map ψ) := by
  let T := divisionClosure φ.range
  have hn : Nontrivial U := ⟨0, 1, fun h =>
    zero_ne_one (p.scalarRank_zero.symm.trans ((congrArg p.scalarRank h).trans
      p.scalarRank_one))⟩
  have ht (x : T) (hx : x ≠ 0) : IsUnit x := by
    have hh := isUnit_of_cyclicInvariant (φ := φ) p hz hu (fun _ _ _ => rfl) hc
      x.property (fun he => hx (Subtype.ext he))
    obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.mp hh
    exact isUnit_iff_exists.mpr ⟨⟨y, inv_mem_divisionClosure _ x.property hxy hyx⟩,
      Subtype.ext hxy, Subtype.ext hyx⟩
  let : DivisionRing T := DivisionRing.ofIsUnitOrEqZero fun x =>
    or_iff_not_imp_right.mpr (ht x)
  let ψ := φ.codRestrict T (fun x => le_divisionClosure _ ⟨x, rfl⟩)
  have he (m n) (A : Mat (MonoidAlgebra E G) m n) :
      p.rank (A.map φ) = rowRank (A.map ψ) :=
    (p.comap T.subtype).rank_eq_rowRank (A.map ψ)
  have hi' : Function.Injective ψ := fun _ _ h => hi (congrArg Subtype.val h)
  let S := Subfield.closure (Set.range ψ)
  have hg : S = ⊤ := by
    have hs : T ≤ S.toSubring.map T.subtype := by
      refine sInf_le ⟨?_, ?_⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨ψ x, Subfield.subset_closure ⟨x, rfl⟩, rfl⟩
      · rintro _ y ⟨x, hx, rfl⟩ hxy hyx
        have hne : x ≠ 0 := by
          intro h
          simp [h] at hxy
        refine ⟨x⁻¹, S.inv_mem hx, ?_⟩
        rw [← mul_one (T.subtype x⁻¹), ← hxy, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ hne, map_one, one_mul]
    apply top_unique
    intro x _
    obtain ⟨y, hy, he'⟩ := hs x.property
    exact (show y = x from Subtype.ext he') ▸ (show y ∈ S from hy)
  refine ⟨T, inferInstance, ψ, ?_, he⟩
  exact (isHughesFree_iff_cyclicInvariant ψ hi' hg).mpr
    ⟨p.comap φ, he, fun K _ χ _ => cyclicInvariant_all φ p hz hu hc K χ⟩

theorem IsHughesFree.unique_equiv {D F : Type*} [DivisionRing D] [DivisionRing F]
    {ψ : MonoidAlgebra E G →+* D} {ρ : MonoidAlgebra E G →+* F}
    (hψ : IsHughesFree E G D ψ) (hρ : IsHughesFree E G F ρ) (hl : LocallyIndicable G) :
    ∃! f : D ≃+* F, f.toRingHom.comp ψ = ρ := by
  apply (rowRank_eq_iff_unique_equiv ψ ρ hψ.2.1 hρ.2.1).mp
  intro m n A
  have he := rank_eq_of_common_cyclicInvariant (divisionRank D) (divisionRank F) ψ ρ
    (divisionRank_faithful D) (divisionRank_isUnit D)
    (divisionRank_faithful F) (divisionRank_isUnit F)
    (fun H hn hg => by
      obtain ⟨χ, hp⟩ := hl H hn hg
      exact ⟨χ, hp, hψ.cyclicInvariant ψ χ hg hp, hρ.cyclicInvariant ρ χ hg hp⟩) A
  rw [SylvesterRank.rank_eq_rowRank, SylvesterRank.rank_eq_rowRank] at he
  exact_mod_cast he

end B0194
