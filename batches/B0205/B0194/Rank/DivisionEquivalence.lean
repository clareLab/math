module

public import B0194.Rank.DivisionExtension

@[expose] public noncomputable section

namespace B0194

variable {R D E : Type*} [Ring R] [DivisionRing D] [DivisionRing E]
  (φ : R →+* D) (ψ : R →+* E)

theorem rowRank_eq_iff_unique_equiv (hc : Subfield.closure (Set.range φ) = ⊤)
    (hc' : Subfield.closure (Set.range ψ) = ⊤) :
    (∀ m n (A : Mat R m n), rowRank (A.map φ) = rowRank (A.map ψ)) ↔
      ∃! f : D ≃+* E, f.toRingHom.comp φ = ψ := by
  constructor
  · intro he
    let r := divisionRank E
    have hu (x : E) (hx : r.scalarRank x = 1) : IsUnit x := by
      refine isUnit_iff_ne_zero.mpr ?_
      rintro rfl
      rw [SylvesterRank.scalarRank_zero] at hx
      exact zero_ne_one hx
    obtain ⟨f, hf, hf'⟩ := divisionRank_extension φ ψ hc r
      (fun x => (r.scalarRank_eq_zero_iff x).mp) hu
      (fun m n A => by rw [r.rank_eq_rowRank, he])
    have hs : Subfield.closure (Set.range ψ) ≤ f.fieldRange := by
      refine Subfield.closure_le.mpr ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨φ a, DFunLike.congr_fun hf a⟩
    rw [hc', top_le_iff, RingHom.fieldRange_eq_top_iff] at hs
    refine ⟨RingEquiv.ofBijective f ⟨f.injective, hs⟩, hf, fun g hg => ?_⟩
    exact RingEquiv.ext fun a => DFunLike.congr_fun (hf' g.toRingHom hg) a
  · rintro ⟨f, hf, _⟩ m n A
    rw [← hf]
    exact (rowRank_map_division f.toRingHom (A.map φ)).symm

end B0194
