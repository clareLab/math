module

public import B0194.Rank.CyclicDescent
public import B0194.Rank.CyclicRegular

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

universe u v

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  {φ : MonoidAlgebra E G →+* U} (p : SylvesterRank U)

theorem integral_of_cyclicInvariant
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    {r : SylvesterRank (MonoidAlgebra E G)}
    (hr : ∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = p.rank (A.map φ))
    (hc : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant r χ)
    (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n) : ∃ z : ℤ, r.rank A = z := by
  rw [hr]
  have hs (x : U) (h : p.scalarRank x = 0) : x = 0 :=
    congrArg (fun M => M 0 0) (hz 1 (Matrix.of fun _ _ => x) h)
  have ht (x : U) (h : p.scalarRank x = 1) : IsUnit x :=
    isUnit_of_scalar_matrix _ (hu 1 _ (by rwa [Nat.cast_one]))
  refine (p.integral_iff_isUnit φ.range hs ht).mpr ?_ m n _ fun i j => ⟨A i j, rfl⟩
  intro x hx
  obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.mp (isUnit_of_cyclicInvariant p hz hu hr hc
    x.property (fun he => hx (Subtype.ext he)))
  exact isUnit_iff_exists.mpr ⟨⟨y, inv_mem_divisionClosure _ x.property hxy hyx⟩,
    Subtype.ext hxy, Subtype.ext hyx⟩

theorem FiniteQuotientFamily.integral_regular_limit {G I : Type u} [Group G]
    (P : FiniteQuotientFamily G I) (ω : Ultrafilter I) (h : P.Growing ω)
    (E : Type v) [DivisionRing E] (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n) :
    ∃ z : ℤ, Tendsto (fun i => regularRank (A.map (mapDomain (P.π i)))) ω (𝓝 (z : ℝ)) := by
  obtain ⟨r, hr, hc⟩ := P.exists_invariant_regular_limit ω h E
  let p := RankUltraproduct.rank ω E P.Q
  have he (m n) (B : Mat (MonoidAlgebra E G) m n) :
      r.rank B = p.rank (B.map (P.regularEmbedding ω E)) :=
    tendsto_nhds_unique (hr m n B) (P.tendsto_regularEmbedding ω E m n B)
  obtain ⟨z, hz⟩ := integral_of_cyclicInvariant p
    (fun _ B => (RankUltraproduct.faithful ω E P.Q B).mp)
    (fun _ B => (RankUltraproduct.isUnit_iff ω E P.Q B).mpr) he hc m n A
  exact ⟨z, hz ▸ hr m n A⟩

end B0194
