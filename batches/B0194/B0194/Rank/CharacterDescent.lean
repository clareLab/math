module

public import B0194.Rank.RationalComparison
public import B0194.Rank.CyclicDirections
public import B0194.Rank.MatrixModels

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra SylvesterRank

variable {G E U D : Type*} [Group G] [DivisionRing E] [Ring U] [DivisionRing D]
  {φ : MonoidAlgebra E G →+* U} {S : Set G} {a : Weight} {x : U}

theorem RationalExpression.isUnit_of_character (p : SylvesterRank U)
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (χ : G →* Multiplicative ℤ)
    (hc : CyclicInvariant (p.comap φ) (χ.comp (⊤ : Subgroup G).subtype))
    (h : RationalExpression φ true 1 S a x)
    (hi : ∀ b y, Weight.degree b < Weight.degree a → RationalSum φ b y → y ≠ 0 → IsUnit y)
    (hs : ∃ t ∈ S, χ t ≠ 1) (hn : x ≠ 0) : IsUnit x := by
  let f (t : G) := (χ t).toAdd
  have hr (m n) (A : Mat (MonoidAlgebra E G) m n) :
      (p.comap φ).rank A = p.rank (A.map φ) := rfl
  obtain ⟨X, lx, hx⟩ := h.expansion p hz hu hr hc f (fun _ => rfl) hi
    (fun _ _ => trivial) (Subgroup.one_mem _) le_rfl
  by_contra hnu
  obtain ⟨d, hd, hu', _⟩ := lx.exists_nonunit_coefficient p hz hu hr hc hn hnu
  rcases hx d with hl | ⟨hd', _, he⟩
  · have hh : LowerSum φ a (X d) := hl
    obtain ⟨b, hb, hz' | hh⟩ := hh
    · exact hd hz'.1
    exact hu' (hi b _ (Weight.degree_lt hb) hh hd)
  obtain ⟨t, ht, ht'⟩ := hs
  exact ht' (Multiplicative.toAdd.injective
    (he (hd'.symm.trans (by simp [f])) t ht))

theorem exists_character_ne_one (hl : LocallyIndicable G)
    (hs : S.Finite) (hn : Subgroup.closure S ≠ ⊥) :
    let H := Subgroup.closure S
    ∃ χ : H →* Multiplicative ℤ, ∃ t ∈ H.subtype ⁻¹' S, χ t ≠ 1 := by
  let H := Subgroup.closure S
  obtain ⟨χ, hp⟩ := hl H hn ((Subgroup.fg_iff _).mpr ⟨S, rfl, hs⟩)
  refine ⟨χ, ?_⟩
  by_contra! h
  have he : H ≤ χ.ker.map H.subtype := by
    unfold H
    rw [Subgroup.closure_le]
    intro t ht
    let u : H := ⟨t, Subgroup.subset_closure ht⟩
    exact ⟨u, h u ht, rfl⟩
  obtain ⟨t, ht⟩ := hp (Multiplicative.ofAdd 1)
  obtain ⟨u, hu, he'⟩ := he t.property
  have hh : χ t = 1 := (show u = t from Subtype.ext he') ▸ (show χ u = 1 from hu)
  rw [ht] at hh
  exact one_ne_zero (show (1 : ℤ) = 0 from congrArg Multiplicative.toAdd hh)

theorem cyclicInvariant_restriction (ψ : MonoidAlgebra E G →+* D)
    (hc : ∀ K : Subgroup G, ∀ χ : K →* Multiplicative ℤ,
      CyclicInvariant ((divisionRank D).comap ψ) χ)
    (H : Subgroup G) (K : Subgroup H) (χ : K →* Multiplicative ℤ) :
    CyclicInvariant ((divisionRank D).comap (ψ.comp (mapDomainRingHom E H.subtype))) χ := by
  let e := subgroupEquivMap K
  have he : (χ.comp e.symm.toMonoidHom).comp e.toMonoidHom = χ := by ext; simp
  rw [← he]
  exact (hc _ _).restrict ψ (divisionRank D)

theorem RationalExpression.isUnit_of_fst_ne_zero {ψ : MonoidAlgebra E G →+* D}
    (p : SylvesterRank U) (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (hle : ∀ m n (A : Mat (MonoidAlgebra E G) m n),
      (divisionRank D).rank (A.map ψ) ≤ p.rank (A.map φ))
    {z : D × U} (h : RationalExpression (ψ.prod φ) true 1 S a z) (hn : z.1 ≠ 0) :
    IsUnit z := by
  have hi := isUnit_iff_ne_zero.mpr hn
  have he : (divisionRank D).scalarRank z.1 ≤ p.scalarRank z.2 :=
    scalarRank_le_of_mem_graph _ _ hle h.mem_divisionClosure
  obtain ⟨y, hy, hy'⟩ := isUnit_iff_exists.mp (isUnit_of_scalarRank_le hu he hi)
  exact isUnit_iff_exists.mpr ⟨(z.1⁻¹, y),
    Prod.ext (mul_inv_cancel₀ hn) hy, Prod.ext (inv_mul_cancel₀ hn) hy'⟩

end B0194
