module

public import B0194.Rank.RelativeDivisionRank
public import B0194.Rank.IndicableQuotientTwist
public import B0194.Rank.RankTransfer

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra SylvesterRank

universe u v

theorem SylvesterRank.exists_divisionRank_of_integral {R : Type u} [Ring R]
    (r : SylvesterRank R) (hi : ∀ m n (A : Mat R m n), ∃ z : ℤ, r.rank A = z) :
    ∃ (D : Type (u + 1)) (_ : DivisionRing D) (φ : R →+* D),
      ∀ m n (A : Mat R m n), (divisionRank D).rank (A.map φ) = r.rank A := by
  obtain ⟨U, _, φ, p, hr, hz, hu⟩ := r.exists_realization
  have : Nontrivial U := ⟨0, 1, fun h =>
    zero_ne_one (p.scalarRank_zero.symm.trans ((congrArg p.scalarRank h).trans
      p.scalarRank_one))⟩
  let T := divisionClosure φ.range
  have ht : ∀ x : T, x ≠ 0 → IsUnit x := by
    refine (p.integral_iff_isUnit φ.range
      (fun x hx => congrArg (fun M => M 0 0) (hz 1 1 (Matrix.of fun _ _ => x) hx))
      (fun x hx => isUnit_of_scalar_matrix _ (hu 1 _ (by rwa [Nat.cast_one])))).mp ?_
    intro m n A ha
    choose B hb using fun i j => show ∃ z, φ z = A i j from ha i j
    rw [show A = (Matrix.of B).map φ from Matrix.ext fun i j => (hb i j).symm, hr]
    exact hi _ _ _
  let : DivisionRing T := DivisionRing.ofIsUnitOrEqZero fun x =>
    or_iff_not_imp_right.mpr (ht x)
  let ψ := φ.codRestrict T (fun x => le_divisionClosure _ ⟨x, rfl⟩)
  refine ⟨T, inferInstance, ψ, fun m n A => ?_⟩
  rw [SylvesterRank.rank_eq_rowRank, ← hr]
  exact ((p.comap T.subtype).rank_eq_rowRank (A.map ψ)).symm

variable {G : Type u} [Group G] {Q : Type*} [Group Q] {E : Type v} [DivisionRing E]

theorem LocallyIndicable.rank_eq_of_kernel (hl : LocallyIndicable Q) (f : G →* Q)
    (r s : SylvesterRank (MonoidAlgebra E G))
    (hi : ∀ m n (A : Mat (MonoidAlgebra E G) m n), ∃ z : ℤ, r.rank A = z)
    (hc : ∀ H : Subgroup G, ∀ χ : H →* Multiplicative ℤ, CyclicInvariant r χ)
    (hd : ∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A ≤ s.rank A)
    (hk : ∀ m n (A : Mat (MonoidAlgebra E f.ker) m n),
      s.rank (A.map (mapDomain f.ker.subtype)) = r.rank (A.map (mapDomain f.ker.subtype)))
    {m n : ℕ} (A : Mat (MonoidAlgebra E G) m n) : s.rank A = r.rank A := by
  obtain ⟨D, _, φ, he⟩ := r.exists_divisionRank_of_integral hi
  let d := divisionRank D
  have hc' (H : Subgroup G) (χ : H →* Multiplicative ℤ) :
      CyclicInvariant (d.comap φ) χ := by
    intro C _ _ b T a c M i j e g
    simp only [comap_rank, d, he]
    exact hc H χ C b T a c M i j e g
  obtain ⟨U, _, ψ, p, hp, hz, hu⟩ := s.exists_realization
  have hle (i j) (B : Mat (MonoidAlgebra E G) i j) :
      (divisionRank D).rank (B.map φ) ≤ p.rank (B.map ψ) := by
    rw [he, hp]
    exact hd i j B
  have hk' (i j) (B : Mat (MonoidAlgebra E f.ker) i j) :
      p.rank ((B.map (mapDomain f.ker.subtype)).map ψ) =
        (divisionRank D).rank ((B.map (mapDomain f.ker.subtype)).map φ) := by
    rw [he, hp, hk]
  let q := d.prodAverage p
  let g := φ.prod ψ
  have hz' := d.prodAverage_faithful p (divisionRank_faithful D) (fun n => hz n n)
  have hu' := d.prodAverage_isUnit p (divisionRank_isUnit D) hu
  have hr : ∀ x : divisionClosure g.range, x ≠ 0 → IsUnit x := by
    intro x hx
    have hn : x.val ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨a, ha⟩ := exists_rationalSum_of_mem_divisionClosure g x.property hn
    have hv := relativeDivisionRankComparison E D hl _ G f φ hc' U ψ p
      (fun i => hz i i) hu hle hk' a x.val rfl ha hn
    obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.mp hv
    exact isUnit_iff_exists.mpr ⟨⟨y, inv_mem_divisionClosure _ x.property hxy hyx⟩,
      Subtype.ext hxy, Subtype.ext hyx⟩
  have hm := (q.integral_iff_isUnit g.range
    (fun x hx => congrArg (fun M => M 0 0) (hz' 1 (Matrix.of fun _ _ => x) hx))
    (fun x hx => isUnit_of_scalar_matrix _ (hu' 1 _ (by rwa [Nat.cast_one])))).mpr hr
  have ha (i j) (B : Mat (MonoidAlgebra E G) i j) :
      ∃ z : ℤ, (r.rank B + s.rank B) / 2 = z := by
    rw [← he, ← hp]
    exact hm i j (B.map g) fun a b => ⟨B a b, rfl⟩
  exact (r.eq_of_integral_average s ha A).1.symm

theorem LocallyIndicable.relativelyMaximal (hl : LocallyIndicable Q) (f : G →* Q)
    (hi : IntegralRanks f.ker) (k : Subfield ℂ) : RelativelyMaximal k G f.ker := by
  intro s hd hk m n A
  have hg := hl.integralRanks_of_kernel f hi
  exact hl.rank_eq_of_kernel f (tauSylvester k G) s
    (fun _ _ B => hg _ _ (B.map (toComplex k))) (cyclicInvariant_tau k) hd hk A

theorem LocallyIndicable.rankTransfer (hl : LocallyIndicable Q) (f : G →* Q)
    (hi : IntegralRanks f.ker) : RankTransfer f.ker := by
  refine ⟨?_, fun π ht => hl.twists_of_kernel π f hi ht⟩
  intro s hd hk m n A
  refine hl.rank_eq_of_kernel f (vnRankSylvester G) s (hl.integralRanks_of_kernel f hi)
    cyclicInvariant_vnRank hd ?_ A
  intro i j B
  change _ = vnRank (B.map (mapDomain f.ker.subtype))
  rw [hk i j B, vnRank_map_injective _ f.ker.subtype_injective]

theorem indicable_quotient_rank (K : Subgroup G) [K.Normal]
    (hl : LocallyIndicable (G ⧸ K)) (hi : IntegralRanks K) :
    IntegralRanks G ∧ RankTransfer K ∧ ∀ k : Subfield ℂ, RelativelyMaximal k G K := by
  let f := QuotientGroup.mk' K
  have he : f.ker = K := QuotientGroup.ker_mk' K
  have hk : IntegralRanks f.ker := by rwa [he]
  refine ⟨hl.integralRanks_of_kernel f hk, ?_, ?_⟩
  · rw [← he]
    exact hl.rankTransfer f hk
  intro k
  rw [← he]
  exact hl.relativelyMaximal f hk k

end B0194
