module

public import B0194.Rank.RankRealization
public import B0194.Rank.UnitaryQuotient

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra

universe u v

variable {G : Type u} [Group G] {E : Type v} [DivisionRing E]

theorem SylvesterRank.hughesFree_of_cyclicInvariant (r : SylvesterRank (MonoidAlgebra E G))
    (hc : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant r χ) :
    ∃ (D : Type (max u v + 1)) (_ : DivisionRing D) (ψ : MonoidAlgebra E G →+* D),
      IsHughesFree E G D ψ ∧
        ∀ m n (A : Mat (MonoidAlgebra E G) m n), r.rank A = rowRank (A.map ψ) := by
  obtain ⟨U, _, φ, p, hr, hz, hu⟩ := r.exists_realization
  have hd : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant (p.comap φ) χ := by
    intro H hn hg
    obtain ⟨χ, hp, hh⟩ := hc H hn hg
    refine ⟨χ, hp, ?_⟩
    intro C _ _ b T a c M i j e f
    rw [comap_rank, comap_rank, hr, hr]
    exact hh C b T a c M i j e f
  obtain ⟨D, _, ψ, hf, he⟩ := exists_hughesFree_of_cyclicInvariant φ p
    (injective_of_cyclicInvariant φ p (fun n => hz n n) hu hd) (fun n => hz n n) hu hd
  exact ⟨D, inferInstance, ψ, hf, fun m n A => (hr m n A).symm.trans (he m n A)⟩

theorem LocallyIndicable.exists_hughesFree (hl : LocallyIndicable G) :
    ∃ (D : Type (u + 1)) (_ : DivisionRing D) (ψ : MonoidAlgebra ℂ G →+* D),
      IsHughesFree ℂ G D ψ ∧
        ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), vnRank A = rowRank (A.map ψ) := by
  refine (vnRankSylvester G).hughesFree_of_cyclicInvariant ?_
  intro H hn hg
  obtain ⟨χ, hp⟩ := hl H hn hg
  exact ⟨χ, hp, cyclicInvariant_vnRank H χ⟩

theorem LocallyIndicable.exists_hughesFree_subfield (hl : LocallyIndicable G)
    (k : Subfield ℂ) :
    ∃ (D : Type (u + 1)) (_ : DivisionRing D) (ψ : MonoidAlgebra k G →+* D),
      IsHughesFree k G D ψ ∧
        ∀ m n (A : Mat (MonoidAlgebra k G) m n), tau k A = rowRank (A.map ψ) := by
  refine (tauSylvester k G).hughesFree_of_cyclicInvariant ?_
  intro H hn hg
  obtain ⟨χ, hp⟩ := hl H hn hg
  exact ⟨χ, hp, cyclicInvariant_tau k H χ⟩

theorem LocallyIndicable.integralRanks (hl : LocallyIndicable G) : IntegralRanks G := by
  obtain ⟨D, _, ψ, _, he⟩ := hl.exists_hughesFree
  exact fun m n A => ⟨rowRank (A.map ψ), by rw [he, Int.cast_natCast]⟩

theorem LocallyIndicable.twists (hl : LocallyIndicable G) {d : ℕ}
    (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) : Twists π := by
  obtain ⟨D, _, ψ, hf, he⟩ := hl.exists_hughesFree
  exact hf.twists hl he π

theorem dominatesModelLimits_of_augmentation {k : Subfield ℂ}
    (ha : ∀ m n (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ tau k A) :
    DominatesModelLimits k G (tauFun k G) := by
  obtain ⟨U, _, φ, p, hr, hz, hu⟩ := (tauSylvester k G).exists_realization
  refine dominatesModelLimits_of_cyclicInvariant φ p (fun n => hz n n) hu
    (r := tauSylvester k G) (fun m n A => (hr m n A).symm) ?_ ha
  intro H hn hg
  obtain ⟨χ, hp⟩ := locallyIndicable_of_augRank_le k ha H hn hg
  exact ⟨χ, hp, cyclicInvariant_tau k H χ⟩

theorem LocallyIndicable.complex_dominatesModelLimits (hl : LocallyIndicable G)
    (ha : ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), (augRank A : ℝ) ≤ vnRank A) :
    DominatesModelLimits ℂ G (fun _ _ A => vnRank A) := by
  obtain ⟨U, _, φ, p, hr, hz, hu⟩ := (vnRankSylvester G).exists_realization
  refine dominatesModelLimits_of_cyclicInvariant φ p (fun n => hz n n) hu
    (r := vnRankSylvester G) (fun m n A => (hr m n A).symm) ?_ ha
  intro H hn hg
  obtain ⟨χ, hp⟩ := hl H hn hg
  exact ⟨χ, hp, cyclicInvariant_vnRank H χ⟩

end B0194
