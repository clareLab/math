module

public import B0194.Rank.AugmentationModels
public import B0194.Rank.IntegralCenter

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

universe u v

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {φ : MonoidAlgebra ℂ G →+* D} (hf : IsHughesFree ℂ G D φ)
  (hl : LocallyIndicable G)
  (he : ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), vnRank A = rowRank (A.map φ))

include hf hl he in
theorem IsHughesFree.twists {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) :
    Twists π := by
  by_cases hd : d = 0
  · subst d
    exact twists_of_trivial π (fun _ => Subsingleton.elim _ _)
  let ω : Ultrafilter Unit := pure ()
  let σ := fun g => (π g).val
  have hs : IsMatrixModel ω (fun _ => d) (fun _ => σ) := by
    refine ⟨fun _ => Nat.pos_of_ne_zero hd, fun _ => ?_, fun g h => ?_⟩
    · simp [σ]
    simp [σ]
  intro m n A
  have ht := hf.tendsto_twistedModel φ hl ω _ _ hs m n A
  have hh : (rowRank (twistedModel φ σ A) : ℝ) / d = rowRank (A.map φ) :=
    tendsto_nhds_unique tendsto_const_nhds ht
  have hh' := (div_eq_iff (show (d : ℝ) ≠ 0 by exact_mod_cast hd)).mp hh
  rw [← modelExpansion_map, mul_comm] at hh'
  let X := twist π A
  let e := (Fintype.equivFin (Fin m × Fin d)).symm
  let f := (Fintype.equivFin (Fin n × Fin d)).symm
  rw [← vnRank_submatrix_equiv X e f, he, he]
  change (rowRank ((X.map φ).submatrix e f) : ℝ) = _
  rw [rowRank_submatrix_equiv]
  exact hh'

variable {I : Type u} {l : Filter I} [l.NeBot] (P : FiniteQuotientFamily G I)
  (h : P.Growing l)

include h in
theorem FiniteQuotientFamily.exists_hughesFree_of_vnRank_limit
    (ht : ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n),
      Tendsto (fun i => regularRank (A.map (mapDomain (P.π i)))) l (𝓝 (vnRank A))) :
    ∃ (L : Type u) (_ : DivisionRing L) (ψ : MonoidAlgebra ℂ G →+* L),
      IsHughesFree ℂ G L ψ ∧
        ∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), vnRank A = rowRank (A.map ψ) := by
  let ω := Ultrafilter.of l
  let p := RankUltraproduct.rank ω ℂ P.Q
  let ρ := P.regularEmbedding ω ℂ
  have hr (m n) (A : Mat (MonoidAlgebra ℂ G) m n) : vnRank A = p.rank (A.map ρ) :=
    tendsto_nhds_unique ((ht m n A).mono_left (Ultrafilter.of_le l))
      (P.tendsto_regularEmbedding ω ℂ m n A)
  have hc : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant (p.comap ρ) χ := by
    intro H hn hg
    obtain ⟨χ, hp⟩ := P.locallyIndicable h H hn hg
    refine ⟨χ, hp, ?_⟩
    intro C _ _ b T a c M i j e f
    rw [SylvesterRank.comap_rank, SylvesterRank.comap_rank, ← hr, ← hr]
    exact cyclicInvariant_vnRank H χ C b T a c M i j e f
  obtain ⟨L, _, ψ, hf, he⟩ := exists_hughesFree_of_cyclicInvariant ρ p
    (P.regularEmbedding_injective ω ℂ (fun H hn hg =>
      (h H hn hg).mono_left (Ultrafilter.of_le l)))
    (fun _ A => (RankUltraproduct.faithful ω ℂ P.Q A).mp)
    (fun _ A => (RankUltraproduct.isUnit_iff ω ℂ P.Q A).mpr) hc
  exact ⟨L, inferInstance, ψ, hf, fun m n A => (hr m n A).trans (he m n A)⟩

include h in
theorem FiniteQuotientFamily.integral_twists
    (hh : IsMaximalRank (tauFun ⊤ G) ∨
      ∀ m n (A : Mat (MonoidAlgebra (⊤ : Subfield ℂ) G) m n), (augRank A : ℝ) ≤ tau ⊤ A) :
    IntegralRanks G ∧ (∀ k : Subfield ℂ, CenterValuedAtiyah k G) ∧
      ∀ (d : ℕ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ), Twists π ∧ BettiTwists π := by
  have ht (m n) (A : Mat (MonoidAlgebra ℂ G) m n) :
      Tendsto (fun i => regularRank (A.map (mapDomain (P.π i)))) l (𝓝 (vnRank A)) := by
    rcases hh with hm | ha
    · exact P.regularRank_tendsto h hm A
    obtain ⟨B, rfl⟩ := SylvesterRank.lift_matrix _ (toComplexHom_surjective G) A
    exact P.regularRank_tendsto_of_augmentation ha h B
  obtain ⟨L, _, ψ, hf, he⟩ := P.exists_hughesFree_of_vnRank_limit h ht
  have hi : IntegralRanks G := fun m n A => ⟨rowRank (A.map ψ), by
    rw [Int.cast_natCast, he]⟩
  refine ⟨hi, hi.centerValuedAtiyah, fun d π => ?_⟩
  have hw := hf.twists (P.locallyIndicable h) he π
  exact ⟨hw, bettiTwists_of_twists π hw⟩

end B0194
