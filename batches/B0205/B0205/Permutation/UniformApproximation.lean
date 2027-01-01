module

public import B0205.Permutation.PermutationApproximation
public import B0194.Rank.CyclicComparison

@[expose] public noncomputable section

namespace B0205

open B0194 Filter Topology MonoidAlgebra
open scoped Classical

universe u v

structure HughesFreeDatum (G : Type u) [Group G] (m n : ℕ) where
  E : Type u
  D : Type v
  [divisionRingE : DivisionRing E]
  [divisionRingD : DivisionRing D]
  φ : MonoidAlgebra E G →+* D
  A : Mat (MonoidAlgebra E G) m n

attribute [instance] HughesFreeDatum.divisionRingE HughesFreeDatum.divisionRingD
theorem rowRank_representationMatrix_scalar {R D : Type*} [Ring R] [DivisionRing D]
    (φ : R →+* D) {m n : ℕ} (M : Mat R m n) :
    rowRank (representationMatrix ((Matrix.scalar Unit).comp φ) M) = rowRank (M.map φ) := by
  have he : representationMatrix ((Matrix.scalar Unit).comp φ) M =
      (M.map φ).submatrix (Equiv.prodPUnit _) (Equiv.prodPUnit _) := by
    refine Matrix.ext fun p q => ?_
    simp [representationMatrix, Matrix.scalar_apply]
  rw [he, rowRank_submatrix_equiv]

theorem uniform_permutation_approximation :
    Statements.UniformPermutationApproximation.{u, v} := by
  intro G I _ l X _ _ _ hX T m n ε hε
  by_contra hne
  rw [Filter.not_eventually] at hne
  have := Filter.frequently_iff_neBot.mp hne
  set J := {i | ¬∀ (E : Type u) (D : Type v) [DivisionRing E] [DivisionRing D]
    (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
      ∀ A : Mat (MonoidAlgebra E G) m n, (∀ j k, (A j k).coeff.support ⊆ T) →
        |permRank (X i) A - rowRank (A.map φ)| ≤ ε} with hJdef
  let ω := Ultrafilter.of (l ⊓ 𝓟 J)
  have hωle : (ω : Filter I) ≤ l ⊓ 𝓟 J := Ultrafilter.of_le _
  have hωl : (ω : Filter I) ≤ l := hωle.trans inf_le_left
  have hJ : J ∈ (ω : Filter I) := le_principal_iff.mp (hωle.trans inf_le_right)
  let Good : I → HughesFreeDatum.{u, v} G m n → Prop := fun i w =>
    IsHughesFree w.E G w.D w.φ ∧ (∀ j k, (w.A j k).coeff.support ⊆ T) ∧
      ε < |permRank (X i) w.A - rowRank (w.A.map w.φ)|
  have hex (i : I) (hi : i ∈ J) : ∃ w, Good i w := by
    simp only [hJdef, Set.mem_ofPred_eq] at hi
    push Not at hi
    obtain ⟨E, D, iE, iD, φ, hφ, A, hA, hlt⟩ := hi
    exact ⟨{ E := E, D := D, φ := φ, A := A }, hφ, hA, hlt⟩
  obtain ⟨j₀, hj₀⟩ := (ω : Filter I).nonempty_of_mem hJ
  let κ : I → I := fun i => if i ∈ J then i else j₀
  have hκ (i : I) : κ i ∈ J := by
    by_cases h : i ∈ J
    · simp only [κ, ite_eq_left h]
      exact h
    · simp only [κ, ite_eq_right h]
      exact hj₀
  let W : I → HughesFreeDatum.{u, v} G m n := fun i => (hex (κ i) (hκ i)).choose
  have hWs (i : I) : Good (κ i) (W i) := (hex (κ i) (hκ i)).choose_spec
  have hW (i : I) : IsHughesFree (W i).E G (W i).D (W i).φ ∧
      (∀ j k, ((W i).A j k).coeff.support ⊆ T) := ⟨(hWs i).1, (hWs i).2.1⟩
  have hgap : ∀ᶠ i in (ω : Filter I),
      ε < |permRank (X i) (W i).A - rowRank ((W i).A.map (W i).φ)| := by
    filter_upwards [hJ] with i hi
    have h := (hWs i).2.2
    have hκi : κ i = i := ite_eq_left hi
    rw [hκi] at h
    exact h
  let Ec : I → Type u := fun i => (W i).E
  let Dc : I → Type v := fun i => (W i).D
  let Eω := DivisionUltraproduct ω Ec
  let Aω : Mat (MonoidAlgebra Eω G) m n := ultraMatrix ω (fun i => (W i).A) T
  have hl : LocallyIndicable G := locallyIndicable_of_growth (hX.mono hωl)
  obtain ⟨D₁, _, ψ₁, hψ₁, he₁⟩ := exists_hughesFree_permutation ω (Ec := Ec) (hX.mono hωl)
    (RingHom.id Eω)
  have ht₁ : Tendsto (fun i => permRank (X i) (W i).A) ω (𝓝 (rowRank (Aω.map ψ₁) : ℝ)) := by
    rw [← he₁, map_ultraMatrix ω (permFamily (X := X) (Ec := Ec)) (fun i => (W i).A) T
      fun i => (hW i).2]
    exact tendsto_permRank ω fun i => (W i).A
  let ψ₂ : ∀ i, MonoidAlgebra (Ec i) G →+* Matrix Unit Unit (Dc i) := fun i =>
    (Matrix.scalar Unit).comp (W i).φ
  have hc₂ : ∀ H : Subgroup G, H ≠ ⊥ → H.FG → ∃ χ : H →* Multiplicative ℤ,
      Function.Surjective χ ∧ CyclicInvariant ((MatrixUltraproduct.rank ω Dc
        (fun _ => Unit)).comap (embedding ω ψ₂ (RingHom.id Eω))) χ := by
    intro H hn hg
    obtain ⟨χ, hχ⟩ := hl H hn hg
    refine ⟨χ, hχ, ?_⟩
    intro C _ _ b T' m' n' a l' s e f
    rw [SylvesterRank.comap_rank, SylvesterRank.comap_rank, embedding_cyclicExpansion,
      embedding_subgroupSum]
    have h1 := tendsto_liftMatrix ω ψ₂
      (fun i => cyclicExpansion χ b T' (fun g j k => representative ω (RingHom.id Eω)
        (a g j k) i) e f)
    have h2 := tendsto_liftMatrix ω ψ₂
      (fun i => subgroupSum (G := G) T' (fun g j k => representative ω (RingHom.id Eω)
        (a g j k) i))
    refine tendsto_nhds_unique h1 ((h2.const_mul (Fintype.card C : ℝ)).congr fun i => ?_)
    simp only [ψ₂, rowRank_representationMatrix_scalar, Fintype.card_unit, Nat.cast_one,
      div_one]
    have hci := IsHughesFree.cyclicInvariant (W i).φ χ (hW i).1 hg hχ C b T' m' n'
      (fun g j k => representative ω (RingHom.id Eω) (a g j k) i) l' s e f
    rw [SylvesterRank.comap_rank, SylvesterRank.comap_rank, SylvesterRank.rank_eq_rowRank,
      SylvesterRank.rank_eq_rowRank] at hci
    exact hci.symm
  obtain ⟨D₂, _, ψ₂', hψ₂', he₂⟩ := exists_hughesFree_of_embedding ω ψ₂ (RingHom.id Eω) hc₂
  have ht₂ : Tendsto (fun i => (rowRank ((W i).A.map (W i).φ) : ℝ)) ω
      (𝓝 (rowRank (Aω.map ψ₂') : ℝ)) := by
    rw [← he₂, map_ultraMatrix ω ψ₂ (fun i => (W i).A) T fun i => (hW i).2]
    refine (tendsto_liftMatrix ω ψ₂ fun i => (W i).A).congr fun i => ?_
    simp only [ψ₂, rowRank_representationMatrix_scalar, Fintype.card_unit, Nat.cast_one,
      div_one]
  have heq : rowRank (Aω.map ψ₁) = rowRank (Aω.map ψ₂') :=
    (rowRank_eq_iff_unique_equiv ψ₁ ψ₂' hψ₁.2.1 hψ₂'.2.1).mpr (hψ₁.unique_equiv hψ₂' hl) m n Aω
  rw [heq] at ht₁
  have hd : Tendsto (fun i => permRank (X i) (W i).A - rowRank ((W i).A.map (W i).φ)) ω
      (𝓝 0) := by
    simpa using ht₁.sub ht₂
  have hsmall := (Metric.tendsto_nhds.mp hd) ε hε
  obtain ⟨i, h1, h2⟩ := (hsmall.and hgap).exists
  rw [Real.dist_eq, sub_zero] at h1
  linarith

end B0205
