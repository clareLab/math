module

public import B0192.Hughes.EdgeTwist
public import B0192.Sylvester.LaurentFactorization
public import B0192.Sylvester.NormalizedFactorization

public section

namespace B0192

open SkewLaurentSeries MulAction Matrix
open LinearMap (range)

variable {G : Type*} [Group G]

theorem fg_iSup_of_finite {ι : Type*} [Finite ι] {L : ι → Subgroup G}
    (h : ∀ i, (L i).FG) : (⨆ i, L i).FG := by
  choose S he hf using fun i => (Subgroup.fg_iff _).mp (h i)
  refine (Subgroup.fg_iff _).mpr ⟨⋃ i, S i, le_antisymm ?_ ?_, Set.finite_iUnion hf⟩
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact (show Subgroup.closure (S i) ≤ ⨆ j, L j by rw [he]; exact le_iSup L i)
      (Subgroup.subset_closure hi)
  · refine iSup_le fun i => ?_
    rw [← he i]
    exact Subgroup.closure_mono (Set.subset_iUnion S i)

variable (V : Type*) {U D : Type*} [Group U] [DivisionRing D] [MulAction G V]
  {deg : U →* G} {φ : U →* Dˣ} {E : Subgroup G} {ε : U}
  {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype μ]

theorem exists_edgeMatrix_twist (hε : deg ε = 1) (hφε : (φ ε : D) = -1)
    (hd : Function.Surjective deg) (s : ι → U)
    (hi : ∀ (i : ι) (P : Subgroup G), (∀ p ∈ P, (deg (s i))⁻¹ * p * deg (s i) ∈ E) →
      ∀ β : P →* Multiplicative ℤ, Function.Surjective β → IsPowerIndependent deg φ β)
    (W : Matrix ι κ (unitClosure deg φ E)) (Z : Matrix κ μ D)
    (r : κ → ι) (hw : W.submatrix r id = 1)
    (hz : IndependentRowsOver (unitClosure deg φ E).subtype Z) :
    ∃ L : Subgroup G, L.FG ∧ ∀ J : Subgroup G, L ≤ J → ∀ ψ : J →* Multiplicative ℤ,
      ∃ B : Matrix ι κ (CentralLaurentSeries D), B.submatrix r id = 1 ∧
        (∀ i j, IsEdgeTwist V deg φ E ψ (s i) (s (r j)) (W i j) (B i j)) ∧
        (range (mulVecRight ((W.map (unitClosure deg φ E).subtype * Z).map (C 1))) ≤
          range (mulVecRight B) → L ≤ kernelSubgroup ψ) := by
  choose L hf hl using fun x : ι × κ => exists_edgeTwist V ε hε hφε hd (hi x.1)
    (W x.1 x.2) (W x.1 x.2).2 (s (r x.2))
  refine ⟨⨆ x, L x, fg_iSup_of_finite hf, fun J hJ ψ => ?_⟩
  choose b hb hb' using fun i j => hl (i, j) J ((le_iSup L (i, j)).trans hJ) ψ
  let B := Matrix.of b
  have hp : B.submatrix r id = 1 := by
    ext i j : 1
    have he : W (r i) j = (1 : Matrix κ κ (unitClosure deg φ E)) i j :=
      congrArg (fun A => A i j) hw
    rw [Matrix.one_apply] at he ⊢
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl] at he ⊢
      exact (hb (r i) i).2.2.1 rfl (by rw [he]; rfl)
    · rw [ite_eq_right h] at he ⊢
      exact (hb (r i) j).2.1 (by rw [he]; rfl)
  refine ⟨B, hp, hb, fun h => ?_⟩
  have he := hz.eq_of_pivot W B (fun i j n =>
    ⟨⟨_, (hb i j).1 n⟩, rfl⟩) r hw hp h
  refine iSup_le fun x => hb' x.1 x.2 ?_
  exact congrArg (fun A => A x.1 x.2) he

end B0192
