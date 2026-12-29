module

public import B0188.LinearAlgebra.SmithLength
public import B0188.LinearAlgebra.CongruenceLength
public import B0188.LinearAlgebra.ElementaryDivisors

@[expose] public section

open B0176 B0183

namespace B0188

open Matrix Module IsDiscreteValuationRing IsLocalRing

universe u v w

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {ι : Type v} {κ : Type w} [Fintype κ] [Fintype ι]
  {s : R} {A : Matrix ι κ R} {e : Multiset ℕ}

theorem exists_elementaryExponents (hs : Irreducible s) (A : Matrix ι κ R) :
    ∃ e, HasElementaryExponents s A e := by
  classical
  obtain ⟨n, b⟩ := (LinearMap.range A.mulVecLin).smithNormalForm (Pi.basisFun R ι)
  have hn (i : Fin n) : b.a i ≠ 0 := by
    intro hz
    apply b.bN.ne_zero i
    apply Subtype.ext
    rw [b.snf, hz, zero_smul]
    rfl
  choose d hd using fun i => associated_pow_irreducible (hn i) hs
  exact ⟨_, n, b, d, hd, rfl⟩

omit [Fintype ι] in
theorem HasElementaryExponents.card_eq_rank (he : HasElementaryExponents s A e) :
    e.card = (A.map (algebraMap R (FractionRing R))).rank := by
  obtain ⟨n, b, d, _, rfl⟩ := he
  rw [fractionRank_eq_rank, Matrix.rank, finrank_eq_card_basis b.bN]
  simp

theorem HasElementaryExponents.length_eq (hs : Irreducible s)
    (he : HasElementaryExponents s A e) (h : ℕ) :
    reducedImageLength s A h = ↑(truncatedLength e h) := by
  obtain ⟨n, b, d, hd, rfl⟩ := he
  rw [reducedImageLength_smith A s hs b d hd, truncatedLength, Multiset.map_map]
  rfl

theorem HasElementaryExponents.count_eq (hs : Irreducible s)
    (he : HasElementaryExponents s A e) (h : ℕ) :
    exponentCount e h = congruenceRank s A h := by
  cases h with
  | zero => simp [exponentCount, congruenceRank_zero]
  | succ h =>
    have hm : s ∈ maximalIdeal R := hs.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self s
    have hd : ∀ a ∈ maximalIdeal R, s ∣ a := by
      simp only [hs.maximalIdeal_eq, Ideal.mem_span_singleton, imp_self, implies_true]
    have hl := reducedImageLength_succ s hs.ne_zero hm hd A h
    rw [he.length_eq hs, he.length_eq hs, truncatedLength_succ, ← Nat.cast_add,
      Nat.cast_inj] at hl
    exact Nat.add_left_cancel hl

theorem HasElementaryExponents.unique (hs : Irreducible s)
    (he : HasElementaryExponents s A e) {f : Multiset ℕ} (hf : HasElementaryExponents s A f) :
    e = f := by
  apply Multiset.ext.mpr
  intro i
  have hh := (he.count_eq hs (i + 1)).trans (hf.count_eq hs (i + 1)).symm
  rw [exponentCount_succ, exponentCount_succ, he.count_eq hs, hf.count_eq hs] at hh
  exact Nat.add_left_cancel hh

end B0188
