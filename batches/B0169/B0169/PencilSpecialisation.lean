module

public import Mathlib.RingTheory.Nullstellensatz
public import B0169.GenericRank

@[expose] public section

namespace B0169

open MvPolynomial Module Matrix

def HasPencilSlopeGT {K τ : Type*} [Field K] [Fintype τ] {m : ℕ} (M : Fin m → Matrix τ τ K)
    (c : ℕ) : Prop :=
  ∀ D : Submodule K (Fin m → K), D ≠ ⊥ → ∃ v ∈ D, c * finrank K D < (∑ l, v l • M l).rank

theorem exists_aeval_ne_zero_of_ker {F Ω S : Type*} [Field F] [IsAlgClosed F] [Field Ω]
    [Algebra F Ω] [Finite S] (ψ : MvPolynomial S F →ₐ[F] Ω) {δ : MvPolynomial S F}
    (hδ : ψ δ ≠ 0) : ∃ a : S → F, (∀ g, ψ g = 0 → aeval a g = 0) ∧ aeval a δ ≠ 0 := by
  by_contra h
  push Not at h
  have hmem : δ ∈ vanishingIdeal F (zeroLocus F (RingHom.ker ψ)) := by
    rw [mem_vanishingIdeal_iff]
    intro a ha
    exact h a fun g hg => ha g (RingHom.mem_ker.2 hg)
  rw [vanishingIdeal_zeroLocus_eq_radical, (RingHom.ker_isPrime ψ).radical] at hmem
  exact hδ (RingHom.mem_ker.1 hmem)

theorem rank_map_le_of_ker {R Ω F' : Type*} [CommRing R] [Field Ω] [Field F'] (ψ : R →+* Ω)
    (φ : R →+* F') (h : ∀ g, ψ g = 0 → φ g = 0) {m n : Type*} [Fintype m] [Fintype n]
    (N : Matrix m n R) : (N.map φ).rank ≤ (N.map ψ).rank := by
  obtain ⟨r, c, hrc⟩ := exists_submatrix_det_ne_zero (N.map φ)
  refine le_rank_of_submatrix_det_ne_zero (N.map ψ) r c fun h0 => hrc ?_
  have e1 : ((N.map φ).submatrix r c).det = φ (N.submatrix r c).det := by
    rw [RingHom.map_det]
    rfl
  have e2 : ((N.map ψ).submatrix r c).det = ψ (N.submatrix r c).det := by
    rw [RingHom.map_det]
    rfl
  rw [e1]
  exact h _ (e2 ▸ h0)

theorem HasPencilSlopeGT.map {F Ω τ : Type*} [Field F] [IsAlgClosed F] [Field Ω] [Algebra F Ω]
    [Fintype τ] {m : ℕ} {M : Fin m → Matrix τ τ F} {c : ℕ} (hM : HasPencilSlopeGT M c) :
    HasPencilSlopeGT (fun l => (M l).map (algebraMap F Ω)) c := by
  classical
  intro D hD
  by_contra hall
  push Not at hall
  set t := finrank Ω D with ht
  let b := Module.finBasis Ω D
  let β : Matrix (Fin t) (Fin m) Ω := Matrix.of fun i l => (b i : Fin m → Ω) l
  have hbli : LinearIndependent Ω fun i => (b i : Fin m → Ω) :=
    b.linearIndependent.map' D.subtype (Submodule.ker_subtype D)
  have hβ : β.rank = t := by
    rw [rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hbli).trans (Fintype.card_fin t)
  obtain ⟨r, col, hdet⟩ := exists_submatrix_det_ne_zero β
  let ψ : MvPolynomial (Fin t × Fin m) F →ₐ[F] Ω := aeval fun p => β p.1 p.2
  let G : Matrix (Fin t) (Fin m) (MvPolynomial (Fin t × Fin m) F) := Matrix.of fun i l => X (i, l)
  have hG : (G.submatrix r col).map ψ = β.submatrix r col := by
    ext i l
    simp [G, ψ]
  have hψδ : ψ (G.submatrix r col).det ≠ 0 := by
    have e : ψ (G.submatrix r col).det = (β.submatrix r col).det := by
      rw [← hG]
      exact RingHom.map_det ψ.toRingHom _
    rw [e]
    exact hdet
  obtain ⟨a, hker, ha⟩ := exists_aeval_ne_zero_of_ker ψ hψδ
  let α : Matrix (Fin t) (Fin m) F := Matrix.of fun i l => a (i, l)
  have hGa : (G.submatrix r col).map (aeval (R := F) a) = α.submatrix r col := by
    ext i l
    simp [G, α]
  have hαdet : (α.submatrix r col).det ≠ 0 := by
    have e : aeval (R := F) a (G.submatrix r col).det = (α.submatrix r col).det := by
      rw [← hGa]
      exact RingHom.map_det (aeval (R := F) a).toRingHom _
    rw [← e]
    exact ha
  have hα1 : t ≤ α.rank := by
    have h := le_rank_of_submatrix_det_ne_zero α r col hαdet
    rw [hβ] at h
    exact h
  have hα2 : α.rank ≤ t := (rank_le_card_height α).trans_eq (Fintype.card_fin t)
  let D' : Submodule F (Fin m → F) := Submodule.span F (Set.range α.row)
  have hD' : finrank F D' = t := by
    have e := rank_eq_finrank_span_row α
    change finrank F (Submodule.span F (Set.range α.row)) = t
    omega
  have ht0 : t ≠ 0 := by
    intro h0
    exact hD (Submodule.finrank_eq_zero.1 h0)
  have hD'0 : D' ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hD'
    exact ht0 hD'.symm
  obtain ⟨v', hv', hlt⟩ := hM D' hD'0
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hv'
  let N : Matrix τ τ (MvPolynomial (Fin t × Fin m) F) :=
    ∑ l, (∑ i, C (s i) * X (i, l)) • (M l).map C
  have h1 : N.map (aeval (R := F) a) = ∑ l, (∑ i, s i • α.row i) l • M l := by
    ext p q
    simp [N, α, Matrix.row, Matrix.sum_apply, Finset.sum_mul]
  let v : Fin m → Ω := ∑ i, algebraMap F Ω (s i) • (b i : Fin m → Ω)
  have hv : v ∈ D := D.sum_mem fun i _ => D.smul_mem _ (b i).2
  have h2 : N.map ψ = ∑ l, v l • (M l).map (algebraMap F Ω) := by
    ext p q
    simp only [N, ψ, v, β, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      map_sum, map_mul, aeval_C, aeval_X, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply]
  have h3 := rank_map_le_of_ker ψ.toRingHom (aeval (R := F) a).toRingHom hker N
  have h4 : (N.map ψ).rank ≤ c * t := by
    rw [h2]
    exact hall v hv
  have h5 : (N.map (aeval (R := F) a)).rank = (∑ l, (∑ i, s i • α.row i) l • M l).rank := by
    rw [h1]
  change (N.map (aeval (R := F) a)).rank ≤ (N.map ψ).rank at h3
  rw [hD'] at hlt
  omega

end B0169
