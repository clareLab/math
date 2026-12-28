module

public import B0173.Classification.NonRedundancyBounds
public import B0173.Classification.RankOneProduct

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder Kronecker

variable {n : ℕ} {M : TwoQubitMatrix} {ε : ℝ} {E : Finset (Fin n × Fin n)}

theorem dotProduct_hamiltonian_of_mem_groundSpace_erase {i j : Fin n} (hij : i ≠ j)
    {ψ : (Fin n → Fin 2) → ℂ} (hψ : ψ ∈ groundSpace M (E.erase (i, j)))
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ a b, a ≠ b → (a, b) ∉ E → w a b = 0) :
    star ψ ⬝ᵥ (hamiltonian M w *ᵥ ψ) =
      (w i j : ℂ) * (star ψ ⬝ᵥ (pairOperator M i j *ᵥ ψ)) := by
  have hz : ∀ a b : Fin n, (a, b) ≠ (i, j) →
      (if a ≠ b then (w a b : ℂ) * (star ψ ⬝ᵥ (pairOperator M a b *ᵥ ψ)) else 0) = 0 := by
    intro a b h
    split_ifs with hab
    · by_cases hm : (a, b) ∈ E
      · have he : pairOperator M a b *ᵥ ψ = 0 :=
          (mem_groundSpace_iff _ _ _).mp hψ (a, b) (mem_erase.mpr ⟨h, hm⟩)
        rw [he, dotProduct_zero, mul_zero]
      · rw [hw a b hab hm, Complex.ofReal_zero, zero_mul]
    · rfl
  rw [dotProduct_mulVec_hamiltonian, sum_eq_single_of_mem i (mem_univ i)]
  · rw [sum_eq_single_of_mem j (mem_univ j)]
    · simp [hij]
    · intro b _ hb
      exact hz i b fun h => hb (congrArg Prod.snd h)
  · intro a _ ha
    exact sum_eq_zero fun b _ => hz a b fun h => ha (congrArg Prod.fst h)

theorem weight_bounds_of_isNonRedundant (hM : M.PosSemidef)
    (hE : IsNonRedundant M E) {w v : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ a b, a ≠ b → (a, b) ∉ E → w a b = 0)
    (hv : IsSparsifier M ε w v) {i j : Fin n} (he : (i, j) ∈ E) :
    (1 - ε) * w i j ≤ v i j ∧ v i j ≤ (1 + ε) * w i j := by
  have hij : i ≠ j := hE.1 (i, j) he
  have hvz : ∀ a b, a ≠ b → (a, b) ∉ E → v a b = 0 :=
    fun a b h h' => hv.2.1 a b h (hw a b h h')
  have hex : ∃ ψ ∈ groundSpace M (E.erase (i, j)), pairOperator M i j *ᵥ ψ ≠ 0 := by
    by_contra! h
    apply hE.2 (i, j) he
    ext ψ
    constructor
    · intro hψ
      rw [mem_groundSpace_iff]
      intro f hf
      by_cases heq : f = (i, j)
      · subst f
        exact h ψ hψ
      · exact (mem_groundSpace_iff _ _ _).mp hψ f (mem_erase.mpr ⟨heq, hf⟩)
    · intro hψ
      exact (mem_groundSpace_iff _ _ _).mpr fun f hf =>
        (mem_groundSpace_iff _ _ _).mp hψ f (mem_of_mem_erase hf)
  obtain ⟨ψ, hψ, hne⟩ := hex
  have hp := posSemidef_pairOperator hM i j
  let q := star ψ ⬝ᵥ (pairOperator M i j *ᵥ ψ)
  have hq : (0 : ℂ) ≤ q := hp.dotProduct_mulVec_nonneg ψ
  have eq : q = (q.re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa [eq_comm] using (Complex.le_def.mp hq).2
  have hpos : 0 < q.re := by
    refine lt_of_le_of_ne (by simpa using (Complex.le_def.mp hq).1) ?_
    intro h
    apply hne
    apply hp.dotProduct_mulVec_zero_iff.mp
    exact eq.trans (by rw [← h, Complex.ofReal_zero])
  have h := sparsifier_bounds hv ψ (x := w i j * q.re) (x' := v i j * q.re)
    (by rw [dotProduct_hamiltonian_of_mem_groundSpace_erase hij hψ hw,
      Complex.ofReal_mul, ← eq])
    (by rw [dotProduct_hamiltonian_of_mem_groundSpace_erase hij hψ hvz,
      Complex.ofReal_mul, ← eq])
  rw [← mul_assoc, ← mul_assoc] at h
  exact ⟨(mul_le_mul_iff_left₀ hpos).mp h.1, (mul_le_mul_iff_left₀ hpos).mp h.2⟩

theorem nonRedundancyNumber_le_sparsificationNumber (hM : M.PosSemidef) (hε : 0 ≤ ε)
    (hε₁ : ε < 1) (n : ℕ) : nonRedundancyNumber M n ≤ sparsificationNumber M n ε := by
  apply nonRedundancyNumber_le
  intro F hF
  let w : Matrix (Fin n) (Fin n) ℝ := fun i j => if (i, j) ∈ F then 1 else 0
  have hw : ∀ a b, a ≠ b → (a, b) ∉ F → w a b = 0 := by
    intro a b _ h
    simp [w, h]
  have hw₀ : ∀ a b, 0 ≤ w a b := by
    intro a b
    simp only [w]
    split <;> norm_num
  apply le_sparsificationNumber hM hε hw₀
  intro v hv
  apply card_le_card
  rintro ⟨i, j⟩ he
  have h := (weight_bounds_of_isNonRedundant hM hF hw hv he).1
  have hw₁ : w i j = 1 := by simp [w, he]
  rw [hw₁, mul_one] at h
  exact mem_filter.mpr ⟨mem_univ _, hF.1 _ he, (lt_of_lt_of_le (sub_pos.mpr hε₁) h).ne'⟩

theorem sparsificationNumber_eq_of_rankOneProduct {P B : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P.PosSemidef) (hr : P.rank = 1) (hB : B.PosDef)
    (hM : M = P ⊗ₖ B ∨ M = B ⊗ₖ P) (hn : 2 ≤ n) (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (hT : threshold (conditionNumber B) ≤ ε) : sparsificationNumber M n ε = n := by
  rw [sparsificationNumber_eq_of_kronecker hM]
  have h := nonRedundancyNumber_le_sparsificationNumber (hP.kronecker hB.posSemidef) hε hε₁ n
  rw [nonRedundancyNumber_kronecker_posDef hP hr hB hn] at h
  exact le_antisymm (sparsificationNumber_kronecker_le hP hB hε hε₁
    ((threshold_le_iff (minEigenvalue_pos hB)).mp hT)) h

end B0173
