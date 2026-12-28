module

public import B0173.Classification.NonRedundancy
public import B0173.Classification.DisjointPairBlocks
public import B0173.Classification.BipartiteLowerBound
public import B0173.Qubit.SiteOperatorAlgebra

@[expose] public section

namespace B0173

open Finset Matrix Function
open scoped ComplexOrder Kronecker

noncomputable section

variable {n : ℕ}

theorem bddAbove_nonRedundant (M : TwoQubitMatrix) (n : ℕ) :
    BddAbove {k | ∃ E : Finset (Fin n × Fin n), IsNonRedundant M E ∧ E.card = k} := by
  refine ⟨n * n, ?_⟩
  rintro k ⟨E, _, rfl⟩
  calc E.card ≤ (univ : Finset (Fin n × Fin n)).card := card_le_card (subset_univ _)
    _ = n * n := by simp

theorem le_nonRedundancyNumber {M : TwoQubitMatrix} {E : Finset (Fin n × Fin n)}
    (hE : IsNonRedundant M E) : E.card ≤ nonRedundancyNumber M n :=
  le_csSup (bddAbove_nonRedundant M n) ⟨E, hE, rfl⟩

theorem isNonRedundant_empty (M : TwoQubitMatrix) :
    IsNonRedundant M (∅ : Finset (Fin n × Fin n)) :=
  ⟨fun e he => by simp at he, fun e he => by simp at he⟩

theorem nonRedundancyNumber_le {M : TwoQubitMatrix} {m : ℕ}
    (h : ∀ E : Finset (Fin n × Fin n), IsNonRedundant M E → E.card ≤ m) :
    nonRedundancyNumber M n ≤ m := by
  unfold nonRedundancyNumber
  refine csSup_le ⟨0, ∅, isNonRedundant_empty M, rfl⟩ ?_
  rintro k ⟨E, hE, rfl⟩
  exact h E hE

theorem pairOperator_ne_zero {M : TwoQubitMatrix} (hM : M ≠ 0) {i j : Fin n} (hij : i ≠ j) :
    pairOperator M i j ≠ 0 := by
  intro h
  apply hM
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  have hagree : ∀ k, k ≠ i → k ≠ j → pairUpdate (fun _ => 0) i j a₁ a₂ k =
      pairUpdate (fun _ => 0) i j b₁ b₂ k := fun k hki hkj => by
    rw [pairUpdate_apply_of_ne _ hki hkj, pairUpdate_apply_of_ne _ hki hkj]
  have h1 := congrFun (congrFun h (pairUpdate (fun _ => 0) i j a₁ a₂))
    (pairUpdate (fun _ => 0) i j b₁ b₂)
  simp only [pairOperator, Matrix.zero_apply] at h1
  rw [ite_eq_left hagree, pairUpdate_apply_left _ hij, pairUpdate_apply_right,
    pairUpdate_apply_left _ hij, pairUpdate_apply_right] at h1
  rw [h1, Matrix.zero_apply]

theorem groundSpace_singleton_ne_top {M : TwoQubitMatrix} (hM : M ≠ 0) {e : Fin n × Fin n}
    (he : e.1 ≠ e.2) : groundSpace M {e} ≠ ⊤ := by
  intro h
  have hall : ∀ ψ, pairOperator M e.1 e.2 *ᵥ ψ = 0 := fun ψ => by
    have hψ : ψ ∈ groundSpace M {e} := by
      rw [h]
      exact Submodule.mem_top
    exact (mem_groundSpace_iff M {e} ψ).1 hψ e (mem_singleton_self e)
  apply pairOperator_ne_zero hM he
  ext c c'
  have h1 := congrFun (hall (Pi.single c' 1)) c
  simp [mulVec, dotProduct, Pi.single_apply] at h1
  rw [h1, Matrix.zero_apply]

theorem groundSpace_empty (M : TwoQubitMatrix) :
    groundSpace M (∅ : Finset (Fin n × Fin n)) = ⊤ := by
  simp [groundSpace]

theorem isNonRedundant_singleton {M : TwoQubitMatrix} (hM : M ≠ 0) {e : Fin n × Fin n}
    (he : e.1 ≠ e.2) : IsNonRedundant M {e} := by
  refine ⟨fun f hf => by rw [mem_singleton.1 hf]; exact he, fun f hf => ?_⟩
  rw [mem_singleton.1 hf, erase_singleton, groundSpace_empty]
  exact (groundSpace_singleton_ne_top hM he).symm

theorem one_le_nonRedundancyNumber {M : TwoQubitMatrix} (hM : M ≠ 0) (hn : 2 ≤ n) :
    1 ≤ nonRedundancyNumber M n := by
  have he : ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)).1 ≠
      ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)).2 := by
    simp [Fin.ext_iff]
  have h := le_nonRedundancyNumber (isNonRedundant_singleton hM he)
  rwa [card_singleton] at h

theorem eq_zero_of_mulVec_pairOperator_posDef {M : TwoQubitMatrix} (hM : M.PosDef)
    {i j : Fin n} (hij : i ≠ j) {ψ : (Fin n → Fin 2) → ℂ}
    (h : pairOperator M i j *ᵥ ψ = 0) : ψ = 0 := by
  by_contra hψ
  have hS := sum_norm_sq_pos hψ
  have hα := minEigenvalue_pos hM
  have h1 := (posSemidef_pairOperator_sub_smul_one (posSemidef_sub_minEigenvalue hM.1)
    hij).dotProduct_mulVec_nonneg ψ
  rw [sub_mulVec, dotProduct_sub, h, dotProduct_zero, smul_mulVec, one_mulVec, dotProduct_smul,
    dotProduct_star_self_eq, smul_eq_mul, zero_sub, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    Complex.zero_le_real] at h1
  nlinarith [mul_pos hα hS]

theorem card_le_one_of_isNonRedundant_posDef {M : TwoQubitMatrix} (hM : M.PosDef)
    {E : Finset (Fin n × Fin n)} (hE : IsNonRedundant M E) : E.card ≤ 1 := by
  by_contra h
  push Not at h
  obtain ⟨e, he, f, hf, hef⟩ := one_lt_card.1 h
  apply hE.2 e he
  have hb : ∀ F : Finset (Fin n × Fin n), f ∈ F → groundSpace M F = ⊥ := fun F hfF =>
    (Submodule.eq_bot_iff _).2 fun ψ hψ =>
      eq_zero_of_mulVec_pairOperator_posDef hM (hE.1 f hf)
        ((mem_groundSpace_iff M F ψ).1 hψ f hfF)
  rw [hb _ (mem_erase.2 ⟨Ne.symm hef, hf⟩), hb _ hf]

theorem ne_zero_of_posDef {m : Type} [Fintype m] [DecidableEq m] [Nonempty m]
    {A : Matrix m m ℂ} (hA : A.PosDef) : A ≠ 0 := by
  obtain ⟨v, -, hv⟩ := exists_unit_minEigenvalue hA.1
  have hα := minEigenvalue_pos hA
  rintro rfl
  rw [zero_mulVec, dotProduct_zero] at hv
  exact hα.ne' (by exact_mod_cast hv.symm)

theorem nonRedundancyNumber_posDef {M : TwoQubitMatrix} (hM : M.PosDef) (hn : 2 ≤ n) :
    nonRedundancyNumber M n = 1 :=
  le_antisymm (nonRedundancyNumber_le fun _ hE => card_le_one_of_isNonRedundant_posDef hM hE)
    (one_le_nonRedundancyNumber (ne_zero_of_posDef hM) hn)

def disjointPairInstance (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.image fun t : Fin (n / 2) => (leftSite t, rightSite t)

theorem card_disjointPairInstance (n : ℕ) : (disjointPairInstance n).card = n / 2 := by
  unfold disjointPairInstance
  rw [card_image_of_injective]
  · simp
  · intro t t' h
    have := Fin.mk.inj (Prod.mk.inj h).1
    exact Fin.ext (by omega)

theorem isNonRedundant_disjointPairInstance {M : TwoQubitMatrix} (hM : M.PosSemidef)
    (hM0 : M ≠ 0) (hM' : ¬ M.PosDef) : IsNonRedundant M (disjointPairInstance n) := by
  obtain ⟨x, hx, hMx⟩ := exists_unit_minEigenvalue hM.1
  obtain ⟨y, hy, hMy⟩ := exists_unit_maxEigenvalue hM.1
  rw [minEigenvalue_eq_zero hM hM', Complex.ofReal_zero] at hMx
  have hβ := maxEigenvalue_pos hM hM0
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨t, _, rfl⟩ := mem_image.1 he
    exact leftSite_ne_rightSite t
  · obtain ⟨t₀, _, rfl⟩ := mem_image.1 he
    set z : Fin (n / 2) → Fin 2 × Fin 2 → ℂ := fun t => if t = t₀ then y else x with hzdef
    have hz : ∀ t, star (z t) ⬝ᵥ z t = 1 := by
      intro t
      simp only [hzdef]
      split_ifs
      · exact hy
      · exact hx
    have hMz : ∀ t, star (z t) ⬝ᵥ (M *ᵥ z t) =
        ((if t = t₀ then maxEigenvalue M else 0 : ℝ) : ℂ) := by
      intro t
      simp only [hzdef]
      split_ifs
      · exact hMy
      · rw [hMx, Complex.ofReal_zero]
    obtain ⟨r, hr, hΦ⟩ := exists_real_dotProduct_pairBlockVector hz
    have hform : ∀ t, star (pairBlockVector z) ⬝ᵥ
        (pairOperator M (leftSite t) (rightSite t) *ᵥ pairBlockVector z) =
          (((if t = t₀ then maxEigenvalue M else 0) * r : ℝ) : ℂ) := fun t => by
      rw [dotProduct_mulVec_pairOperator_pairBlockVector M t (hz t), hΦ, hMz, Complex.ofReal_mul]
    intro hG
    have hmem : pairBlockVector z ∈
        groundSpace M ((disjointPairInstance n).erase (leftSite t₀, rightSite t₀)) := by
      rw [mem_groundSpace_iff]
      intro f hf
      obtain ⟨hfe, hf'⟩ := mem_erase.1 hf
      obtain ⟨t, _, rfl⟩ := mem_image.1 hf'
      have ht : t ≠ t₀ := by
        rintro rfl
        exact hfe rfl
      refine ((posSemidef_pairOperator hM _ _).dotProduct_mulVec_zero_iff).1 ?_
      rw [hform t, ite_eq_right ht, zero_mul, Complex.ofReal_zero]
    rw [hG, mem_groundSpace_iff] at hmem
    have h1 := hmem _ he
    have h2 := hform t₀
    rw [h1, dotProduct_zero, ite_eq_left rfl] at h2
    exact (mul_pos hβ hr).ne' (by exact_mod_cast h2.symm)

theorem div_two_le_nonRedundancyNumber {M : TwoQubitMatrix} (hM : M.PosSemidef) (hM0 : M ≠ 0)
    (hM' : ¬ M.PosDef) : n / 2 ≤ nonRedundancyNumber M n := by
  have h := le_nonRedundancyNumber (isNonRedundant_disjointPairInstance (n := n) hM hM0 hM')
  rwa [card_disjointPairInstance] at h

theorem mulVec_pairOperator_kronecker_eq_zero_iff (P : Matrix (Fin 2) (Fin 2) ℂ)
    {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.PosDef) {i j : Fin n} (hij : i ≠ j)
    {ψ : (Fin n → Fin 2) → ℂ} :
    pairOperator (P ⊗ₖ B) i j *ᵥ ψ = 0 ↔ siteOperator P i *ᵥ ψ = 0 := by
  have hinv : siteOperator B⁻¹ j * siteOperator B j = 1 := by
    rw [siteOperator_mul_siteOperator_same,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det B).1 hB.isUnit), siteOperator_one]
  rw [← siteOperator_mul_siteOperator P B hij, siteOperator_commute P B hij, ← mulVec_mulVec]
  constructor
  · intro h
    have h1 := congrArg (fun v => siteOperator B⁻¹ j *ᵥ v) h
    simp only [mulVec_mulVec, mulVec_zero] at h1
    rw [← mul_assoc, hinv, one_mul] at h1
    exact h1
  · intro h
    rw [h, mulVec_zero]

theorem card_le_of_isNonRedundant_kronecker_posDef (P : Matrix (Fin 2) (Fin 2) ℂ)
    {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.PosDef) {E : Finset (Fin n × Fin n)}
    (hE : IsNonRedundant (P ⊗ₖ B) E) : E.card ≤ n := by
  have hinj : Set.InjOn Prod.fst (E : Set (Fin n × Fin n)) := by
    intro e he e' he' hee'
    by_contra hne
    apply hE.2 e he
    ext ψ
    rw [mem_groundSpace_iff, mem_groundSpace_iff]
    constructor
    · intro h f hf
      by_cases hfe : f = e
      · rw [hfe]
        have h' := h e' (mem_erase.2 ⟨Ne.symm hne, he'⟩)
        rw [mulVec_pairOperator_kronecker_eq_zero_iff P hB (hE.1 e' he')] at h'
        rw [mulVec_pairOperator_kronecker_eq_zero_iff P hB (hE.1 e he), hee']
        exact h'
      · exact h f (mem_erase.2 ⟨hfe, hf⟩)
    · intro h f hf
      exact h f (mem_of_mem_erase hf)
  calc E.card = (E.image Prod.fst).card := (card_image_of_injOn hinj).symm
    _ ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
    _ = n := by simp

theorem isNonRedundant_cycleInstance_posDef {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosSemidef)
    (hr : P.rank = 1) {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.PosDef) (hn : 2 ≤ n) :
    IsNonRedundant (P ⊗ₖ B) (cycleInstance (by omega : 0 < n)) := by
  obtain ⟨p, q, μ, hμ, hp, hq, hPp, hPq⟩ := exists_unit_vectors_of_rank_eq_one hP hr
  obtain ⟨a₀, ha₀⟩ := exists_ne_zero_of_unit hp
  obtain ⟨t₀, ht₀⟩ := exists_ne_zero_of_unit hq
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.1 he
    exact (cyclicSuccessor_ne hn i).symm
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.1 he
    set φ : Fin n → Fin 2 → ℂ := fun x => if x = i then p else q with hφ
    have hzero : ∀ k, k ≠ i → siteOperator P k *ᵥ productVector φ = 0 := by
      intro k hk
      funext c
      rw [mulVec_siteOperator_productVector, Pi.zero_apply]
      have : φ k = q := by simp [hφ, hk]
      rw [this, hPq, Pi.zero_apply, zero_mul]
    have hne : siteOperator P i *ᵥ productVector φ ≠ 0 := by
      intro h
      have h1 := congrFun h (update (fun _ => t₀) i a₀)
      rw [mulVec_siteOperator_productVector, Pi.zero_apply, update_self] at h1
      have hi : φ i = p := by simp [hφ]
      rw [hi, hPp] at h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · rw [Pi.smul_apply, smul_eq_mul] at h2
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact hμ.ne' (by exact_mod_cast h3)
        · exact ha₀ h3
      · rw [Finset.prod_eq_zero_iff] at h2
        obtain ⟨x, hx, h3⟩ := h2
        have hxi : x ≠ i := ne_of_mem_erase hx
        rw [update_of_ne hxi] at h3
        have : φ x = q := by simp [hφ, hxi]
        rw [this] at h3
        exact ht₀ h3
    intro hG
    apply hne
    have hmem : productVector φ ∈ groundSpace (P ⊗ₖ B)
        ((cycleInstance (by omega : 0 < n)).erase (i, cyclicSuccessor (by omega) i)) := by
      rw [mem_groundSpace_iff]
      intro f hf
      obtain ⟨hfe, hf'⟩ := mem_erase.1 hf
      obtain ⟨k, _, rfl⟩ := mem_image.1 hf'
      have hk : k ≠ i := by
        rintro rfl
        exact hfe rfl
      rw [mulVec_pairOperator_kronecker_eq_zero_iff P hB (cyclicSuccessor_ne hn k).symm]
      exact hzero k hk
    rw [hG, mem_groundSpace_iff] at hmem
    have h1 := hmem _ he
    rwa [mulVec_pairOperator_kronecker_eq_zero_iff P hB (cyclicSuccessor_ne hn i).symm] at h1

theorem nonRedundancyNumber_kronecker_posDef {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P.PosSemidef) (hr : P.rank = 1) {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.PosDef)
    (hn : 2 ≤ n) : nonRedundancyNumber (P ⊗ₖ B) n = n := by
  apply le_antisymm (nonRedundancyNumber_le fun _ hE =>
    card_le_of_isNonRedundant_kronecker_posDef P hB hE)
  have h := le_nonRedundancyNumber (isNonRedundant_cycleInstance_posDef hP hr hB hn)
  rwa [card_cycleInstance] at h

theorem groundSpace_kronecker_comm (A C : Matrix (Fin 2) (Fin 2) ℂ)
    (E : Finset (Fin n × Fin n)) :
    groundSpace (A ⊗ₖ C) E = groundSpace (C ⊗ₖ A) (E.image Prod.swap) := by
  ext ψ
  rw [mem_groundSpace_iff, mem_groundSpace_iff]
  constructor
  · intro h f hf
    obtain ⟨e, he, rfl⟩ := mem_image.1 hf
    rw [Prod.fst_swap, Prod.snd_swap, ← pairOperator_kronecker_swap]
    exact h e he
  · intro h e he
    rw [pairOperator_kronecker_swap]
    exact h _ (mem_image_of_mem _ he)

theorem isNonRedundant_image_swap {A C : Matrix (Fin 2) (Fin 2) ℂ}
    {E : Finset (Fin n × Fin n)} (hE : IsNonRedundant (A ⊗ₖ C) E) :
    IsNonRedundant (C ⊗ₖ A) (E.image Prod.swap) := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hf
    exact (hE.1 e he).symm
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hf
    rw [← image_erase Prod.swap_injective, ← groundSpace_kronecker_comm,
      ← groundSpace_kronecker_comm]
    exact hE.2 e he

theorem nonRedundancyNumber_kronecker_le (A C : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    nonRedundancyNumber (A ⊗ₖ C) n ≤ nonRedundancyNumber (C ⊗ₖ A) n := by
  refine nonRedundancyNumber_le fun E hE => ?_
  calc E.card = (E.image Prod.swap).card := (card_image_of_injective _ Prod.swap_injective).symm
    _ ≤ _ := le_nonRedundancyNumber (isNonRedundant_image_swap hE)

theorem nonRedundancyNumber_kronecker_comm (A C : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    nonRedundancyNumber (A ⊗ₖ C) n = nonRedundancyNumber (C ⊗ₖ A) n :=
  le_antisymm (nonRedundancyNumber_kronecker_le A C n) (nonRedundancyNumber_kronecker_le C A n)

theorem fin_two_eq_of_ne : ∀ a b c : Fin 2, a ≠ c → b ≠ c → a = b := by
  decide

theorem rank_eq_one_of_not_posDef {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.PosSemidef)
    (hB0 : B ≠ 0) (hB' : ¬ B.PosDef) : B.rank = 1 := by
  obtain ⟨k₀, hk₀⟩ := exists_eigenvalues_eq_minEigenvalue hB.1
  obtain ⟨k₁, hk₁⟩ := exists_eigenvalues_eq_maxEigenvalue hB.1
  rw [minEigenvalue_eq_zero hB hB'] at hk₀
  have hβ := maxEigenvalue_pos hB hB0
  have hne : k₁ ≠ k₀ := by
    intro h
    rw [h, hk₀] at hk₁
    linarith
  rw [hB.1.rank_eq_card_non_zero_eigs, Fintype.card_eq_one_iff]
  refine ⟨⟨k₁, by rw [hk₁]; exact hβ.ne'⟩, fun y => Subtype.ext ?_⟩
  obtain ⟨k, hk⟩ := y
  have hkk : k ≠ k₀ := by
    intro h
    apply hk
    rw [h]
    exact hk₀
  exact fin_two_eq_of_ne k k₁ k₀ hkk hne

theorem isNonRedundant_bipartite {P Q : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosSemidef)
    (hrP : P.rank = 1) (hQ : Q.PosSemidef) (hrQ : Q.rank = 1) :
    IsNonRedundant (P ⊗ₖ Q) (firstHalf n ×ˢ secondHalf n) := by
  obtain ⟨p, p', μ, hμ, hp, hp', hPp, hPp'⟩ := exists_unit_vectors_of_rank_eq_one hP hrP
  obtain ⟨q, q', ν, hν, hq, hq', hQq, hQq'⟩ := exists_unit_vectors_of_rank_eq_one hQ hrQ
  have hPQ := hP.kronecker hQ
  have hmemE : ∀ e ∈ firstHalf n ×ˢ secondHalf n,
      (e.1 : ℕ) < n / 2 ∧ ¬ (e.2 : ℕ) < n / 2 := fun e he => by
    obtain ⟨h1, h2⟩ := mem_product.1 he
    exact ⟨mem_firstHalf.1 h1, mem_secondHalf.1 h2⟩
  have hoff : ∀ e ∈ firstHalf n ×ˢ secondHalf n, e.1 ≠ e.2 := fun e he h => by
    have h' := hmemE e he
    rw [h] at h'
    exact h'.2 h'.1
  refine ⟨hoff, fun e he => ?_⟩
  obtain ⟨hi, hj⟩ := hmemE e he
  set φ : Fin n → Fin 2 → ℂ := fun x => if x = e.1 then p else if x = e.2 then q else
    if (x : ℕ) < n / 2 then p' else q' with hφ
  have hφu : ∀ x, star (φ x) ⬝ᵥ φ x = 1 := fun x => by
    simp only [hφ]
    split_ifs <;> assumption
  have hform : ∀ f ∈ firstHalf n ×ˢ secondHalf n,
      star (productVector φ) ⬝ᵥ (pairOperator (P ⊗ₖ Q) f.1 f.2 *ᵥ productVector φ) =
        (star (φ f.1) ⬝ᵥ (P *ᵥ φ f.1)) * (star (φ f.2) ⬝ᵥ (Q *ᵥ φ f.2)) := fun f hf =>
    dotProduct_mulVec_pairOperator_kronecker P Q φ hφu (hoff f hf)
  intro hG
  have hmem : productVector φ ∈
      groundSpace (P ⊗ₖ Q) ((firstHalf n ×ˢ secondHalf n).erase e) := by
    rw [mem_groundSpace_iff]
    intro f hf
    obtain ⟨hfe, hf'⟩ := mem_erase.1 hf
    obtain ⟨hfi, hfj⟩ := hmemE f hf'
    refine ((posSemidef_pairOperator hPQ _ _).dotProduct_mulVec_zero_iff).1 ?_
    rw [hform f hf']
    by_cases h1 : f.1 = e.1
    · have h2 : f.2 ≠ e.2 := fun h2 => hfe (Prod.ext h1 h2)
      have h3 : f.2 ≠ e.1 := fun h3 => hfj (by rw [h3]; exact hi)
      have h4 : φ f.2 = q' := by
        simp only [hφ]
        rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right hfj]
      rw [h4, hQq', dotProduct_zero, mul_zero]
    · have h3 : f.1 ≠ e.2 := fun h3 => hj (by rw [← h3]; exact hfi)
      have h4 : φ f.1 = p' := by
        simp only [hφ]
        rw [ite_eq_right h1, ite_eq_right h3, ite_eq_left hfi]
      rw [h4, hPp', dotProduct_zero, zero_mul]
  rw [hG, mem_groundSpace_iff] at hmem
  have h1 := hmem e he
  have h2 := hform e he
  rw [h1, dotProduct_zero] at h2
  have he1 : φ e.1 = p := by
    simp only [hφ]
    exact ite_eq_left trivial
  have he2 : φ e.2 = q := by
    simp only [hφ]
    rw [ite_eq_right (hoff e he).symm]
    exact ite_eq_left trivial
  rw [he1, he2, dotProduct_mulVec_of_eq_smul hp hPp, dotProduct_mulVec_of_eq_smul hq hQq,
    ← Complex.ofReal_mul] at h2
  exact (mul_pos hμ hν).ne' (by exact_mod_cast h2.symm)

theorem le_nonRedundancyNumber_bipartite {P Q : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosSemidef)
    (hrP : P.rank = 1) (hQ : Q.PosSemidef) (hrQ : Q.rank = 1) :
    n ^ 2 / 4 ≤ nonRedundancyNumber (P ⊗ₖ Q) n := by
  have h := le_nonRedundancyNumber (isNonRedundant_bipartite (n := n) hP hrP hQ hrQ)
  rwa [card_product, card_firstHalf, card_secondHalf, mul_sub_half_eq] at h

end

end B0173
