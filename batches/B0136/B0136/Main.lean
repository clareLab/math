module

public import B0136.Count
public import B0136.Eigenlattice
public import B0136.Extension
public import B0136.RegularRepresentation
public import B0136.Statements.Main
public import B0136.Transport

@[expose] public section

namespace B0136

open Finset Matrix

theorem card_sum_plane (n : ℕ) : Fintype.card ((Plane × Fin n) ⊕ (Plane × Fin n)) = 8 * n := by
  simp [Fintype.card_sum, Fintype.card_prod]
  ring

theorem card_elementaryAbelianGroup_prod (n : ℕ) :
    Fintype.card (ElementaryAbelianGroup × Fin n) = 8 * n := by
  change Fintype.card ((Fin 3 → ZMod 2) × Fin n) = 8 * n
  simp [Fintype.card_prod]

noncomputable def latticeEquiv {n : ℕ} (A : Matrix (Plane × Fin n) (Plane × Fin n) (ZMod 2))
    (hA : HyperplaneMatricesInvertible A) : latticeOfMatrix A ≃ₗ[ℤ] (Fin (8 * n) → ℤ) :=
  ((freeBasis A (1, 0, 0) hA (by decide)).reindex
    (Fintype.equivFinOfCardEq (card_sum_plane n))).equivFun

open Classical in
noncomputable def matrixRepresentation {n : ℕ}
    (A : Matrix (Plane × Fin n) (Plane × Fin n) (ZMod 2)) :
    Representation ℤ ElementaryAbelianGroup (Fin (8 * n) → ℤ) :=
  if hA : HyperplaneMatricesInvertible A then
    transportRepresentation (latticeEquiv A hA) (latticeRepresentation A)
  else 1

theorem matrixRepresentation_of {n : ℕ} {A : Matrix (Plane × Fin n) (Plane × Fin n) (ZMod 2)}
    (hA : HyperplaneMatricesInvertible A) :
    matrixRepresentation A =
      transportRepresentation (latticeEquiv A hA) (latticeRepresentation A) :=
  dite_eq_left hA

def IsIsomorphic {V : Type*} [AddCommGroup V] (ρ ρ' : Representation ℤ ElementaryAbelianGroup V) :
    Prop :=
  ∃ e : V ≃ₗ[ℤ] V, ∀ g x, e (ρ g x) = ρ' g (e x)

def matrixSetoid (n : ℕ) : Setoid (Matrix (Plane × Fin n) (Plane × Fin n) (ZMod 2)) where
  r A B := IsIsomorphic (matrixRepresentation A) (matrixRepresentation B)
  iseqv := by
    refine ⟨fun A => ⟨LinearEquiv.refl ℤ _, fun g x => rfl⟩, ?_, ?_⟩
    · rintro A B ⟨e, he⟩
      refine ⟨e.symm, fun g x => ?_⟩
      apply e.injective
      rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]
    · rintro A B C ⟨e, he⟩ ⟨e', he'⟩
      exact ⟨e.trans e', fun g x => by simp only [LinearEquiv.trans_apply, he, he']⟩

theorem exists_blockMul_of_isIsomorphic {n : ℕ}
    {A B : Matrix (Plane × Fin n) (Plane × Fin n) (ZMod 2)} (hA : HyperplaneMatricesInvertible A)
    (hB : HyperplaneMatricesInvertible B)
    (h : IsIsomorphic (matrixRepresentation A) (matrixRepresentation B)) :
    ∃ γ : Space → Matrix (Fin n) (Fin n) (ZMod 2), ∀ v : Space × Fin n → ZMod 2,
      (∃ y, v = graphMatrix B *ᵥ y) ↔ ∃ x, v = blockMul γ (graphMatrix A *ᵥ x) := by
  obtain ⟨e, he⟩ := h
  rw [matrixRepresentation_of hA, matrixRepresentation_of hB] at he
  obtain ⟨f, hf⟩ := exists_intertwining_of_transport _ _ _ _ e he
  exact exists_blockMul_of_linearEquiv hA hB f hf

open Classical in
theorem card_class_le {n : ℕ} (A₀ : Matrix (Plane × Fin n) (Plane × Fin n) (ZMod 2))
    (hA₀ : HyperplaneMatricesInvertible A₀) :
    #{B | HyperplaneMatricesInvertible B ∧ IsIsomorphic (matrixRepresentation A₀)
      (matrixRepresentation B)} ≤ 2 ^ (8 * n ^ 2) := by
  classical
  let γ : Matrix (Plane × Fin n) (Plane × Fin n) (ZMod 2) →
      Space → Matrix (Fin n) (Fin n) (ZMod 2) := fun B =>
    if h : HyperplaneMatricesInvertible B ∧
        IsIsomorphic (matrixRepresentation A₀) (matrixRepresentation B) then
      Classical.choose (exists_blockMul_of_isIsomorphic hA₀ h.1 h.2)
    else 0
  have hγ : ∀ B, (h : HyperplaneMatricesInvertible B ∧
      IsIsomorphic (matrixRepresentation A₀) (matrixRepresentation B)) →
      ∀ v : Space × Fin n → ZMod 2,
        (∃ y, v = graphMatrix B *ᵥ y) ↔ ∃ x, v = blockMul (γ B) (graphMatrix A₀ *ᵥ x) := by
    intro B h
    simp only [γ]
    rw [dite_eq_left h]
    exact Classical.choose_spec (exists_blockMul_of_isIsomorphic hA₀ h.1 h.2)
  calc #{B | HyperplaneMatricesInvertible B ∧ IsIsomorphic (matrixRepresentation A₀)
        (matrixRepresentation B)}
      ≤ #(univ : Finset (Space → Matrix (Fin n) (Fin n) (ZMod 2))) := by
        refine Finset.card_le_card_of_injOn γ (by intro B _; exact Finset.mem_univ _) ?_
        intro B hB B' hB' hBB'
        have h1 := hγ B (Finset.mem_filter.1 hB).2
        have h2 := hγ B' (Finset.mem_filter.1 hB').2
        apply eq_of_range_graphMatrix_eq
        intro v
        rw [h1 v, h2 v, hBB']
    _ = 2 ^ (8 * n ^ 2) := by
        rw [Finset.card_univ, Fintype.card_fun]
        have hM : Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) = (2 ^ n) ^ n := by
          change Fintype.card (Fin n → Fin n → ZMod 2) = _
          simp
        have hS : Fintype.card Space = 8 := rfl
        rw [hM, hS, ← pow_mul, ← pow_mul]
        congr 1
        ring

theorem small_case (n : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3) :
    ∃ (K : ℕ) (ρ : Fin K → Representation ℤ ElementaryAbelianGroup (Fin (8 * n) → ℤ)),
      (2 : ℝ) ^ (8 * (n : ℤ) ^ 2 - 28 * n) ≤ K ∧
      (∀ i g, g ≠ 1 → ∃ (b : Module.Basis (Fin (8 * n)) ℤ (Fin (8 * n) → ℤ))
        (σ : Equiv.Perm (Fin (8 * n))), (∀ k, σ k ≠ k) ∧ ∀ k, ρ i g (b k) = b (σ k)) ∧
      (∀ i (χ : ElementaryAbelianGroup →* ℤˣ),
        Module.finrank ℤ ↥(⨅ g, Module.End.eigenspace (ρ i g) (χ g : ℤ)) = n) ∧
      ∀ i j, (∃ e : (Fin (8 * n) → ℤ) ≃ₗ[ℤ] (Fin (8 * n) → ℤ),
        ∀ g x, e (ρ i g x) = ρ j g (e x)) → i = j := by
  let E : ElementaryAbelianGroup × Fin n ≃ Fin (8 * n) :=
    Fintype.equivFinOfCardEq (card_elementaryAbelianGroup_prod n)
  let eV : (ElementaryAbelianGroup × Fin n → ℤ) ≃ₗ[ℤ] (Fin (8 * n) → ℤ) :=
    LinearEquiv.funCongrLeft ℤ ℤ E.symm
  refine ⟨1, fun _ => transportRepresentation eV (regularRepresentation n), ?_, ?_, ?_, ?_⟩
  · have hexp : 8 * (n : ℤ) ^ 2 - 28 * n ≤ 0 := by
      have h1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
      have h3 : (n : ℤ) ≤ 3 := by exact_mod_cast hn3
      nlinarith
    simpa using zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
  · intro _ g hg
    exact exists_basis_transport eV (regularRepresentation n) g _ (leftTranslation n g)
      (leftTranslation_ne n g hg) (regularRepresentation_basis n g) E
  · intro _ χ
    exact (finrank_iInf_eigenspace_transport eV (regularRepresentation n)
      (fun g => (χ g : ℤ))).trans (finrank_iInf_eigenspace_regularRepresentation n χ)
  · intro i j _
    exact Subsingleton.elim i j

theorem large_case (n : ℕ) (hn : 4 ≤ n) :
    ∃ (K : ℕ) (ρ : Fin K → Representation ℤ ElementaryAbelianGroup (Fin (8 * n) → ℤ)),
      (2 : ℝ) ^ (8 * (n : ℤ) ^ 2 - 28 * n) ≤ K ∧
      (∀ i g, g ≠ 1 → ∃ (b : Module.Basis (Fin (8 * n)) ℤ (Fin (8 * n) → ℤ))
        (σ : Equiv.Perm (Fin (8 * n))), (∀ k, σ k ≠ k) ∧ ∀ k, ρ i g (b k) = b (σ k)) ∧
      (∀ i (χ : ElementaryAbelianGroup →* ℤˣ),
        Module.finrank ℤ ↥(⨅ g, Module.End.eigenspace (ρ i g) (χ g : ℤ)) = n) ∧
      ∀ i j, (∃ e : (Fin (8 * n) → ℤ) ≃ₗ[ℤ] (Fin (8 * n) → ℤ),
        ∀ g x, e (ρ i g x) = ρ j g (e x)) → i = j := by
  classical
  let S : Finset (Matrix (Plane × Fin n) (Plane × Fin n) (ZMod 2)) :=
    univ.filter HyperplaneMatricesInvertible
  let s := matrixSetoid n
  let T := S.image (Quotient.mk s)
  have hrep : ∀ c : T, ∃ A ∈ S, Quotient.mk s A = c := fun c => Finset.mem_image.1 c.2
  choose rep hrepS hrepc using hrep
  have hrepA : ∀ c, HyperplaneMatricesInvertible (rep c) :=
    fun c => (Finset.mem_filter.1 (hrepS c)).2
  refine ⟨T.card, fun i => matrixRepresentation (rep (T.equivFin.symm i)), ?_, ?_, ?_, ?_⟩
  · have hS := two_pow_le_card_hyperplaneMatricesInvertible (n := n) (by omega)
    have hT : S.card ≤ 2 ^ (8 * n ^ 2) * T.card := by
      refine Finset.card_le_mul_card_image S _ fun c hc => ?_
      obtain ⟨A₀, hA₀S, rfl⟩ := Finset.mem_image.1 hc
      have hA₀ := (Finset.mem_filter.1 hA₀S).2
      refine le_trans (Finset.card_le_card ?_) (card_class_le A₀ hA₀)
      intro B hB
      obtain ⟨hBS, hBc⟩ := Finset.mem_filter.1 hB
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hBS).2, ?_⟩
      exact Quotient.exact hBc.symm
    have hnat : 2 ^ (16 * n ^ 2) ≤ 2 ^ (28 * n) * 2 ^ (8 * n ^ 2) * T.card := by
      calc 2 ^ (16 * n ^ 2) ≤ 2 ^ (28 * n) * S.card := hS
        _ ≤ 2 ^ (28 * n) * (2 ^ (8 * n ^ 2) * T.card) := Nat.mul_le_mul_left _ hT
        _ = _ := by ring
    have hreal : (2 : ℝ) ^ (16 * n ^ 2) ≤ 2 ^ (28 * n) * 2 ^ (8 * n ^ 2) * T.card := by
      exact_mod_cast hnat
    have key : (2 : ℝ) ^ (8 * (n : ℤ) ^ 2 - 28 * n) * ((2 : ℝ) ^ (28 * n) * 2 ^ (8 * n ^ 2)) =
        2 ^ (16 * n ^ 2) := by
      rw [show ((2 : ℝ) ^ (28 * n) * 2 ^ (8 * n ^ 2)) = (2 : ℝ) ^ ((28 * n + 8 * n ^ 2 : ℕ) : ℤ)
        by rw [zpow_natCast, pow_add]]
      rw [← zpow_add₀ two_ne_zero,
        show (8 * (n : ℤ) ^ 2 - 28 * n) + ((28 * n + 8 * n ^ 2 : ℕ) : ℤ) = ((16 * n ^ 2 : ℕ) : ℤ)
          by push_cast; ring, zpow_natCast]
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ (28 * n) * 2 ^ (8 * n ^ 2))
    rw [key]
    calc (2 : ℝ) ^ (16 * n ^ 2) ≤ 2 ^ (28 * n) * 2 ^ (8 * n ^ 2) * T.card := hreal
      _ = T.card * (2 ^ (28 * n) * 2 ^ (8 * n ^ 2)) := by ring
  · intro i g hg
    have hA := hrepA (T.equivFin.symm i)
    have ht : toSpace g ≠ 0 := fun h => hg ((toSpace_eq_zero_iff g).1 h)
    dsimp only
    rw [matrixRepresentation_of hA]
    exact exists_basis_transport _ _ g (freeBasis _ (toSpace g) hA ht) (Equiv.sumComm _ _)
      (fun k => by cases k <;> simp) (latticeRepresentation_freeBasis hA ht g rfl)
      (Fintype.equivFinOfCardEq (card_sum_plane n))
  · intro i χ
    have hA := hrepA (T.equivFin.symm i)
    obtain ⟨l, hl⟩ := exists_character_eq χ
    have key : ∀ ρ' : Representation ℤ ElementaryAbelianGroup (Fin (8 * n) → ℤ),
        ρ' = transportRepresentation (latticeEquiv _ hA) (latticeRepresentation _) →
        Module.finrank ℤ ↥(⨅ g, Module.End.eigenspace (ρ' g) (χ g : ℤ)) = n := by
      rintro ρ' rfl
      refine (finrank_iInf_eigenspace_transport (latticeEquiv _ hA) (latticeRepresentation _)
        (fun g => (χ g : ℤ))).trans ?_
      have key2 : ∀ μ : ElementaryAbelianGroup → ℤ, μ = (fun g => sign (dot l (toSpace g))) →
          Module.finrank ℤ
            ↥(⨅ g, Module.End.eigenspace (latticeRepresentation (rep (T.equivFin.symm i)) g)
              (μ g)) = n := by
        rintro μ rfl
        exact (finrank_iInf_eigenspace_latticeRepresentation _ l).trans (Fintype.card_fin n)
      exact key2 (fun g => (χ g : ℤ)) (funext hl)
    exact key _ (matrixRepresentation_of hA)
  · intro i j hij
    apply T.equivFin.symm.injective
    apply Subtype.ext
    rw [← hrepc (T.equivFin.symm i), ← hrepc (T.equivFin.symm j)]
    exact Quotient.sound hij

theorem latticesFreeOnSubgroupsOfOrderTwo : ∀ n : ℕ, 1 ≤ n → ∃ (K : ℕ)
    (ρ : Fin K → Representation ℤ (Multiplicative (Fin 3 → ZMod 2)) (Fin (8 * n) → ℤ)),
    (2 : ℝ) ^ (8 * (n : ℤ) ^ 2 - 28 * n) ≤ K ∧
    (∀ i g, g ≠ 1 → ∃ (b : Module.Basis (Fin (8 * n)) ℤ (Fin (8 * n) → ℤ))
      (σ : Equiv.Perm (Fin (8 * n))), (∀ k, σ k ≠ k) ∧ ∀ k, ρ i g (b k) = b (σ k)) ∧
    (∀ i (χ : Multiplicative (Fin 3 → ZMod 2) →* ℤˣ),
      Module.finrank ℤ ↥(⨅ g, Module.End.eigenspace (ρ i g) (χ g : ℤ)) = n) ∧
    ∀ i j, (∃ e : (Fin (8 * n) → ℤ) ≃ₗ[ℤ] (Fin (8 * n) → ℤ),
      ∀ g x, e (ρ i g x) = ρ j g (e x)) → i = j := by
  intro n hn
  rcases Nat.lt_or_ge n 4 with h | h
  · exact small_case n hn (by omega)
  · exact large_case n h

end B0136
