module

public import B0166.Examples.SharpBound
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

namespace B0166

open Module Finset ChainSemigroup

variable {F : Type*} [Field F] {n : ℕ}

def chainTop (hn : 0 < n) (k : Fin 2) : ContractedSemigroupAlgebra F (ChainSemigroup 2 n) :=
  contractedOf F (ChainSemigroup.mk k ⟨n - 1, by omega⟩)

theorem mul_chainTop_semigroup (hn : 0 < n) (s : ChainSemigroup 2 n) (k : Fin 2) :
    s * ChainSemigroup.mk k ⟨n - 1, by omega⟩ = 0 := by
  cases s with
  | zero => rfl
  | mk k' i' =>
    rw [mk_mul_mk, dite_eq_right]
    · rfl
    · rintro ⟨-, h⟩
      simp only at h
      omega

theorem product_chainTop (hn : 0 < n) (z : ContractedSemigroupAlgebra F (ChainSemigroup 2 n))
    (k : Fin 2) : contractedProduct F (ChainSemigroup 2 n) z (chainTop hn k) = 0 := by
  induction z using contracted_induction with
  | h0 => simp
  | hadd f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, add_zero]
  | hsmul c s _ =>
    rw [map_smul, LinearMap.smul_apply, chainTop, contractedProduct_of, mul_chainTop_semigroup hn,
      contractedOf_zero, smul_zero]

theorem coeff_contractedOf {d : ℕ} (s : ChainSemigroup d n) (hs : s ≠ 0)
    (t : {s : ChainSemigroup d n // s ≠ 0}) :
    contractedOf F s t = if t.val = s then 1 else 0 := by
  classical
  rw [contractedOf_of_ne hs, Finsupp.single_apply]
  by_cases h : t.val = s
  · rw [ite_eq_left (Subtype.ext h.symm), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (congrArg Subtype.val h').symm), ite_eq_right h]

theorem missingRootPlane :
    ∀ (F : Type) [Field F] (n : ℕ), 2 ≤ n → (∃ a : F, ∀ b : F, b ^ n ≠ a) →
      ∃ (μ : BilinearProduct F (Fin (2 * n - 1) → F)) (V : Submodule F (Fin (2 * n - 1) → F)),
        IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) (n + 1) ∧ finrank F V = 2 ∧
        NonzeroPowers μ n V ∧ finrank F (Fin (2 * n - 1) → F) < n * finrank F V := by
  intro F _ n hn ha
  obtain ⟨a, ha⟩ := ha
  have hn0 : 0 < n := by omega
  let μ := contractedProduct F (ChainSemigroup 2 n)
  let top : Fin 2 → ChainSemigroup 2 n := fun k => ChainSemigroup.mk k ⟨n - 1, by omega⟩
  let bot : Fin 2 → ChainSemigroup 2 n := fun k => ChainSemigroup.mk k ⟨0, hn0⟩
  have hbt : ∀ k k', bot k ≠ top k' := by
    intro k k' h
    have h2 := congrArg Fin.val (ChainSemigroup.mk.inj h).2
    simp only at h2
    omega
  have htt : top 1 ≠ top 0 := fun h => absurd (ChainSemigroup.mk.inj h).1 (by decide)
  have hbb : ∀ k k', k ≠ k' → bot k ≠ bot k' := fun k k' hk h =>
    hk (ChainSemigroup.mk.inj h).1
  let w : ContractedSemigroupAlgebra F (ChainSemigroup 2 n) := chainTop hn0 1 + a • chainTop hn0 0
  let I : Submodule F (ContractedSemigroupAlgebra F (ChainSemigroup 2 n)) := Submodule.span F {w}
  have hcoef : ∀ (s : ChainSemigroup 2 n) (hs : s ≠ 0), w ⟨s, hs⟩ =
      (if s = top 1 then 1 else 0) + a * (if s = top 0 then 1 else 0) := by
    intro s hs
    simp only [w, chainTop, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul]
    rw [coeff_contractedOf _ (mk_ne_zero _ _), coeff_contractedOf _ (mk_ne_zero _ _)]
  have hw1 : w ⟨top 1, mk_ne_zero _ _⟩ = 1 := by
    rw [hcoef, ite_eq_left rfl, ite_eq_right htt, mul_zero, add_zero]
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw1; exact one_ne_zero (hw1.symm.trans rfl)
  have hI : ∀ z, ∀ y ∈ I, μ z y ∈ I := by
    intro z y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, map_add, map_smul, product_chainTop, product_chainTop, smul_zero, add_zero,
      smul_zero]
    exact Submodule.zero_mem _
  have hc : ∀ x y, μ x y = μ y x := contractedProduct_comm
  let ν := quotientProduct μ I hI hc
  have hrank : finrank F (ContractedSemigroupAlgebra F (ChainSemigroup 2 n) ⧸ I) = 2 * n - 1 := by
    have h1 := Submodule.finrank_quotient_add_finrank I
    rw [finrank_span_singleton hw0, chain_finrank] at h1
    omega
  have htop0 : chainTop hn0 0 ∉ I := by
    intro h
    obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp h
    have h1 := congrArg (fun f => f ⟨top 1, mk_ne_zero _ _⟩) hc'
    simp only [Finsupp.smul_apply, smul_eq_mul, hw1, mul_one, chainTop] at h1
    rw [coeff_contractedOf _ (mk_ne_zero _ _), ite_eq_right htt] at h1
    rw [h1, zero_smul] at hc'
    have h2 : chainTop (F := F) hn0 0 ⟨top 0, mk_ne_zero _ _⟩ = 0 := by rw [← hc']; rfl
    rw [chainTop, coeff_contractedOf _ (mk_ne_zero _ _), ite_eq_left rfl] at h2
    exact one_ne_zero h2
  let gens : Fin 2 → ContractedSemigroupAlgebra F (ChainSemigroup 2 n) ⧸ I :=
    fun k => I.mkQ (chainGenerator hn0 k)
  have hgens : LinearIndependent F gens := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmem : ∑ k, g k • chainGenerator hn0 k ∈ I := by
      rw [← Submodule.Quotient.mk_eq_zero]
      simpa [gens, map_sum] using hg
    obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp hmem
    intro k
    have h1 := congrArg (fun f => f ⟨bot k, mk_ne_zero _ _⟩) hc'
    simp only [Finsupp.smul_apply, smul_eq_mul, Finset.sum_apply',
      chainGenerator] at h1
    rw [hcoef, ite_eq_right (hbt k 1), ite_eq_right (hbt k 0), mul_zero, add_zero, mul_zero] at h1
    rw [Finset.sum_eq_single k] at h1
    · rw [coeff_contractedOf _ (mk_ne_zero _ _), ite_eq_left rfl, mul_one] at h1
      exact h1.symm
    · intro k' _ hk'
      rw [coeff_contractedOf _ (mk_ne_zero _ _), ite_eq_right (hbb k k' (Ne.symm hk')), mul_zero]
    · simp
  let V : Submodule F (ContractedSemigroupAlgebra F (ChainSemigroup 2 n) ⧸ I) :=
    Submodule.span F (Set.range gens)
  have hVrank : finrank F V = 2 := by
    rw [finrank_span_eq_card hgens, Fintype.card_fin]
  have hV : NonzeroPowers ν n V := by
    intro v hv hv0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
    have hlift : ∑ k, c k • gens k = I.mkQ (∑ k, c k • chainGenerator hn0 k) := by
      simp [gens]
    rw [hlift, ← quotient_power μ I hI hc, chain_power_sum hn0 c hn0 le_rfl]
    intro hzero
    have hsum : ∑ k : Fin 2, c k ^ n • contractedOf F (ChainSemigroup.mk k ⟨n - 1, by omega⟩) =
        c 0 ^ n • chainTop hn0 0 + c 1 ^ n • chainTop hn0 1 := by
      rw [Fin.sum_univ_two]
      rfl
    rw [hsum] at hzero
    have hdecomp : c 0 ^ n • chainTop hn0 0 + c 1 ^ n • chainTop hn0 1 =
        (c 0 ^ n - a * c 1 ^ n) • chainTop (F := F) hn0 0 + c 1 ^ n • w := by
      simp only [w]
      module
    have hwq : I.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero I).mpr (Submodule.subset_span rfl)
    rw [hdecomp, map_add, map_smul, map_smul, hwq, smul_zero, add_zero] at hzero
    have hcoef' : c 0 ^ n - a * c 1 ^ n = 0 := by
      by_contra hne
      exact htop0 ((Submodule.Quotient.mk_eq_zero I).mp
        ((smul_eq_zero.mp hzero).resolve_left hne))
    by_cases h1 : c 1 = 0
    · rw [h1, zero_pow (by omega), mul_zero, sub_zero] at hcoef'
      have h0 : c 0 = 0 := pow_eq_zero_iff (by omega) |>.mp hcoef'
      apply hv0
      simp [Fin.sum_univ_two, h0, h1]
    · apply ha (c 0 / c 1)
      rw [div_pow, div_eq_iff (pow_ne_zero _ h1)]
      linear_combination hcoef'
  let e := LinearEquiv.ofFinrankEq (ContractedSemigroupAlgebra F (ChainSemigroup 2 n) ⧸ I)
    (Fin (2 * n - 1) → F)
    (by rw [hrank, Module.finrank_fin_fun])
  refine ⟨transportProduct e ν, V.map e.toLinearMap,
    transport_commAssoc e ν (quotient_commAssoc μ I hI hc contractedProduct_commAssoc),
    transport_productsVanish e ν (quotient_productsVanish μ I hI hc
      (contracted_productsVanish ChainSemigroup.productsVanish)), ?_,
    transport_nonzeroPowers e ν n V hV, ?_⟩
  · rw [LinearEquiv.finrank_map_eq, hVrank]
  · rw [LinearEquiv.finrank_map_eq, hVrank, Module.finrank_fin_fun]
    omega

end B0166
