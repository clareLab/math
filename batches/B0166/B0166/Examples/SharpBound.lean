module

public import B0166.Examples.Chains
public import B0166.Contracted.Frobenius
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

noncomputable section

namespace B0166

open Module Finset ChainSemigroup

variable {F : Type*} [Field F] {d n : ℕ}

def nonzeroChainEquiv : {s : ChainSemigroup d n // s ≠ 0} ≃ Fin d × Fin n where
  toFun s := match s with
    | ⟨zero, h⟩ => absurd rfl h
    | ⟨ChainSemigroup.mk k i, _⟩ => (k, i)
  invFun p := ⟨ChainSemigroup.mk p.1 p.2, mk_ne_zero _ _⟩
  left_inv s := by
    rcases s with ⟨_ | ⟨k, i⟩, h⟩
    · exact absurd rfl h
    · rfl
  right_inv p := rfl

theorem chain_finrank : finrank F (ContractedSemigroupAlgebra F (ChainSemigroup d n)) = d * n := by
  rw [contracted_finrank, Nat.card_congr nonzeroChainEquiv, Nat.card_prod,
    Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]

def chainGenerator (hn : 0 < n) (k : Fin d) : ContractedSemigroupAlgebra F (ChainSemigroup d n) :=
  contractedOf F (ChainSemigroup.mk k ⟨0, hn⟩)

theorem chainGenerator_linearIndependent (hn : 0 < n) :
    LinearIndependent F (chainGenerator (F := F) (d := d) hn) := by
  have := (Finsupp.basisSingleOne (R := F)
    (ι := {s : ChainSemigroup d n // s ≠ 0})).linearIndependent
  have hinj : Function.Injective fun k : Fin d =>
      (⟨ChainSemigroup.mk k ⟨0, hn⟩, mk_ne_zero _ _⟩ : {s : ChainSemigroup d n // s ≠ 0}) := by
    intro k k' h
    have := congrArg Subtype.val h
    simp only [ChainSemigroup.mk.injEq] at this
    exact this.1
  convert this.comp _ hinj using 1
  funext k
  simp only [chainGenerator, Function.comp_apply, Finsupp.coe_basisSingleOne]
  exact contractedOf_val ⟨_, mk_ne_zero k _⟩

theorem chain_power_sum (hn : 0 < n) (c : Fin d → F) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    power (contractedProduct F (ChainSemigroup d n)) m (∑ k, c k • chainGenerator hn k) =
      ∑ k, c k ^ m • contractedOf F (ChainSemigroup.mk k ⟨m - 1, by omega⟩) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simp [power_one, chainGenerator]
    · rw [power_succ _ hm', ih hm' (by omega)]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, chainGenerator,
        contractedProduct_of, smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · rw [mk_zero_mul k (i := m - 1) (by omega), ← pow_succ]
        congr 2
        exact congrArg (ChainSemigroup.mk k) (Fin.ext (by simp only; omega))
      · intro k' _ hk'
        rw [mk_mul_mk_other (Ne.symm hk'), contractedOf_zero, smul_zero]
      · simp

theorem chain_power_ne_zero (hn : 0 < n) (c : Fin d → F) (k : Fin d) (hk : c k ≠ 0) :
    power (contractedProduct F (ChainSemigroup d n)) n (∑ k, c k • chainGenerator hn k) ≠ 0 := by
  rw [chain_power_sum hn c hn le_rfl]
  intro h
  have := congrArg (fun f => f ⟨ChainSemigroup.mk k ⟨n - 1, by omega⟩, mk_ne_zero _ _⟩) h
  simp only [Finsupp.coe_zero, Pi.zero_apply] at this
  rw [contracted_coeff_sum, sum_eq_single_of_mem k (by simp)] at this
  · exact pow_ne_zero _ hk this
  · intro k' hk' hne
    simp only [mem_filter, ChainSemigroup.mk.injEq] at hk'
    exact absurd hk'.2.1 hne

theorem chainSpan_nonzeroPowers (hn : 0 < n) :
    NonzeroPowers (contractedProduct F (ChainSemigroup d n)) n
      (Submodule.span F (Set.range (chainGenerator (F := F) (d := d) hn))) := by
  intro v hv hv0
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
  have : ∃ k, c k ≠ 0 := by
    by_contra h
    push Not at h
    apply hv0
    simp [h]
  obtain ⟨k, hk⟩ := this
  exact chain_power_ne_zero hn c k hk

theorem sharpPowerBound :
    ∀ (F : Type) [Field F] (n d : ℕ), 1 ≤ n → 1 ≤ d →
      ∃ (μ : BilinearProduct F (Fin (n * d) → F)) (V : Submodule F (Fin (n * d) → F)),
        IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) (n + 1) ∧ finrank F V = d ∧
        NonzeroPowers μ n V := by
  intro F _ n d hn hd
  have hn0 : 0 < n := by omega
  let S := ChainSemigroup d n
  let μ := contractedProduct F S
  let V := Submodule.span F (Set.range (chainGenerator (F := F) (d := d) hn0))
  have hdim : finrank F (ContractedSemigroupAlgebra F S) = n * d := by
    rw [chain_finrank, mul_comm]
  let e := LinearEquiv.ofFinrankEq (ContractedSemigroupAlgebra F S) (Fin (n * d) → F)
    (by rw [hdim, Module.finrank_fin_fun])
  refine ⟨transportProduct e μ, V.map e.toLinearMap, transport_commAssoc e μ
    contractedProduct_commAssoc, transport_productsVanish e μ
    (contracted_productsVanish ChainSemigroup.productsVanish), ?_,
    transport_nonzeroPowers e μ n V (chainSpan_nonzeroPowers hn0)⟩
  rw [LinearEquiv.finrank_map_eq, finrank_span_eq_card (chainGenerator_linearIndependent hn0),
    Fintype.card_fin]

end B0166
