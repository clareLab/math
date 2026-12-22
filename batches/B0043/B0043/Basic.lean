module

public import B0043.Statements.Main
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace B0043

open Finset Matrix Function Statements

noncomputable section

variable {p : ℕ} {R I J L σ : Type*}

def contract [CommSemiring R] [Fintype I] (X : Tensor p I R) (v : Fin p → I → R) : R :=
  ∑ x, X x * ∏ k, v k (x k)

def sliceMatrix [CommSemiring R] [Fintype I] [DecidableEq I] (X : Tensor p I R) (i j : Fin p)
    (w : Fin p → I → R) : Matrix I I R :=
  of fun a b => contract X (update (update w i (Pi.single a 1)) j (Pi.single b 1))

def flattening (X : Tensor p I R) (k : Fin p) : Matrix I ({l // l ≠ k} → I) R :=
  of fun a r => X ((Equiv.funSplitAt k I).symm (a, r))

def partialFlattening [CommSemiring R] [Fintype I] [DecidableEq I] (X : Tensor p I R)
    (i : Fin p) (A : Finset (Fin p)) (w : Fin p → I → R) : Matrix I (Fin p → I) R :=
  of fun a z => contract X fun k =>
    if k = i then Pi.single a 1 else if k ∈ A then Pi.single (z k) 1 else w k

def SliceMatrixRankLE [Field R] [Fintype I] [DecidableEq I] (X : Tensor p I R) (m : ℕ) : Prop :=
  ∀ i j : Fin p, i ≠ j → ∀ w, (sliceMatrix X i j w).rank ≤ m

def kron [Mul R] (X : Tensor p I R) (W : Tensor p L R) : Tensor p (I × L) R :=
  fun x => X (fun k => (x k).1) * W (fun k => (x k).2)

def HasSpanningRows [CommSemiring R] [Fintype I] [Fintype σ] (X : Tensor p I R) (i j : Fin p)
    (e : σ → I) (Γ : I → I → σ × I → R) : Prop :=
  ∀ x, X x = ∑ q : σ × I, Γ (x i) (x j) q * X (update (update x i (e q.1)) j q.2)

theorem contract_single [CommSemiring R] [Fintype I] [DecidableEq I] (X : Tensor p I R)
    (x : Fin p → I) : contract X (fun k => Pi.single (x k) 1) = X x := by
  rw [contract, Fintype.sum_eq_single x fun y hy => ?_]
  · simp
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hy
  exact mul_eq_zero_of_right _
    (prod_eq_zero (mem_univ k) (by rw [Pi.single_apply, ite_eq_right hk]))

theorem contract_update [CommSemiring R] [Fintype I] (X : Tensor p I R) (v : Fin p → I → R)
    (k : Fin p) (u : I → R) :
    contract X (update v k u) = ∑ x, u (x k) * (X x * ∏ l ∈ {k}ᶜ, v l (x l)) := by
  unfold contract
  refine sum_congr rfl fun x _ => ?_
  have h (l) (hl : l ∈ ({k}ᶜ : Finset (Fin p))) : update v k u l (x l) = v l (x l) := by
    rw [update_of_ne (by simpa using hl)]
  rw [Fintype.prod_eq_mul_prod_compl k, update_self, prod_congr rfl h]
  ring

def contractLin [CommSemiring R] [Fintype I] (X : Tensor p I R) (v : Fin p → I → R)
    (k : Fin p) : (I → R) →ₗ[R] R where
  toFun u := contract X (update v k u)
  map_add' u u' := by simp only [contract_update, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c u := by
    simp only [contract_update, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

theorem contract_update_sum {τ : Type*} [CommSemiring R] [Fintype I] (X : Tensor p I R)
    (w : Fin p → I → R) (k : Fin p) (s : Finset τ) (u : τ → I → R) :
    contract X (update w k (∑ t ∈ s, u t)) = ∑ t ∈ s, contract X (update w k (u t)) :=
  map_sum (contractLin X w k) u s

theorem contract_eq_sum_single [CommSemiring R] [Fintype I] [DecidableEq I] (X : Tensor p I R)
    (v : Fin p → I → R) (k : Fin p) :
    contract X v = ∑ c, v k c * contract X (update v k (Pi.single c 1)) := by
  rw [show contract X v = contract X (update v k (v k)) by rw [update_eq_self]]
  simp only [contract_update, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (x k)]
  · simp
  · intro c _ hc
    simp [hc]
  · simp

theorem contract_tensorPower [CommSemiring R] [Fintype I] (X : Tensor p I R) (M : ℕ)
    (v : Fin p → Fin M → I → R) :
    contract (tensorPower X M) (fun k y => ∏ t, v k t (y t)) = ∏ t, contract X (v · t) := by
  simp only [contract, tensorPower]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ => I) _ _ fun x => ?_
  simp only [Equiv.piComm_apply, Function.swap, prod_mul_distrib]
  rw [prod_comm]
  rfl

theorem restrictsAfterMerging_pow [CommSemiring R] [Fintype I] {S : Tensor p I R}
    {T : Tensor p J R} {i j : Fin p} (h : RestrictsAfterMerging i j S T) (n : ℕ) :
    RestrictsAfterMerging i j (tensorPower S n) (tensorPower T n) := by
  obtain ⟨H, A, hT⟩ := h
  refine ⟨fun y x => ∏ t, H (y.1 t, y.2 t) (x.1 t, x.2 t), fun k y x => ∏ t, A k (y t) (x t),
    fun y => ?_⟩
  simp only [tensorPower]
  rw [prod_congr rfl fun t _ => hT fun k => y k t, Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ => I) _ _ fun g => ?_
  simp only [Equiv.piComm_apply, Function.swap, prod_mul_distrib]
  rw [prod_comm]

theorem restrictsAfterMerging_swap [CommSemiring R] [Fintype I] {S : Tensor p I R}
    {T : Tensor p J R} {i j : Fin p} (h : RestrictsAfterMerging i j S T) :
    RestrictsAfterMerging j i S T := by
  obtain ⟨H, A, hT⟩ := h
  exact ⟨fun y x => H (y.2, y.1) (x.2, x.1), A, fun y => by rw [hT y, pair_comm]⟩

theorem HasSpanningRows.pow [CommSemiring R] [Fintype I] [Fintype σ] {X : Tensor p I R}
    {i j : Fin p} {e : σ → I} {Γ : I → I → σ × I → R} (h : HasSpanningRows X i j e Γ) (n : ℕ) :
    HasSpanningRows (tensorPower X n) i j (fun (q : Fin n → σ) t => e (q t))
      (fun a b (q : (Fin n → σ) × (Fin n → I)) => ∏ t, Γ (a t) (b t) (q.1 t, q.2 t)) := by
  intro x
  simp only [tensorPower]
  rw [prod_congr rfl fun t _ => h fun k => x k t, Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun g => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, prod_mul_distrib, Prod.mk.eta]
  congr 1
  refine prod_congr rfl fun t _ => congrArg X (funext fun k => ?_)
  simp only [update_apply]
  split_ifs <;> rfl

theorem restricts_tensorPower_add [CommSemiring R] [Fintype I] {n M : ℕ} {S : Tensor p I R}
    {Y : Tensor p J R} (h : Restricts (kron (tensorPower S n) (tensorPower S M)) Y) :
    Restricts (tensorPower S (n + M)) Y := by
  obtain ⟨A, hA⟩ := h
  refine ⟨fun k y x => A k y ((Fin.appendEquiv n M).symm x), fun y => ?_⟩
  rw [hA y, ← (Equiv.piCongrRight fun _ : Fin p => Fin.appendEquiv (α := I) n M).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  simp only [kron, tensorPower, Equiv.piCongrRight_apply, Pi.map_apply,
    Equiv.symm_apply_apply, Fin.prod_univ_add]
  simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right]

end

end B0043
