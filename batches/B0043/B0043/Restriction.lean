module

public import B0043.Rank

@[expose] public section

namespace B0043

open Finset Matrix Function Statements

noncomputable section

variable {p : ℕ} {R K I J L σ Λ : Type*}

def funSplitAtPair {i j : Fin p} (h : i ≠ j) :
    (Fin p → I) ≃ I × I × ({k // k ≠ i ∧ k ≠ j} → I) where
  toFun x := (x i, x j, fun k => x k)
  invFun y k := if hi : k = i then y.1 else if hj : k = j then y.2.1 else y.2.2 ⟨k, hi, hj⟩
  left_inv x := by
    funext k
    dsimp only
    split_ifs with hi hj <;> subst_vars <;> rfl
  right_inv y := by
    obtain ⟨a, b, r⟩ := y
    refine Prod.ext (by simp) (Prod.ext (by simp [h.symm]) ?_)
    funext k
    simp [k.2.1, k.2.2]

theorem funSplitAtPair_symm_apply_left {i j : Fin p} (h : i ≠ j) (a b : I)
    (r : {k // k ≠ i ∧ k ≠ j} → I) : (funSplitAtPair h).symm (a, b, r) i = a := by
  simp [funSplitAtPair]

theorem funSplitAtPair_symm_apply_right {i j : Fin p} (h : i ≠ j) (a b : I)
    (r : {k // k ≠ i ∧ k ≠ j} → I) : (funSplitAtPair h).symm (a, b, r) j = b := by
  simp [funSplitAtPair, h.symm]

theorem funSplitAtPair_symm_apply_other {i j : Fin p} (h : i ≠ j) (a b : I)
    (r : {k // k ≠ i ∧ k ≠ j} → I) (k : {k // k ≠ i ∧ k ≠ j}) :
    (funSplitAtPair h).symm (a, b, r) k = r k := by
  simp [funSplitAtPair, k.2.1, k.2.2]

theorem update_funSplitAtPair_symm {i j : Fin p} (h : i ≠ j) (a b a' b' : I)
    (r : {k // k ≠ i ∧ k ≠ j} → I) :
    update (update ((funSplitAtPair h).symm (a, b, r)) i a') j b' =
      (funSplitAtPair h).symm (a', b', r) := by
  funext k
  by_cases hj : k = j
  · subst hj
    rw [update_self, funSplitAtPair_symm_apply_right]
  rw [update_of_ne hj]
  by_cases hi : k = i
  · subst hi
    rw [update_self, funSplitAtPair_symm_apply_left]
  rw [update_of_ne hi]
  exact (funSplitAtPair_symm_apply_other h a b r ⟨k, hi, hj⟩).trans
    (funSplitAtPair_symm_apply_other h a' b' r ⟨k, hi, hj⟩).symm

theorem contract_kron [CommSemiring R] [Fintype I] [Fintype L] (X : Tensor p I R)
    (W : Tensor p L R) (α : Fin p → I → R) (β : Fin p → L → R) :
    contract (kron X W) (fun k z => α k z.1 * β k z.2) = contract X α * contract W β := by
  simp only [contract, kron, sum_mul_sum]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin p) (fun _ => I) (fun _ => L)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, prod_mul_distrib]
  ring

theorem contract_update_update [CommSemiring R] [Fintype I] [DecidableEq I] (X : Tensor p I R)
    {i j : Fin p} (hij : i ≠ j) (g : Fin p → I → R) (a b : I → R) :
    contract X (update (update g i a) j b) =
      ∑ c, ∑ d, a c * b d * contract X (update (update g i (Pi.single c 1)) j (Pi.single d 1)) := by
  rw [contract_eq_sum_single X _ i]
  refine sum_congr rfl fun c _ => ?_
  rw [update_of_ne hij, update_self, update_comm hij.symm, update_idem,
    contract_eq_sum_single X _ j, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [update_self, update_idem, mul_assoc]

theorem prod_eq_mul_mul_prod_compl {M : Type*} [CommMonoid M] {i j : Fin p} (hij : i ≠ j)
    (φ : Fin p → M) : ∏ k, φ k = φ i * φ j * ∏ k ∈ ({i, j} : Finset (Fin p))ᶜ, φ k := by
  rw [← prod_compl_mul_prod ({i, j} : Finset (Fin p)), prod_pair hij]
  exact mul_comm _ _

def contractRest [CommSemiring R] [Fintype I] (X : Tensor p I R) {i j : Fin p} (hij : i ≠ j)
    (g : Fin p → I → R) (a b : I) : R :=
  ∑ r, X ((funSplitAtPair hij).symm (a, b, r)) *
    ∏ k ∈ ({i, j} : Finset (Fin p))ᶜ, g k ((funSplitAtPair hij).symm (a, b, r) k)

theorem sum_update_update [CommSemiring R] [Fintype I] [DecidableEq I] (X : Tensor p I R)
    {i j : Fin p} (hij : i ≠ j) (a b : I) (f : I → I → R) (g : Fin p → I → R) :
    ∑ x : Fin p → I, X (update (update x i a) j b) *
        (f (x i) (x j) * ∏ k ∈ ({i, j} : Finset (Fin p))ᶜ, g k (x k)) =
      (∑ x₀, ∑ x₁, f x₀ x₁) * contractRest X hij g a b := by
  have hrest (x₀ x₁ a' b' : I) (r : {k // k ≠ i ∧ k ≠ j} → I) :
      ∏ k ∈ ({i, j} : Finset (Fin p))ᶜ, g k ((funSplitAtPair hij).symm (x₀, x₁, r) k) =
        ∏ k ∈ ({i, j} : Finset (Fin p))ᶜ, g k ((funSplitAtPair hij).symm (a', b', r) k) := by
    refine prod_congr rfl fun k hk => congrArg (g k) ?_
    have hk' : k ≠ i ∧ k ≠ j := by simpa [not_or] using hk
    exact (funSplitAtPair_symm_apply_other hij x₀ x₁ r ⟨k, hk'⟩).trans
      (funSplitAtPair_symm_apply_other hij a' b' r ⟨k, hk'⟩).symm
  rw [contractRest, ← (funSplitAtPair hij).symm.sum_comp]
  simp only [Fintype.sum_prod_type, update_funSplitAtPair_symm, funSplitAtPair_symm_apply_left,
    funSplitAtPair_symm_apply_right]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun x₀ _ => sum_congr rfl fun x₁ _ => sum_congr rfl fun r _ => ?_
  rw [hrest x₀ x₁ a b r]
  ring

theorem contract_update_update_single [CommSemiring R] [Fintype I] [DecidableEq I]
    (X : Tensor p I R) {i j : Fin p} (hij : i ≠ j) (a b : I) (g : Fin p → I → R) :
    contract X (update (update g i (Pi.single a 1)) j (Pi.single b 1)) =
      contractRest X hij g a b := by
  have h := sum_update_update X hij a b
    (fun x₀ x₁ => Pi.single (M := fun _ => R) a 1 x₀ * Pi.single (M := fun _ => R) b 1 x₁) g
  have hone : ∑ x₀ : I, ∑ x₁ : I,
      Pi.single (M := fun _ => R) a 1 x₀ * Pi.single (M := fun _ => R) b 1 x₁ = 1 := by
    rw [← sum_mul_sum]
    simp
  rw [hone, one_mul] at h
  rw [← h, contract]
  refine sum_congr rfl fun x _ => ?_
  have hC : ∏ k ∈ ({i, j} : Finset (Fin p))ᶜ,
      update (update g i (Pi.single a 1)) j (Pi.single b 1) k (x k) =
      ∏ k ∈ ({i, j} : Finset (Fin p))ᶜ, g k (x k) := by
    refine prod_congr rfl fun k hk => ?_
    have hk' : k ≠ i ∧ k ≠ j := by simpa [not_or] using hk
    rw [update_of_ne hk'.2, update_of_ne hk'.1]
  rw [prod_eq_mul_mul_prod_compl hij, update_of_ne hij, update_self, update_self, hC]
  by_cases hx : x i = a ∧ x j = b
  · rw [← hx.1, ← hx.2, update_eq_self, update_eq_self]
  · rcases not_and_or.mp hx with h1 | h1 <;> simp [h1]

private theorem sum_rearrange {β γ δ : Type*} [CommSemiring K] [Fintype β] [Fintype γ]
    [Fintype δ] (P : K) (u : β → K) (h : β → γ × δ → K) (z : γ → δ → K) :
    P * ∑ c, u c * ∑ q : γ × δ, h c q * z q.1 q.2 =
      ∑ s, ∑ b, P * (∑ c, u c * h c (s, b)) * z s b := by
  simp only [Fintype.sum_prod_type, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

def kronMap [CommSemiring K] [Fintype Λ] (i j : Fin p) (A : Fin p → J → I → K)
    (α β : J → Λ → I → K) (X : Matrix Λ L K) (Y : Matrix L Λ K) (v : Fin p → L → K)
    (k : Fin p) (yk : J) (zk : I × L) : K :=
  if k = i then ∑ l, α yk l zk.1 * X l zk.2
  else if k = j then ∑ l, β yk l zk.1 * Y zk.2 l
  else A k yk zk.1 * v k zk.2

theorem sum_kronMap_mul [Field K] [Fintype I] [Fintype L] [Fintype Λ] [DecidableEq I]
    [DecidableEq L] [DecidableEq Λ] (X : Tensor p I K) (W : Tensor p L K) {i j : Fin p}
    (hij : i ≠ j) (v : Fin p → L → K) (P : Matrix Λ L K) (Q : Matrix L Λ K)
    (hN : P * sliceMatrix W i j v * Q = 1) (A : Fin p → J → I → K) (α β : J → Λ → I → K)
    (y : Fin p → J) :
    ∑ z, (∏ k, kronMap i j A α β P Q v k (y k) (z k)) * kron X W z =
      ∑ l, contract X (update (update (fun k => A k (y k)) i (α (y i) l)) j (β (y j) l)) := by
  have hW (l l') : contract W (update (update v i (P l)) j (fun w => Q w l')) =
      if l = l' then 1 else 0 := by
    rw [contract_update_update W hij, ← Matrix.one_apply, ← hN]
    simp only [Matrix.mul_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
    change _ = P l c * contract W (update (update v i (Pi.single c 1)) j (Pi.single d 1)) * Q d l'
    ring
  have hfun : (fun k => kronMap i j A α β P Q v k (y k)) =
      update (update (fun k (zk : I × L) => A k (y k) zk.1 * v k zk.2) i
        (∑ l, fun zk : I × L => α (y i) l zk.1 * P l zk.2)) j
        (∑ l, fun zk : I × L => β (y j) l zk.1 * Q zk.2 l) := by
    funext k zk
    simp only [kronMap, update_apply, ite_apply, Finset.sum_apply]
    split_ifs <;> subst_vars <;> first | rfl | exact absurd rfl hij
  rw [show ∑ z, (∏ k, kronMap i j A α β P Q v k (y k) (z k)) * kron X W z =
      contract (kron X W) (fun k => kronMap i j A α β P Q v k (y k)) from
    sum_congr rfl fun z _ => mul_comm _ _, hfun, contract_update_sum]
  refine sum_congr rfl fun l' _ => ?_
  rw [update_comm hij, contract_update_sum]
  have h2 (l) : contract (kron X W)
      (update (update (fun k (zk : I × L) => A k (y k) zk.1 * v k zk.2) j
        (fun zk => β (y j) l' zk.1 * Q zk.2 l')) i (fun zk => α (y i) l zk.1 * P l zk.2)) =
      contract X (update (update (fun k => A k (y k)) i (α (y i) l)) j (β (y j) l')) *
        (if l = l' then 1 else 0) := by
    rw [← update_comm hij, ← hW, ← contract_kron]
    congr 1
    funext k zk
    simp only [update_apply]
    split_ifs <;> rfl
  rw [sum_congr rfl fun l _ => h2 l]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]

theorem restricts_kron_of_spanningRows [Field K] [Fintype I] [Fintype J] [Fintype L]
    [Fintype σ] [DecidableEq I] [DecidableEq J] [DecidableEq L] {X : Tensor p I K}
    {Y : Tensor p J K} {W : Tensor p L K} {i j : Fin p} (hij : i ≠ j)
    (hm : RestrictsAfterMerging i j X Y) (e : σ → I) (Γ : I → I → σ × I → K)
    (hΓ : HasSpanningRows X i j e Γ) (v : Fin p → L → K)
    (hrank : Fintype.card σ * (flattening Y i).rank ≤ (sliceMatrix W i j v).rank) :
    Restricts (kron X W) Y := by
  classical
  obtain ⟨H, A, hY⟩ := hm
  obtain ⟨P, U, -, hPU, -⟩ := B0028.exists_rank_factorization (flattening Y i)
  obtain ⟨XN, YN, hN⟩ := exists_mul_mul_eq_one (Λ := Fin (flattening Y i).rank × σ)
    (sliceMatrix W i j v) (by rwa [Fintype.card_prod, Fintype.card_fin, mul_comm])
  let β (yj : J) (l : Fin (flattening Y i).rank × σ) (b : I) : K :=
    ∑ c, U l.1 c * ∑ x₀, ∑ x₁, H (c, yj) (x₀, x₁) * Γ x₀ x₁ (l.2, b)
  have key (y : Fin p → J) : Y y = ∑ l : Fin (flattening Y i).rank × σ,
      contract X (update (update (fun k => A k (y k)) i
        (fun a => if a = e l.2 then P (y i) l.1 else 0)) j (β (y j) l)) := by
    have h1 : Y y = ∑ ρ, P (y i) ρ * ∑ c, U ρ c * Y (update y i c) := by
      have h := congrFun (congrFun hPU (y i)) (fun l => y l)
      have hs (c : J) : (Equiv.funSplitAt i J).symm (c, fun l => y l) = update y i c := by
        funext l
        rcases eq_or_ne l i with rfl | hl
        · simp [Equiv.funSplitAt_symm_apply]
        · simp [Equiv.funSplitAt_symm_apply, hl]
      simp only [flattening, of_apply, hs, update_eq_self] at h
      exact h.symm
    have h2 (c : J) : Y (update y i c) = ∑ q : σ × I,
        (∑ x₀, ∑ x₁, H (c, y j) (x₀, x₁) * Γ x₀ x₁ q) *
          contractRest X hij (fun k => A k (y k)) (e q.1) q.2 := by
      rw [hY, update_self, update_of_ne hij.symm]
      have hA (x : Fin p → I) : ∏ k ∈ ({i, j} : Finset (Fin p))ᶜ, A k (update y i c k) (x k) =
          ∏ k ∈ ({i, j} : Finset (Fin p))ᶜ, A k (y k) (x k) :=
        prod_congr rfl fun k hk => by rw [update_of_ne (by rintro rfl; simp at hk)]
      simp only [hA]
      have h (x : Fin p → I) : H (c, y j) (x i, x j) *
          (∏ k ∈ ({i, j} : Finset (Fin p))ᶜ, A k (y k) (x k)) * X x =
          ∑ q : σ × I, X (update (update x i (e q.1)) j q.2) *
            ((H (c, y j) (x i, x j) * Γ (x i) (x j) q) *
              ∏ k ∈ ({i, j} : Finset (Fin p))ᶜ, A k (y k) (x k)) := by
        conv_lhs => rw [hΓ x]
        rw [mul_sum]
        exact sum_congr rfl fun q _ => by ring
      rw [sum_congr rfl fun x _ => h x, sum_comm]
      exact sum_congr rfl fun q _ => sum_update_update X hij (e q.1) q.2
        (fun x₀ x₁ => H (c, y j) (x₀, x₁) * Γ x₀ x₁ q) fun k => A k (y k)
    have h3 (l : Fin (flattening Y i).rank × σ) : contract X (update (update (fun k => A k (y k))
        i (fun a => if a = e l.2 then P (y i) l.1 else 0)) j (β (y j) l)) =
        ∑ b, P (y i) l.1 * β (y j) l b * contractRest X hij (fun k => A k (y k)) (e l.2) b := by
      rw [contract_update_update X hij]
      simp only [contract_update_update_single X hij]
      rw [sum_eq_single (e l.2)]
      · rw [ite_eq_left rfl]
      · intro a _ ha
        simp [ha]
      · simp
    rw [sum_congr rfl fun l _ => h3 l, h1, Fintype.sum_prod_type]
    simp only [h2]
    exact sum_congr rfl fun ρ _ => sum_rearrange (P (y i) ρ) (U ρ)
      (fun c q => ∑ x₀, ∑ x₁, H (c, y j) (x₀, x₁) * Γ x₀ x₁ q)
      (fun s b => contractRest X hij (fun k => A k (y k)) (e s) b)
  refine ⟨kronMap i j A (fun yk l a => if a = e l.2 then P yk l.1 else 0) β XN YN v,
    fun y => ?_⟩
  rw [key y, sum_kronMap_mul X W hij v XN YN hN]

end

end B0043
