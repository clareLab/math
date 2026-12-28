module

public import B0176.Valuation.Lattice
public import B0176.Rank.InnerRank
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section

noncomputable section

namespace B0176

open Finset Matrix

universe u v

section Field

variable {K : Type u} [Field K]

theorem le_of_mul_eq_smul_one {r s : ℕ} {a : K} (ha : a ≠ 0)
    (U : Matrix (Fin r) (Fin s) (PowerSeries K)) (D : Matrix (Fin s) (Fin r) (PowerSeries K))
    (h : U * D = PowerSeries.C a • (1 : Matrix (Fin r) (Fin r) (PowerSeries K))) : r ≤ s := by
  have h1 : U.map PowerSeries.constantCoeff * D.map PowerSeries.constantCoeff =
      a • (1 : Matrix (Fin r) (Fin r) K) := by
    rw [← Matrix.map_mul, h]
    refine Matrix.ext fun p q => ?_
    by_cases hpq : p = q
    · subst hpq
      simp
    · simp [hpq]
  have hunit : IsUnit (a • (1 : Matrix (Fin r) (Fin r) K)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ ha).isUnit
  have hr := Matrix.rank_of_isUnit _ hunit
  rw [Fintype.card_fin, ← h1] at hr
  calc r = _ := hr.symm
    _ ≤ (U.map PowerSeries.constantCoeff).rank := Matrix.rank_mul_le_left _ _
    _ ≤ s := Matrix.rank_le_width _

theorem smul_cancel_of_ne_zero {m n : Type*} {c : PowerSeries K} (hc : c ≠ 0)
    {M N : Matrix m n (PowerSeries K)} (h : c • M = c • N) : M = N :=
  Matrix.ext fun p q => mul_left_cancel₀ hc (by simpa using congrFun (congrFun h p) q)

end Field

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

section Lift

def liftSeries (f : PowerSeries K) (hf : f ∈ integralSeries v) : PowerSeries (integer v) :=
  PowerSeries.mk fun n => ⟨PowerSeries.coeff n f, (mem_integralSeries v).mp hf n⟩

theorem map_liftSeries (f : PowerSeries K) (hf : f ∈ integralSeries v) :
    PowerSeries.map (integer v).subtype (liftSeries f hf) = f := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_map, liftSeries, PowerSeries.coeff_mk]
  rfl

def liftMatrix {m n : Type*} (M : Matrix m n (PowerSeries K))
    (hM : ∀ i j, M i j ∈ integralSeries v) : Matrix m n (PowerSeries (integer v)) :=
  Matrix.of fun i j => liftSeries (M i j) (hM i j)

theorem map_liftMatrix {m n : Type*} (M : Matrix m n (PowerSeries K))
    (hM : ∀ i j, M i j ∈ integralSeries v) :
    (liftMatrix M hM).map (PowerSeries.map (integer v).subtype) = M :=
  Matrix.ext fun i j => map_liftSeries (M i j) (hM i j)

theorem map_subtype_injective {m n : Type*} :
    Function.Injective fun M : Matrix m n (PowerSeries (integer v)) =>
      M.map (PowerSeries.map (integer v).subtype) :=
  Matrix.map_injective (PowerSeries.map_injective _ Subtype.val_injective)

theorem constantCoeff_map_subtype (f : PowerSeries (integer v)) :
    PowerSeries.constantCoeff (PowerSeries.map (integer v).subtype f) =
      ((PowerSeries.constantCoeff f : integer v) : K) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rfl

theorem C_mem_integralSeries {a : K} (ha : a ∈ integer v) :
    PowerSeries.C a ∈ integralSeries v :=
  ⟨PowerSeries.C ⟨a, ha⟩, by rw [PowerSeries.map_C]; rfl⟩

theorem smul_one_mem {n : Type*} [DecidableEq n] {a : K} (ha : a ∈ integer v) (p q : n) :
    (PowerSeries.C a • (1 : Matrix n n (PowerSeries K))) p q ∈ integralSeries v := by
  by_cases hpq : p = q
  · subst hpq
    simpa using C_mem_integralSeries ha
  · simp [hpq]

end Lift

namespace LatticeChain

variable {r : ℕ} (L : LatticeChain v r)

theorem C_mul_series_mem {c : K} (hc : c ∈ integer v)
    (hrow : ∀ k q, c * L.row (k + 1) q ∈ integer v) (p : Fin (r + 1)) (q : Fin r) :
    PowerSeries.C c * L.series p q ∈ integralSeries v := by
  have hy : ∀ p q, (c • (1 : Matrix (Fin r) (Fin r) K)) p q ∈ integer v := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      simpa using hc
    · simp [hpq]
  have hr : ∀ k q, Matrix.vecMul (L.row (k + 1)) (c • (1 : Matrix (Fin r) (Fin r) K)) q ∈
      integer v := by
    intro k q
    rw [Matrix.vecMul_smul, Matrix.vecMul_one, Pi.smul_apply, smul_eq_mul]
    exact hrow k q
  have h := L.series_mul_map_C_mem hy hr p q
  have hmap : (c • (1 : Matrix (Fin r) (Fin r) K)).map PowerSeries.C =
      PowerSeries.C c • (1 : Matrix (Fin r) (Fin r) (PowerSeries K)) := by
    refine Matrix.ext fun p q => ?_
    by_cases hpq : p = q
    · subst hpq
      simp
    · simp [hpq]
  rw [hmap, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, mul_comm] at h
  rw [mul_comm]
  exact h

end LatticeChain

section Witness

variable {r : ℕ} {ℓ u : ℕ → Fin r → K} {a : K}

theorem interpolation_of_factorization (ha0 : a ≠ 0) (L L' : LatticeChain v r)
    (hL : ∀ k, L.row (k + 1) = ℓ k) (hL' : ∀ j k, L'.row (j + 1) k = a⁻¹ * u j k) {l : ℕ}
    (U : Matrix (Fin r) (Fin l) (PowerSeries (integer v)))
    (U' : Matrix (Fin (r + 1)) (Fin l) (PowerSeries (integer v)))
    (D : Matrix (Fin l) (Fin r) (PowerSeries (integer v)))
    (D₁ : Matrix (Fin l) (Fin (r + 1)) (PowerSeries (integer v)))
    (hUD : U.map (PowerSeries.map (integer v).subtype) * D.map (PowerSeries.map (integer v).subtype)
      = PowerSeries.C a • 1)
    (hFU : L.series * U.map (PowerSeries.map (integer v).subtype) =
      U'.map (PowerSeries.map (integer v).subtype))
    (hDG : D.map (PowerSeries.map (integer v).subtype) * (PowerSeries.C a • L'.series).transpose =
      PowerSeries.C a • D₁.map (PowerSeries.map (integer v).subtype)) :
    ∃ (m : ℕ) (C : Fin m → Fin r → K), (∀ l k, C l k ∈ integer v) ∧
      (∀ i l, (∑ k, ℓ i k * C l k) ∈ integer v) ∧
      ∀ j, ∃ d : Fin m → K, (∀ l, d l ∈ integer v) ∧ ∀ k, u j k = ∑ l, C l k * d l := by
  have hcA : PowerSeries.C a ≠ 0 := by
    intro h0
    exact ha0 (by simpa using congrArg PowerSeries.constantCoeff h0)
  set U₀ := (U.map PowerSeries.constantCoeff).map (integer v).subtype with hU₀
  set D₀ := (D.transpose.map PowerSeries.constantCoeff).map (integer v).subtype with hD₀
  have key : ∀ p q, ∑ s, U₀ p s * D₀ q s = if p = q then a else 0 := by
    intro p q
    have h := congrArg (fun M => PowerSeries.constantCoeff (M p q)) hUD
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply, constantCoeff_map_subtype,
      Matrix.smul_apply, smul_eq_mul] at h
    refine h.trans ?_
    by_cases hpq : p = q
    · subst hpq
      simp
    · simp [hpq]
  have hU : ∀ p q, (L.series * U.map (PowerSeries.map (integer v).subtype)) p q ∈
      integralSeries v := by
    intro p q
    rw [hFU, Matrix.map_apply]
    exact map_mem_integralSeries v _
  have hD : ∀ p q, (L'.series * D.transpose.map (PowerSeries.map (integer v).subtype)) p q ∈
      integralSeries v := by
    intro p q
    have h := congrFun (congrFun hDG q) p
    have e : (L'.series * D.transpose.map (PowerSeries.map (integer v).subtype)) p q =
        PowerSeries.map (integer v).subtype (D₁ q p) := by
      apply mul_left_cancel₀ hcA
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h
      rw [← h, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact map_mem_integralSeries v _
  have h1 := fun i => L.basis_mul_constantCoeff_mem U hU i
  have h3 := fun i => L'.basis_mul_constantCoeff_mem D.transpose hD i
  refine ⟨l, fun q k => U₀ k q, fun q k => (PowerSeries.constantCoeff (U k q)).2, ?_, ?_⟩
  · intro i q
    have h := (L.mem_of_basis_mul_mem (h1 (i + 1))).2 i (Nat.lt_succ_self i) q
    rw [hL] at h
    simpa [Matrix.vecMul, dotProduct, hU₀] using h
  · intro j
    refine ⟨fun q => Matrix.vecMul (L'.row (j + 1)) D₀ q,
      fun q => (L'.mem_of_basis_mul_mem (h3 (j + 1))).2 j (Nat.lt_succ_self j) q, fun k => ?_⟩
    simp only [Matrix.vecMul, dotProduct, hL']
    have e : ∑ q, U₀ k q * ∑ k', a⁻¹ * u j k' * D₀ k' q =
        ∑ k', a⁻¹ * u j k' * ∑ q, U₀ k q * D₀ k' q := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [e]
    simp_rw [key]
    rw [Finset.sum_eq_single k (fun k' _ hk' => by simp [Ne.symm hk']) (by simp)]
    split_ifs with hk
    · rw [mul_right_comm, inv_mul_cancel₀ ha0, one_mul]
    · exact absurd rfl hk

theorem toRows₁_map {m₁ m₂ n : Type*} {α β : Type*} (A : Matrix (m₁ ⊕ m₂) n α) (f : α → β) :
    (A.map f).toRows₁ = A.toRows₁.map f :=
  Matrix.ext fun _ _ => rfl

theorem toRows₂_map {m₁ m₂ n : Type*} {α β : Type*} (A : Matrix (m₁ ⊕ m₂) n α) (f : α → β) :
    (A.map f).toRows₂ = A.toRows₂.map f :=
  Matrix.ext fun _ _ => rfl

theorem toCols₁_map {m n₁ n₂ : Type*} {α β : Type*} (A : Matrix m (n₁ ⊕ n₂) α) (f : α → β) :
    (A.map f).toCols₁ = A.toCols₁.map f :=
  Matrix.ext fun _ _ => rfl

theorem toCols₂_map {m n₁ n₂ : Type*} {α β : Type*} (A : Matrix m (n₁ ⊕ n₂) α) (f : α → β) :
    (A.map f).toCols₂ = A.toCols₂.map f :=
  Matrix.ext fun _ _ => rfl

theorem exists_blocks (h : ¬ FinitelyGeneratedInterpolation v r) :
    ∃ (C : Matrix (Fin (r + 1)) (Fin r ⊕ Fin (r + 1)) (PowerSeries (integer v)))
      (A : Matrix (Fin r ⊕ Fin (r + 1)) (Fin r ⊕ Fin (r + 1)) (PowerSeries (integer v)))
      (R : Matrix (Fin r ⊕ Fin (r + 1)) (Fin (r + 1)) (PowerSeries (integer v))),
      C * A = 0 ∧ A * R = 0 ∧
      (∃ (P : Matrix (Fin r ⊕ Fin (r + 1)) (Fin r) (PowerSeries K))
        (Q : Matrix (Fin r) (Fin r ⊕ Fin (r + 1)) (PowerSeries K)),
        A.map (PowerSeries.map (integer v).subtype) = P * Q) ∧
      (∀ (s : ℕ) (U : Matrix (Fin (r + 1)) (Fin s) (PowerSeries (integer v)))
        (D : Matrix (Fin s) (Fin r ⊕ Fin (r + 1)) (PowerSeries (integer v))),
        C = U * D → r + 1 ≤ s) ∧
      (∀ (s : ℕ) (U : Matrix (Fin r ⊕ Fin (r + 1)) (Fin s) (PowerSeries (integer v)))
        (D : Matrix (Fin s) (Fin r ⊕ Fin (r + 1)) (PowerSeries (integer v))),
        A = U * D → r + 1 ≤ s) ∧
      ∀ (l : ℕ) (U : Matrix (Fin r ⊕ Fin (r + 1)) (Fin l) (PowerSeries (integer v)))
        (D : Matrix (Fin l) (Fin r ⊕ Fin (r + 1)) (PowerSeries (integer v))),
        C * U = 0 → A = U * D → D * R ≠ 0 := by
  simp only [FinitelyGeneratedInterpolation, not_forall] at h
  obtain ⟨ℓ, u, hu, ⟨a, ha0, haV, hℓa⟩, hℓu, hno⟩ := h
  obtain ⟨L, hL⟩ := exists_latticeChain (v := v) ℓ
  obtain ⟨L', hL'⟩ := exists_latticeChain (v := v) fun j k => a⁻¹ * u j k
  have hL'' : ∀ j k, L'.row (j + 1) k = a⁻¹ * u j k := fun j k => by rw [hL']
  set F := L.series with hF
  set F' := L'.series with hF'
  set c : PowerSeries K := PowerSeries.C a with hcdef
  have hc : c ≠ 0 := by
    intro h0
    exact ha0 (by simpa [hcdef] using congrArg PowerSeries.constantCoeff h0)
  have hFa : ∀ p q, (c • F) p q ∈ integralSeries v := fun p q => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact L.C_mul_series_mem haV (fun k q => by rw [hL]; exact hℓa k q) p q
  have hF'a : ∀ p q, (c • F') p q ∈ integralSeries v := fun p q => by
    rw [Matrix.smul_apply, smul_eq_mul]
    refine L'.C_mul_series_mem haV (fun k q => ?_) p q
    rw [hL'', ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    exact hu k q
  set G := (c • F').transpose with hG
  have hGm : ∀ p q, G p q ∈ integralSeries v := fun p q => hF'a q p
  have hFG : ∀ p q, (F * G) p q ∈ integralSeries v := by
    refine L.series_mul_mem G (fun i n p q => L.basis_mul_mem
      (fun p q => (mem_integralSeries v).mp (hGm p q) n) (fun k q => ?_) i p q)
    let y : Matrix (Fin r) (Fin 1) K := Matrix.of fun p _ => a * ℓ k p
    have hy : ∀ p q, y p q ∈ integer v := fun p _ => hℓa k p
    have hyr : ∀ j q, Matrix.vecMul (L'.row (j + 1)) y q ∈ integer v := by
      intro j q
      have e : Matrix.vecMul (L'.row (j + 1)) y q = ∑ p, ℓ k p * u j p := by
        simp only [Matrix.vecMul, dotProduct, hL'', y, Matrix.of_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [show a⁻¹ * u j p * (a * ℓ k p) = (a⁻¹ * a) * (ℓ k p * u j p) by ring,
          inv_mul_cancel₀ ha0, one_mul]
      rw [e]
      exact hℓu k j
    have h1 := (mem_integralSeries v).mp (L'.series_mul_map_C_mem hy hyr q 0) n
    convert h1 using 1
    rw [hL, Matrix.mul_apply, map_sum]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, hG, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, y,
      Matrix.of_apply, hcdef, hF']
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  let Ak : Matrix (Fin r ⊕ Fin (r + 1)) (Fin r ⊕ Fin (r + 1)) (PowerSeries K) :=
    Matrix.fromBlocks (c • 1) G (c • F) (F * G)
  let Ck : Matrix (Fin (r + 1)) (Fin r ⊕ Fin (r + 1)) (PowerSeries K) :=
    Matrix.fromCols (-(c • F)) (c • 1)
  let Rk : Matrix (Fin r ⊕ Fin (r + 1)) (Fin (r + 1)) (PowerSeries K) :=
    Matrix.fromRows (-G) (c • 1)
  have hAk : ∀ i j, Ak i j ∈ integralSeries v := by
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact smul_one_mem haV i j
    · exact hGm i j
    · exact hFa i j
    · exact hFG i j
  have hCk : ∀ i j, Ck i j ∈ integralSeries v := by
    intro i j
    rcases j with j | j
    · exact neg_mem (hFa i j)
    · exact smul_one_mem haV i j
  have hRk : ∀ i j, Rk i j ∈ integralSeries v := by
    intro i j
    rcases i with i | i
    · exact neg_mem (hGm i j)
    · exact smul_one_mem haV i j
  have hCA : Ck * Ak = 0 := by
    simp only [Ck, Ak]
    rw [Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
      smul_neg, neg_add_cancel, Matrix.fromCols_zero]
  have hAR : Ak * Rk = 0 := by
    simp only [Ak, Rk]
    rw [Matrix.fromBlocks_mul_fromRows]
    simp only [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
      neg_add_cancel, Matrix.fromRows_zero]
  have hmapA : (liftMatrix Ak hAk).map (PowerSeries.map (integer v).subtype) = Ak :=
    map_liftMatrix Ak hAk
  have hmapC : (liftMatrix Ck hCk).map (PowerSeries.map (integer v).subtype) = Ck :=
    map_liftMatrix Ck hCk
  have hmapR : (liftMatrix Rk hRk).map (PowerSeries.map (integer v).subtype) = Rk :=
    map_liftMatrix Rk hRk
  have hblocks : ∀ {l : ℕ} (U : Matrix (Fin r ⊕ Fin (r + 1)) (Fin l) (PowerSeries (integer v)))
      (D : Matrix (Fin l) (Fin r ⊕ Fin (r + 1)) (PowerSeries (integer v))),
      liftMatrix Ak hAk = U * D →
      c • 1 = U.toRows₁.map (PowerSeries.map (integer v).subtype) *
          D.toCols₁.map (PowerSeries.map (integer v).subtype) ∧
        G = U.toRows₁.map (PowerSeries.map (integer v).subtype) *
          D.toCols₂.map (PowerSeries.map (integer v).subtype) ∧
        c • F = U.toRows₂.map (PowerSeries.map (integer v).subtype) *
          D.toCols₁.map (PowerSeries.map (integer v).subtype) ∧
        F * G = U.toRows₂.map (PowerSeries.map (integer v).subtype) *
          D.toCols₂.map (PowerSeries.map (integer v).subtype) := by
    intro l U D hUD
    have e := congrArg (fun M => M.map (PowerSeries.map (integer v).subtype)) hUD
    simp only [hmapA, Matrix.map_mul] at e
    rw [← Matrix.fromRows_toRows (U.map (PowerSeries.map (integer v).subtype)),
      ← Matrix.fromCols_toCols (D.map (PowerSeries.map (integer v).subtype)),
      Matrix.fromRows_mul_fromCols, toRows₁_map, toRows₂_map, toCols₁_map, toCols₂_map] at e
    exact Matrix.fromBlocks_inj.mp e
  have hcore := fun {l : ℕ} U U' D D₁ hUD hFU hDG =>
    hno (interpolation_of_factorization (l := l) ha0 L L' hL hL'' U U' D D₁ hUD hFU hDG)
  refine ⟨liftMatrix Ck hCk, liftMatrix Ak hAk, liftMatrix Rk hRk, ?_, ?_,
    ⟨Matrix.fromRows 1 F, Matrix.fromCols (c • 1) G, ?_⟩, ?_, ?_, ?_⟩
  · apply map_subtype_injective
    show (liftMatrix Ck hCk * liftMatrix Ak hAk).map (PowerSeries.map (integer v).subtype) =
      (0 : Matrix (Fin (r + 1)) (Fin r ⊕ Fin (r + 1)) (PowerSeries (integer v))).map
        (PowerSeries.map (integer v).subtype)
    rw [Matrix.map_mul, hmapC, hmapA, hCA,
      Matrix.map_zero _ (map_zero (PowerSeries.map (integer v).subtype))]
  · apply map_subtype_injective
    show (liftMatrix Ak hAk * liftMatrix Rk hRk).map (PowerSeries.map (integer v).subtype) =
      (0 : Matrix (Fin r ⊕ Fin (r + 1)) (Fin (r + 1)) (PowerSeries (integer v))).map
        (PowerSeries.map (integer v).subtype)
    rw [Matrix.map_mul, hmapA, hmapR, hAR,
      Matrix.map_zero _ (map_zero (PowerSeries.map (integer v).subtype))]
  · rw [hmapA, Matrix.fromRows_mul_fromCols, Matrix.one_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one]
  · intro s U D hCUD
    have e := congrArg (fun M => M.map (PowerSeries.map (integer v).subtype)) hCUD
    simp only [hmapC, Matrix.map_mul] at e
    have hsel : Ck * Matrix.fromRows (0 : Matrix (Fin r) (Fin (r + 1)) (PowerSeries K)) 1 =
        c • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (PowerSeries K)) := by
      simp only [Ck]
      rw [Matrix.fromCols_mul_fromRows, Matrix.mul_zero, zero_add, Matrix.smul_mul,
        Matrix.one_mul]
    rw [e, Matrix.mul_assoc] at hsel
    exact le_of_mul_eq_smul_one ha0 _ _ hsel
  · intro s U D hAUD
    by_contra hs
    obtain ⟨h1, h2, h3, h4⟩ := hblocks U D hAUD
    have hrs : r ≤ s := le_of_mul_eq_smul_one ha0 _ _ h1.symm
    have hsr : s = r := by omega
    have hinv : U.toRows₁.map (PowerSeries.map (integer v).subtype) *
        (PowerSeries.C a⁻¹ • D.toCols₁.map (PowerSeries.map (integer v).subtype)) = 1 := by
      rw [Matrix.mul_smul, ← h1, smul_smul, hcdef, ← map_mul, inv_mul_cancel₀ ha0, map_one,
        one_smul]
    have hinv' := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by simp [hsr])).mp hinv
    have hDU : D.toCols₁.map (PowerSeries.map (integer v).subtype) *
        U.toRows₁.map (PowerSeries.map (integer v).subtype) = c • 1 := by
      calc D.toCols₁.map (PowerSeries.map (integer v).subtype) *
            U.toRows₁.map (PowerSeries.map (integer v).subtype) =
            (c * PowerSeries.C a⁻¹) • (D.toCols₁.map (PowerSeries.map (integer v).subtype) *
              U.toRows₁.map (PowerSeries.map (integer v).subtype)) := by
            rw [hcdef, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_smul]
        _ = c • ((PowerSeries.C a⁻¹ • D.toCols₁.map (PowerSeries.map (integer v).subtype)) *
              U.toRows₁.map (PowerSeries.map (integer v).subtype)) := by
            rw [Matrix.smul_mul, smul_smul]
        _ = c • 1 := by rw [hinv']
    refine hcore U.toRows₁ U.toRows₂ D.toCols₁ D.toCols₂ h1.symm ?_ ?_
    · show F * U.toRows₁.map (PowerSeries.map (integer v).subtype) =
        U.toRows₂.map (PowerSeries.map (integer v).subtype)
      apply smul_cancel_of_ne_zero hc
      rw [← Matrix.smul_mul, h3, Matrix.mul_assoc, hDU, Matrix.mul_smul, Matrix.mul_one]
    · show D.toCols₁.map (PowerSeries.map (integer v).subtype) * G =
        c • D.toCols₂.map (PowerSeries.map (integer v).subtype)
      rw [h2, ← Matrix.mul_assoc, hDU, Matrix.smul_mul, Matrix.one_mul]
  · intro l U D hCU hAUD hDR
    obtain ⟨h1, h2, h3, h4⟩ := hblocks U D hAUD
    have eU := congrArg (fun M => M.map (PowerSeries.map (integer v).subtype)) hCU
    simp only [hmapC, Matrix.map_mul, Matrix.map_zero, map_zero] at eU
    rw [← Matrix.fromRows_toRows (U.map (PowerSeries.map (integer v).subtype)), toRows₁_map,
      toRows₂_map] at eU
    simp only [Ck] at eU
    rw [Matrix.fromCols_mul_fromRows, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul, neg_add_eq_zero] at eU
    have eD := congrArg (fun M => M.map (PowerSeries.map (integer v).subtype)) hDR
    simp only [hmapR, Matrix.map_mul, Matrix.map_zero, map_zero] at eD
    rw [← Matrix.fromCols_toCols (D.map (PowerSeries.map (integer v).subtype)), toCols₁_map,
      toCols₂_map] at eD
    simp only [Rk] at eD
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one,
      neg_add_eq_zero] at eD
    exact hcore U.toRows₁ U.toRows₂ D.toCols₁ D.toCols₂ h1.symm
      (smul_cancel_of_ne_zero hc eU) eD

end Witness

end B0176
