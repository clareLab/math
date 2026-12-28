module

public import B0176.Valuation.LatticeSeries
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Data.Fintype.Lattice

@[expose] public section

noncomputable section

namespace B0176

open Finset

universe u v

section Elementary

variable {R : Type*} [CommRing R] {n : ℕ}

def lastRowOffDiagonal (w : Fin (n + 1) → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun s t => if s = Fin.last n then (if t = Fin.last n then 0 else w t) else 0

theorem lastRowOffDiagonal_mul_self (w : Fin (n + 1) → R) :
    lastRowOffDiagonal w * lastRowOffDiagonal w = 0 := by
  ext s t
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = Fin.last n <;> simp [lastRowOffDiagonal, hu]

theorem one_add_lastRowOffDiagonal_last (w : Fin (n + 1) → R) (hw : w (Fin.last n) = 1)
    (t : Fin (n + 1)) : (1 + lastRowOffDiagonal w) (Fin.last n) t = w t := by
  by_cases ht : t = Fin.last n
  · subst ht
    simp [lastRowOffDiagonal, hw]
  · simp [lastRowOffDiagonal, ht, Ne.symm ht]

theorem one_add_lastRowOffDiagonal_mul_one_sub (w : Fin (n + 1) → R) :
    (1 + lastRowOffDiagonal w) * (1 - lastRowOffDiagonal w) = 1 := by
  rw [add_mul, one_mul, mul_sub, mul_one, lastRowOffDiagonal_mul_self]
  abel

theorem submatrix_one_mul {m : Type*} (σ : Equiv.Perm (Fin (n + 1)))
    (Y : Matrix (Fin (n + 1)) m R) :
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R).submatrix σ id * Y = Y.submatrix σ id := by
  ext s c
  simp [Matrix.mul_apply, Matrix.one_apply]

end Elementary

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

theorem appendRow_mul_mem {r s : ℕ} {B : Matrix (Fin r) (Fin r) K} {w : Fin r → K}
    {y : Matrix (Fin r) (Fin s) K} :
    (∀ p q, (appendRow B w * y) p q ∈ integer v) ↔
      (∀ p q, (B * y) p q ∈ integer v) ∧ ∀ q, Matrix.vecMul w y q ∈ integer v := by
  rw [appendRow_mul]
  constructor
  · intro h
    exact ⟨fun p q => by simpa using h (Fin.castSucc p) q, fun q => by simpa using h (Fin.last r) q⟩
  · rintro ⟨h1, h2⟩ p q
    refine Fin.lastCases ?_ (fun p => ?_) p
    · simpa using h2 q
    · simpa using h1 p q

theorem exists_vecMul_eq_zero {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin r) K) :
    ∃ z : Fin (r + 1) → K, z ≠ 0 ∧ Matrix.vecMul z M = 0 := by
  let M' : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
    Matrix.of fun s t => Fin.lastCases 0 (fun q => M s q) t
  have hdet : M'.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.last r) (fun s => by simp [M'])
  obtain ⟨z, hz, hzM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  refine ⟨z, hz, funext fun q => ?_⟩
  have h := congrFun hzM (Fin.castSucc q)
  simpa [M', Matrix.vecMul, dotProduct] using h

theorem exists_pivot {n : ℕ} (z : Fin (n + 1) → K) (hz : z ≠ 0) :
    ∃ p, z p ≠ 0 ∧ ∀ s, z s * (z p)⁻¹ ∈ integer v := by
  obtain ⟨p, hp⟩ := Finite.exists_min fun s => v (z s)
  have hp0 : z p ≠ 0 := by
    intro h0
    apply hz
    funext s
    have h := hp s
    rw [h0, v.map_zero, top_le_iff, AddValuation.top_iff] at h
    exact h
  refine ⟨p, hp0, fun s => ?_⟩
  show 0 ≤ v (z s * (z p)⁻¹)
  refine nonneg_of_le_mul v (y := z p) ((v.ne_top_iff).mpr hp0) ?_
  rw [inv_mul_cancel_right₀ hp0]
  exact hp s

theorem exists_transition {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (w : Fin r → K) :
    ∃ (B' : Matrix (Fin r) (Fin r) K) (T N : Matrix (Fin (r + 1)) (Fin (r + 1)) (integer v)),
      N * T = 1 ∧ T.map (integer v).subtype * appendRow B' 0 = appendRow B w := by
  set M := appendRow B w
  obtain ⟨z, hz, hzM⟩ := exists_vecMul_eq_zero M
  obtain ⟨p, hp0, hpV⟩ := exists_pivot (v := v) z hz
  let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap p (Fin.last r)
  let wV : Fin (r + 1) → integer v := fun s => ⟨z (σ s) * (z p)⁻¹, hpV _⟩
  have hwlast : wV (Fin.last r) = 1 :=
    Subtype.ext (by simp [wV, σ, mul_inv_cancel₀ hp0])
  let P : Matrix (Fin (r + 1)) (Fin (r + 1)) (integer v) :=
    (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (integer v)).submatrix σ id
  let E := 1 + lastRowOffDiagonal wV
  let N := E * P
  let T := P * (1 - lastRowOffDiagonal wV)
  have hPP : P * P = 1 := by
    rw [submatrix_one_mul, Matrix.submatrix_submatrix]
    refine Matrix.ext fun s t => ?_
    show (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (integer v))
      (Equiv.swap p (Fin.last r) (Equiv.swap p (Fin.last r) s)) t = _
    rw [Equiv.swap_apply_self]
  have hNT : N * T = 1 := by
    simp only [N, T, E]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P P, hPP, Matrix.one_mul,
      one_add_lastRowOffDiagonal_mul_one_sub]
  have hTN : T * N = 1 := mul_eq_one_comm.mp hNT
  have hNM : ∀ c, (N.map (integer v).subtype * M) (Fin.last r) c = 0 := by
    intro c
    have hP : P.map (integer v).subtype =
        (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) K).submatrix σ id := by
      refine Matrix.ext fun s t => ?_
      simp only [P, Matrix.map_apply, Matrix.submatrix_apply, Matrix.one_apply, id]
      split_ifs <;> rfl
    have hmap : N.map (integer v).subtype =
        E.map (integer v).subtype * (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) K).submatrix σ id := by
      rw [← hP]
      exact Matrix.map_mul
    rw [hmap, Matrix.mul_assoc, submatrix_one_mul, Matrix.mul_apply]
    have hE : ∀ t, E.map (integer v).subtype (Fin.last r) t = z (σ t) * (z p)⁻¹ := by
      intro t
      show (((1 + lastRowOffDiagonal wV) (Fin.last r) t : integer v) : K) = _
      rw [one_add_lastRowOffDiagonal_last wV hwlast]
    simp only [hE, Matrix.submatrix_apply, id]
    rw [show (∑ t, z (σ t) * (z p)⁻¹ * M (σ t) c) = ∑ s, z s * (z p)⁻¹ * M s c from
      Equiv.sum_comp σ (fun s => z s * (z p)⁻¹ * M s c)]
    have h := congrFun hzM c
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h
    calc ∑ s, z s * (z p)⁻¹ * M s c = (z p)⁻¹ * ∑ s, z s * M s c := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = 0 := by rw [h, mul_zero]
  refine ⟨Matrix.of fun q c => (N.map (integer v).subtype * M) (Fin.castSucc q) c, T, N, hNT, ?_⟩
  have happ : appendRow (Matrix.of fun q c => (N.map (integer v).subtype * M) (Fin.castSucc q) c)
      0 = N.map (integer v).subtype * M := by
    refine Matrix.ext fun s c => ?_
    refine Fin.lastCases ?_ (fun q => ?_) s
    · simp only [appendRow, Matrix.of_apply, Fin.lastCases_last, Pi.zero_apply]
      exact (hNM c).symm
    · simp only [appendRow, Matrix.of_apply, Fin.lastCases_castSucc]
  rw [happ, ← Matrix.mul_assoc, ← Matrix.map_mul, hTN, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul]

theorem exists_latticeChain {r : ℕ} (ℓ : ℕ → Fin r → K) :
    ∃ L : LatticeChain v r, ∀ k, L.row (k + 1) = ℓ k := by
  choose next T N hNT hT using fun (B : Matrix (Fin r) (Fin r) K) (w : Fin r → K) =>
    exists_transition (v := v) B w
  let basis : ℕ → Matrix (Fin r) (Fin r) K := fun i => Nat.rec 1 (fun k B => next B (ℓ k)) i
  let row : ℕ → Fin r → K := fun
    | 0 => 0
    | k + 1 => ℓ k
  let L : LatticeChain v r :=
    { basis := basis
      row := row
      transition := fun i => T (basis i) (ℓ i)
      inverse := fun i => N (basis i) (ℓ i)
      basis_zero := rfl
      inverse_mul := fun i => hNT _ _
      transition_mul := fun i => hT _ _ }
  exact ⟨L, fun k => rfl⟩

namespace LatticeChain

variable {r : ℕ} (L : LatticeChain v r)

theorem mem_of_basis_mul_mem {s : ℕ} {y : Matrix (Fin r) (Fin s) K} {i : ℕ}
    (h : ∀ p q, (L.basis i * y) p q ∈ integer v) :
    (∀ p q, y p q ∈ integer v) ∧
      ∀ k < i, ∀ q, Matrix.vecMul (L.row (k + 1)) y q ∈ integer v := by
  induction i with
  | zero =>
    refine ⟨fun p q => by simpa [L.basis_zero] using h p q, fun k hk => absurd hk (by omega)⟩
  | succ i ih =>
    have h' : ∀ p q, (appendRow (L.basis i) (L.row (i + 1)) * y) p q ∈ integer v := by
      intro p q
      rw [← L.transition_mul, Matrix.mul_assoc]
      refine mul_mem_integer v (fun a b => ((L.transition i) a b).2) (fun a b => ?_) p q
      rw [appendRow_mul]
      refine Fin.lastCases ?_ (fun j => ?_) a
      · simp
      · simpa using h j b
    obtain ⟨hB, hw⟩ := appendRow_mul_mem.mp h'
    obtain ⟨hy, hk⟩ := ih hB
    refine ⟨hy, fun k hk' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
    · exact hk k hk'
    · exact hw

theorem basis_mul_mem {s : ℕ} {y : Matrix (Fin r) (Fin s) K} (hy : ∀ p q, y p q ∈ integer v)
    (hrow : ∀ k q, Matrix.vecMul (L.row (k + 1)) y q ∈ integer v) (i : ℕ) (p : Fin r)
    (q : Fin s) : (L.basis i * y) p q ∈ integer v := by
  induction i generalizing p q with
  | zero => simpa [L.basis_zero] using hy p q
  | succ i ih =>
    have e : appendRow (L.basis (i + 1)) 0 = (L.inverse i).map (integer v).subtype *
        appendRow (L.basis i) (L.row (i + 1)) := by
      rw [← L.transition_mul, ← Matrix.mul_assoc, ← Matrix.map_mul, L.inverse_mul,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
    have h2 : ∀ p q, (appendRow (L.basis (i + 1)) 0 * y) p q ∈ integer v := by
      intro p q
      rw [e, Matrix.mul_assoc]
      refine mul_mem_integer v (fun a b => ((L.inverse i) a b).2) (fun a b => ?_) p q
      exact appendRow_mul_mem.mpr ⟨fun a b => ih a b, hrow i⟩ a b
    exact (appendRow_mul_mem.mp h2).1 p q

theorem series_mul_map_C_mem {s : ℕ} {y : Matrix (Fin r) (Fin s) K}
    (hy : ∀ p q, y p q ∈ integer v)
    (hrow : ∀ k q, Matrix.vecMul (L.row (k + 1)) y q ∈ integer v) (p : Fin (r + 1))
    (q : Fin s) : (L.series * y.map PowerSeries.C) p q ∈ integralSeries v := by
  refine L.series_mul_mem _ (fun i n a b => ?_) p q
  by_cases hn : n = 0
  · subst hn
    have hy0 : (y.map PowerSeries.C).map (PowerSeries.coeff 0) = y := by
      ext a b
      simp
    rw [hy0]
    exact L.basis_mul_mem hy hrow i a b
  · have hy0 : (y.map PowerSeries.C).map (PowerSeries.coeff n) = 0 := by
      ext a b
      simp [PowerSeries.coeff_C, hn]
    rw [hy0, Matrix.mul_zero]
    exact zero_mem _

end LatticeChain

end B0176
