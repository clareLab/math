module

public import B0127.Complexity.Enumeration
public import B0127.Complexity.MatrixCode
public import B0127.Complexity.PiTwo

@[expose] public section

namespace B0127

open B0060.Statements FreeStarAlgebra Primrec
open scoped Matrix

noncomputable def polyEval {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (x : Gen → 𝒜) (p : Poly Gen) : 𝒜 :=
  (p.map fun t => Complex.I ^ t.1 • (t.2.map x).prod).sum

theorem polyEval_cons {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (x : Gen → 𝒜) (t : ℕ × List Gen)
    (p : Poly Gen) :
    polyEval x (t :: p) = Complex.I ^ t.1 • (t.2.map x).prod + polyEval x p := by
  simp [polyEval]

theorem map_val_eq_polyEval {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
    (π : FreeStarAlgebra Gen →⋆ₐ[ℂ] 𝒜) (p : Poly Gen) :
    π p.val = polyEval (fun g => π (gen g)) p := by
  rw [Poly.val, map_list_sum, List.map_map, polyEval]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [Function.comp_apply, map_smul, map_word]

theorem list_prod_map_smul {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (a : ℂ) (f : Gen → 𝒜)
    (w : List Gen) : (w.map fun g => a • f g).prod = a ^ w.length • (w.map f).prod := by
  induction w with
  | nil => simp
  | cons g w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
      smul_mul_smul_comm, pow_succ']

theorem natPow_eq (b e : ℕ) : (fun x => x * b)^[e] 1 = b ^ e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [Function.iterate_succ_apply', ih, pow_succ]

theorem primrec_pow : Primrec₂ fun b e : ℕ => b ^ e :=
  (nat_iterate snd (const 1) (nat_mul.comp snd (fst.comp fst)).to₂).of_eq fun x =>
    natPow_eq x.1 x.2

namespace MatCode

def herm (M : MatCode) : MatCode := M ++ star M

def wordCode (N : ℕ) (H : Gen → MatCode) (w : List Gen) : MatCode :=
  w.foldr (fun g acc => mul N (H g) acc) (one N)

def deg (p : Poly Gen) : ℕ := (p.map fun t => t.2.length).sum

def polyCode (N Δ K : ℕ) (H : Gen → MatCode) (p : Poly Gen) : MatCode :=
  p.flatMap fun t => rep (Δ ^ (K - t.2.length)) (unit t.1 (wordCode N H t.2))

def powCode (N k : ℕ) (S : MatCode) : MatCode := (fun acc => mul N S acc)^[k] (one N)

def normSqLeB (N Δ K m : ℕ) (Q : MatCode) : Bool :=
  decide (m * count N 0 (mul N (star Q) Q) ≤ N * Δ ^ (2 * K) + m * count N 2 (mul N (star Q) Q))

def normSqGeB (N Δ K h : ℕ) (Q : MatCode) : Bool :=
  decide (N * Δ ^ (2 * K) + h * count N 2 (mul N (star Q) Q) ≤ h * count N 0 (mul N (star Q) Q))

def normB (N Δ h j : ℕ) (H : MatCode) : Bool :=
  decide (N ^ 4 * count N 0 (powCode N (2 ^ (j + 1)) (mul N (star H) H)) ≤
    (h * Δ) ^ (2 ^ (j + 2)) + N ^ 4 * count N 2 (powCode N (2 ^ (j + 1)) (mul N (star H) H)))

variable {N : ℕ}

theorem valM_herm (M : MatCode) : valM N (herm M) = valM N M + (valM N M)ᴴ := by
  rw [herm, valM_append, valM_star]

theorem valM_wordCode (H : Gen → MatCode) (w : List Gen) :
    valM N (wordCode N H w) = (w.map fun g => valM N (H g)).prod := by
  induction w with
  | nil => exact valM_one
  | cons g w ih => rw [wordCode, List.foldr_cons, ← wordCode, valM_mul, ih, List.map_cons,
      List.prod_cons]

theorem le_deg {p : Poly Gen} {t : ℕ × List Gen} (ht : t ∈ p) : t.2.length ≤ deg p :=
  List.le_sum_of_mem (List.mem_map_of_mem ht)

theorem valM_polyCode {Δ K : ℕ} (hΔ : (Δ : ℂ) ≠ 0) (H : Gen → MatCode) (p : Poly Gen)
    (hK : ∀ t ∈ p, t.2.length ≤ K) : valM N (polyCode N Δ K H p) =
      (Δ : ℂ) ^ K • polyEval (fun g => (Δ : ℂ)⁻¹ • valM N (H g)) p := by
  induction p with
  | nil => simp [polyCode, polyEval, valM_nil]
  | cons t p ih =>
    rw [polyCode, List.flatMap_cons, valM_append, ← polyCode,
      ih fun t' ht' => hK t' (List.mem_cons_of_mem _ ht'), valM_rep, valM_unit, valM_wordCode,
      polyEval_cons, smul_add, list_prod_map_smul]
    congr 1
    have hs : ((Δ ^ (K - t.2.length) : ℕ) : ℂ) = (Δ : ℂ) ^ K * ((Δ : ℂ)⁻¹) ^ t.2.length := by
      rw [Nat.cast_pow, pow_sub₀ _ hΔ (hK t List.mem_cons_self), inv_pow]
    rw [hs, mul_smul, smul_comm (((Δ : ℂ)⁻¹) ^ t.2.length) (Complex.I ^ t.1)]

theorem valM_powCode (k : ℕ) (S : MatCode) : valM N (powCode N k S) = (valM N S) ^ k := by
  induction k with
  | zero => exact valM_one
  | succ k ih => rw [powCode, Function.iterate_succ_apply', ← powCode, valM_mul, ih, pow_succ']

theorem count_sub_count {Q : MatCode} {A : Matrix (Fin N) (Fin N) ℂ} (hQ : valM N Q = A) :
    (count N 0 (mul N (star Q) Q) : ℝ) - count N 2 (mul N (star Q) Q) =
      (Matrix.trace (Aᴴ * A)).re := by
  rw [← re_trace_valM, valM_mul, valM_star, hQ]

theorem re_trace_smul_conjTranspose (r : ℕ) (E : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.trace (((r : ℂ) • E)ᴴ * ((r : ℂ) • E))).re =
      (r : ℝ) ^ 2 * (Matrix.trace (Eᴴ * E)).re := by
  rw [Matrix.conjTranspose_smul, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_natCast, Complex.mul_re]
  simp [sq]

theorem normSqLeB_iff {Δ K m : ℕ} (hN : 0 < N) (hΔ : 0 < Δ) (hm : 0 < m) {Q : MatCode}
    {E : Matrix (Fin N) (Fin N) ℂ} (hQ : valM N Q = (Δ : ℂ) ^ K • E) :
    normSqLeB N Δ K m Q = true ↔ hsNormSq (toM.symm E) ≤ 1 / m := by
  have key := count_sub_count hQ
  rw [show ((Δ : ℂ) ^ K) = ((Δ ^ K : ℕ) : ℂ) by push_cast; rfl, re_trace_smul_conjTranspose]
    at key
  push_cast at key
  rw [normSqLeB, decide_eq_true_iff, ← Nat.cast_le (α := ℝ), hsNormSq_toM_symm]
  push_cast
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hΔ' : (0 : ℝ) < (Δ : ℝ) ^ K := by positivity
  rw [div_le_div_iff₀ hN' hm', one_mul]
  set T := (Matrix.trace (Eᴴ * E)).re
  have e : ((Δ : ℝ) ^ (2 * K)) = ((Δ : ℝ) ^ K) ^ 2 := by rw [pow_mul']
  rw [e]
  constructor
  · intro hh
    have h1 : (m : ℝ) * (((Δ : ℝ) ^ K) ^ 2 * T) ≤ N * ((Δ : ℝ) ^ K) ^ 2 := by
      rw [← key]; linarith
    have h2 : (T * m) * ((Δ : ℝ) ^ K) ^ 2 ≤ N * ((Δ : ℝ) ^ K) ^ 2 := by linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  · intro hh
    have h2 : (T * m) * ((Δ : ℝ) ^ K) ^ 2 ≤ N * ((Δ : ℝ) ^ K) ^ 2 :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    have h1 : (m : ℝ) * ((count N 0 (mul N (star Q) Q) : ℝ) - count N 2 (mul N (star Q) Q)) ≤
        N * ((Δ : ℝ) ^ K) ^ 2 := by rw [key]; linarith
    linarith

theorem normSqGeB_iff {Δ K h : ℕ} (hN : 0 < N) (hΔ : 0 < Δ) (hh : 0 < h) {Q : MatCode}
    {E : Matrix (Fin N) (Fin N) ℂ} (hQ : valM N Q = (Δ : ℂ) ^ K • E) :
    normSqGeB N Δ K h Q = true ↔ 1 / h ≤ hsNormSq (toM.symm E) := by
  have key := count_sub_count hQ
  rw [show ((Δ : ℂ) ^ K) = ((Δ ^ K : ℕ) : ℂ) by push_cast; rfl, re_trace_smul_conjTranspose]
    at key
  push_cast at key
  rw [normSqGeB, decide_eq_true_iff, ← Nat.cast_le (α := ℝ), hsNormSq_toM_symm]
  push_cast
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  rw [div_le_div_iff₀ hh' hN', one_mul]
  set T := (Matrix.trace (Eᴴ * E)).re
  have e : ((Δ : ℝ) ^ (2 * K)) = ((Δ : ℝ) ^ K) ^ 2 := by rw [pow_mul']
  rw [e]
  constructor
  · intro h0
    have h1 : N * ((Δ : ℝ) ^ K) ^ 2 ≤ (h : ℝ) * (((Δ : ℝ) ^ K) ^ 2 * T) := by
      rw [← key]; linarith
    have h2 : N * ((Δ : ℝ) ^ K) ^ 2 ≤ (T * h) * ((Δ : ℝ) ^ K) ^ 2 := by linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  · intro h0
    have h2 : N * ((Δ : ℝ) ^ K) ^ 2 ≤ (T * h) * ((Δ : ℝ) ^ K) ^ 2 :=
      mul_le_mul_of_nonneg_right h0 (by positivity)
    have h1 : N * ((Δ : ℝ) ^ K) ^ 2 ≤
        (h : ℝ) * ((count N 0 (mul N (star Q) Q) : ℝ) - count N 2 (mul N (star Q) Q)) := by
      rw [key]; linarith
    linarith

theorem normB_iff {Δ h j : ℕ} (hΔ : 0 < Δ) (H : MatCode) :
    normB N Δ h j H = true ↔ (N : ℝ) ^ 4 * (Matrix.trace
      ((((Δ : ℂ)⁻¹ • valM N H)ᴴ * ((Δ : ℂ)⁻¹ • valM N H)) ^ (2 ^ (j + 1)))).re ≤
        (h : ℝ) ^ (2 ^ (j + 2)) := by
  have hΔ' : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have e1 : (((Δ : ℂ)⁻¹ • valM N H)ᴴ * ((Δ : ℂ)⁻¹ • valM N H)) ^ (2 ^ (j + 1)) =
      (((Δ : ℝ)⁻¹ ^ (2 ^ (j + 2)) : ℝ) : ℂ) • ((valM N H)ᴴ * valM N H) ^ (2 ^ (j + 1)) := by
    rw [Matrix.conjTranspose_smul, smul_mul_smul_comm, smul_pow, Complex.star_def, map_inv₀,
      Complex.conj_natCast, ← pow_two, ← pow_mul, show 2 * 2 ^ (j + 1) = 2 ^ (j + 2) by ring]
    push_cast
    rfl
  have e2 := re_trace_valM (N := N) (powCode N (2 ^ (j + 1)) (mul N (star H) H))
  rw [valM_powCode, valM_mul, valM_star] at e2
  rw [e1, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, e2, normB, decide_eq_true_iff,
    ← Nat.cast_le (α := ℝ)]
  push_cast
  have hp : (0 : ℝ) < (Δ : ℝ) ^ (2 ^ (j + 2)) := by positivity
  have e3 : ((h : ℝ) * Δ) ^ (2 ^ (j + 2)) = (h : ℝ) ^ (2 ^ (j + 2)) * (Δ : ℝ) ^ (2 ^ (j + 2)) :=
    mul_pow _ _ _
  rw [e3, inv_pow]
  set A := (count N 0 (powCode N (2 ^ (j + 1)) (mul N (star H) H)) : ℝ)
  set B := (count N 2 (powCode N (2 ^ (j + 1)) (mul N (star H) H)) : ℝ)
  set P := (Δ : ℝ) ^ (2 ^ (j + 2))
  rw [show (N : ℝ) ^ 4 * (P⁻¹ * (A - B)) = ((N : ℝ) ^ 4 * (A - B)) / P by field_simp,
    div_le_iff₀ hp]
  constructor <;> intro h0 <;> linarith

end MatCode

end B0127
