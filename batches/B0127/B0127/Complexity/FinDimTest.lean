module

public import B0127.Complexity.Descriptors
public import B0127.Complexity.LevelTest
public import B0127.Complexity.PolyMatrixCode

@[expose] public section

namespace B0127

open B0060.Statements FreeStarAlgebra Primrec Polynomial
open scoped Matrix

noncomputable def signedEval {𝒜 : Type*} [Ring 𝒜] (x : Gen → 𝒜) (p : Poly Gen) : 𝒜 :=
  (p.map fun t => (-1 : 𝒜) ^ (t.1 / 2) * (t.2.map x).prod).sum

theorem signedEval_cons {𝒜 : Type*} [Ring 𝒜] (x : Gen → 𝒜) (t : ℕ × List Gen) (p : Poly Gen) :
    signedEval x (t :: p) = (-1 : 𝒜) ^ (t.1 / 2) * (t.2.map x).prod + signedEval x p := by
  simp [signedEval]

theorem map_signedEval {𝒜 ℬ F : Type*} [Ring 𝒜] [Ring ℬ] [FunLike F 𝒜 ℬ] [RingHomClass F 𝒜 ℬ]
    (φ : F) (x : Gen → 𝒜) (p : Poly Gen) :
    φ (signedEval x p) = signedEval (fun g => φ (x g)) p := by
  induction p with
  | nil => simp [signedEval]
  | cons t p ih =>
    rw [signedEval_cons, signedEval_cons, map_add, ih, map_mul, map_pow, map_neg, map_one,
      map_list_prod, List.map_map]
    rfl

theorem polyEval_eq_signedEval {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (x : Gen → 𝒜) (p : Poly Gen)
    (hp : ∀ t ∈ p, t.1 = 0 ∨ t.1 = 2) : polyEval x p = signedEval x p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rw [polyEval_cons, signedEval_cons, ih fun t' ht' => hp t' (List.mem_cons_of_mem _ ht')]
    rcases hp t List.mem_cons_self with h | h
    · rw [h]
      simp
    · rw [h]
      simp [Complex.I_sq]

theorem relPoly_coeff (c : Statements.StructCode) (d : RelDesc) :
    ∀ t ∈ c.relPoly d, t.1 = 0 ∨ t.1 = 2 := by
  rcases d with g | l | ⟨R, ts, ss⟩ | ⟨R, ts, i, j, a, b⟩
  · simp [Statements.StructCode.relPoly]
  · intro t ht
    simp only [Statements.StructCode.relPoly, List.mem_append, List.mem_map,
      List.mem_singleton] at ht
    rcases ht with ⟨a, -, rfl⟩ | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp [Statements.StructCode.relPoly]
  · simp [Statements.StructCode.relPoly]

theorem commPoly_coeff (g g' : Gen) : ∀ t ∈ commPoly g g', t.1 = 0 ∨ t.1 = 2 := by
  simp [commPoly]

theorem list_prod_map_smul_comm {R 𝒜 : Type*} [CommRing R] [Ring 𝒜] [Algebra R 𝒜] (a : R)
    (f : Gen → 𝒜) (w : List Gen) :
    (w.map fun g => a • f g).prod = a ^ w.length • (w.map f).prod := by
  induction w with
  | nil => simp
  | cons g w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
      smul_mul_smul_comm, pow_succ']

namespace PolyCode

def herm (M : PolyCode) : PolyCode := M ++ transpose M

def wordCode (N : ℕ) (H : Gen → PolyCode) (w : List Gen) : PolyCode :=
  w.foldr (fun g acc => mul N (H g) acc) (one N)

def polyCode (N Δ K : ℕ) (H : Gen → PolyCode) (p : Poly Gen) : PolyCode :=
  p.flatMap fun t => rep (Δ ^ (K - t.2.length)) (sign (t.1 / 2) (wordCode N H t.2))

def expBound (m : PolyCode) : ℕ := (m.map fun t => t.2.2.2).sum

def sgnPart (m : PolyCode) (D s n d p : ℕ) : ℕ :=
  (m.map fun t => if (t.1 + s * t.2.2.2) % 2 = p then n ^ t.2.2.2 * d ^ (D - t.2.2.2) else 0).sum

def signCheck (m : PolyCode) (a b : ℕ × ℕ) (d : ℕ) : Bool :=
  (decide (sgnPart m (expBound m) a.1 a.2 d 0 < sgnPart m (expBound m) a.1 a.2 d 1) &&
    decide (sgnPart m (expBound m) b.1 b.2 d 1 < sgnPart m (expBound m) b.1 b.2 d 0)) ||
  (decide (sgnPart m (expBound m) a.1 a.2 d 1 < sgnPart m (expBound m) a.1 a.2 d 0) &&
    decide (sgnPart m (expBound m) b.1 b.2 d 0 < sgnPart m (expBound m) b.1 b.2 d 1))

section Lemmas

variable {R : Type*} [CommRing R] {N : ℕ} {z : R}

theorem val_herm (M : PolyCode) : val N z (herm M) = val N z M + (val N z M)ᵀ := by
  rw [herm, val_append, val_transpose]

theorem val_wordCode (H : Gen → PolyCode) (w : List Gen) :
    val N z (wordCode N H w) = (w.map fun g => val N z (H g)).prod := by
  induction w with
  | nil => exact val_one
  | cons g w ih => rw [wordCode, List.foldr_cons, ← wordCode, val_mul, ih, List.map_cons,
      List.prod_cons]

theorem neg_one_pow_mul (s : ℕ) (P : Matrix (Fin N) (Fin N) R) :
    (-1 : Matrix (Fin N) (Fin N) R) ^ s * P = (-1 : R) ^ s • P := by
  rw [show (-1 : Matrix (Fin N) (Fin N) R) ^ s =
      algebraMap R (Matrix (Fin N) (Fin N) R) ((-1 : R) ^ s) by
    rw [map_pow, map_neg, map_one], ← Algebra.smul_def]

theorem val_polyCode {Δ K : ℕ} {d : R} (hΔ : (Δ : R) * d = 1) (H : Gen → PolyCode)
    (p : Poly Gen) (hK : ∀ t ∈ p, t.2.length ≤ K) :
    val N z (polyCode N Δ K H p) = (Δ : R) ^ K • signedEval (fun g => d • val N z (H g)) p := by
  induction p with
  | nil => simp [polyCode, signedEval, val_nil]
  | cons t p ih =>
    rw [polyCode, List.flatMap_cons, val_append, ← polyCode,
      ih fun t' ht' => hK t' (List.mem_cons_of_mem _ ht'), val_rep, val_sign, val_wordCode,
      signedEval_cons, smul_add, list_prod_map_smul_comm, mul_smul_comm, neg_one_pow_mul]
    congr 1
    have hle := hK t List.mem_cons_self
    have e : ((Δ ^ (K - t.2.length) : ℕ) : R) = (Δ : R) ^ K * d ^ t.2.length := by
      rw [Nat.cast_pow]
      conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow, hΔ, one_pow,
        mul_one]
    rw [e, mul_smul]

theorem sval_eq_sgnPart {D : ℕ} (m : PolyCode) (hD : ∀ t ∈ m, t.2.2.2 ≤ D) (s n d : ℕ)
    (hd : 0 < d) :
    (d : ℝ) ^ D * sval ((-1 : ℝ) ^ s * n / d) m =
      (sgnPart m D s n d 0 : ℝ) - sgnPart m D s n d 1 := by
  induction m with
  | nil => simp [sval, sgnPart]
  | cons t m ih =>
    rw [sval_cons, mul_add, ih fun t' ht' => hD t' (List.mem_cons_of_mem _ ht')]
    simp only [sgnPart, List.map_cons, List.sum_cons, Nat.cast_add]
    have hle := hD t List.mem_cons_self
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have key : (d : ℝ) ^ D * ((-1 : ℝ) ^ t.1 * ((-1 : ℝ) ^ s * n / d) ^ t.2.2.2) =
        (-1 : ℝ) ^ (t.1 + s * t.2.2.2) * ((n : ℝ) ^ t.2.2.2 * (d : ℝ) ^ (D - t.2.2.2)) := by
      rw [div_pow, mul_pow, ← pow_mul, pow_add]
      conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add]
      field_simp
    rw [key]
    rcases Nat.mod_two_eq_zero_or_one (t.1 + s * t.2.2.2) with h | h
    · rw [(Nat.even_iff.mpr h).neg_one_pow, ite_eq_left h, ite_eq_right (by omega)]
      push_cast
      ring
    · rw [(Nat.odd_iff.mpr h).neg_one_pow, ite_eq_right (by omega), ite_eq_left h]
      push_cast
      ring

theorem le_expBound {m : PolyCode} {t : ℕ × ℕ × ℕ × ℕ} (ht : t ∈ m) : t.2.2.2 ≤ expBound m :=
  List.le_sum_of_mem (List.mem_map_of_mem ht)

end Lemmas

theorem primrec_herm : Primrec herm :=
  (list_append.comp Primrec.id primrec_transpose).of_eq fun _ => rfl

theorem primrec_expBound : Primrec expBound :=
  (list_sum (list_map Primrec.id (snd.comp (snd.comp (snd.comp snd))).to₂)).of_eq fun _ => rfl

theorem primrec_sgnPart : Primrec fun x : PolyCode × ℕ × ℕ × ℕ × ℕ × ℕ =>
    sgnPart x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have hc : PrimrecPred fun y : (PolyCode × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      (y.2.1 + y.1.2.2.1 * y.2.2.2.2) % 2 = y.1.2.2.2.2.2 :=
    Primrec.primrecPred (primrec_decide_eq (nat_mod.comp (nat_add.comp (fst.comp snd)
      (nat_mul.comp (fst.comp (snd.comp (snd.comp fst))) (snd.comp (snd.comp (snd.comp snd)))))
        (const 2)) (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))))
  have hv : Primrec fun y : (PolyCode × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      y.1.2.2.2.1 ^ y.2.2.2.2 * y.1.2.2.2.2.1 ^ (y.1.2.1 - y.2.2.2.2) :=
    nat_mul.comp (primrec_pow.comp (fst.comp (snd.comp (snd.comp (snd.comp fst))))
      (snd.comp (snd.comp (snd.comp snd))))
      (primrec_pow.comp (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst)))))
        (nat_sub.comp (fst.comp (snd.comp fst)) (snd.comp (snd.comp (snd.comp snd)))))
  exact (list_sum (list_map fst (Primrec.ite hc hv (const 0)).to₂)).of_eq fun _ => rfl

theorem primrec_signCheck : Primrec fun x : PolyCode × (ℕ × ℕ) × (ℕ × ℕ) × ℕ =>
    signCheck x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hm := (fst : Primrec fun x : PolyCode × (ℕ × ℕ) × (ℕ × ℕ) × ℕ => x.1)
  have hD := primrec_expBound.comp hm
  have hd := snd.comp (snd.comp (snd : Primrec fun x : PolyCode × (ℕ × ℕ) × (ℕ × ℕ) × ℕ => x.2))
  have hpart : ∀ {f : PolyCode × (ℕ × ℕ) × (ℕ × ℕ) × ℕ → ℕ × ℕ}, Primrec f → ∀ p : ℕ,
      Primrec fun x : PolyCode × (ℕ × ℕ) × (ℕ × ℕ) × ℕ =>
        sgnPart x.1 (expBound x.1) (f x).1 (f x).2 x.2.2.2 p :=
    fun hf p => primrec_sgnPart.comp (Primrec.pair hm (Primrec.pair hD (Primrec.pair
      (fst.comp hf) (Primrec.pair (snd.comp hf) (Primrec.pair hd (const p))))))
  have ha := fst.comp (snd : Primrec fun x : PolyCode × (ℕ × ℕ) × (ℕ × ℕ) × ℕ => x.2)
  have hb := fst.comp (snd.comp (snd : Primrec fun x : PolyCode × (ℕ × ℕ) × (ℕ × ℕ) × ℕ => x.2))
  exact (Primrec.or.comp
    (Primrec.and.comp (primrec_decide_lt (hpart ha 0) (hpart ha 1))
      (primrec_decide_lt (hpart hb 1) (hpart hb 0)))
    (Primrec.and.comp (primrec_decide_lt (hpart ha 1) (hpart ha 0))
      (primrec_decide_lt (hpart hb 0) (hpart hb 1)))).of_eq fun _ => rfl

end PolyCode

end B0127
