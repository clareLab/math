module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import B0100.SL2.Predicates

@[expose] public section

namespace B0100

open Matrix

theorem allBelow_eq_true (f : Nat → Bool) (n : Nat) :
    allBelow f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    change (f n && allBelow f n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h2 i hi
      · exact h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem sumBelow_eq (f : Nat → Int) (n : Nat) :
    sumBelow f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumBelow f n + f n = _
    rw [ih, Finset.sum_range_succ]

theorem matCode_digits {a b c d : ℕ} (ha : a < 29) (hb : b < 29) (hc : c < 29) (hd : d < 29) :
    matCode a b c d % 29 = a ∧ matCode a b c d / 29 % 29 = b ∧
      matCode a b c d / 841 % 29 = c ∧ matCode a b c d / 24389 % 29 = d ∧
      matCode a b c d < 707281 := by
  unfold matCode
  omega

def encode (g : SpecialLinearGroup (Fin 2) (ZMod 29)) : ℕ :=
  matCode (g.1 0 0).val (g.1 0 1).val (g.1 1 0).val (g.1 1 1).val

theorem encode_digits (g : SpecialLinearGroup (Fin 2) (ZMod 29)) :
    encode g % 29 = (g.1 0 0).val ∧ encode g / 29 % 29 = (g.1 0 1).val ∧
      encode g / 841 % 29 = (g.1 1 0).val ∧ encode g / 24389 % 29 = (g.1 1 1).val ∧
      encode g < 707281 :=
  matCode_digits (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _)

theorem encode_injective : Function.Injective encode := by
  intro g h hgh
  obtain ⟨a1, b1, c1, d1, -⟩ := encode_digits g
  obtain ⟨a2, b2, c2, d2, -⟩ := encode_digits h
  rw [hgh] at a1 b1 c1 d1
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact ZMod.val_injective _ (a1.symm.trans a2)
  · exact ZMod.val_injective _ (b1.symm.trans b2)
  · exact ZMod.val_injective _ (c1.symm.trans c2)
  · exact ZMod.val_injective _ (d1.symm.trans d2)

theorem val_mul_add (x y z w : ZMod 29) :
    (x * y + z * w).val = (x.val * y.val + z.val * w.val) % 29 := by
  rw [ZMod.val_add, ZMod.val_mul, ZMod.val_mul, ← Nat.add_mod]

theorem encode_mul (g h : SpecialLinearGroup (Fin 2) (ZMod 29)) :
    encode (g * h) = mulCode (encode g) (encode h) := by
  obtain ⟨a1, b1, c1, d1, -⟩ := encode_digits g
  obtain ⟨a2, b2, c2, d2, -⟩ := encode_digits h
  simp only [mulCode, a1, b1, c1, d1, a2, b2, c2, d2]
  simp only [encode, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    val_mul_add]

theorem encode_inv (g : SpecialLinearGroup (Fin 2) (ZMod 29)) :
    encode g⁻¹ = invCode (encode g) := by
  obtain ⟨a1, b1, c1, d1, -⟩ := encode_digits g
  simp only [invCode, a1, b1, c1, d1]
  simp only [encode, SpecialLinearGroup.SL2_inv_expl, SpecialLinearGroup.coe_mk, of_apply,
    cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, ZMod.neg_val']

theorem encode_one : encode 1 = identityCode := by decide

theorem natCast_val_eq (x : ZMod 29) : ((x.val : ℕ) : ZMod 29) = x := ZMod.natCast_zmod_val x

theorem codeValid_encode (g : SpecialLinearGroup (Fin 2) (ZMod 29)) :
    codeValid (encode g) = true := by
  obtain ⟨a1, b1, c1, d1, hlt⟩ := encode_digits g
  have hd : encode g / 24389 = (g.1 1 1).val := by
    rw [← d1]
    omega
  simp only [codeValid, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, a1, b1, c1, hd]
  refine ⟨hlt, ?_⟩
  have hdet := SpecialLinearGroup.det_coe g
  rw [det_fin_two] at hdet
  have hb : (g.1 0 1).val * (g.1 1 0).val ≤ 841 :=
    le_trans (Nat.mul_le_mul (Nat.le_of_lt_succ (ZMod.val_lt (g.1 0 1)))
      (Nat.le_of_lt_succ (ZMod.val_lt (g.1 1 0)))) (by norm_num)
  have key : (((g.1 0 0).val * (g.1 1 1).val + 841 - (g.1 0 1).val * (g.1 1 0).val : ℕ) :
      ZMod 29) = 1 := by
    rw [Nat.cast_sub (le_trans hb (Nat.le_add_left _ _)), Nat.cast_add, Nat.cast_mul,
      Nat.cast_mul, natCast_val_eq, natCast_val_eq, natCast_val_eq, natCast_val_eq]
    have h841 : ((841 : ℕ) : ZMod 29) = 0 := by decide
    rw [h841, add_zero, hdet]
  have hf : Fact (1 < 29) := ⟨by norm_num⟩
  have := congrArg ZMod.val key
  rwa [ZMod.val_natCast, ZMod.val_one] at this

def entryMatrix (c : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod 29) :=
  !![((c % 29 : ℕ) : ZMod 29), ((c / 29 % 29 : ℕ) : ZMod 29);
    ((c / 841 % 29 : ℕ) : ZMod 29), ((c / 24389 % 29 : ℕ) : ZMod 29)]

theorem det_entryMatrix {c : ℕ} (h : codeValid c = true) : (entryMatrix c).det = 1 := by
  simp only [codeValid, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨hlt, hdet⟩ := h
  have hd : c / 24389 % 29 = c / 24389 := by omega
  rw [entryMatrix, det_fin_two_of, hd]
  have hb : c / 29 % 29 * (c / 841 % 29) ≤ 841 :=
    le_trans (Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)))
      (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)))) (by norm_num)
  have key := congrArg (fun n : ℕ => (n : ZMod 29)) hdet
  simp only [ZMod.natCast_mod, Nat.cast_one] at key
  rw [Nat.cast_sub (le_trans hb (Nat.le_add_left _ _))] at key
  push_cast at key
  have h841 : (841 : ZMod 29) = 0 := by decide
  rw [h841, add_zero] at key
  simpa [ZMod.natCast_mod] using key

noncomputable def ofCode (c : ℕ) : SpecialLinearGroup (Fin 2) (ZMod 29) :=
  if h : codeValid c = true then SpecialLinearGroup.mk (entryMatrix c) (det_entryMatrix h) else 1

theorem encode_ofCode {c : ℕ} (h : codeValid c = true) : encode (ofCode c) = c := by
  have hlt : c < 707281 := by
    simp only [codeValid, Bool.and_eq_true, Nat.blt_eq] at h
    exact h.1
  simp only [ofCode, h, ↓reduceDIte, encode, SpecialLinearGroup.coe_mk, entryMatrix, of_apply,
    cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, ZMod.val_natCast]
  unfold matCode
  omega

def CodeIn (U : Subgroup (SpecialLinearGroup (Fin 2) (ZMod 29))) (c : ℕ) : Prop :=
  ∃ g ∈ U, encode g = c

variable {U V : Subgroup (SpecialLinearGroup (Fin 2) (ZMod 29))}

theorem codeIn_encode_iff (g : SpecialLinearGroup (Fin 2) (ZMod 29)) :
    CodeIn U (encode g) ↔ g ∈ U :=
  ⟨fun ⟨_, hg', he⟩ => encode_injective he ▸ hg', fun hg => ⟨g, hg, rfl⟩⟩

theorem CodeIn.mul {c c' : ℕ} (h : CodeIn U c) (h' : CodeIn U c') : CodeIn U (mulCode c c') := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g * g', U.mul_mem hg hg', encode_mul g g'⟩

theorem CodeIn.inv {c : ℕ} (h : CodeIn U c) : CodeIn U (invCode c) := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, U.inv_mem hg, encode_inv g⟩

theorem codeIn_identity : CodeIn U identityCode := ⟨1, U.one_mem, encode_one⟩

theorem CodeIn.mono {c : ℕ} (hUV : U ≤ V) (h : CodeIn U c) : CodeIn V c := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g, hUV hg, rfl⟩

theorem codeIn_ofCode {c : ℕ} (h : codeValid c = true) (hU : ofCode c ∈ U) : CodeIn U c :=
  ⟨ofCode c, hU, encode_ofCode h⟩

end B0100
