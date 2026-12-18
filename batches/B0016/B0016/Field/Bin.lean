module

public import B0016.Field.Irred

@[expose] public section

namespace B0016

open Polynomial Statements

def GF (d : ℕ) : Type := Bits d

def gf {d : ℕ} (x : Bits d) : GF d := x

instance (d : ℕ) : Fintype (GF d) := inferInstanceAs (Fintype (Bits d))

instance (d : ℕ) : DecidableEq (GF d) := inferInstanceAs (DecidableEq (Bits d))

theorem card_GF (d : ℕ) : Fintype.card (GF d) = 2 ^ d := by
  change Fintype.card (Fin d → Bool) = 2 ^ d
  simp

noncomputable def bitsPoly {d : ℕ} (a : Bits d) : (ZMod 2)[X] := listPoly (List.ofFn a)

noncomputable def toAdj (d : ℕ) (a : Bits d) : AdjoinRoot (modPoly d) :=
  AdjoinRoot.mk (modPoly d) (bitsPoly a)

theorem ext_of_lt {n j : ℕ} (x : Fin n → Bool) (h : j < n) : ext x j = x ⟨j, h⟩ := dite_eq_left h

theorem ext_of_ge {n j : ℕ} (x : Fin n → Bool) (h : n ≤ j) : ext x j = false :=
  dite_eq_right (by omega)

theorem coeff_bitsPoly {d : ℕ} (a : Bits d) (j : ℕ) : (bitsPoly a).coeff j = bitZ (ext a j) := by
  rw [bitsPoly, coeff_listPoly, getD_ofFn]

theorem bitsPoly_fadd {d : ℕ} (a b : Bits d) : bitsPoly (fadd d a b) = bitsPoly a + bitsPoly b := by
  ext j
  rw [coeff_add, coeff_bitsPoly, coeff_bitsPoly, coeff_bitsPoly, ← bitZ_xor]
  by_cases h : j < d
  · rw [ext_of_lt _ h, ext_of_lt _ h, ext_of_lt _ h]
    rfl
  · rw [ext_of_ge _ (by omega), ext_of_ge _ (by omega), ext_of_ge _ (by omega)]
    rfl

theorem bitsPoly_fzero (d : ℕ) : bitsPoly (fzero d) = 0 := by
  ext j
  rw [coeff_bitsPoly, coeff_zero]
  by_cases h : j < d
  · rw [ext_of_lt _ h]
    rfl
  · rw [ext_of_ge _ (by omega)]
    rfl

theorem bitsPoly_fone {d : ℕ} (hd : 1 ≤ d) : bitsPoly (fone d) = 1 := by
  ext j
  rw [coeff_bitsPoly, coeff_one]
  by_cases h : j < d
  · rw [ext_of_lt _ h]
    by_cases h0 : j = 0
    · simp [fone, h0, bitZ_true]
    · simp [fone, h0, bitZ_false]
  · rw [ext_of_ge _ (by omega), ite_eq_right (by omega), bitZ_false]

theorem bitsPoly_xtime {d : ℕ} (hd : 1 ≤ d) (r : Bits d) :
    bitsPoly (xtimeWith d (modulus d) r) =
      X * bitsPoly r + C (bitZ (ext r (d - 1))) * modPoly d := by
  ext j
  rw [coeff_add, coeff_C_mul, coeff_modPoly, coeff_bitsPoly]
  by_cases h : j < d
  · rw [ext_of_lt _ h]
    show bitZ ((decide (j ≠ 0) && ext r (j - 1)) ^^
      (ext r (d - 1) && (modulus d).getD j false)) = _
    rw [bitZ_xor, bitZ_and, bitZ_and]
    rcases j with _ | j
    · simp [bitZ_false]
    · simp [coeff_X_mul, coeff_bitsPoly, bitZ_true]
  · rw [ext_of_ge _ (by omega), bitZ_false]
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [coeff_X_mul, coeff_bitsPoly]
    rcases Nat.lt_or_ge j d with hj | hj
    · have hjd : j = d - 1 := by omega
      have hm : j + 1 = d := by omega
      rw [hm, modulus_getD_self, hjd, bitZ_true, mul_one]
      cases ext r (d - 1) <;> decide
    · rw [ext_of_ge _ hj, modulus_getD_gt d (j + 1) (by omega), bitZ_false, mul_zero, add_zero]

theorem toAdj_fadd (d : ℕ) (a b : Bits d) : toAdj d (fadd d a b) = toAdj d a + toAdj d b := by
  rw [toAdj, bitsPoly_fadd, map_add]
  rfl

theorem toAdj_fzero (d : ℕ) : toAdj d (fzero d) = 0 := by
  rw [toAdj, bitsPoly_fzero, map_zero]

theorem toAdj_fone {d : ℕ} (hd : 1 ≤ d) : toAdj d (fone d) = 1 := by
  rw [toAdj, bitsPoly_fone hd, map_one]

theorem toAdj_xtime {d : ℕ} (hd : 1 ≤ d) (r : Bits d) :
    toAdj d (xtimeWith d (modulus d) r) = AdjoinRoot.root (modPoly d) * toAdj d r := by
  rw [toAdj, bitsPoly_xtime hd, map_add, map_mul, map_mul, AdjoinRoot.mk_X]
  have h0 : AdjoinRoot.mk (modPoly d) (modPoly d) = 0 := AdjoinRoot.mk_self
  rw [h0, mul_zero, add_zero]
  rfl

theorem toAdj_fold {d : ℕ} (hd : 1 ≤ d) (a b : Bits d) (L : List (Fin d)) :
    toAdj d (L.foldr (fun k r => mat (fadd d (xtimeWith d (modulus d) r)
      (if b k then a else fzero d))) (fzero d)) =
      toAdj d a * AdjoinRoot.mk (modPoly d) (listPoly (L.map b)) := by
  induction L with
  | nil => simp [toAdj_fzero, listPoly_nil]
  | cons k L ih =>
    rw [List.foldr_cons, mat_eq, toAdj_fadd, toAdj_xtime hd, ih, List.map_cons, listPoly_cons,
      map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    cases b k
    · rw [ite_eq_right (by decide), toAdj_fzero, bitZ_false, map_zero]
      ring
    · rw [ite_eq_left rfl, bitZ_true, map_one]
      ring

theorem toAdj_fmul {d : ℕ} (hd : 1 ≤ d) (a b : Bits d) :
    toAdj d (fmul d a b) = toAdj d a * toAdj d b := by
  have h := toAdj_fold hd a b (List.finRange d)
  rw [← List.ofFn_eq_map] at h
  unfold fmul
  simp only
  rw [List.foldl_reverse]
  exact h

theorem toAdj_injective (d : ℕ) : Function.Injective (toAdj d) := by
  intro a b hab
  rw [toAdj, toAdj, AdjoinRoot.mk_eq_mk] at hab
  have hzr : bitsPoly a - bitsPoly b = 0 := by
    refine eq_zero_of_dvd_of_degree_lt hab ?_
    rw [degree_eq_natDegree (modulus_monic d).ne_zero, modulus_natDegree]
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_bitsPoly, coeff_bitsPoly, ext_of_ge a hm, ext_of_ge b hm, sub_self]
  funext i
  have hc := congrArg (fun q => q.coeff i) (sub_eq_zero.mp hzr)
  simp only [coeff_bitsPoly, ext_of_lt _ i.isLt] at hc
  exact bitZ_inj hc

theorem toAdj_surjective (d : ℕ) : Function.Surjective (toAdj d) := by
  intro y
  induction y using AdjoinRoot.induction_on with
  | ih q =>
    set q' := q %ₘ modPoly d with hq'
    have hdeg : q'.degree < d := by
      have := degree_modByMonic_lt q (modulus_monic d)
      rwa [degree_eq_natDegree (modulus_monic d).ne_zero, modulus_natDegree] at this
    refine ⟨fun i => decide (q'.coeff i = 1), ?_⟩
    have hp : bitsPoly (fun i : Fin d => decide (q'.coeff i = 1)) = q' := by
      ext j
      rw [coeff_bitsPoly]
      by_cases h : j < d
      · rw [ext_of_lt _ h, bitZ_decide]
      · rw [ext_of_ge _ (by omega), bitZ_false]
        have hj : (d : WithBot ℕ) ≤ j := by exact_mod_cast not_lt.mp h
        exact (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg hj)).symm
    rw [toAdj, hp, AdjoinRoot.mk_eq_mk]
    exact dvd_modByMonic_sub q (modPoly d)

instance (d : ℕ) [Fact (1 ≤ d)] : Fact (Irreducible (modPoly d)) :=
  ⟨modulus_irreducible Fact.out⟩

noncomputable def gfEquiv (d : ℕ) [Fact (1 ≤ d)] : GF d ≃ AdjoinRoot (modPoly d) :=
  Equiv.ofBijective (toAdj d) ⟨toAdj_injective d, toAdj_surjective d⟩

noncomputable instance instFieldGF (d : ℕ) [Fact (1 ≤ d)] : Field (GF d) :=
  letI e := gfEquiv d
  letI : Zero (GF d) := ⟨fzero d⟩
  letI : One (GF d) := ⟨fone d⟩
  letI : Add (GF d) := ⟨fadd d⟩
  letI : Mul (GF d) := ⟨fmul d⟩
  letI : Neg (GF d) := ⟨fun a => e.symm (-e a)⟩
  letI : Sub (GF d) := ⟨fun a b => e.symm (e a - e b)⟩
  letI : Inv (GF d) := ⟨fun a => e.symm (e a)⁻¹⟩
  letI : Div (GF d) := ⟨fun a b => e.symm (e a / e b)⟩
  letI : SMul ℕ (GF d) := ⟨fun n a => e.symm (n • e a)⟩
  letI : SMul ℤ (GF d) := ⟨fun n a => e.symm (n • e a)⟩
  letI : SMul ℚ≥0 (GF d) := ⟨fun n a => e.symm (n • e a)⟩
  letI : SMul ℚ (GF d) := ⟨fun n a => e.symm (n • e a)⟩
  letI : Pow (GF d) ℕ := ⟨fun a n => e.symm (e a ^ n)⟩
  letI : Pow (GF d) ℤ := ⟨fun a n => e.symm (e a ^ n)⟩
  letI : NatCast (GF d) := ⟨fun n => e.symm n⟩
  letI : IntCast (GF d) := ⟨fun n => e.symm n⟩
  letI : NNRatCast (GF d) := ⟨fun n => e.symm n⟩
  letI : RatCast (GF d) := ⟨fun n => e.symm n⟩
  Function.Injective.field e e.injective (toAdj_fzero d) (toAdj_fone Fact.out)
    (toAdj_fadd d) (toAdj_fmul Fact.out) (fun _ => e.apply_symm_apply _)
    (fun _ _ => e.apply_symm_apply _) (fun _ => e.apply_symm_apply _)
    (fun _ _ => e.apply_symm_apply _) (fun _ _ => e.apply_symm_apply _)
    (fun _ _ => e.apply_symm_apply _) (fun _ _ => e.apply_symm_apply _)
    (fun _ _ => e.apply_symm_apply _) (fun _ _ => e.apply_symm_apply _)
    (fun _ _ => e.apply_symm_apply _) (fun _ => e.apply_symm_apply _)
    (fun _ => e.apply_symm_apply _) (fun _ => e.apply_symm_apply _)
    (fun _ => e.apply_symm_apply _)

theorem fmul_eq {d : ℕ} [Fact (1 ≤ d)] (a b : GF d) : fmul d a b = a * b := rfl

def coordHom {d : ℕ} [Fact (1 ≤ d)] (i : Fin d) : GF d →+ ZMod 2 where
  toFun x := bitZ (x i)
  map_zero' := rfl
  map_add' x y := bitZ_xor (x i) (y i)

theorem bitZ_sum_apply {d m : ℕ} [Fact (1 ≤ d)] (f : Fin m → GF d) (i : Fin d) :
    bitZ ((∑ j, f j) i) = ∑ j, bitZ (f j i) :=
  map_sum (coordHom i) f Finset.univ

theorem bitZ_foldl {α : Type} (g : α → Bool) (L : List α) (b : Bool) :
    bitZ (L.foldl (fun acc k => acc ^^ g k) b) = bitZ b + (L.map fun k => bitZ (g k)).sum := by
  induction L generalizing b with
  | nil => simp
  | cons k L ih =>
    rw [List.foldl_cons, ih, bitZ_xor, List.map_cons, List.sum_cons]
    ring

theorem bitZ_xorSum {m : ℕ} (g : Fin m → Bool) :
    bitZ ((List.finRange m).foldl (fun acc k => acc ^^ g k) false) = ∑ k, bitZ (g k) := by
  rw [bitZ_foldl, bitZ_false, zero_add, Fin.sum_univ_def]

theorem bitZ_matVec {a b : ℕ} (M : Fin a → Fin b → Bool) (x : Fin b → Bool) (i : Fin a) :
    bitZ (matVec M x i) = ∑ k, bitZ (M i k) * bitZ (x k) := by
  have h := bitZ_xorSum (fun k => M i k && x k)
  simp only [bitZ_and] at h
  exact h

theorem bitZ_tag {n d : ℕ} (z : Fin n → Bits d) (x : Fin n → Bool) (k : Fin d) :
    bitZ (tag z x k) = ∑ i, bitZ (x i) * bitZ (z i k) := by
  have h := bitZ_xorSum (fun i => x i && z i k)
  simp only [bitZ_and] at h
  exact h

theorem gf_ext {d : ℕ} {x y : GF d} (h : ∀ i, bitZ (x i) = bitZ (y i)) : x = y :=
  funext fun i => bitZ_inj (h i)

theorem eq_sum_unit {d : ℕ} [Fact (1 ≤ d)] (a : Bits d) :
    gf a = ∑ k, (if a k then gf (fun l => decide (l = k)) else 0 : GF d) := by
  apply gf_ext
  intro i
  rw [bitZ_sum_apply, Finset.sum_eq_single i]
  · show bitZ (a i) = _
    cases h : a i
    · rw [ite_eq_right (by decide)]
      rfl
    · rw [ite_eq_left rfl]
      show bitZ true = bitZ (decide (i = i))
      rw [decide_eq_true rfl]
  · intro k _ hk
    cases a k
    · rw [ite_eq_right (by decide)]
      rfl
    · rw [ite_eq_left rfl]
      show bitZ (decide (i = k)) = 0
      rw [decide_eq_false (Ne.symm hk)]
      rfl
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem matVec_mulMat (d : ℕ) (t a : Bits d) : matVec (mulMat d t) a = fmul d t a := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · funext i
    exact i.elim0
  have : Fact (1 ≤ d) := ⟨hd⟩
  have key : gf (fmul d t a) =
      ∑ k, (if a k then gf (fmul d t (fun l => decide (l = k))) else 0 : GF d) := by
    rw [show gf (fmul d t a) = gf t * gf a from rfl, eq_sum_unit a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_ite, mul_zero]
    rfl
  funext i
  apply bitZ_inj
  rw [bitZ_matVec]
  have hi := congrArg (fun x : GF d => bitZ (x i)) key
  simp only [bitZ_sum_apply] at hi
  change _ = bitZ ((gf (fmul d t a)) i)
  rw [hi]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulMat_apply]
  cases a k
  · rw [ite_eq_right (by decide), bitZ_false, mul_zero]
    rfl
  · rw [ite_eq_left rfl, bitZ_true, mul_one]
    rfl

theorem tag_eq {n d : ℕ} [Fact (1 ≤ d)] (z : Fin n → GF d) (x : Fin n → Bool) :
    tag z x = ∑ i, if x i then z i else 0 := by
  apply gf_ext
  intro k
  rw [bitZ_sum_apply]
  refine (bitZ_tag z x k).trans (Finset.sum_congr rfl fun i _ => ?_)
  cases x i
  · rw [ite_eq_right (by decide), bitZ_false, zero_mul]
    rfl
  · rw [ite_eq_left rfl, bitZ_true, one_mul]

end B0016
