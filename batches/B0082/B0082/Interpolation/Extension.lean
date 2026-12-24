module

public import B0082.Interpolation.Products

@[expose] public section

namespace B0082

open MvPolynomial Matrix

variable {F : Type*} [Field F] [Fintype F] {m : ℕ}

local notation "A" => MvPolynomial (Fin 2) F

structure IsFrobeniusInvolution (F : Type*) [Field F] [Fintype F] (h : ℕ) : Prop where
  pos : 0 < h
  mul_self_eq_card : h * h = Fintype.card F
  add_pow : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h
  add_pow_mvPolynomial : ∀ a b : MvPolynomial (Fin 2) F, (a + b) ^ h = a ^ h + b ^ h
  add_pow_card_pow : ∀ k (a b : MvPolynomial (Fin 2) F),
    (a + b) ^ Fintype.card F ^ k = a ^ Fintype.card F ^ k + b ^ Fintype.card F ^ k
  pow_pow : ∀ a : F, (a ^ h) ^ h = a

noncomputable def coordinates {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) (Truncated R m)) : Fin 2 × Fin 2 × Fin m → R :=
  fun c => Truncated.coeff c.2.2 (M c.1 c.2.1)

noncomputable def indicatorProduct (δ : Fin 2 × Fin 2 × Fin m → F)
    (c : Fin 2 × Fin 2 × Fin m → A) : A :=
  ∏ k, (1 - (c k - C (δ k)) ^ (Fintype.card F - 1))

open Classical in
theorem eval_indicatorProduct (δ : Fin 2 × Fin 2 × Fin m → F) (c : Fin 2 × Fin 2 × Fin m → A)
    (v : Fin 2 → F) :
    eval v (indicatorProduct δ c) = if (fun k => eval v (c k)) = δ then 1 else 0 := by
  classical
  simp only [indicatorProduct, map_prod, map_sub, map_one, map_pow, eval_C]
  split_ifs with hc
  · refine Finset.prod_eq_one fun k _ => ?_
    rw [← hc, sub_self, zero_pow (by have := Fintype.one_lt_card (α := F); omega), sub_zero]
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.2 hk), sub_self]

theorem indicatorProduct_sub_mem (δ : Fin 2 × Fin 2 × Fin m → F)
    {c c' : Fin 2 × Fin 2 × Fin m → A} {J : Ideal A} (h : ∀ k, c k - c' k ∈ J) :
    indicatorProduct δ c - indicatorProduct δ c' ∈ J := by
  rw [← Ideal.Quotient.eq]
  simp only [indicatorProduct, map_prod, map_sub, map_one, map_pow]
  congr 1
  funext k
  rw [Ideal.Quotient.eq.2 (h k)]

theorem shift_indicatorProduct (i : Fin 2) (t : F) (δ : Fin 2 × Fin 2 × Fin m → F)
    (c : Fin 2 × Fin 2 × Fin m → A) :
    shift i t (indicatorProduct δ c) = indicatorProduct δ (fun k => shift i t (c k)) := by
  simp only [indicatorProduct, map_prod, map_sub, map_one, map_pow, shift_C]

theorem coordinates_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) (Truncated R m)) (k : Fin 2 × Fin 2 × Fin m) :
    coordinates ((Truncated.map f).mapMatrix M) k = f (coordinates M k) :=
  Truncated.coeff_map f _ _

omit [Fintype F] in
theorem coordinates_injective {M M' : Matrix (Fin 2) (Fin 2) (Truncated F m)}
    (h : coordinates M = coordinates M') : M = M' := by
  ext a b
  exact Truncated.ext fun k hk => congrFun h (a, b, ⟨k, hk⟩)

section Interpolant

variable [hm : Fact (1 < m)]

noncomputable def liftMatrix (g : CongruenceElement F m) : Matrix (Fin 2) (Fin 2) (Truncated A m) :=
  (Truncated.map (C : F →+* A)).mapMatrix (elementMatrix g)

omit [Fintype F] in
theorem liftMatrix_mul (g g' : CongruenceElement F m) :
    liftMatrix (g * g') = liftMatrix g * liftMatrix g' := by
  simp only [liftMatrix, elementMatrix, Subgroup.coe_mul, Units.val_mul, map_mul]

omit [Fintype F] in
theorem liftMatrix_unipotentRow (h : ℕ) (t : F) :
    liftMatrix (unipotentRow (m := m) h t) =
      ((upperAt h (C t) : GL (Fin 2) (Truncated A m)) : Matrix (Fin 2) (Fin 2) _) :=
  upperAt_map _ h t

omit [Fintype F] in
theorem liftMatrix_unipotentColumn (t : F) :
    liftMatrix (unipotentColumn (m := m) t) =
      ((lowerAt (C t) : GL (Fin 2) (Truncated A m)) : Matrix (Fin 2) (Fin 2) _) :=
  lowerAt_map _ t

omit [Fintype F] in
theorem map_shift_liftMatrix (i : Fin 2) (t : F) (g : CongruenceElement F m) :
    (Truncated.map (shift i t).toRingHom).mapMatrix (liftMatrix g) = liftMatrix g := by
  ext a b
  simp only [liftMatrix, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact Truncated.ext fun k _ => by
    rw [Truncated.coeff_map, Truncated.coeff_map]
    exact shift_C i t _

omit [Fintype F] in
theorem map_eval_liftMatrix (g : CongruenceElement F m) :
    (Truncated.map (MvPolynomial.eval (0 : Fin 2 → F))).mapMatrix (liftMatrix g) =
      elementMatrix g := by
  ext a b
  simp only [liftMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Truncated.map_map]
  rw [show (MvPolynomial.eval (0 : Fin 2 → F)).comp C = RingHom.id F from RingHom.ext eval_C,
    Truncated.map_id]

noncomputable def interpolant (h P K : ℕ) (δ g : CongruenceElement F m) : F :=
  eval (evalPoint 0 (-(levelOneMap h g).1) (-(levelOneMap h g).2))
    (truncation P (indicatorProduct (coordinates (elementMatrix δ))
      (coordinates (liftMatrix g * ((telescopeProduct F m h K : GL (Fin 2) (Truncated A m)) :
        Matrix (Fin 2) (Fin 2) (Truncated A m))))))

omit [Field F] [Fintype F] in
theorem evalPoint_swap (u v : F) : evalPoint 0 u v = evalPoint 1 v u := by
  funext k
  fin_cases k <;> rfl

omit [Fintype F] in
theorem coordinates_sub_mem {J : Ideal A} (g : CongruenceElement F m)
    {W W' : Matrix (Fin 2) (Fin 2) (Truncated A m)}
    (hW : ∀ a b, (W - W') a b ∈ Truncated.coeffIdeal J) (k : Fin 2 × Fin 2 × Fin m) :
    coordinates (liftMatrix g * W) k - coordinates (liftMatrix g * W') k ∈ J := by
  simp only [coordinates]
  rw [← Truncated.coeff_sub, ← Matrix.sub_apply, ← Matrix.mul_sub]
  refine (Truncated.mem_coeffIdeal.1 ?_) _
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hW l _)

variable {h : ℕ} (hfrobF : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h)
  (hfrob : ∀ a b : MvPolynomial (Fin 2) F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
  (hfrobQ : ∀ k (a b : MvPolynomial (Fin 2) F), (a + b) ^ Fintype.card F ^ k =
    a ^ Fintype.card F ^ k +
    b ^ Fintype.card F ^ k)
  (hinv : ∀ a : F, (a ^ h) ^ h = a) (hq : h * h = Fintype.card F)

include hfrobF hfrob hh hfrobQ hinv hq

omit hfrobF hfrob hfrobQ hinv hq in
open Classical in
theorem interpolant_of_levelOneMap_eq_zero {P K : ℕ} (hP : 0 < P) (δ δ' : CongruenceElement F m)
    (hδ' : levelOneMap h δ' = 0) : interpolant h P K δ δ' = if δ' = δ then 1 else 0 := by
  classical
  have hev : evalPoint (0 : Fin 2) (-(levelOneMap h δ').1) (-(levelOneMap h δ').2) = 0 := by
    rw [hδ']
    funext k
    simp [evalPoint]
  rw [interpolant, hev, eval_zero, constantCoeff_eq, coeff_truncation, ite_eq_left ⟨hP, hP⟩,
    ← constantCoeff_eq, ← eval_zero, eval_indicatorProduct]
  have hc : (fun k => eval (0 : Fin 2 → F) (coordinates (liftMatrix δ' *
      ((telescopeProduct F m h K : GL (Fin 2) (Truncated A m)) :
        Matrix (Fin 2) (Fin 2) (Truncated A m))) k)) = coordinates (elementMatrix δ') := by
    funext k
    rw [← coordinates_map, map_mul, map_eval_liftMatrix, ← coe_glMap,
      glMap_eval_telescopeProduct hh, Units.val_one, Matrix.mul_one]
  rw [hc]
  by_cases hd : δ' = δ
  · subst hd
    simp
  · rw [ite_eq_right (fun h' => hd (Subtype.ext (Units.ext (coordinates_injective h')))),
      ite_eq_right hd]

omit hfrobF hfrobQ hinv hq hm in
theorem isBoundedMatrix_productRow (K : ℕ) :
    IsBoundedMatrix (2 * h) 0 1 0 ((productRow F m h K : GL (Fin 2) (Truncated A m)) :
      Matrix (Fin 2) (Fin 2) (Truncated A m)) := by
  induction K with
  | zero => exact IsBoundedMatrix.one
  | succ K ih =>
    rw [productRow, Units.val_mul]
    simpa using (isBoundedMatrix_factorRowConj hfrob hh K).mul ih

omit hfrobF hfrob hh hfrobQ hinv hm in
theorem isBoundedMatrix_productColumn (K : ℕ) :
    IsBoundedMatrix (2 * h) 1 0 0 ((productColumn F m h K : GL (Fin 2) (Truncated A m)) :
      Matrix (Fin 2) (Fin 2) (Truncated A m)) := by
  induction K with
  | zero => exact IsBoundedMatrix.one
  | succ K ih =>
    rw [productColumn, Units.val_mul]
    simpa using (isBoundedMatrix_factorColumnConj hq K).mul ih

omit hfrobF hfrob hh hfrobQ hinv hq hm in
theorem isBounded_indicatorProduct {d : ℕ} {i j : Fin 2} {E : ℤ} (hE : 0 ≤ E)
    (δ : Fin 2 × Fin 2 × Fin m → F) {c : Fin 2 × Fin 2 × Fin m → A}
    (hc : ∀ k, IsBounded d i j E (c k)) :
    IsBounded d i j ((Finset.univ : Finset (Fin 2 × Fin 2 × Fin m)).card *
      ((Fintype.card F - 1 : ℕ) * E)) (indicatorProduct δ c) := by
  refine IsBounded.prod _ fun k _ => ?_
  refine (IsBounded.one.mono (by positivity)).sub ?_
  exact ((hc k).sub ((IsBounded.C _).mono hE)).pow _

omit hq in
theorem interpolant_row_mem {P K : ℕ} (hP0 : 0 < P)
    (hEP : ((Finset.univ : Finset (Fin 2 × Fin 2 × Fin m)).card *
      ((Fintype.card F - 1 : ℕ) * ((h : ℤ) * 1)) : ℤ) < P)
    (hPt : ∀ t : F, t ^ P = t) (hPfrob : ∀ x y : A, (x + y) ^ P = x ^ P + y ^ P)
    (hPK : P ≤ Fintype.card F ^ K * h) (δ g : CongruenceElement F m)
    (hg : (levelOneMap h g).1 = 0) :
    (fun t => interpolant h P K δ (g * unipotentRow h t)) ∈ reedSolomonCode F (2 * h) := by
  set W' := ((productRow F m h K * upperAt h (X 0) : GL (Fin 2) (Truncated A m)) :
    Matrix (Fin 2) (Fin 2) (Truncated A m)) with hW'
  have hpos : ∀ t, levelOneMap h (g * unipotentRow h t) = (t, (levelOneMap h g).2) := by
    intro t
    rw [levelOneMap_mul hfrobF, levelOneMap_unipotentRow, hinv]
    ext
    · simp [hg]
    · simp
  have hshift : ∀ t, (fun k => shift 0 t (coordinates (liftMatrix g * W') k)) =
      coordinates (liftMatrix (g * unipotentRow h t) * W') := by
    intro t
    funext k
    calc shift 0 t (coordinates (liftMatrix g * W') k)
        = coordinates ((Truncated.map (shift 0 t).toRingHom).mapMatrix
            (liftMatrix g * W')) k := (coordinates_map _ _ _).symm
      _ = coordinates (liftMatrix g * (((upperAt h (C t) : GL (Fin 2) (Truncated A m)) :
            Matrix (Fin 2) (Fin 2) (Truncated A m)) * W')) k := by
          rw [map_mul, map_shift_liftMatrix, hW', ← coe_glMap,
            glMap_shift_rowInterpolant hfrob hh hfrobQ, Units.val_mul]
      _ = coordinates (liftMatrix (g * unipotentRow h t) * W') k := by
          rw [liftMatrix_mul, liftMatrix_unipotentRow, Matrix.mul_assoc]
  have key : ∀ t, interpolant h P K δ (g * unipotentRow h t) =
      eval (evalPoint 0 (-t) (-(levelOneMap h g).2)) (truncation P (shift 0 t
        (indicatorProduct (coordinates (elementMatrix δ)) (coordinates (liftMatrix g * W'))))) := by
    intro t
    rw [interpolant, hpos, shift_indicatorProduct, hshift]
    congr 1
    refine truncation_eq_of_sub_mem (indicatorProduct_sub_mem _ fun k => ?_)
    rw [← neg_sub]
    exact neg_mem (coordinates_sub_mem _ (rowInterpolant_sub_telescopeProduct hfrob hh hPK) k)
  rw [show (fun t => interpolant h P K δ (g * unipotentRow h t)) = _ from funext key]
  refine truncation_shift_mem_reedSolomonCode (i := 0) (j := 1) (by decide) hP0 hEP hPt hPfrob
    _ (isBounded_indicatorProduct (by positivity) _ fun k => ?_)
  have hX : IsBounded (2 * h) 0 1 1 (X 0 : A) := by
    simpa using IsBounded.X_pow_left (F := F) (d := 2 * h) (i := 0) (j := 1) (by decide) 1
  have hM := (IsBoundedMatrix.map_C (d := 2 * h) (i := 0) (j := 1) (elementMatrix g)).mul
    ((isBoundedMatrix_productRow hfrob hh K).mul
      (isBoundedMatrix_upperAt (m := m) (h := h) zero_le_one hX))
  exact ((hM k.1 k.2.1) k.2.2).mono (le_of_eq (by ring))

omit hfrob hinv in
theorem interpolant_column_mem {P K : ℕ} (hP0 : 0 < P)
    (hEP : ((Finset.univ : Finset (Fin 2 × Fin 2 × Fin m)).card *
      ((Fintype.card F - 1 : ℕ) * (1 : ℤ)) : ℤ) < P)
    (hPt : ∀ t : F, t ^ P = t) (hPfrob : ∀ x y : A, (x + y) ^ P = x ^ P + y ^ P)
    (hPK : P ≤ Fintype.card F ^ K) (δ g : CongruenceElement F m) (hg : (levelOneMap h g).2 = 0) :
    (fun t => interpolant h P K δ (g * unipotentColumn t)) ∈ reedSolomonCode F (2 * h) := by
  set W'' := ((productColumn F m h K * lowerAt (X 1) : GL (Fin 2) (Truncated A m)) :
    Matrix (Fin 2) (Fin 2) (Truncated A m)) with hW''
  have hpos : ∀ t, levelOneMap h (g * unipotentColumn t) = ((levelOneMap h g).1, t) := by
    intro t
    rw [levelOneMap_mul hfrobF, levelOneMap_unipotentColumn hh]
    ext
    · simp
    · simp [hg]
  have hshift : ∀ t, (fun k => shift 1 t (coordinates (liftMatrix g * W'') k)) =
      coordinates (liftMatrix (g * unipotentColumn t) * W'') := by
    intro t
    funext k
    calc shift 1 t (coordinates (liftMatrix g * W'') k)
        = coordinates ((Truncated.map (shift 1 t).toRingHom).mapMatrix
            (liftMatrix g * W'')) k := (coordinates_map _ _ _).symm
      _ = coordinates (liftMatrix g * (((lowerAt (C t) : GL (Fin 2) (Truncated A m)) :
            Matrix (Fin 2) (Fin 2) (Truncated A m)) * W'')) k := by
          rw [map_mul, map_shift_liftMatrix, hW'', ← coe_glMap,
            glMap_shift_columnInterpolant hfrobQ, Units.val_mul]
      _ = coordinates (liftMatrix (g * unipotentColumn t) * W'') k := by
          rw [liftMatrix_mul, liftMatrix_unipotentColumn, Matrix.mul_assoc]
  have key : ∀ t, interpolant h P K δ (g * unipotentColumn t) =
      eval (evalPoint 1 (-t) (-(levelOneMap h g).1)) (truncation P (shift 1 t
        (indicatorProduct (coordinates (elementMatrix δ))
          (coordinates (liftMatrix g * W''))))) := by
    intro t
    rw [interpolant, hpos, evalPoint_swap, shift_indicatorProduct, hshift]
    congr 1
    refine truncation_eq_of_sub_mem (indicatorProduct_sub_mem _ fun k => ?_)
    rw [← neg_sub]
    exact neg_mem (coordinates_sub_mem _ (columnInterpolant_sub_telescopeProduct hPK) k)
  rw [show (fun t => interpolant h P K δ (g * unipotentColumn t)) = _ from funext key]
  refine truncation_shift_mem_reedSolomonCode (i := 1) (j := 0) (by decide) hP0 hEP hPt hPfrob
    _ (isBounded_indicatorProduct zero_le_one _ fun k => ?_)
  have hY : IsBounded (2 * h) 1 0 1 (X 1 : A) := by
    simpa using IsBounded.X_pow_left (F := F) (d := 2 * h) (i := 1) (j := 0) (by decide) 1
  have hM := (IsBoundedMatrix.map_C (d := 2 * h) (i := 1) (j := 0) (elementMatrix g)).mul
    ((isBoundedMatrix_productColumn hq K).mul (isBoundedMatrix_lowerAt (m := m) zero_le_one hY))
  exact ((hM k.1 k.2.1) k.2.2).mono (le_of_eq (by ring))

omit hfrobF hfrob hh hfrobQ hinv hq in
open Classical in
theorem exists_interpolant (hF : IsFrobeniusInvolution F h) (δ : CongruenceElement F m) :
    ∃ f : CongruenceElement F m → F,
      (∀ g, (fun t => f (g * unipotentRow h t)) ∈ reedSolomonCode F (2 * h)) ∧
      (∀ g, (fun t => f (g * unipotentColumn t)) ∈ reedSolomonCode F (2 * h)) ∧
      ∀ δ', levelOneMap h δ' = 0 → f δ' = if δ' = δ then 1 else 0 := by
  obtain ⟨hh, hq, hfrobF, hfrob, hfrobQ, hinv⟩ := hF
  set N := (Finset.univ : Finset (Fin 2 × Fin 2 × Fin m)).card * ((Fintype.card F - 1) * h)
    with hN
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hP0 : 0 < Fintype.card F ^ (N + 1) := pow_pos (by omega) _
  have hlt : N < Fintype.card F ^ (N + 1) :=
    (Nat.lt_succ_self N).trans (Nat.lt_pow_self (n := N + 1) (by omega))
  have hltZ : (N : ℤ) < ((Fintype.card F ^ (N + 1) : ℕ) : ℤ) := by exact_mod_cast hlt
  have hcardRow : ((Finset.univ : Finset (Fin 2 × Fin 2 × Fin m)).card *
      ((Fintype.card F - 1 : ℕ) * ((h : ℤ) * 1)) : ℤ) < ((Fintype.card F ^ (N + 1) : ℕ) : ℤ) := by
    refine lt_of_le_of_lt (le_of_eq ?_) hltZ
    rw [hN]
    push_cast
    ring
  have hcardColumn : ((Finset.univ : Finset (Fin 2 × Fin 2 × Fin m)).card *
      ((Fintype.card F - 1 : ℕ) * (1 : ℤ)) : ℤ) < ((Fintype.card F ^ (N + 1) : ℕ) : ℤ) := by
    refine lt_of_le_of_lt ?_ hltZ
    rw [hN]
    have h1 : (1 : ℤ) ≤ h := by exact_mod_cast hh
    have h0 : (0 : ℤ) ≤ ((Fintype.card F - 1 : ℕ) : ℤ) := by positivity
    have h2 : (0 : ℤ) ≤ ((Finset.univ : Finset (Fin 2 × Fin 2 × Fin m)).card : ℤ) := by positivity
    push_cast
    nlinarith [mul_nonneg h2 h0]
  refine ⟨interpolant h (Fintype.card F ^ (N + 1)) (N + 1) δ, fun g => ?_, fun g => ?_,
    fun δ' hδ' => interpolant_of_levelOneMap_eq_zero hh hP0 δ δ' hδ'⟩
  · set a := (levelOneMap h g).1
    have hg' : (levelOneMap h (g * unipotentRow h (-a))).1 = 0 := by
      rw [levelOneMap_mul hfrobF, levelOneMap_unipotentRow, hinv]
      simp [a]
    have hmem := interpolant_row_mem hfrobF hfrob hh hfrobQ hinv hP0 hcardRow
      (FiniteField.pow_card_pow (N + 1)) (hfrobQ (N + 1)) (Nat.le_mul_of_pos_right _ hh) δ _ hg'
    have := mem_reedSolomonCode_comp_add hmem a
    convert this using 2 with t
    simp only [mul_assoc, unipotentRow_mul hfrobF, neg_add_cancel_left]
  · set b := (levelOneMap h g).2
    have hg' : (levelOneMap h (g * unipotentColumn (-b))).2 = 0 := by
      rw [levelOneMap_mul hfrobF, levelOneMap_unipotentColumn hh]
      simp [b]
    have hmem := interpolant_column_mem hfrobF hh hfrobQ hq hP0 hcardColumn
      (FiniteField.pow_card_pow (N + 1)) (hfrobQ (N + 1)) le_rfl δ _ hg'
    have := mem_reedSolomonCode_comp_add hmem b
    convert this using 2 with t
    simp only [mul_assoc, unipotentColumn_mul, neg_add_cancel_left]

end Interpolant

end B0082
