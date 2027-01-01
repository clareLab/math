module

public import B0177.Comparison.Rank
public import B0177.Comparison.Degeneration

@[expose] public section

namespace B0177

open Matrix MatrixMonoid

universe u

variable {R : Type u} [Ring R]

theorem directSum_mul_directSum {m n s t k p : ℕ} (A : RM R m n) (B : RM R s t) (C : RM R n k)
    (D : RM R t p) : directSum A B * directSum C D = directSum (A * C) (B * D) := by
  rw [directSum, directSum, directSum, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

namespace ProjectiveState

variable (χ : ProjectiveState R)

theorem val_submatrix_equiv {m n : ℕ} (e : RM R n n) (he : e * e = e) (σ : Fin m ≃ Fin n) :
    χ.val (e.submatrix σ σ) = χ.val e := by
  have h₁ : e.submatrix σ σ * e.submatrix σ σ = e.submatrix σ σ := by
    rw [Matrix.submatrix_mul_equiv, he]
  symm
  refine χ.val_eq_of_equiv e (e.submatrix σ σ) (e.submatrix (Equiv.refl _) σ)
    ((1 : RM R n n).submatrix σ (Equiv.refl _)) he h₁ ?_ ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]
    rfl
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul]

theorem val_empty : χ.val (0 : RM R 0 0) = 0 := by
  have h := χ.val_directSum (0 : RM R 0 0) (0 : RM R 0 0) (by simp) (by simp)
  have h' := χ.val_eq_of_equiv (directSum (0 : RM R 0 0) (0 : RM R 0 0)) (0 : RM R 0 0)
    (0 : RM R (0 + 0) 0) (0 : RM R 0 (0 + 0)) (Matrix.ext fun i _ => Fin.elim0 i)
    (by simp) (Matrix.ext fun i _ => Fin.elim0 i) (by simp)
  linarith

noncomputable def idemVal {ι : Type} [Fintype ι] (g : Matrix ι ι R) : ℝ :=
  χ.val (g.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem idem_submatrix (g : Matrix ι ι R) (hg : g * g = g) {β : Type} [Fintype β] (σ : β ≃ ι) :
    g.submatrix σ σ * g.submatrix σ σ = g.submatrix σ σ := by
  rw [Matrix.submatrix_mul_equiv, hg]

omit [DecidableEq ι] [DecidableEq κ] in
theorem idemVal_eq_of_equiv (g : Matrix ι ι R) (h : Matrix κ κ R) (hg : g * g = g)
    (hh : h * h = h) (x : Matrix ι κ R) (y : Matrix κ ι R) (hxy : x * y = g) (hyx : y * x = h) :
    χ.idemVal g = χ.idemVal h := by
  refine χ.val_eq_of_equiv _ _
    (x.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)
    (y.submatrix (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm)
    (idem_submatrix g hg _) (idem_submatrix h hh _) ?_ ?_
  · rw [Matrix.submatrix_mul_equiv, hxy]
  · rw [Matrix.submatrix_mul_equiv, hyx]

omit [DecidableEq ι] in
theorem idemVal_nonneg (g : Matrix ι ι R) (hg : g * g = g) : 0 ≤ χ.idemVal g :=
  χ.val_nonneg _ (idem_submatrix g hg _)

theorem idemVal_fin {n : ℕ} (e : RM R n n) (he : e * e = e) : χ.idemVal e = χ.val e :=
  χ.val_submatrix_equiv e he _

omit [DecidableEq κ] in
theorem idemVal_submatrix_equiv (g : Matrix ι ι R) (hg : g * g = g) (τ : κ ≃ ι) :
    χ.idemVal (g.submatrix τ τ) = χ.idemVal g := by
  refine χ.idemVal_eq_of_equiv _ _ (idem_submatrix g hg τ) hg
    (g.submatrix τ (Equiv.refl ι)) ((1 : Matrix ι ι R).submatrix (Equiv.refl ι) τ) ?_ ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul]
    rfl

omit [DecidableEq ι] in
theorem idemVal_of_isEmpty [IsEmpty ι] (g : Matrix ι ι R) : χ.idemVal g = 0 := by
  have hc : Fintype.card ι = 0 := Fintype.card_eq_zero
  have e₁ : ∀ i : Fin (Fintype.card ι), False := fun i =>
    IsEmpty.false ((Fintype.equivFin ι).symm i)
  have h := χ.val_eq_of_equiv (g.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm)
    (0 : RM R 0 0) (0 : RM R (Fintype.card ι) 0) (0 : RM R 0 (Fintype.card ι))
    (Matrix.ext fun i _ => (e₁ i).elim) (by simp) (Matrix.ext fun i _ => (e₁ i).elim)
    (Matrix.ext fun i _ => Fin.elim0 i)
  rw [idemVal, h, χ.val_empty]

theorem idemVal_fromBlocks (g : Matrix ι ι R) (h : Matrix κ κ R) (hg : g * g = g)
    (hh : h * h = h) : χ.idemVal (fromBlocks g 0 0 h) = χ.idemVal g + χ.idemVal h := by
  let eι := (Fintype.equivFin ι).symm
  let eκ := (Fintype.equivFin κ).symm
  let τ : Fin (Fintype.card ι + Fintype.card κ) ≃ ι ⊕ κ :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr eι eκ)
  have hF : fromBlocks g 0 0 h * fromBlocks g 0 0 h = fromBlocks g 0 0 h := by
    rw [Matrix.fromBlocks_multiply]
    simp [hg, hh]
  have key : directSum (g.submatrix eι eι) (h.submatrix eκ eκ) =
      (fromBlocks g 0 0 h).submatrix τ τ := by
    have e : fromBlocks (g.submatrix eι eι) 0 0 (h.submatrix eκ eκ) =
        (fromBlocks g 0 0 h).submatrix (Sum.map eι eκ) (Sum.map eι eκ) := by
      ext (i | i) (j | j) <;> rfl
    rw [directSum, e, Matrix.submatrix_submatrix]
    rfl
  have h₁ := χ.val_directSum (g.submatrix eι eι) (h.submatrix eκ eκ)
    (idem_submatrix g hg _) (idem_submatrix h hh _)
  rw [key] at h₁
  have h₂ := χ.idemVal_fin _ (idem_submatrix (fromBlocks g 0 0 h) hF τ)
  rw [idemVal_submatrix_equiv χ _ hF τ] at h₂
  rw [h₂, h₁]
  rfl

theorem idemVal_add_of_orthogonal (a b : Matrix ι ι R) (ha : a * a = a) (hb : b * b = b)
    (hab : a * b = 0) (hba : b * a = 0) : χ.idemVal (a + b) = χ.idemVal a + χ.idemVal b := by
  have hs : (a + b) * (a + b) = a + b := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ha, hb, hab, hba]
    abel
  have hF : fromBlocks a 0 0 b * fromBlocks a 0 0 b = fromBlocks a 0 0 b := by
    rw [Matrix.fromBlocks_multiply]
    simp [ha, hb]
  rw [χ.idemVal_eq_of_equiv (a + b) (fromBlocks a 0 0 b) hs hF (Matrix.fromCols a b)
    (Matrix.fromRows a b) ?_ ?_, χ.idemVal_fromBlocks a b ha hb]
  · rw [Matrix.fromCols_mul_fromRows, ha, hb]
  · rw [Matrix.fromRows_mul_fromCols, ha, hb, hab, hba]

theorem idemVal_blockDiagonal (g : Matrix ι ι R) (hg : g * g = g) (k : ℕ) :
    χ.idemVal (blockDiagonal (fun _ : Fin k => g)) = k * χ.idemVal g := by
  induction k with
  | zero =>
    rw [χ.idemVal_of_isEmpty]
    simp
  | succ k ih =>
    let σ : ι × Fin (k + 1) ≃ (ι × Fin k) ⊕ ι :=
      { toFun := fun x => if h : (x.2 : ℕ) < k then Sum.inl (x.1, ⟨x.2, h⟩) else Sum.inr x.1
        invFun := Sum.elim (fun p => (p.1, Fin.castSucc p.2)) (fun i => (i, Fin.last k))
        left_inv := by
          rintro ⟨i, a⟩
          by_cases h : (a : ℕ) < k
          · simp [h]
          · have ha : a = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
            simp [ha]
        right_inv := by
          rintro (⟨i, a⟩ | i)
          · simp
          · simp }
    have hB : blockDiagonal (fun _ : Fin k => g) * blockDiagonal (fun _ : Fin k => g) =
        blockDiagonal (fun _ : Fin k => g) := by
      rw [← blockDiagonal_mul, hg]
    have hF : fromBlocks (blockDiagonal (fun _ : Fin k => g)) 0 0 g *
        fromBlocks (blockDiagonal (fun _ : Fin k => g)) 0 0 g =
        fromBlocks (blockDiagonal (fun _ : Fin k => g)) 0 0 g := by
      rw [Matrix.fromBlocks_multiply]
      simp [hB, hg]
    have e : (fromBlocks (blockDiagonal (fun _ : Fin k => g)) 0 0 g).submatrix σ σ =
        blockDiagonal (fun _ : Fin (k + 1) => g) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      by_cases ha : (a : ℕ) < k <;> by_cases hb : (b : ℕ) < k <;>
        simp [σ, ha, hb, blockDiagonal_apply, Fin.ext_iff] <;> omega
    rw [← e, χ.idemVal_submatrix_equiv _ hF σ, χ.idemVal_fromBlocks _ _ hB hg, ih]
    push_cast
    ring

theorem idemVal_le_of_eq_mul {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (P : Matrix α α R) (Q : Matrix β β R) (hP : P * P = P) (hQ : Q * Q = Q)
    (A : Matrix α β R) (B : Matrix β α R) (h : P = A * Q * B) :
    χ.idemVal P ≤ χ.idemVal Q := by
  let x := P * A * Q
  let y := Q * B * P
  have hxy : x * y = P := by
    have e : x * y = P * (A * Q * B) * P := by
      simp only [x, y, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Q, hQ]
    rw [e, ← h, hP, hP]
  have hyP : y * P = y := by
    simp only [y]
    rw [Matrix.mul_assoc, hP]
  have hxQ : x * Q = x := by
    simp only [x]
    rw [Matrix.mul_assoc, hQ]
  have hQy : Q * y = y := by
    simp only [y]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ]
  let g := y * x
  have hg : g * g = g := by
    simp only [g]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc x y x, hxy, ← Matrix.mul_assoc, hyP]
  have hQg : Q * g = g := by
    simp only [g]
    rw [← Matrix.mul_assoc, hQy]
  have hgQ : g * Q = g := by
    simp only [g]
    rw [Matrix.mul_assoc, hxQ]
  have hb : (Q - g) * (Q - g) = Q - g := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ, hQg, hgQ, hg]
    abel
  have hgb : g * (Q - g) = 0 := by
    rw [Matrix.mul_sub, hgQ, hg, sub_self]
  have hbg : (Q - g) * g = 0 := by
    rw [Matrix.sub_mul, hQg, hg, sub_self]
  have h₁ : χ.idemVal P = χ.idemVal g := χ.idemVal_eq_of_equiv P g hP hg x y hxy rfl
  have h₂ : χ.idemVal Q = χ.idemVal g + χ.idemVal (Q - g) := by
    rw [← χ.idemVal_add_of_orthogonal g (Q - g) hg hb hgb hbg, add_sub_cancel]
  rw [h₁, h₂]
  linarith [χ.idemVal_nonneg (Q - g) hb]

theorem val_le_of_matrixLE {m n : ℕ} (e : RM R m m) (f : RM R n n) (he : e * e = e)
    (hf : f * f = f) (h : MatrixLE (ofFinMat e) (ofFinMat f)) : χ.val e ≤ χ.val f := by
  obtain ⟨c, hc⟩ := exists_blockDiagonal_eq e he (ofFinMat f) h
  have key : ∀ l : ℕ, ((l : ℝ) + 1) * χ.val e ≤ ((l : ℝ) + 1 + c) * χ.val f := by
    intro l
    obtain ⟨A, B, hAB⟩ := hc l
    have hBe : blockDiagonal (fun _ : Fin (l + 1) => e) * blockDiagonal (fun _ => e) =
        blockDiagonal (fun _ : Fin (l + 1) => e) := by
      rw [← blockDiagonal_mul, he]
    have hBf : blockDiagonal (fun _ : Fin (l + 1 + c) => f) * blockDiagonal (fun _ => f) =
        blockDiagonal (fun _ : Fin (l + 1 + c) => f) := by
      rw [← blockDiagonal_mul, hf]
    have h₀ := χ.idemVal_le_of_eq_mul _ _ hBe hBf A B hAB
    rw [χ.idemVal_blockDiagonal e he, χ.idemVal_blockDiagonal f hf, χ.idemVal_fin e he,
      χ.idemVal_fin f hf] at h₀
    push_cast at h₀
    exact h₀
  by_contra hlt
  have hlt' : χ.val f < χ.val e := lt_of_not_ge hlt
  have hf0 : 0 ≤ χ.val f := χ.val_nonneg f hf
  obtain ⟨l, hl⟩ := exists_nat_gt ((c : ℝ) * χ.val f / (χ.val e - χ.val f))
  have hpos : 0 < χ.val e - χ.val f := by linarith
  rw [div_lt_iff₀ hpos] at hl
  have := key l
  nlinarith

end ProjectiveState

theorem exists_sylvesterRank_extending_state (χ : ProjectiveState R) :
    ∃ r : SylvesterRank R, ∀ (n : ℕ) (e : RM R n n), e * e = e → r.rank e = χ.val e := by
  classical
  let S : AddSubmonoid (MatrixMonoid R) :=
    { carrier := {x | ∃ (n : ℕ) (e : RM R n n), e * e = e ∧ x = mk (ofFinMat e)}
      zero_mem' := ⟨0, 0, by simp, mk_zero_fin.symm⟩
      add_mem' := by
        rintro _ _ ⟨m, e, he, rfl⟩ ⟨n, f, hf, rfl⟩
        refine ⟨m + n, directSum e f, ?_, (mk_directSum e f).symm⟩
        rw [directSum_mul_directSum, he, hf] }
  have hval : ∀ (n : ℕ) (e : RM R n n) (n' : ℕ) (e' : RM R n' n'), e * e = e → e' * e' = e' →
      mk (ofFinMat e) = mk (ofFinMat e') → χ.val e = χ.val e' := by
    intro n e n' e' he he' h
    exact le_antisymm (χ.val_le_of_matrixLE e e' he he' (le_of_mk_eq h))
      (χ.val_le_of_matrixLE e' e he' he (le_of_mk_eq h.symm))
  let v : MatrixMonoid R → ℝ := fun x =>
    if h : ∃ (n : ℕ) (e : RM R n n), e * e = e ∧ x = mk (ofFinMat e) then
      χ.val (Classical.choose (Classical.choose_spec h)) else 0
  have hv : ∀ (n : ℕ) (e : RM R n n), e * e = e → v (mk (ofFinMat e)) = χ.val e := by
    intro n e he
    have h : ∃ (n' : ℕ) (e' : RM R n' n'), e' * e' = e' ∧ mk (ofFinMat e) = mk (ofFinMat e') :=
      ⟨n, e, he, rfl⟩
    have hv' : v (mk (ofFinMat e)) = χ.val (Classical.choose (Classical.choose_spec h)) :=
      dite_eq_left_of_eq_true (eq_true h)
    rw [hv']
    obtain ⟨h₁, h₂⟩ := Classical.choose_spec (Classical.choose_spec h)
    exact (hval _ _ _ _ he h₁ h₂).symm
  obtain ⟨r, hr⟩ := exists_sylvesterRank_of_extension S v ⟨1, 1, mul_one 1, rfl⟩
    (by rw [show (unit : MatrixMonoid R) = mk (ofFinMat (1 : RM R 1 1)) from rfl,
      hv 1 1 (mul_one 1), χ.val_one])
    (by
      rintro _ ⟨m, e, he, rfl⟩ _ ⟨n, f, hf, rfl⟩
      have hef : directSum e f * directSum e f = directSum e f := by
        rw [directSum_mul_directSum, he, hf]
      rw [← mk_directSum, hv _ _ hef, hv _ _ he, hv _ _ hf, χ.val_directSum e f he hf])
    (by
      rintro _ ⟨m, e, he, rfl⟩ _ ⟨n, f, hf, rfl⟩ hle
      rw [hv _ _ he, hv _ _ hf]
      exact χ.val_le_of_matrixLE e f he hf hle)
  exact ⟨r, fun n e he => (hr n n e ⟨n, e, he, rfl⟩).trans (hv n e he)⟩

theorem exists_sylvesterRank_of_rankCondition [RankCondition R] : Nonempty (SylvesterRank R) := by
  classical
  have hkey : ∀ k k' : ℕ, MatrixMonoid.le (k • (unit : MatrixMonoid R)) (k' • unit) →
      k ≤ k' := by
    intro k k' h
    rw [← mk_one_fin, ← mk_one_fin] at h
    exact le_of_matrixLE_one h
  let S : AddSubmonoid (MatrixMonoid R) := AddSubmonoid.multiples unit
  let v : MatrixMonoid R → ℝ := fun x =>
    if h : ∃ k : ℕ, k • (unit : MatrixMonoid R) = x then ((Classical.choose h : ℕ) : ℝ) else 0
  have hv : ∀ k : ℕ, v (k • unit) = k := by
    intro k
    have h : ∃ k' : ℕ, k' • (unit : MatrixMonoid R) = k • unit := ⟨k, rfl⟩
    have hv' : v (k • unit) = ((Classical.choose h : ℕ) : ℝ) := dite_eq_left_of_eq_true (eq_true h)
    rw [hv']
    have hs := Classical.choose_spec h
    have a₁ := hkey _ _ (orderUnitPreorder.le_of_eq hs)
    have a₂ := hkey _ _ (orderUnitPreorder.le_of_eq hs.symm)
    exact_mod_cast le_antisymm a₁ a₂
  obtain ⟨r, -⟩ := exists_sylvesterRank_of_extension S v (AddSubmonoid.mem_multiples _)
    (by rw [← one_nsmul unit, hv]; simp)
    (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      simp only [← add_nsmul, hv]
      push_cast
      ring)
    (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hle
      simp only [hv]
      exact_mod_cast hkey a b hle)
  exact ⟨r⟩

end B0177
