module

public import B0163.Projective.DerivedLength

@[expose] public section

namespace B0163

open Matrix Statements

def embeddingMatrix (N n : ℕ) : Matrix (Fin N) (Fin n) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = j then 1 else 0

theorem embeddingMatrix_mul_apply {N n m : ℕ} (F : Matrix (Fin n) (Fin m) ℂ) (i : Fin N)
    (k : Fin m) :
    (embeddingMatrix N n * F) i k = if h : (i : ℕ) < n then F ⟨i, h⟩ k else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp [embeddingMatrix]
    · intro l _ hl
      simp only [embeddingMatrix, Matrix.of_apply]
      rw [ite_eq_right (fun h' => hl (Fin.ext h'.symm)), zero_mul]
    · simp
  · refine Finset.sum_eq_zero fun l _ => ?_
    simp only [embeddingMatrix, Matrix.of_apply]
    rw [ite_eq_right (fun h' : (i : ℕ) = l => h (h' ▸ l.2)), zero_mul]

theorem mul_embeddingMatrix_transpose_apply {N n m : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin N) :
    (X * (embeddingMatrix N n)ᵀ) i j = if h : (j : ℕ) < n then X i ⟨j, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp [embeddingMatrix]
    · intro l _ hl
      simp only [Matrix.transpose_apply, embeddingMatrix, Matrix.of_apply]
      rw [ite_eq_right (fun h' => hl (Fin.ext h'.symm)), mul_zero]
    · simp
  · refine Finset.sum_eq_zero fun l _ => ?_
    simp only [Matrix.transpose_apply, embeddingMatrix, Matrix.of_apply]
    rw [ite_eq_right (fun h' : (j : ℕ) = l => h (h' ▸ l.2)), mul_zero]

theorem embeddingMatrix_transpose_mul {N n : ℕ} (h : n ≤ N) :
    (embeddingMatrix N n)ᵀ * embeddingMatrix N n = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨a, by omega⟩ : Fin N)]
  · simp [embeddingMatrix, Matrix.one_apply, Fin.ext_iff]
  · intro i _ hi
    simp only [Matrix.transpose_apply, embeddingMatrix, Matrix.of_apply]
    rw [ite_eq_right (fun h' => hi (Fin.ext h')), zero_mul]
  · simp

theorem padMatrix_eq {N n : ℕ} (_h : n ≤ N) (F : Matrix (Fin n) (Fin n) ℂ) :
    padMatrix N F = embeddingMatrix N n * F * (embeddingMatrix N n)ᵀ := by
  ext i j
  rw [mul_embeddingMatrix_transpose_apply]
  unfold padMatrix
  by_cases hj : (j : ℕ) < n
  · rw [dite_eq_left hj, embeddingMatrix_mul_apply]
    by_cases hi : (i : ℕ) < n
    · rw [dite_eq_left ⟨hi, hj⟩, dite_eq_left hi]
    · rw [dite_eq_right (fun h' => hi h'.1), dite_eq_right hi]
  · rw [dite_eq_right hj, dite_eq_right (fun h' => hj h'.2)]

theorem padMatrix_self {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : padMatrix N A = A := by
  ext i j
  unfold padMatrix
  rw [dite_eq_left ⟨i.2, j.2⟩]

theorem extension_mul {N M : ℕ} (E : Matrix (Fin N) (Fin M) ℂ) (hE : Eᵀ * E = 1)
    (X Y : Matrix (Fin M) (Fin M) ℂ) :
    (E * X * Eᵀ + (1 - E * Eᵀ)) * (E * Y * Eᵀ + (1 - E * Eᵀ)) = E * (X * Y) * Eᵀ +
      (1 - E * Eᵀ) := by
  have h1 : ∀ Z : Matrix (Fin M) (Fin N) ℂ, Eᵀ * (E * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, hE, Matrix.one_mul]
  have h2 : ∀ Z : Matrix (Fin M) (Fin M) ℂ, Eᵀ * E * Z = Z := fun Z => by
    rw [hE, Matrix.one_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc, h1]
  abel

noncomputable def extendedHom {G : Type*} [Group G] {N M : ℕ} (E : Matrix (Fin N) (Fin M) ℂ)
    (hE : Eᵀ * E = 1) (ψ : G →* GL (Fin M) ℂ) : G →* GL (Fin N) ℂ where
  toFun g := ⟨E * (ψ g : Matrix (Fin M) (Fin M) ℂ) * Eᵀ + (1 - E * Eᵀ),
    E * (((ψ g)⁻¹ : GL (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ) * Eᵀ + (1 - E * Eᵀ),
    by rw [extension_mul E hE, Units.mul_inv, Matrix.mul_one, add_sub_cancel],
    by rw [extension_mul E hE, Units.inv_mul, Matrix.mul_one, add_sub_cancel]⟩
  map_one' := by
    apply Units.ext
    change E * ((ψ 1 : GL (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ) * Eᵀ + (1 - E * Eᵀ) = 1
    rw [map_one, Units.val_one, Matrix.mul_one, add_sub_cancel]
  map_mul' g h := by
    apply Units.ext
    change E * ((ψ (g * h) : GL (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ) * Eᵀ + (1 - E * Eᵀ) =
      (E * (ψ g : Matrix (Fin M) (Fin M) ℂ) * Eᵀ + (1 - E * Eᵀ)) *
        (E * (ψ h : Matrix (Fin M) (Fin M) ℂ) * Eᵀ + (1 - E * Eᵀ))
    rw [extension_mul E hE, map_mul, Units.val_mul]

theorem extendedHom_val {G : Type*} [Group G] {N M : ℕ} (E : Matrix (Fin N) (Fin M) ℂ)
    (hE : Eᵀ * E = 1) (ψ : G →* GL (Fin M) ℂ) (g : G) :
    (extendedHom E hE ψ g : Matrix (Fin N) (Fin N) ℂ) =
      E * (ψ g : Matrix (Fin M) (Fin M) ℂ) * Eᵀ + (1 - E * Eᵀ) :=
  rfl

theorem bounded_derived_length_flexible_rank_stable :
    ∀ (l : ℕ) (G : Type) [Group G] [Fintype G], Subgroup.derivedSeries G l = ⊥ →
      ∀ (n δ : ℕ) (f : G → GL (Fin n) ℂ),
        (∀ g h, ((f g : Matrix (Fin n) (Fin n) ℂ) * f h - f (g * h)).rank ≤ δ) →
        ∃ (N : ℕ) (ψ : G →* GL (Fin N) ℂ),
          ((N : ℝ) - n ≤ 2 ^ (48 * l) * δ ∧ (n : ℝ) - N ≤ 2 ^ (48 * l) * δ) ∧
          ∀ g, ((padMatrix (max n N) (f g : Matrix (Fin n) (Fin n) ℂ) -
            padMatrix (max n N) (ψ g : Matrix (Fin N) (Fin N) ℂ)).rank : ℝ) ≤
              2 ^ (50 * l) * δ := by
  intro l G _ _ hG n δ f hf
  classical
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have h1 : ∀ a : G, a = 1 := fun a => by
      have h := Subgroup.mem_top a
      rw [← Subgroup.derivedSeries_zero, hG] at h
      exact Subgroup.mem_bot.1 h
    refine ⟨n, 1, ⟨by simp, by simp⟩, fun g => ?_⟩
    rw [h1 g, max_self, padMatrix_self, padMatrix_self, MonoidHom.one_apply, Units.val_one]
    have h := hf 1 1
    rw [mul_one] at h
    have e : (f 1 : Matrix (Fin n) (Fin n) ℂ) * f 1 - f 1 =
        ((f 1 : Matrix (Fin n) (Fin n) ℂ) - 1) * f 1 := by
      rw [Matrix.sub_mul, Matrix.one_mul]
    rw [e, rank_mul_units] at h
    simpa using (Nat.cast_le (α := ℝ)).2 h
  have hadm := isAdmissible_of_derivedSeries l G hG (trivialCocycle G)
  obtain ⟨M, ρ, J, hρ, hJ⟩ := hadm n f
  have hf' : ∀ g h, ((f g : Matrix (Fin n) (Fin n) ℂ) * f h -
      (((trivialCocycle G).α g h : ℂˣ) : ℂ) • (f (g * h) : Matrix (Fin n) (Fin n) ℂ)).rank ≤ δ :=
    fun g h => by simpa [trivialCocycle] using hf g h
  have hΓ0 : 0 < Fintype.card G := Fintype.card_pos
  have hΓ : (0 : ℝ) < Fintype.card G := by exact_mod_cast hΓ0
  have havg : averageDefect (trivialCocycle G) f ≤ δ := by
    unfold averageDefect
    rw [div_le_iff₀ (by positivity)]
    have h := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => Finset.sum_le_sum
      fun y (_ : y ∈ Finset.univ) => (Nat.cast_le (α := ℝ)).2 (hf' x y)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    calc _ ≤ _ := h
      _ = _ := by ring
  set c : ℝ := 2 ^ (48 * l) with hc
  have hc1 : 1 ≤ c := one_le_pow₀ (by norm_num)
  set e := nullityAddCorank J with he
  set T₀ := ∑ g, (((ρ g : Matrix (Fin M) (Fin M) ℂ) * J -
    J * (f g : Matrix (Fin n) (Fin n) ℂ)).rank : ℝ) with hT₀
  have hδ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hJ' : (e : ℝ) + T₀ / Fintype.card G ≤ c * δ :=
    hJ.trans (mul_le_mul_of_nonneg_left havg (by linarith))
  have hT0 : 0 ≤ T₀ / Fintype.card G := by
    rw [hT₀]
    positivity
  have hpt : ∀ g, ((((ρ g : Matrix (Fin M) (Fin M) ℂ) * J -
      J * (f g : Matrix (Fin n) (Fin n) ℂ)).rank : ℕ) : ℝ) ≤ 2 * (T₀ / Fintype.card G) + δ := by
    intro g
    have h := card_mul_rank_intertwining_le (trivialCocycle G) ρ hρ J f δ hf' g
    have h2 : (Fintype.card G : ℝ) * (((ρ g : Matrix (Fin M) (Fin M) ℂ) * J -
        J * (f g : Matrix (Fin n) (Fin n) ℂ)).rank : ℝ) ≤ 2 * T₀ + Fintype.card G * δ := by
      rw [hT₀]
      exact_mod_cast h
    have e2 : 2 * (T₀ / Fintype.card G) + δ = (2 * T₀ + Fintype.card G * δ) / Fintype.card G := by
      field_simp
    rw [e2, le_div_iff₀ hΓ]
    linarith
  let ψ₀ : G →* GL (Fin M) ℂ :=
    { toFun := ρ
      map_one' := by
        have h := hρ 1 1
        simp only [trivialCocycle, Units.val_one, one_smul, mul_one] at h
        exact mul_eq_right.1 (Units.ext h)
      map_mul' := fun g h => Units.ext (by
        have := hρ g h
        simp only [trivialCocycle, Units.val_one, one_smul] at this
        rw [Units.val_mul, this]) }
  set N := max M n with hN
  have hMN : M ≤ N := le_max_left M n
  have hnN : n ≤ N := le_max_right M n
  set EM := embeddingMatrix N M with hEMdef
  set En := embeddingMatrix N n with hEndef
  have hEM : EMᵀ * EM = 1 := embeddingMatrix_transpose_mul hMN
  have hEn : Enᵀ * En = 1 := embeddingMatrix_transpose_mul hnN
  let ρ' := extendedHom EM hEM ψ₀
  let A₀ : Matrix (Fin N) (Fin N) ℂ := EM * J * Enᵀ
  obtain ⟨B, hB⟩ := exists_units_rank_sub_le A₀
  rw [Fintype.card_fin] at hB
  have hA₀ : J.rank ≤ A₀.rank := by
    have e1 : EMᵀ * A₀ * En = J := by
      simp only [A₀, Matrix.mul_assoc, hEn, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hEM, Matrix.one_mul]
    calc J.rank = (EMᵀ * A₀ * En).rank := by rw [e1]
      _ ≤ A₀.rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  let ψ : G →* GL (Fin N) ℂ := (MulAut.conj B⁻¹).toMonoidHom.comp ρ'
  have hψ : ∀ g, (ψ g : Matrix (Fin N) (Fin N) ℂ) =
      ((B⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * ρ' g * B := fun g => by
    simp [ψ]
  have hrJ : J.rank ≤ M := J.rank_le_height.trans (by simp)
  have hrJ' : J.rank ≤ n := J.rank_le_width.trans (by simp)
  have heN : N - J.rank ≤ e := by
    rw [he]
    unfold nullityAddCorank
    rw [hN]
    omega
  refine ⟨N, ψ, ⟨?_, ?_⟩, fun g => ?_⟩
  · have h1 : (N : ℝ) - n ≤ e := by
      have : N - n ≤ e := by
        rw [he]
        unfold nullityAddCorank
        rw [hN]
        omega
      have h2 : ((N - n : ℕ) : ℝ) = (N : ℝ) - n := Nat.cast_sub hnN
      rw [← h2]
      exact_mod_cast this
    have h3 : (e : ℝ) ≤ c * δ := by linarith
    exact h1.trans h3
  · have h1 : (n : ℝ) - N ≤ 0 := by
      have : (n : ℝ) ≤ N := by exact_mod_cast hnN
      linarith
    have h2 : (0 : ℝ) ≤ c * δ := mul_nonneg (by linarith) hδ0
    linarith
  · rw [show max n N = N from max_eq_right hnN, padMatrix_self, padMatrix_eq hnN, ← hEndef,
      rank_sub_comm]
    have hp := hpt g
    set Fg : Matrix (Fin n) (Fin n) ℂ := (f g : Matrix (Fin n) (Fin n) ℂ) with hFg
    set Rg : Matrix (Fin M) (Fin M) ℂ := (ρ g : Matrix (Fin M) (Fin M) ℂ) with hRg
    set Pg : Matrix (Fin N) (Fin N) ℂ := (ρ' g : Matrix (Fin N) (Fin N) ℂ) with hPg
    set Bm : Matrix (Fin N) (Fin N) ℂ := (B : Matrix (Fin N) (Fin N) ℂ) with hBm
    have e1 : (ψ g : Matrix (Fin N) (Fin N) ℂ) - En * Fg * Enᵀ =
        ((B⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * (Pg * Bm - Bm * (En * Fg * Enᵀ)) := by
      rw [hψ, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul,
        Matrix.one_mul]
    have e2 : Pg * A₀ - A₀ * (En * Fg * Enᵀ) = EM * (Rg * J - J * Fg) * Enᵀ := by
      change (EM * Rg * EMᵀ + (1 - EM * EMᵀ)) * (EM * J * Enᵀ) - EM * J * Enᵀ * (En * Fg * Enᵀ) = _
      have h1 : ∀ Z : Matrix (Fin M) (Fin N) ℂ, EMᵀ * (EM * Z) = Z := fun Z => by
        rw [← Matrix.mul_assoc, hEM, Matrix.one_mul]
      have h2 : ∀ Z : Matrix (Fin n) (Fin N) ℂ, Enᵀ * (En * Z) = Z := fun Z => by
        rw [← Matrix.mul_assoc, hEn, Matrix.one_mul]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_assoc, h1, h2]
      abel
    have e3 : Pg * Bm - Bm * (En * Fg * Enᵀ) = Pg * (Bm - A₀) - (Bm - A₀) * (En * Fg * Enᵀ) +
        (Pg * A₀ - A₀ * (En * Fg * Enᵀ)) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    have hr : ((ψ g : Matrix (Fin N) (Fin N) ℂ) - En * Fg * Enᵀ).rank ≤
        2 * e + (Rg * J - J * Fg).rank := by
      rw [e1, rank_units_mul, e3, e2]
      have r1 := Matrix.rank_mul_le_right Pg (Bm - A₀)
      have r2 := Matrix.rank_mul_le_left (Bm - A₀) (En * Fg * Enᵀ)
      have r3 := (Matrix.rank_mul_le_left (EM * (Rg * J - J * Fg)) Enᵀ).trans
        (Matrix.rank_mul_le_right _ _)
      have r4 := rank_add_le (Pg * (Bm - A₀) - (Bm - A₀) * (En * Fg * Enᵀ))
        (EM * (Rg * J - J * Fg) * Enᵀ)
      have r5 := rank_sub_le (Pg * (Bm - A₀)) ((Bm - A₀) * (En * Fg * Enᵀ))
      omega
    have hrR := (Nat.cast_le (α := ℝ)).2 hr
    push_cast at hrR
    have h3 : (e : ℝ) + T₀ / Fintype.card G ≤ c * δ := hJ'
    have h4 : 2 * c + 1 ≤ (2 : ℝ) ^ (50 * l) := by
      have h5 : (2 : ℝ) ^ (50 * l) = c * 2 ^ (2 * l) := by
        rw [hc, ← pow_add]
        ring_nf
      have h6 : (4 : ℝ) ≤ 2 ^ (2 * l) := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * l) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [h5]
      nlinarith
    have h7 : (2 * c + 1) * δ ≤ (2 : ℝ) ^ (50 * l) * δ := mul_le_mul_of_nonneg_right h4 hδ0
    have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith

end B0163
