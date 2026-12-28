module

public import B0174.Algebra.MatrixModel
public import B0174.Algebra.Point
public import B0174.Algebra.Graded
public import B0174.Algebra.NearRepresentation
public import B0174.Abelian.PolynomialRing

@[expose] public section

namespace B0174

open Matrix Module B0038 Statements

noncomputable section

theorem lift_blockMatrix {n m' b N : ℕ} (ζ : Fin m' → Matrix (Fin N) (Fin N) ℂ)
    (Λ : Fin n → Matrix (Fin b) (Fin b) (FreeAlgebra ℂ (Fin m'))) (x : FreeAlgebra ℂ (Fin n)) :
    FreeAlgebra.lift ℂ (fun l => blockMatrix b N ((FreeAlgebra.lift ℂ ζ).mapMatrix (Λ l))) x =
      blockMatrix b N ((FreeAlgebra.lift ℂ ζ).mapMatrix (FreeAlgebra.lift ℂ Λ x)) := by
  have h : FreeAlgebra.lift ℂ (fun l => blockMatrix b N ((FreeAlgebra.lift ℂ ζ).mapMatrix (Λ l))) =
      (blockMatrix b N).toAlgHom.comp ((FreeAlgebra.lift ℂ ζ).mapMatrix.comp
        (FreeAlgebra.lift ℂ Λ)) := by
    refine FreeAlgebra.hom_ext (funext fun l => ?_)
    simp
  rw [h]
  rfl

theorem rank_blockMatrix_mapMatrix_le {m' b N : ℕ} (ζ : Fin m' → Matrix (Fin N) (Fin N) ℂ)
    (Z : Matrix (Fin b) (Fin b) (FreeAlgebra ℂ (Fin m'))) (C : ℕ)
    (hZ : ∀ k l, (FreeAlgebra.lift ℂ ζ (Z k l)).rank ≤ C) :
    (blockMatrix b N ((FreeAlgebra.lift ℂ ζ).mapMatrix Z)).rank ≤ b * b * C := by
  refine (rank_blockMatrix_le _).trans ?_
  have h : ∑ k : Fin b, ∑ l : Fin b, (((FreeAlgebra.lift ℂ ζ).mapMatrix Z) k l).rank ≤
      ∑ _k : Fin b, ∑ _l : Fin b, C :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
      simpa [AlgHom.mapMatrix_apply] using hZ k l
  refine h.trans ?_
  simp [Finset.sum_const, Nat.mul_assoc]

theorem highDimNotRankStable :
    ∀ (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] [Nontrivial R],
      3 ≤ ringKrullDim R → AlgebraRankObstruction ℂ R := by
  intro R _ _ _ _ hR n k P φ hφ hker
  classical
  obtain ⟨c, b, D, Λ, q, hc, hb, hD0, hq0, hPI, hqI⟩ := exists_matrix_model R hR n φ hφ
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨γ₀, γ, hγ⟩ := exists_eval_ne_zero_of_ne_zero _ hD0
  have hPker : ∀ j, φ (P j) = 0 := by
    intro j
    have h : P j ∈ relIdeal P := TwoSidedIdeal.subset_span ⟨j, rfl⟩
    rw [← hker] at h
    exact (TwoSidedIdeal.mem_ker _).mp h
  choose CP hCP using fun t : Fin k × Fin b × Fin b =>
    rank_lift_le_of_mem_localizationIdeal D (hPI (P t.1) (hPker t.1) t.2.1 t.2.2)
  choose Cq hCq using fun t : Fin (c' + 1) × Fin b × Fin b =>
    rank_lift_le_of_mem_localizationIdeal D (hqI t.1 t.2.1 t.2.2)
  choose Lq hLq using fun i => rank_lift_sub_lift_le (F := ℂ) (q i)
  set Kc := Finset.univ.sup CP ⊔ Finset.univ.sup Cq with hKc
  set L := Finset.univ.sup Lq with hL
  have hCPK : ∀ t, CP t ≤ Kc := fun t =>
    le_sup_left.trans' (Finset.le_sup (f := CP) (Finset.mem_univ t))
  have hCqK : ∀ t, Cq t ≤ Kc := fun t =>
    le_sup_right.trans' (Finset.le_sup (f := Cq) (Finset.mem_univ t))
  have hLqL : ∀ i, Lq i ≤ L := fun i => Finset.le_sup (f := Lq) (Finset.mem_univ i)
  set Γ : ℝ := 54.5 + 144 * (6 * (9 * 39600 ^ 2)) with hΓ
  have hΓ0 : 0 < Γ := by rw [hΓ]; positivity
  clear_value Γ
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hε0 : (0 : ℝ) < 1 / (880 * b * (L + 1) * Γ) :=
    one_div_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num) hbpos) (by positivity)) hΓ0)
  refine ⟨1 / (880 * b * (L + 1) * Γ), hε0, fun δ hδ => ?_⟩
  set S₀ : ℕ := ⌈(2 * b * Kc : ℝ) / (11 * δ)⌉₊ + ⌈160 * (b * b * Kc : ℝ) * Γ⌉₊ + 8 * b + 6
    with hS₀
  obtain ⟨p, hpS, hp⟩ := Nat.exists_infinite_primes (S₀ + 1)
  have := Fact.mk hp
  obtain ⟨hh, hhp⟩ : ∃ hh, p = 2 * hh + 1 := by
    rcases hp.eq_two_or_odd with h2 | h2
    · omega
    · exact ⟨p / 2, by omega⟩
  set s := p - 1 with hs
  have hsh : s = 2 * hh := by omega
  have hh2 : 2 ≤ hh := by omega
  have hsp : s < p := by omega
  set m := planeDim p with hm
  have hm0 : 0 < m := by rw [hm, planeDim_eq]; exact Nat.add_pos_right _ hp.pos
  set N := 11 * (s * m) with hN
  set e := gradedIndex p s N hN.symm with he
  set τ : Fin (c' + 1) → Matrix (Fin N) (Fin N) ℂ :=
    fun i => gradedMatrix ℂ e (nearOperator p s hh (Fin.cons γ₀ γ : Fin (c' + 1) → ℂ) i) with hτ
  set ϱ := 2 * m with hϱ
  have hτc : ∀ a a', (τ a * τ a' - τ a' * τ a).rank ≤ ϱ := by
    intro a a'
    have e1 : τ a * τ a' - τ a' * τ a = gradedMatrix ℂ e
        (nearOperator p s hh (Fin.cons γ₀ γ : Fin (c' + 1) → ℂ) a *
            nearOperator p s hh (Fin.cons γ₀ γ : Fin (c' + 1) → ℂ) a' -
          nearOperator p s hh (Fin.cons γ₀ γ : Fin (c' + 1) → ℂ) a' *
            nearOperator p s hh (Fin.cons γ₀ γ : Fin (c' + 1) → ℂ) a) := by
      simp only [hτ, map_mul, map_sub]
    rw [e1, rank_gradedMatrix, nearOperator_commutator]
    exact rk_baseOperator_commutator_le (by omega) hsh a a'
  have hliftτ : FreeAlgebra.lift ℂ τ D = gradedMatrix ℂ e
      (FreeAlgebra.lift ℂ (nearOperator p s hh (Fin.cons γ₀ γ : Fin (c' + 1) → ℂ)) D) := by
    have h : FreeAlgebra.lift ℂ τ = (gradedMatrix ℂ e).toAlgHom.comp
        (FreeAlgebra.lift ℂ (nearOperator p s hh (Fin.cons γ₀ γ : Fin (c' + 1) → ℂ))) := by
      refine FreeAlgebra.hom_ext (funext fun i => ?_)
      simp [hτ]
    rw [h]
    rfl
  have hΔ : IsUnit (FreeAlgebra.lift ℂ τ D) := by
    rw [hliftτ]
    exact (isUnit_lift_nearOperator hh γ₀ γ D hγ).map (gradedMatrix ℂ e)
  set Δ' := (FreeAlgebra.lift ℂ τ D)⁻¹ with hΔ'
  have hΔ₁ : FreeAlgebra.lift ℂ τ D * Δ' = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΔ)
  have hΔ₂ : Δ' * FreeAlgebra.lift ℂ τ D = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hΔ)
  set ζ : Fin (c' + 1 + 1) → Matrix (Fin N) (Fin N) ℂ := Fin.cons Δ' τ with hζ
  set A : Fin n → Matrix (Fin (b * N)) (Fin (b * N)) ℂ :=
    fun l => blockMatrix b N ((FreeAlgebra.lift ℂ ζ).mapMatrix (Λ l)) with hA
  have hAlift : ∀ x, FreeAlgebra.lift ℂ A x =
      blockMatrix b N ((FreeAlgebra.lift ℂ ζ).mapMatrix (FreeAlgebra.lift ℂ Λ x)) :=
    fun x => lift_blockMatrix ζ Λ x
  have hdiag : ∀ i : Fin (c' + 1), (FreeAlgebra.lift ℂ ζ).mapMatrix
      (Matrix.diagonal fun _ : Fin b => FreeAlgebra.ι ℂ i.succ) =
        Matrix.diagonal fun _ : Fin b => τ i := by
    intro i
    rw [AlgHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
    simp [hζ]
  have hqA : ∀ i, (FreeAlgebra.lift ℂ A (q i) -
      blockMatrix b N (Matrix.diagonal fun _ : Fin b => τ i)).rank ≤ b * b * (Kc * ϱ) := by
    intro i
    rw [hAlift, ← hdiag, ← map_sub, ← map_sub]
    refine rank_blockMatrix_mapMatrix_le ζ _ _ fun k' l' => ?_
    exact (hCq (i, k', l') N τ Δ' ϱ hτc hΔ₁ hΔ₂).trans (Nat.mul_le_mul_right _ (hCqK _))
  have hn₀ : (0 : ℝ) < (b * N : ℕ) := by
    have : 0 < b * N := Nat.mul_pos hb (Nat.mul_pos (by norm_num) (Nat.mul_pos (by omega) hm0))
    exact_mod_cast this
  have hsS : S₀ ≤ s := by omega
  have hceil1 := Nat.le_ceil ((2 * b * Kc : ℝ) / (11 * δ))
  have hceil2 := Nat.le_ceil (160 * (b * b * Kc : ℝ) * Γ)
  have hs1 : ⌈(2 * b * Kc : ℝ) / (11 * δ)⌉₊ + 1 ≤ s := by omega
  have hs2 : ⌈160 * (b * b * Kc : ℝ) * Γ⌉₊ ≤ s := by omega
  have hs3 : 8 * b ≤ s := by omega
  have hs1R : ((⌈(2 * b * Kc : ℝ) / (11 * δ)⌉₊ : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast hs1
  have hs2R : ((⌈160 * (b * b * Kc : ℝ) * Γ⌉₊ : ℕ) : ℝ) ≤ s := by exact_mod_cast hs2
  have hs3R : (8 : ℝ) * b ≤ s := by exact_mod_cast hs3
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hKR : (0 : ℝ) ≤ Kc := Nat.cast_nonneg _
  have hNR : ((b * N : ℕ) : ℝ) = b * (11 * (s * m)) := by rw [hN]; push_cast; ring
  refine ⟨b * N, A, by exact_mod_cast hn₀, fun j => ?_, fun n' B hB => ?_⟩
  · have h1 : (FreeAlgebra.lift ℂ A (P j)).rank ≤ b * b * (Kc * ϱ) := by
      rw [hAlift]
      refine rank_blockMatrix_mapMatrix_le ζ _ _ fun k' l' => ?_
      exact (hCP (j, k', l') N τ Δ' ϱ hτc hΔ₁ hΔ₂).trans (Nat.mul_le_mul_right _ (hCPK _))
    have h2 : ((FreeAlgebra.lift ℂ A (P j)).rank : ℝ) ≤ b * b * (Kc * (2 * m)) := by
      exact_mod_cast h1
    rw [hNR]
    have h3 : (2 * b * Kc : ℝ) / (11 * δ) < s := by linarith
    rw [div_lt_iff₀ (by positivity)] at h3
    have h4 : (b : ℝ) * b * (Kc * (2 * m)) < δ * (b * (11 * (s * m))) := by
      have : (b : ℝ) * m * (2 * b * Kc) < b * m * (s * (11 * δ)) :=
        mul_lt_mul_of_pos_left h3 (by positivity)
      have e1 : (b : ℝ) * b * (Kc * (2 * m)) = b * m * (2 * b * Kc) := by ring
      have e2 : δ * (b * (11 * (s * m))) = b * m * (s * (11 * δ)) := by ring
      rw [e1, e2]
      exact this
    linarith
  · by_contra hall
    push Not at hall
    have hnM : b * N ≤ max (b * N) n' := le_max_left _ _
    have hn'M : n' ≤ max (b * N) n' := le_max_right _ _
    set M := max (b * N) n' with hM
    set ρ := Finset.univ.sup fun l => padDist (A l) (B l) with hρdef
    have hρs : ∀ l, padDist (A l) (B l) ≤ ρ := fun l =>
      Finset.le_sup (f := fun l => padDist (A l) (B l)) (Finset.mem_univ l)
    have hρ : (ρ : ℝ) < 1 / (880 * b * (L + 1) * Γ) * (b * N : ℕ) := by
      rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with hemp | hne
      · rw [hρdef, hemp, Finset.sup_empty]
        simp only [bot_eq_zero', Nat.cast_zero]
        exact mul_pos hε0 hn₀
      · obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup _ hne fun l => padDist (A l) (B l)
        rw [hρdef, hl]
        exact hall l
    have hBker : ∀ x ∈ relIdeal P, FreeAlgebra.lift ℂ B x = 0 := by
      intro x hx
      have hle : relIdeal P ≤ TwoSidedIdeal.ker (FreeAlgebra.lift ℂ B) := by
        rw [TwoSidedIdeal.span_le]
        rintro _ ⟨j, rfl⟩
        exact (TwoSidedIdeal.mem_ker _).mpr (hB j)
      exact (TwoSidedIdeal.mem_ker _).mp (hle hx)
    set C : Fin (c' + 1) → Matrix (Fin n') (Fin n') ℂ := fun i => FreeAlgebra.lift ℂ B (q i)
      with hC
    have hCcomm : ∀ i i', C i * C i' = C i' * C i := by
      intro i i'
      have hmem : q i * q i' - q i' * q i ∈ relIdeal P := by
        rw [← hker, TwoSidedIdeal.mem_ker, map_sub, map_mul, map_mul, mul_comm, sub_self]
      have h0 := hBker _ hmem
      rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
      exact h0
    set r := b * b * (Kc * ϱ) + L * ρ with hr
    have hclose : ∀ i, (pad M (blockMatrix b N (Matrix.diagonal fun _ : Fin b => τ i)) -
        pad M (C i)).rank ≤ r := by
      intro i
      have hsplit : pad M (blockMatrix b N (Matrix.diagonal fun _ : Fin b => τ i)) - pad M (C i) =
          -pad M (FreeAlgebra.lift ℂ A (q i) -
            blockMatrix b N (Matrix.diagonal fun _ : Fin b => τ i)) +
          (FreeAlgebra.lift ℂ (fun l => pad M (A l)) (q i) -
            FreeAlgebra.lift ℂ (fun l => pad M (B l)) (q i)) := by
        rw [lift_pad hnM, lift_pad hn'M, hq0, zero_smul, zero_smul, add_zero, add_zero, pad_sub]
        simp only [hC]
        abel
      rw [hsplit]
      refine (rank_add_le_add _ _).trans (Nat.add_le_add ?_ ?_)
      · rw [show -pad M (FreeAlgebra.lift ℂ A (q i) -
            blockMatrix b N (Matrix.diagonal fun _ : Fin b => τ i)) =
          0 - pad M (FreeAlgebra.lift ℂ A (q i) -
            blockMatrix b N (Matrix.diagonal fun _ : Fin b => τ i)) by rw [zero_sub],
          rank_sub_comm, sub_zero, rank_pad hnM]
        exact hqA i
      · exact (hLq i M _ _ ρ fun l => hρs l).trans (Nat.mul_le_mul_right _ (hLqL i))
    have hc'2 : 2 ≤ c' := by omega
    set i₁ : Fin (c' + 1) := Fin.succ ⟨0, by omega⟩ with hi₁
    set i₂ : Fin (c' + 1) := Fin.succ ⟨1, by omega⟩ with hi₂
    have hτ0 : τ 0 = gradedMatrix ℂ e (diagMap (toLin' (blockIndexDiagonal ℂ p s)) +
        algebraMap ℂ _ γ₀) := by
      simp only [hτ, nearOperator, baseOperator, Fin.cons_zero, Fin.val_zero, ↓reduceIte]
      rw [add_comm]
    have hτ1 : τ i₁ = gradedMatrix ℂ e (algebraMap ℂ _ (γ ⟨0, by omega⟩) +
        shiftX (gradedBlocks ℂ p s hh)) := by
      have hb1 : baseOperator p s hh i₁ = shiftX (gradedBlocks ℂ p s hh) := by
        simp [baseOperator, hi₁]
      have hc1 : (Fin.cons γ₀ γ : Fin (c' + 1) → ℂ) i₁ = γ ⟨0, by omega⟩ := by
        rw [hi₁, Fin.cons_succ]
      simp only [hτ, nearOperator, hb1, hc1]
    have hτ2 : τ i₂ = gradedMatrix ℂ e (algebraMap ℂ _ (γ ⟨1, by omega⟩) +
        shiftY (gradedBlocks ℂ p s hh)) := by
      have hb2 : baseOperator p s hh i₂ = shiftY (gradedBlocks ℂ p s hh) := by
        simp [baseOperator, hi₂]
      have hc2 : (Fin.cons γ₀ γ : Fin (c' + 1) → ℂ) i₂ = γ ⟨1, by omega⟩ := by
        rw [hi₂, Fin.cons_succ]
      simp only [hτ, nearOperator, hb2, hc2]
    have hT := hclose 0
    have hX := hclose i₁
    have hY := hclose i₂
    rw [hτ0] at hT
    rw [hτ1] at hX
    rw [hτ2] at hY
    have key := shifted_graded_bound hsh hh2 hsp e b hb γ₀ _ _ hnM (pad M (C 0)) (pad M (C i₁))
      (pad M (C i₂)) (by rw [← pad_mul hn'M, ← pad_mul hn'M, hCcomm])
      (by rw [← pad_mul hn'M, ← pad_mul hn'M, hCcomm]) r hT hX hY
    have hrR : ((5 * r : ℕ) : ℝ) = 5 * (b * b * (Kc * (2 * m)) + L * ρ) := by
      rw [hr, hϱ]
      push_cast
      ring
    rw [hrR, ← hΓ, ← hm] at key
    rw [hNR] at hρ
    have hsmR : (((s * m : ℕ)) : ℝ) = s * m := by push_cast; ring
    rw [hsmR] at key
    have hLR : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
    have h160 : 160 * ((b : ℝ) * b * Kc) * Γ ≤ s := by linarith
    have hA1 : (b : ℝ) * m / 2 ≤ s * m / 16 := by
      have := mul_le_mul_of_nonneg_right hs3R hmR.le
      linarith
    have hA2 : 5 * ((b : ℝ) * b * (Kc * (2 * m))) * Γ ≤ s * m / 16 := by
      have := mul_le_mul_of_nonneg_right h160 hmR.le
      have e : 5 * ((b : ℝ) * b * (Kc * (2 * m))) * Γ =
          160 * ((b : ℝ) * b * Kc) * Γ * m / 16 := by
        ring
      rw [e]
      linarith
    have hA3 : 5 * ((L : ℝ) * ρ) * Γ < s * m / 16 := by
      have h1 : (L : ℝ) * ρ ≤ (L + 1) * ρ := by
        linarith [show ((L : ℝ) + 1) * ρ = L * ρ + ρ by ring]
      have h2 : ((L : ℝ) + 1) * ρ < (L + 1) * (1 / (880 * b * (L + 1) * Γ) *
          (b * (11 * (s * m)))) := mul_lt_mul_of_pos_left hρ (by positivity)
      have h3 : ((L : ℝ) + 1) * (1 / (880 * b * (L + 1) * Γ) * (b * (11 * (s * m)))) * Γ =
          s * m / 80 := by
        field_simp [hbpos.ne', hΓ0.ne']
        ring
      have h4 : ((L : ℝ) + 1) * ρ * Γ < s * m / 80 := by
        rw [← h3]
        exact mul_lt_mul_of_pos_right h2 hΓ0
      have h5 := mul_le_mul_of_nonneg_right h1 hΓ0.le
      have e : 5 * ((L : ℝ) * ρ) * Γ = 5 * (L * ρ * Γ) := by ring
      rw [e]
      linarith
    have hsm : (0 : ℝ) < s * m := by
      have : (0 : ℝ) < s := by linarith
      positivity
    rw [mul_add, add_mul] at key
    linarith

end

end B0174
