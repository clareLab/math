module

public import B0099.PartialShift.Distance
public import B0099.Rank.Graded

@[expose] public section

namespace B0099

open B0044 (partialMapMatrix)

section

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_homogeneous_commuting_pair (u v : ι → ℤ) (d : ℤ)
    (hu : ∀ p q, u p = u q ↔ v p = v q) (hd : ∀ p q, u p = u q + d ↔ v p = v q + 1)
    {A B A' B' : Matrix ι ι F} (hc : A' * B' = B' * A') (hA' : VanishesBelow u 0 A')
    (hB' : VanishesBelow u d B') (hA : IsHomogeneous u 0 A) (hB : IsHomogeneous u d B) :
    ∃ At Bt : Matrix ι ι F, At * Bt = Bt * At ∧ IsHomogeneous v 0 At ∧ IsHomogeneous v 1 Bt ∧
      (A - At).rank ≤ (A - A').rank ∧ (B - Bt).rank ≤ (B - B').rank := by
  refine ⟨homogeneousComponent u 0 A', homogeneousComponent u d B',
    homogeneousComponent_mul_comm hA' hB' hc, ?_, ?_, ?_, ?_⟩
  · intro p q h
    rw [homogeneousComponent_apply] at h
    split_ifs at h with h1
    · rw [(hu p q).mp (by simpa using h1), add_zero]
    · exact absurd rfl h
  · intro p q h
    rw [homogeneousComponent_apply] at h
    split_ifs at h with h1
    · exact (hd p q).mp h1
    · exact absurd rfl h
  · have := rank_homogeneousComponent_le (hA.vanishesBelow.sub hA')
    rwa [homogeneousComponent_sub, hA.homogeneousComponent_eq] at this
  · have := rank_homogeneousComponent_le (hB.vanishesBelow.sub hB')
    rwa [homogeneousComponent_sub, hB.homogeneousComponent_eq] at this

theorem weightProjection_telescoping (w : ι → ℤ) (B Bt : Matrix ι ι F) (hB : IsHomogeneous w 1 B)
    (hE : IsHomogeneous w 1 (B - Bt)) (k₁ : ℤ) (m : ℕ)
    (hN : weightProjection F w (k₁ + m) * Bt ^ m * weightProjection F w k₁ = 0) :
    weightProjection F w (k₁ + m) * B ^ m * weightProjection F w k₁ =
      (∑ j ∈ Finset.range m,
        weightProjection F w (k₁ + m) * Bt ^ (m - 1 - j) * weightProjection F w (k₁ + j + 1)) *
        (B - Bt) * ∑ j ∈ Finset.range m, weightProjection F w (k₁ + j) * B ^ j *
          weightProjection F w k₁ := by
  have hBj : ∀ j : ℕ, IsHomogeneous w j (B ^ j) := fun j => by simpa using hB.pow j
  have hterm : ∀ j ∈ Finset.range m,
      weightProjection F w (k₁ + m) * (Bt ^ (m - 1 - j) * (B - Bt) * B ^ j) *
        weightProjection F w k₁ =
      weightProjection F w (k₁ + m) * Bt ^ (m - 1 - j) * weightProjection F w (k₁ + j + 1) *
        (B - Bt) * (weightProjection F w (k₁ + j) * B ^ j * weightProjection F w k₁) := by
    intro j _
    have hBjR := (hBj j).weightProjection_mul_mul_eq (F := F) (a := k₁ + j) (b := k₁) rfl
    have hER := hE.weightProjection_mul_mul_eq (F := F) (a := k₁ + j + 1) (b := k₁ + j) rfl
    calc weightProjection F w (k₁ + m) * (Bt ^ (m - 1 - j) * (B - Bt) * B ^ j) *
          weightProjection F w k₁ =
        weightProjection F w (k₁ + m) * Bt ^ (m - 1 - j) * (B - Bt) *
          (weightProjection F w (k₁ + j) * B ^ j * weightProjection F w k₁) := by
          rw [hBjR]
          simp only [mul_assoc]
      _ = weightProjection F w (k₁ + m) * Bt ^ (m - 1 - j) *
          (weightProjection F w (k₁ + j + 1) * (B - Bt) * weightProjection F w (k₁ + j)) * B ^ j *
            weightProjection F w k₁ := by
          rw [hER]
          simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  have hcross : ∀ j j' : ℕ, j ≠ j' →
      weightProjection F w (k₁ + m) * Bt ^ (m - 1 - j) * weightProjection F w (k₁ + j + 1) *
        (B - Bt) * (weightProjection F w (k₁ + j') * B ^ j' * weightProjection F w k₁) = 0 := by
    intro j j' hne
    have h0 := hE.weightProjection_mul_mul_eq_zero (F := F) (a := k₁ + j + 1) (b := k₁ + j')
      (by omega)
    calc weightProjection F w (k₁ + m) * Bt ^ (m - 1 - j) * weightProjection F w (k₁ + j + 1) *
          (B - Bt) * (weightProjection F w (k₁ + j') * B ^ j' * weightProjection F w k₁) =
        weightProjection F w (k₁ + m) * Bt ^ (m - 1 - j) *
          (weightProjection F w (k₁ + j + 1) * (B - Bt) * weightProjection F w (k₁ + j')) *
            (B ^ j' * weightProjection F w k₁) := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  rw [Finset.sum_mul, Finset.sum_mul]
  have hsum : ∀ j ∈ Finset.range m,
      weightProjection F w (k₁ + m) * Bt ^ (m - 1 - j) * weightProjection F w (k₁ + j + 1) *
        (B - Bt) * ∑ j' ∈ Finset.range m, weightProjection F w (k₁ + j') * B ^ j' *
          weightProjection F w k₁ =
      weightProjection F w (k₁ + m) * (Bt ^ (m - 1 - j) * (B - Bt) * B ^ j) *
        weightProjection F w k₁ := by
    intro j hj
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem j hj fun j' _ hne => hcross j j' (Ne.symm hne),
      hterm j hj]
  rw [Finset.sum_congr rfl hsum, ← Finset.sum_mul, ← Finset.mul_sum, ← pow_sub_pow_eq_sum,
    mul_sub, sub_mul, hN, sub_zero]

end

variable (K L : ℕ) (F : Type*) [Field F]

def rowBlock (p : Fin (2 * K) × Fin L) : ℤ := p.1.val

theorem secondShift_isHomogeneous :
    IsHomogeneous (rowBlock K L) 0 (partialMapMatrix F (secondShift K L)) := by
  intro p q h
  rw [partialMapMatrix_apply] at h
  split_ifs at h with h1
  · have := ((secondShift_eq_some K L p q).mp h1).1
    simp only [rowBlock, add_zero]
    omega
  · exact absurd rfl h

theorem firstShift_isHomogeneous :
    IsHomogeneous (rowBlock K L) 1 (partialMapMatrix F (firstShift K L)) := by
  intro p q h
  rw [partialMapMatrix_apply] at h
  split_ifs at h with h1
  · have := ((firstShift_eq_some K L p q).mp h1).1
    simp only [rowBlock]
    omega
  · exact absurd rfl h

theorem firstShift_pow_rowBlock_apply (m : ℕ) (k₀ k₁ : ℕ) (p q : Fin (2 * K) × Fin L) :
    (weightProjection F (rowBlock K L) k₀ * partialMapMatrix F (firstShift K L) ^ m *
      weightProjection F (rowBlock K L) k₁) p q =
      if p.1.val = k₀ ∧ q.1.val = k₁ ∧ p.1.val = q.1.val + m ∧ p.2.val = q.2.val then 1
      else 0 := by
  rw [mul_weightProjection_apply, weightProjection_mul_apply, firstShift_pow_apply]
  simp only [rowBlock, Nat.cast_inj]
  split_ifs <;> first | rfl | omega

theorem firstHalfProjection_mul_rowBlock (k₀ : ℕ) (hk₀ : K ≤ k₀) :
    firstHalfProjection K L F * weightProjection F (rowBlock K L) k₀ = 0 := by
  ext p q
  rw [mul_weightProjection_apply, firstHalfProjection, coordinateProjection,
    Matrix.diagonal_apply, Matrix.zero_apply]
  simp only [rowBlock, Nat.cast_inj, decide_eq_true_eq]
  split_ifs <;> first | rfl | omega | (subst_vars; omega)

theorem rowBlock_mul_firstHalfProjection (k₁ : ℕ) (hk₁ : k₁ < K) :
    weightProjection F (rowBlock K L) k₁ * firstHalfProjection K L F =
      weightProjection F (rowBlock K L) k₁ := by
  ext p q
  rw [weightProjection_mul_apply, firstHalfProjection, coordinateProjection, weightProjection,
    coordinateProjection, Matrix.diagonal_apply, Matrix.diagonal_apply]
  simp only [rowBlock, Nat.cast_inj, decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

theorem exists_vanishing_row (M : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F)
    (hM : IsHomogeneous (rowBlock K L) 0 M) (hrank : M.rank < K) (f : Fin K → ℕ)
    (hf : Function.Injective f) :
    ∃ t, ∀ p q, p.1.val = f t → M p q = 0 := by
  by_contra h
  simp only [not_exists, not_forall, exists_prop] at h
  choose s c hs hc using h
  have hsc : ∀ t, (s t).1.val = (c t).1.val := fun t => by
    have := hM (s t) (c t) (hc t)
    simp only [rowBlock, add_zero, Nat.cast_inj] at this
    exact this
  have := card_le_rank_of_lowerTriangular M s c f hf hc fun t t' h => by
    have := hM (s t) (c t') h
    simp only [rowBlock, add_zero, Nat.cast_inj] at this
    have h1 := hs t
    have h2 := hs t'
    have h3 := hsc t'
    omega
  rw [Fintype.card_fin] at this
  omega

theorem le_rank_of_homogeneous
    (At Bt : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F) (hc : At * Bt = Bt * At)
    (hAt : IsHomogeneous (rowBlock K L) 0 At) (hBt : IsHomogeneous (rowBlock K L) 1 Bt)
    (hrank : (partialMapMatrix F (secondShift K L) - At).rank < K) :
    L ≤ (partialMapMatrix F (firstShift K L) - Bt).rank := by
  have hD := (secondShift_isHomogeneous K L F).sub hAt
  obtain ⟨t₁, ht₁⟩ := exists_vanishing_row K L F _ hD hrank (fun t => t.val) Fin.val_injective
  obtain ⟨t₀, ht₀⟩ := exists_vanishing_row K L F _ hD hrank (fun t => K + t.val)
    fun x y h => Fin.ext (by simpa using h)
  set k₁ : ℕ := t₁.val with hk₁
  set k₀ : ℕ := K + t₀.val with hk₀
  have hk₁K : k₁ < K := t₁.isLt
  have hk₀K : K ≤ k₀ := by omega
  have hk₀2 : k₀ < 2 * K := by have := t₀.isLt; omega
  set A := partialMapMatrix F (secondShift K L) with hA
  set B := partialMapMatrix F (firstShift K L) with hB
  set R : ℤ → Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F :=
    weightProjection F (rowBlock K L) with hR
  have hRA : ∀ k : ℤ, R k * A = A * R k := fun k =>
    (secondShift_isHomogeneous K L F).weightProjection_mul_eq (by ring)
  have hRAt : ∀ k : ℤ, R k * At = At * R k := fun k => hAt.weightProjection_mul_eq (by ring)
  have hrow : ∀ k : ℕ, (∀ p q, p.1.val = k → (A - At) p q = 0) → R k * A = R k * At := by
    intro k hk
    rw [← sub_eq_zero, ← mul_sub]
    ext p q
    rw [weightProjection_mul_apply, Matrix.zero_apply]
    split_ifs with h
    · exact hk p q (by simpa [rowBlock] using h)
    · rfl
  have e2 := hrow k₀ ht₀
  have e4 : At * R k₁ = A * R k₁ := by rw [← hRAt, ← hrow k₁ ht₁, hRA]
  have hN : R k₀ * Bt ^ (k₀ - k₁) * R k₁ = 0 := by
    set N := R k₀ * Bt ^ (k₀ - k₁) * R k₁ with hNdef
    have e3 : At * Bt ^ (k₀ - k₁) = Bt ^ (k₀ - k₁) * At :=
      ((show Commute At Bt from hc).pow_right _).eq
    have hAN : A * N = N * A := by
      calc A * N = A * R k₀ * Bt ^ (k₀ - k₁) * R k₁ := by simp only [hNdef, mul_assoc]
        _ = R k₀ * At * Bt ^ (k₀ - k₁) * R k₁ := by rw [← hRA, e2]
        _ = R k₀ * (At * Bt ^ (k₀ - k₁)) * R k₁ := by simp only [mul_assoc]
        _ = R k₀ * (Bt ^ (k₀ - k₁) * At) * R k₁ := by rw [e3]
        _ = R k₀ * Bt ^ (k₀ - k₁) * (At * R k₁) := by simp only [mul_assoc]
        _ = R k₀ * Bt ^ (k₀ - k₁) * (R k₁ * A) := by rw [e4, hRA]
        _ = N * A := by simp only [hNdef, mul_assoc]
    have hPN : A ^ L * N = N * A ^ L := ((show Commute A N from hAN).pow_left L).eq
    rw [hA, secondShift_pow_eq] at hPN
    have h1 : firstHalfProjection K L F * N = 0 := by
      rw [hNdef, ← mul_assoc, ← mul_assoc, hR, firstHalfProjection_mul_rowBlock K L F k₀ hk₀K,
        zero_mul, zero_mul]
    have h2 : N * firstHalfProjection K L F = N := by
      rw [hNdef, mul_assoc, hR, rowBlock_mul_firstHalfProjection K L F k₁ hk₁K]
    rw [← h2, ← hPN, h1]
  have hE := (firstShift_isHomogeneous K L F).sub hBt
  have htelescope := weightProjection_telescoping (rowBlock K L) B Bt
    (firstShift_isHomogeneous K L F) hE k₁ (k₀ - k₁)
    (by rw [show (k₁ : ℤ) + ((k₀ - k₁ : ℕ) : ℤ) = k₀ by omega]; exact hN)
  rw [show (k₁ : ℤ) + ((k₀ - k₁ : ℕ) : ℤ) = k₀ by omega] at htelescope
  have hle : (R k₀ * B ^ (k₀ - k₁) * R k₁).rank ≤ (B - Bt).rank := by
    rw [hR, htelescope]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hge := B0044.card_le_rank_of_cols (κ := Fin L) (R k₀ * B ^ (k₀ - k₁) * R k₁)
    (fun x => (⟨k₁, by omega⟩, x)) (fun x => (⟨k₀, hk₀2⟩, x)) (fun _ => 1)
    (fun x y h => (Prod.ext_iff.mp h).2) (fun _ => one_ne_zero) fun x i => by
      rw [hR, hB, firstShift_pow_rowBlock_apply]
      refine if_congr ⟨fun h => Prod.ext (Fin.ext h.1) (Fin.ext h.2.2.2), fun h => ?_⟩ rfl rfl
      subst h
      exact ⟨rfl, rfl, show k₀ = k₁ + (k₀ - k₁) by omega, rfl⟩
  rw [Fintype.card_fin] at hge
  omega

theorem filtration_compatible
    (A' B' : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F) (hc : A' * B' = B' * A')
    (h : (∀ p q, A' p q ≠ 0 → q.1 ≤ p.1) ∧ (∀ p q, B' p q ≠ 0 → q.1.val + 1 ≤ p.1.val) ∨
      (∀ p q, A' p q ≠ 0 → p.1 ≤ q.1) ∧ (∀ p q, B' p q ≠ 0 → p.1.val ≤ q.1.val + 1)) :
    K ≤ (partialMapMatrix F (secondShift K L) - A').rank ∨
      L ≤ (partialMapMatrix F (firstShift K L) - B').rank := by
  obtain ⟨At, Bt, hcomm, hAt, hBt, hrA, hrB⟩ :
      ∃ At Bt : Matrix (Fin (2 * K) × Fin L) (Fin (2 * K) × Fin L) F, At * Bt = Bt * At ∧
        IsHomogeneous (rowBlock K L) 0 At ∧ IsHomogeneous (rowBlock K L) 1 Bt ∧
        (partialMapMatrix F (secondShift K L) - At).rank ≤
          (partialMapMatrix F (secondShift K L) - A').rank ∧
        (partialMapMatrix F (firstShift K L) - Bt).rank ≤
          (partialMapMatrix F (firstShift K L) - B').rank := by
    rcases h with ⟨hA', hB'⟩ | ⟨hA', hB'⟩
    · refine exists_homogeneous_commuting_pair (rowBlock K L) (rowBlock K L) 1 (fun _ _ => Iff.rfl)
        (fun _ _ => Iff.rfl) hc (fun p q hpq => ?_) (fun p q hpq => ?_)
        (secondShift_isHomogeneous K L F) (firstShift_isHomogeneous K L F)
      · by_contra hne
        have h1 : q.1.val ≤ p.1.val := hA' p q hne
        simp only [rowBlock] at hpq
        omega
      · by_contra hne
        have h1 := hB' p q hne
        simp only [rowBlock] at hpq
        omega
    · refine exists_homogeneous_commuting_pair (fun p => -rowBlock K L p) (rowBlock K L) (-1)
        (fun _ _ => by simp only [rowBlock]; omega)
        (fun _ _ => by simp only [rowBlock]; omega) hc (fun p q hpq => ?_)
        (fun p q hpq => ?_) (fun p q hpq => ?_) (fun p q hpq => ?_)
      · by_contra hne
        have h1 : p.1.val ≤ q.1.val := hA' p q hne
        simp only [rowBlock] at hpq
        omega
      · by_contra hne
        have h1 := hB' p q hne
        simp only [rowBlock] at hpq
        omega
      · have h1 := secondShift_isHomogeneous K L F p q hpq
        simp only [rowBlock] at h1 ⊢
        omega
      · have h1 := firstShift_isHomogeneous K L F p q hpq
        simp only [rowBlock] at h1 ⊢
        omega
  by_cases hk : K ≤ (partialMapMatrix F (secondShift K L) - A').rank
  · exact Or.inl hk
  · exact Or.inr ((le_rank_of_homogeneous K L F At Bt hcomm hAt hBt (by omega)).trans hrB)

end B0099
