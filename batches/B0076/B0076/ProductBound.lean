module

public import B0076.Elementary
public import B0076.Kraus.SignAverage
public import B0076.Kraus.PartialTrace
public import B0076.Partition

@[expose] public section

namespace B0076

open Matrix Statements Finset
open scoped Kronecker ComplexOrder
open B0059

theorem posSemidef_fromBlocks_zero {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {X : Matrix m m ℂ} {Y : Matrix n n ℂ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) : (fromBlocks X 0 0 Y).PosSemidef := by
  obtain ⟨F, rfl⟩ := exists_gram_eq hX
  obtain ⟨G, rfl⟩ := exists_gram_eq hY
  have e : fromBlocks (Fᴴ * F) 0 0 (Gᴴ * G) = (fromBlocks F 0 0 G)ᴴ * fromBlocks F 0 0 G := by
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]
    simp
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

theorem posSemidef_of_fromBlocks_zero {m n : Type} [Fintype m] [Fintype n] {X : Matrix m m ℂ}
    {Y : Matrix n n ℂ} (h : (fromBlocks X 0 0 Y).PosSemidef) : X.PosSemidef ∧ Y.PosSemidef :=
  ⟨by convert h.submatrix (Sum.inl : m → m ⊕ n) using 1; ext i j; simp,
    by convert h.submatrix (Sum.inr : n → m ⊕ n) using 1; ext i j; simp⟩

theorem trace_fromBlocks_zero {m n : Type} [Fintype m] [Fintype n] (X : Matrix m m ℂ)
    (Y : Matrix n n ℂ) : trace (fromBlocks X 0 0 Y) = trace X + trace Y := by
  simp [trace, Fintype.sum_sum_type]

theorem smul_one_sub_sum_fromBlocks {m n ι : Type} [DecidableEq m] [DecidableEq n] (c : ℂ)
    (s : Finset ι) (X : ι → Matrix m m ℂ) (Y : ι → Matrix n n ℂ) :
    c • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) - ∑ i ∈ s, fromBlocks (X i) 0 0 (Y i) =
      fromBlocks (c • 1 - ∑ i ∈ s, X i) 0 0 (c • 1 - ∑ i ∈ s, Y i) := by
  ext (i | i) (j | j) <;> simp [Matrix.sum_apply, Matrix.one_apply]

theorem posSemidef_one_sub_sum_of_le {V W J : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [Fintype J] (F : J → Matrix W V ℂ) {x y : J → ℝ} (hxy : ∀ j, x j ≤ y j)
    (h : ((1 : Matrix V V ℂ) - ∑ j, (y j : ℂ) • ((F j)ᴴ * F j)).PosSemidef) :
    ((1 : Matrix V V ℂ) - ∑ j, (x j : ℂ) • ((F j)ᴴ * F j)).PosSemidef := by
  have e : (1 : Matrix V V ℂ) - ∑ j, (x j : ℂ) • ((F j)ᴴ * F j) =
      ((1 : Matrix V V ℂ) - ∑ j, (y j : ℂ) • ((F j)ᴴ * F j)) +
        ∑ j, ((y j - x j : ℝ) : ℂ) • ((F j)ᴴ * F j) := by
    simp only [Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [e]
  exact h.add (posSemidef_sum _ fun j _ => (posSemidef_conjTranspose_mul_self _).smul
    (Complex.zero_le_real.mpr (sub_nonneg.mpr (hxy j))))

theorem posSemidef_smul_one_sub_sum {V W ι : Type} [Fintype V] [DecidableEq V] [Fintype W]
    (s : Finset ι) (F : ι → Matrix W V ℂ) {c N : ℝ} (hN : 0 < N)
    (h : (((c / N : ℝ) : ℂ) • (1 : Matrix V V ℂ) -
      ∑ i ∈ s, ((1 / N : ℝ) : ℂ) • ((F i)ᴴ * F i)).PosSemidef) :
    ((c : ℂ) • (1 : Matrix V V ℂ) - ∑ i ∈ s, (F i)ᴴ * F i).PosSemidef := by
  have hN0 : N ≠ 0 := hN.ne'
  have e1 : N * (c / N) = c := by field_simp
  have e2 : N * (1 / N) = 1 := by field_simp
  have e : (c : ℂ) • (1 : Matrix V V ℂ) - ∑ i ∈ s, (F i)ᴴ * F i =
      (N : ℂ) • (((c / N : ℝ) : ℂ) • (1 : Matrix V V ℂ) -
        ∑ i ∈ s, ((1 / N : ℝ) : ℂ) • ((F i)ᴴ * F i)) := by
    rw [smul_sub, smul_smul, Finset.smul_sum]
    simp only [smul_smul, ← Complex.ofReal_mul, e1, e2, Complex.ofReal_one, one_smul]
  rw [e]
  exact h.smul (Complex.zero_le_real.mpr hN.le)

theorem posSemidef_one_sub_sum_div {V W J : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [Fintype J] (P : J → Matrix W V ℂ) (β : J → ℝ) {b : ℝ} (hb : 0 < b)
    (h : (((b : ℝ) : ℂ) • (1 : Matrix V V ℂ) - ∑ j, (β j : ℂ) • ((P j)ᴴ * P j)).PosSemidef) :
    ((1 : Matrix V V ℂ) - ∑ j, ((β j / b : ℝ) : ℂ) • ((P j)ᴴ * P j)).PosSemidef := by
  have e : (1 : Matrix V V ℂ) - ∑ j, ((β j / b : ℝ) : ℂ) • ((P j)ᴴ * P j) =
      ((1 / b : ℝ) : ℂ) • ((b : ℂ) • (1 : Matrix V V ℂ) - ∑ j, (β j : ℂ) • ((P j)ᴴ * P j)) := by
    rw [smul_sub, smul_smul, Finset.smul_sum, ← Complex.ofReal_mul, one_div_mul_cancel hb.ne',
      Complex.ofReal_one, one_smul]
    simp only [smul_smul, ← Complex.ofReal_mul, one_div_mul_eq_div]
  rw [e]
  exact h.smul (Complex.zero_le_real.mpr (one_div_nonneg.mpr hb.le))

theorem trace_gram_rescale_le {V W : Type} [Fintype V] [Fintype W] (F : Matrix W V ℂ) {c : ℝ}
    (hc : 0 < c) : (trace ((((Real.sqrt (c / (trace (Fᴴ * F)).re) : ℝ) : ℂ) • F)ᴴ *
      (((Real.sqrt (c / (trace (Fᴴ * F)).re) : ℝ) : ℂ) • F))).re ≤ c := by
  rw [gram_sqrt_smul (div_nonneg hc.le (trace_gram_re_nonneg F)), trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]
  rcases (trace_gram_re_nonneg F).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact hc.le
  · rw [div_mul_cancel₀ _ h.ne']

theorem smul_gram_rescale {V W : Type} [Fintype V] [Fintype W] (F : Matrix W V ℂ) {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (e : ℝ) :
    (((trace (Fᴴ * F)).re * e / (c * d) : ℝ) : ℂ) •
      ((((Real.sqrt (c / (trace (Fᴴ * F)).re) : ℝ) : ℂ) • F)ᴴ *
        (((Real.sqrt (c / (trace (Fᴴ * F)).re) : ℝ) : ℂ) • F)) =
      ((e / d : ℝ) : ℂ) • (Fᴴ * F) := by
  rw [gram_sqrt_smul (div_nonneg hc.le (trace_gram_re_nonneg F)), smul_smul,
    ← Complex.ofReal_mul]
  rcases (trace_gram_re_nonneg F).eq_or_lt with h | h
  · rw [eq_zero_of_trace_gram_re F h.symm]
    simp
  · have h0 := h.ne'
    have hc0 := hc.ne'
    have hd0 := hd.ne'
    congr 2
    field_simp

section

variable {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Nonempty A'] [Nonempty B']

theorem hasDecomposition_of_partition [Nonempty A] [Nonempty B] {J : Type} [Fintype J]
    (C : J → Matrix A' A ℂ) (D : J → Matrix B' B ℂ) (s p : J → ℝ) (hs : ∀ j, |s j| ≤ 1)
    (hp : ∀ j, 0 ≤ p j) (hCtr : ∀ j, (trace ((C j)ᴴ * C j)).re ≤ Fintype.card A)
    (hDtr : ∀ j, (trace ((D j)ᴴ * D j)).re ≤ Fintype.card B)
    (hC : ((1 : Matrix A A ℂ) - ∑ j, (p j : ℂ) • ((C j)ᴴ * C j)).PosSemidef)
    (hD : ((1 : Matrix B B ℂ) - ∑ j, (p j : ℂ) • ((D j)ᴴ * D j)).PosSemidef) {q : ℕ}
    (hq : 0 < q) :
    HasDecomposition IsSignedLO
      (fun X => ∑ j, ((p j * s j : ℝ) : ℂ) • Ad (C j ⊗ₖ D j) X)
      (16 * (Fintype.card A + Fintype.card B) + Fintype.card J *
        (Fintype.card A * Fintype.card B) / (q * (Fintype.card A + Fintype.card B))) := by
  have ha : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hb : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  set a : ℝ := (Fintype.card A : ℝ) with ha_def
  set b : ℝ := (Fintype.card B : ℝ) with hb_def
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hab : 0 < a + b := add_pos ha hb
  have hq0' : (q : ℝ) ≠ 0 := hq0.ne'
  have hab' : a + b ≠ 0 := hab.ne'
  set N : ℝ := q * (a + b) with hN_def
  have hN : 0 < N := mul_pos hq0 hab
  obtain ⟨n, hn⟩ : ∃ n : J → ℕ, ∀ j, n j = ⌊N * p j⌋₊ := ⟨_, fun _ => rfl⟩
  have hn1 : ∀ j, (n j : ℝ) / N ≤ p j := fun j => by
    rw [div_le_iff₀ hN, mul_comm, hn]
    exact Nat.floor_le (mul_nonneg hN.le (hp j))
  have hn2 : ∀ j, p j - (n j : ℝ) / N ≤ 1 / N := fun j => by
    have h := Nat.lt_floor_add_one (N * p j)
    rw [← hn] at h
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN]
    linarith
  obtain ⟨m, π, hπ⟩ : ∃ (m : ℕ) (π : Fin m → J), ∀ (M : Type) [AddCommMonoid M] (f : J → M),
      ∑ i, f (π i) = ∑ j, n j • f j :=
    ⟨_, fun i => ((Fintype.equivFin (Σ j, Fin (n j))).symm i).1, fun M _ f => by
      rw [Equiv.sum_comp (Fintype.equivFin (Σ j, Fin (n j))).symm (fun x => f x.1),
        Fintype.sum_sigma]
      simp⟩
  obtain ⟨M, hM⟩ : ∃ M : Fin m → Matrix (A ⊕ B) (A ⊕ B) ℂ, M = fun i =>
      fromBlocks (((1 / N : ℝ) : ℂ) • ((C (π i))ᴴ * C (π i))) 0 0
        (((1 / N : ℝ) : ℂ) • ((D (π i))ᴴ * D (π i))) := ⟨_, rfl⟩
  have hNinv : (0 : ℂ) ≤ ((1 / N : ℝ) : ℂ) := Complex.zero_le_real.mpr (one_div_nonneg.mpr hN.le)
  have hMpsd : ∀ i, (M i).PosSemidef := fun i => by
    simp only [hM]
    exact posSemidef_fromBlocks_zero ((posSemidef_conjTranspose_mul_self _).smul hNinv)
      ((posSemidef_conjTranspose_mul_self _).smul hNinv)
  have hsumn : ∀ {V W : Type} [Fintype V] [Fintype W] (F : J → Matrix W V ℂ),
      ∑ i, ((1 / N : ℝ) : ℂ) • ((F (π i))ᴴ * F (π i)) =
        ∑ j, ((n j / N : ℝ) : ℂ) • ((F j)ᴴ * F j) := by
    intro V W _ _ F
    rw [hπ _ fun j => ((1 / N : ℝ) : ℂ) • ((F j)ᴴ * F j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      mul_one_div]
  have hsum : ((1 : Matrix (A ⊕ B) (A ⊕ B) ℂ) - ∑ i, M i).PosSemidef := by
    have h := smul_one_sub_sum_fromBlocks (1 : ℂ) univ
      (fun i => ((1 / N : ℝ) : ℂ) • ((C (π i))ᴴ * C (π i)))
      (fun i => ((1 / N : ℝ) : ℂ) • ((D (π i))ᴴ * D (π i)))
    simp only [one_smul] at h
    simp only [hM]
    rw [h, hsumn C, hsumn D]
    exact posSemidef_fromBlocks_zero (posSemidef_one_sub_sum_of_le C hn1 hC)
      (posSemidef_one_sub_sum_of_le D hn1 hD)
  have htr : ∀ i, (M i).trace.re ≤ 1 / q := fun i => by
    simp only [hM]
    rw [trace_fromBlocks_zero, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← mul_add]
    calc 1 / N * ((trace ((C (π i))ᴴ * C (π i))).re + (trace ((D (π i))ᴴ * D (π i))).re)
        ≤ 1 / N * (a + b) :=
          mul_le_mul_of_nonneg_left (add_le_add (hCtr _) (hDtr _)) (one_div_nonneg.mpr hN.le)
      _ = 1 / q := by
          rw [hN_def]
          field_simp
  have ht1 : ∑ _k : Fin q, 1 / (q : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hq0.ne']
  obtain ⟨g, hg⟩ := exists_partition_posSemidef (A ⊕ B) m q M (fun _ => 1 / (q : ℝ)) (1 / q) hMpsd
    hsum htr (fun _ => one_div_pos.mpr hq0) ht1
  have h4 : 1 / (q : ℝ) * (1 + Real.sqrt ((q : ℝ) * (1 / q))) ^ 2 = 4 * (a + b) / N := by
    rw [mul_one_div_cancel hq0.ne', Real.sqrt_one, hN_def, mul_div_mul_right _ _ hab.ne']
    ring
  have hgk : ∀ k, (((4 * (a + b) / N : ℝ) : ℂ) • (1 : Matrix (A ⊕ B) (A ⊕ B) ℂ) -
      ∑ i ∈ univ.filter (fun i => g i = k), M i).PosSemidef := fun k => by
    have h := hg k
    simp only [h4, real_smul_one_eq] at h
    exact h
  have hblock : ∀ k, (fromBlocks
      (((4 * (a + b) / N : ℝ) : ℂ) • (1 : Matrix A A ℂ) - ∑ i ∈ univ.filter (fun i => g i = k),
        ((1 / N : ℝ) : ℂ) • ((C (π i))ᴴ * C (π i))) 0 0
      (((4 * (a + b) / N : ℝ) : ℂ) • (1 : Matrix B B ℂ) - ∑ i ∈ univ.filter (fun i => g i = k),
        ((1 / N : ℝ) : ℂ) • ((D (π i))ᴴ * D (π i)))).PosSemidef := fun k => by
    have h := hgk k
    simp only [hM] at h
    rw [smul_one_sub_sum_fromBlocks] at h
    exact h
  have hk : ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] (F : J → Matrix W V ℂ) k,
      (((4 * (a + b) / N : ℝ) : ℂ) • (1 : Matrix V V ℂ) - ∑ i ∈ univ.filter (fun i => g i = k),
        ((1 / N : ℝ) : ℂ) • ((F (π i))ᴴ * F (π i))).PosSemidef →
      (((4 * (a + b) : ℝ) : ℂ) • (1 : Matrix V V ℂ) -
        ∑ γ : {i // g i = k}, (F (π γ))ᴴ * F (π γ)).PosSemidef := by
    intro V W _ _ _ F k h
    rw [← Finset.sum_subtype (p := fun i => g i = k) (univ.filter fun i => g i = k) (by simp)
      (fun i => (F (π i))ᴴ * F (π i))]
    exact posSemidef_smul_one_sub_sum _ (fun i => F (π i)) hN h
  have h4ab : 0 < 4 * (a + b) := by linarith
  have hT := (HasDecomposition.sum univ fun k _ => hasDecomposition_of_gram_le
    (fun γ : {i // g i = k} => C (π γ)) (fun γ => D (π γ)) (fun γ => s (π γ)) (fun γ => hs _)
    h4ab h4ab (hk C k (posSemidef_of_fromBlocks_zero (hblock k)).1)
    (hk D k (posSemidef_of_fromBlocks_zero (hblock k)).2)).smul (1 / N)
  have hR := HasDecomposition.sum univ fun j _ =>
    (hasDecomposition_ad (s j) (hs j) (C j) (D j)).smul (p j - n j / N)
  refine ((hT.add hR).congr fun X => ?_).mono (add_le_add (le_of_eq ?_) ?_)
  · have hTX : ((1 / N : ℝ) : ℂ) • ∑ k, ∑ γ : {i // g i = k},
        (s (π γ) : ℂ) • Ad (C (π γ) ⊗ₖ D (π γ)) X =
        ∑ j, ((n j / N : ℝ) : ℂ) • ((s j : ℂ) • Ad (C j ⊗ₖ D j) X) := by
      rw [Fintype.sum_fiberwise g fun i => (s (π i) : ℂ) • Ad (C (π i) ⊗ₖ D (π i)) X,
        hπ _ fun j => (s j : ℂ) • Ad (C j ⊗ₖ D j) X, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Nat.cast_smul_eq_nsmul ℂ (n j), smul_smul ((1 / N : ℝ) : ℂ) ((n j : ℕ) : ℂ)]
      congr 1
      push_cast
      ring
    rw [hTX, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul, smul_smul]
    congr 1
    push_cast
    ring
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      abs_of_pos (one_div_pos.mpr hN), hN_def]
    field_simp
    ring
  · calc ∑ j, |p j - n j / N| * ((trace ((C j)ᴴ * C j)).re * (trace ((D j)ᴴ * D j)).re)
        ≤ ∑ _j : J, 1 / N * (a * b) := Finset.sum_le_sum fun j _ => by
          rw [abs_of_nonneg (sub_nonneg.mpr (hn1 j))]
          exact mul_le_mul (hn2 j) (mul_le_mul (hCtr j) (hDtr j) (trace_gram_re_nonneg _) ha.le)
            (mul_nonneg (trace_gram_re_nonneg _) (trace_gram_re_nonneg _))
            (one_div_nonneg.mpr hN.le)
      _ = Fintype.card J * (a * b) / N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

theorem hasDecomposition_sum_ad_le [Nonempty A] [Nonempty B] {J : Type} [Fintype J]
    (P : J → Matrix A' A ℂ) (Q : J → Matrix B' B ℂ) (s : J → ℝ) (hs : ∀ j, |s j| ≤ 1)
    (hP : (((Fintype.card B : ℝ) : ℂ) • (1 : Matrix A A ℂ) -
      ∑ j, (((trace ((Q j)ᴴ * Q j)).re : ℝ) : ℂ) • ((P j)ᴴ * P j)).PosSemidef)
    (hQ : (((Fintype.card A : ℝ) : ℂ) • (1 : Matrix B B ℂ) -
      ∑ j, (((trace ((P j)ᴴ * P j)).re : ℝ) : ℂ) • ((Q j)ᴴ * Q j)).PosSemidef)
    {q : ℕ} (hq : 0 < q) :
    HasDecomposition IsSignedLO (fun X => ∑ j, (s j : ℂ) • Ad (P j ⊗ₖ Q j) X)
      (16 * (Fintype.card A + Fintype.card B) + Fintype.card J *
        (Fintype.card A * Fintype.card B) / (q * (Fintype.card A + Fintype.card B))) := by
  have ha : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hb : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  set a : ℝ := (Fintype.card A : ℝ) with ha_def
  set b : ℝ := (Fintype.card B : ℝ) with hb_def
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hα : ∀ j, 0 ≤ (trace ((P j)ᴴ * P j)).re := fun j => trace_gram_re_nonneg _
  have hβ : ∀ j, 0 ≤ (trace ((Q j)ᴴ * Q j)).re := fun j => trace_gram_re_nonneg _
  obtain ⟨C, hCdef⟩ : ∃ C : J → Matrix A' A ℂ,
      C = fun j => ((Real.sqrt (a / (trace ((P j)ᴴ * P j)).re) : ℝ) : ℂ) • P j := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : J → Matrix B' B ℂ,
      D = fun j => ((Real.sqrt (b / (trace ((Q j)ᴴ * Q j)).re) : ℝ) : ℂ) • Q j := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p : J → ℝ,
      p = fun j => (trace ((P j)ᴴ * P j)).re * (trace ((Q j)ᴴ * Q j)).re / (a * b) := ⟨_, rfl⟩
  have hp : ∀ j, 0 ≤ p j := fun j => by
    rw [hpdef]
    exact div_nonneg (mul_nonneg (hα j) (hβ j)) (mul_pos ha hb).le
  have hCtr : ∀ j, (trace ((C j)ᴴ * C j)).re ≤ a := fun j => by
    rw [hCdef]
    exact trace_gram_rescale_le (P j) ha
  have hDtr : ∀ j, (trace ((D j)ᴴ * D j)).re ≤ b := fun j => by
    rw [hDdef]
    exact trace_gram_rescale_le (Q j) hb
  have hpC : ∀ j, (p j : ℂ) • ((C j)ᴴ * C j) =
      (((trace ((Q j)ᴴ * Q j)).re / b : ℝ) : ℂ) • ((P j)ᴴ * P j) := fun j => by
    rw [hpdef, hCdef]
    exact smul_gram_rescale (P j) ha hb _
  have hpD : ∀ j, (p j : ℂ) • ((D j)ᴴ * D j) =
      (((trace ((P j)ᴴ * P j)).re / a : ℝ) : ℂ) • ((Q j)ᴴ * Q j) := fun j => by
    simp only [hpdef, hDdef]
    rw [mul_comm (trace ((P j)ᴴ * P j)).re, mul_comm a b]
    exact smul_gram_rescale (Q j) hb ha _
  have hC : ((1 : Matrix A A ℂ) - ∑ j, (p j : ℂ) • ((C j)ᴴ * C j)).PosSemidef := by
    simp only [hpC]
    exact posSemidef_one_sub_sum_div P _ hb hP
  have hD : ((1 : Matrix B B ℂ) - ∑ j, (p j : ℂ) • ((D j)ᴴ * D j)).PosSemidef := by
    simp only [hpD]
    exact posSemidef_one_sub_sum_div Q _ ha hQ
  refine (hasDecomposition_of_partition C D s p hs hp hCtr hDtr hC hD hq).congr fun X => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hCdef, hDdef]
  dsimp only
  rw [ad_kronecker_sqrt_smul (div_nonneg ha.le (hα j)) (div_nonneg hb.le (hβ j)), smul_smul]
  rcases (hα j).eq_or_lt with h | h
  · rw [eq_zero_of_trace_gram_re (P j) h.symm]
    simp [ad_zero_left]
  rcases (hβ j).eq_or_lt with h' | h'
  · rw [eq_zero_of_trace_gram_re (Q j) h'.symm]
    simp [ad_zero_left]
  have h0 := h.ne'
  have h0' := h'.ne'
  rw [← Complex.ofReal_mul, hpdef]
  congr 2
  field_simp

theorem hasDecomposition_of_isSEPStar_le [Nonempty A] [Nonempty B]
    {G : Map (A × B) (A' × B')} (hG : IsSEPStar G) {δ : ℝ} (hδ : 0 < δ) :
    HasDecomposition IsSignedLO G (16 * (Fintype.card A + Fintype.card B) + δ) := by
  obtain ⟨r, P, Q, s, hs, h1, hG⟩ := hG
  obtain ⟨N₀, -, hT⟩ := exists_tail_decomposition hs h1 hG (half_pos hδ)
  have ha : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hb : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : ℕ → Fin r → M),
      ∑ i ∈ range N₀, ∑ l, f i l = ∑ j : Fin N₀ × Fin r, f j.1 j.2 := by
    intro M _ f
    rw [Finset.sum_range, Fintype.sum_prod_type]
  obtain ⟨q, hq, hqδ⟩ : ∃ q : ℕ, 0 < q ∧ (Fintype.card (Fin N₀ × Fin r) : ℝ) *
      (Fintype.card A * Fintype.card B) / (q * (Fintype.card A + Fintype.card B)) ≤ δ / 2 := by
    have hc : 0 < ((Fintype.card A : ℝ) + Fintype.card B) * (δ / 2) :=
      mul_pos (add_pos ha hb) (half_pos hδ)
    refine ⟨⌈(Fintype.card (Fin N₀ × Fin r) : ℝ) * (Fintype.card A * Fintype.card B) /
      (((Fintype.card A : ℝ) + Fintype.card B) * (δ / 2))⌉₊ + 1, Nat.succ_pos _, ?_⟩
    have h := Nat.le_ceil ((Fintype.card (Fin N₀ × Fin r) : ℝ) *
      (Fintype.card A * Fintype.card B) / (((Fintype.card A : ℝ) + Fintype.card B) * (δ / 2)))
    rw [div_le_iff₀ hc] at h
    rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (add_pos ha hb))]
    push_cast
    nlinarith
  have hhead := hasDecomposition_sum_ad_le (fun j : Fin N₀ × Fin r => P j.1 j.2)
    (fun j => Q j.1 j.2) (fun j => s j.1) (fun j => hs _)
    (by
      have h := posSemidef_sub_sum_weighted_gram_left h1 N₀
      rw [hsum fun i l => (((trace ((Q i l)ᴴ * Q i l)).re : ℝ) : ℂ) • ((P i l)ᴴ * P i l)] at h
      exact h)
    (by
      have h := posSemidef_sub_sum_weighted_gram_right h1 N₀
      rw [hsum fun i l => (((trace ((P i l)ᴴ * P i l)).re : ℝ) : ℂ) • ((Q i l)ᴴ * Q i l)] at h
      exact h) hq
  refine ((hhead.add hT).congr fun X => ?_).mono ?_
  · have hH : ∑ j : Fin N₀ × Fin r, (s j.1 : ℂ) • Ad (P j.1 j.2 ⊗ₖ Q j.1 j.2) X =
        ∑ i ∈ range N₀, (s i : ℂ) • ∑ l, Ad (P i l ⊗ₖ Q i l) X := by
      simp only [Finset.smul_sum]
      exact (hsum fun i l => (s i : ℂ) • Ad (P i l ⊗ₖ Q i l) X).symm
    show G X = ∑ j : Fin N₀ × Fin r, (s j.1 : ℂ) • Ad (P j.1 j.2 ⊗ₖ Q j.1 j.2) X +
      (G X - ∑ i ∈ range N₀, (s i : ℂ) • ∑ l, Ad (P i l ⊗ₖ Q i l) X)
    rw [hH]
    abel
  · linarith

end

theorem product_cost_bound : Statements.ProductCostBound := by
  intro A B A' B' _ _ _ _ _ _ _ _ N
  have hk : (0 : ℝ) < 16 * (Fintype.card A + Fintype.card B) := by
    have h1 : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    have h2 : (0 : ℝ) ≤ Fintype.card B := Nat.cast_nonneg _
    linarith
  have h := cost_isSignedLO_le N hk fun G hG _ _ η hη => by
    classical
    exact hasDecomposition_of_isSEPStar_le hG hη
  rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16), ENNReal.ofReal_add (Nat.cast_nonneg _)
    (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat] at h

end B0076
