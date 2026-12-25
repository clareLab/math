module

public import B0120.Heisenberg.CommonShift

@[expose] public section

namespace B0120

open Module Matrix

theorem common_shift_arith (q p b T R Z z₀ D E N : ℝ) (hq : 2 ≤ q) (hp : 2 * p + 2 = q)
    (hp0 : 0 ≤ p) (_hR : 0 ≤ R) (_hz₀ : 0 ≤ z₀) (_hD : 0 ≤ D) (_hE : 0 ≤ E) (_hb : 0 ≤ b)
    (hT : T = R + q * Z) (h0 : q * D + 2 * R ≤ 2 * q * R) (hz : D ≤ 2 * (q - 1) * z₀)
    (hZ : D ≤ 2 * Z) (hP : q * z₀ + p * E ≤ q * Z) (hN : N ≤ q * z₀ + D)
    (hN' : q * q * b ≤ R + N) (hEig : 2 * q * q * b ≤ D + 2 * E) :
    (q = 2 → q ^ 3 * b ≤ 3 * T) ∧ (q = 4 → 19 * q ^ 3 * b ≤ 56 * T) ∧
      (8 ≤ q → q ^ 4 * b ≤ (3 * q - 1) * T) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h
    have hp' : p = 0 := by linarith
    subst hp'
    nlinarith
  · subst h
    have hp' : p = 1 := by linarith
    subst hp'
    nlinarith
  · have hp' : p = (q - 2) / 2 := by linarith
    subst hp'
    have hq1 : 0 < q - 1 := by linarith
    have hA : q ^ 2 * D ≤ 2 * (q - 1) * T := by
      have h1 : q * (q - 1) * D ≤ q * (q - 1) * (2 * Z) :=
        mul_le_mul_of_nonneg_left hZ (by positivity)
      have h2 : q * D ≤ 2 * (q - 1) * R := by linarith
      rw [hT]
      nlinarith
    have hB : 2 * (q - 1) * (q - 2) * q ^ 2 * b - (q ^ 2 - 7 * q + 2) * D ≤
        4 * (q - 1) * T := by
      have h1 : 2 * q * D ≤ 4 * (q - 1) * R := by linarith
      have h2 : 2 * q * D ≤ 4 * (q - 1) * (q * z₀) := by
        have := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 2 * q)
        nlinarith
      have h3 : (q - 1) * (q - 2) * (2 * q ^ 2 * b - D) ≤ (q - 1) * (q - 2) * (2 * E) := by
        refine mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
      have h4 : 4 * (q - 1) * (q * z₀ + (q - 2) / 2 * E) ≤ 4 * (q - 1) * (q * Z) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
      rw [hT]
      linarith
    have hc : 0 ≤ q ^ 2 - 7 * q + 2 := by nlinarith
    rcases le_total (2 * (q - 1) * q ^ 2 * b) ((3 * q - 1) * D) with hd | hd
    · have h1 : (3 * q - 1) * (q ^ 2 * D) ≤ (3 * q - 1) * (2 * (q - 1) * T) :=
        mul_le_mul_of_nonneg_left hA (by linarith)
      have h2 : q ^ 2 * (2 * (q - 1) * q ^ 2 * b) ≤ q ^ 2 * ((3 * q - 1) * D) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      have h3 : 2 * (q - 1) * (q ^ 4 * b) ≤ 2 * (q - 1) * ((3 * q - 1) * T) := by nlinarith
      exact le_of_mul_le_mul_left h3 (by linarith)
    · have h1 : (3 * q - 1) * (2 * (q - 1) * (q - 2) * q ^ 2 * b - (q ^ 2 - 7 * q + 2) * D) ≤
          (3 * q - 1) * (4 * (q - 1) * T) := mul_le_mul_of_nonneg_left hB (by linarith)
      have h2 : (q ^ 2 - 7 * q + 2) * ((3 * q - 1) * D) ≤
          (q ^ 2 - 7 * q + 2) * (2 * (q - 1) * q ^ 2 * b) := mul_le_mul_of_nonneg_left hd hc
      have h3 : 4 * (q - 1) * (q ^ 4 * b) ≤ 4 * (q - 1) * ((3 * q - 1) * T) := by nlinarith
      exact le_of_mul_le_mul_left h3 (by linarith)

theorem heisenbergCommonShift : Statements.HeisenbergCommonShift := by
  intro F K _ _ _ _ b c A B hF hK hc
  classical
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  obtain ⟨ψ, hψ1, hψpm⟩ := exists_sign_character (K := K) hF
  have hneg : (-1 : K) ≠ 1 := fun h => h2 (by linear_combination -h)
  have hψ : ψ ≠ 1 := fun h => hneg (by simpa [h] using hψ1.symm)
  have : CharP F 2 := ringChar.of_eq hF
  obtain ⟨n, -, hcard⟩ := FiniteField.card F 2
  have hq : (Fintype.card F : K) ≠ 0 := by
    rw [hcard]; push_cast; exact pow_ne_zero _ h2
  have hrank := rank_convolutionMatrix_eq ψ hψ hq (fun _ => c) A B
  set z := fun l => finrank K ↥(LinearMap.range (fiberOperator ψ (fun _ => c) A B l)) with hz
  set l₀ := c⁻¹ with hl₀def
  have hl₀ : ψ (l₀ * c) = -1 := by rw [hl₀def, inv_mul_cancel₀ hc, hψ1]
  have hl₀0 : l₀ ≠ 0 := inv_ne_zero hc
  have hshift : ∀ l, ψ ((l + l₀) * c) = -ψ (l * c) := fun l => by
    rw [add_mul, AddChar.map_add_eq_mul, hl₀]; ring
  have hψ0 : ∀ l, ψ (l * c) = -1 → l ≠ 0 := fun l h hl => by
    rw [hl, zero_mul, AddChar.map_zero_eq_one] at h; exact hneg h.symm
  set Sp := Finset.univ.filter (fun l : F => l ≠ 0 ∧ ψ (l * c) = 1) with hSp
  set Sm := Finset.univ.filter (fun l : F => ψ (l * c) = -1) with hSm
  have hdisj : Disjoint Sp Sm := by
    rw [Finset.disjoint_filter]
    intro l _ h h'
    rw [h.2] at h'; exact hneg h'.symm
  have hunion : Finset.univ.erase 0 = Sp ∪ Sm := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, hSp, hSm,
      Finset.mem_filter, true_and]
    constructor
    · intro hl
      rcases hψpm (l * c) with h | h
      · exact Or.inl ⟨hl, h⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact h.1
      · exact hψ0 l h
  have h0Sp : (0 : F) ∉ Sp := by simp [hSp]
  have hSmeq : Sm = (insert 0 Sp).map (Equiv.addRight l₀).toEmbedding := by
    ext l
    simp only [hSm, hSp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Finset.mem_insert, Equiv.addRight_symm_apply]
    have e := hshift (l + -l₀)
    rw [neg_add_cancel_right] at e
    constructor
    · intro h
      by_cases h0 : l + -l₀ = 0
      · exact Or.inl h0
      · refine Or.inr ⟨h0, ?_⟩
        rw [h] at e
        linear_combination e
    · rintro (h | ⟨-, h⟩)
      · rw [show l = l₀ by linear_combination h]; exact hl₀
      · rw [e, h]
  have hcardS : Sm.card = Sp.card + 1 := by
    rw [hSmeq, Finset.card_map, Finset.card_insert_of_notMem h0Sp]
  have hcardU : Sp.card + Sm.card = Fintype.card F - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hunion, Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ]
  have hq2 : 2 ≤ Fintype.card F := by
    rw [hcard]
    exact le_self_pow₀ (by norm_num) (PNat.ne_zero n) |>.trans' (by norm_num)
  have hp : 2 * Sp.card + 2 = Fintype.card F := by omega
  have hsumZ : ∑ l ∈ Finset.univ.erase 0, z l = z l₀ + ∑ l ∈ Sp, (z l + z (l + l₀)) := by
    rw [hunion, Finset.sum_union hdisj, hSmeq, Finset.sum_map, Finset.sum_insert h0Sp,
      Finset.sum_add_distrib]
    simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, zero_add]
    ring
  have hP : Fintype.card F * z l₀ +
      Sp.card * ∑ s, ∑ t, ((2 : K) • 1 + characterSum ψ A s - characterSum ψ A t).rank ≤
      Fintype.card F * ∑ l ∈ Finset.univ.erase 0, z l := by
    rw [hsumZ, mul_add]
    have e : Fintype.card F * ∑ l ∈ Sp, (z l + z (l + l₀)) =
        ∑ l ∈ Sp, Fintype.card F * (z l + z (l + l₀)) := Finset.mul_sum _ _ _
    have : Sp.card * ∑ s, ∑ t, ((2 : K) • 1 + characterSum ψ A s - characterSum ψ A t).rank ≤
        ∑ l ∈ Sp, Fintype.card F * (z l + z (l + l₀)) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun l hl => ?_
      have hl' := (Finset.mem_filter.1 hl).2
      exact sum_rank_two_add_sub_le_fiber ψ c A B l (l + l₀) hl'.1 (hψ0 _ (by rw [hshift, hl'.2]))
        hl'.2 (by rw [hshift, hl'.2])
    omega
  have hZ : (∑ s, ∑ t, (characterSum ψ A s - characterSum ψ A t).rank) * (Fintype.card F - 1) ≤
      2 * (Fintype.card F - 1) * ∑ l ∈ Finset.univ.erase 0, z l := by
    rw [Finset.mul_sum]
    calc _ = ∑ _l ∈ Finset.univ.erase (0 : F),
          ∑ s, ∑ t, (characterSum ψ A s - characterSum ψ A t).rank := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            smul_eq_mul]
          ring
      _ ≤ _ := Finset.sum_le_sum fun l hl =>
          sum_rank_sub_le_fiber ψ (fun _ => c) A B l (Finset.ne_of_mem_erase hl)
  have h0 := sum_rank_sub_add_le ψ A B
  have hzl₀ := sum_rank_sub_le_fiber ψ (fun _ => c) A B l₀ hl₀0
  have hN := sum_rank_neg_add_le_fiber ψ hψ hq c A B l₀ hl₀0 hl₀
  have hN' := card_sq_mul_le_sum_rank A B h2 ψ
  have hEig := card_sq_mul_le_sum_rank_sub ψ A h2
  have key := common_shift_arith (Fintype.card F) Sp.card b
    (convolutionMatrix (heisenbergSum (fun _ => c) A B)).rank
    (∑ ρ, ∑ σ, (1 + characterSum ψ A ρ + characterSum ψ B σ).rank)
    (∑ l ∈ Finset.univ.erase 0, z l) (z l₀)
    (∑ s, ∑ t, (characterSum ψ A s - characterSum ψ A t).rank)
    (∑ s, ∑ t, ((2 : K) • 1 + characterSum ψ A s - characterSum ψ A t).rank)
    (∑ s, ∑ σ, ((-1 : K) • 1 + characterSum ψ A s + characterSum ψ B σ).rank)
    (by exact_mod_cast hq2) (by exact_mod_cast hp) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hrank) (by exact_mod_cast h0)
    (by
      have := (Nat.cast_le (α := ℝ)).2 hzl₀
      push_cast [Nat.cast_sub (show 1 ≤ Fintype.card F by omega)] at this
      exact this)
    (by
      have hq1 : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq2
        linarith
      have h' := (Nat.cast_le (α := ℝ)).2 hZ
      push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card F)] at h' ⊢
      by_contra hcon
      rw [not_le] at hcon
      nlinarith [mul_lt_mul_of_pos_right hcon hq1])
    (by exact_mod_cast hP) (by exact_mod_cast hN) (by exact_mod_cast hN')
    (by exact_mod_cast hEig)
  obtain ⟨k2, k4, k8⟩ := key
  have hpow : Fintype.card F = 2 ∨ Fintype.card F = 4 ∨ 8 ≤ Fintype.card F := by
    rw [hcard]
    rcases n with ⟨_ | _ | _ | m, hn⟩
    · exact absurd hn (by norm_num)
    · left; norm_num
    · right; left; norm_num
    · right; right
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (m + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hT : (0 : ℝ) ≤ (convolutionMatrix (heisenbergSum (fun _ => c) A B)).rank := by positivity
  refine ⟨?_, fun h4 => ?_, fun h8 => ?_⟩
  · rcases hpow with h | h | h
    · have := k2 (by exact_mod_cast h)
      exact_mod_cast this
    · have := k4 (by exact_mod_cast h)
      have hb : (0 : ℝ) ≤ b := by positivity
      have : ((Fintype.card F : ℕ) : ℝ) ^ 3 * b ≤ 3 * (convolutionMatrix
          (heisenbergSum (fun _ => c) A B)).rank := by nlinarith
      exact_mod_cast this
    · have h8' : (8 : ℝ) ≤ Fintype.card F := by exact_mod_cast h
      have := k8 h8'
      have hb : (0 : ℝ) ≤ b := by positivity
      have h3 : ((Fintype.card F : ℕ) : ℝ) ^ 3 * b ≤ 3 * (convolutionMatrix
          (heisenbergSum (fun _ => c) A B)).rank := by
        have hq0 : (0 : ℝ) < Fintype.card F := by linarith
        have : (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) ^ 3 * b) ≤
            (Fintype.card F : ℝ) * (3 * (convolutionMatrix
              (heisenbergSum (fun _ => c) A B)).rank) := by nlinarith
        exact le_of_mul_le_mul_left this hq0
      exact_mod_cast h3
  · have := k4 (by exact_mod_cast h4)
    exact_mod_cast this
  · have h8' : (8 : ℝ) ≤ Fintype.card F := by exact_mod_cast h8
    have := k8 h8'
    have e : ((3 * Fintype.card F - 1 : ℕ) : ℝ) = 3 * (Fintype.card F : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have : ((Fintype.card F ^ 4 * b : ℕ) : ℝ) ≤
        ((3 * Fintype.card F - 1 : ℕ) : ℝ) * (convolutionMatrix
          (heisenbergSum (fun _ => c) A B)).rank := by
      rw [e]; push_cast; exact this
    exact_mod_cast this

end B0120
