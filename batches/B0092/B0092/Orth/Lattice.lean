module

public import B0092.Statements.Main
public import B0092.Orth.Cube
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace B0092

open Finset Matrix B0034 B0034.Statements B0092.Statements

variable {n : ℕ}

theorem mem_latticePreimage (A : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℤ) :
    x ∈ latticePreimage A ↔ ∃ z : Fin n → ℤ, ∀ i, (z i : ℚ) = (A *ᵥ fun j => (x j : ℚ)) i := by
  rw [latticePreimage, AddSubgroup.mem_comap, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, fun i => congrFun hz i⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, funext hz⟩

theorem latticePreimage_finiteIndex (A : Matrix (Fin n) (Fin n) ℚ) :
    (latticePreimage A).FiniteIndex := by
  set D : ℕ := ∏ i, ∏ j, (A i j).den with hD
  have hD0 : D ≠ 0 := by
    rw [hD]
    exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => (A i j).den_nz
  have : NeZero D := ⟨hD0⟩
  let π : (Fin n → ℤ) →+ (Fin n → ZMod D) := (Int.castAddHom (ZMod D)).compLeft (Fin n)
  have hint : ∀ i j, ∃ z : ℤ, A i j * D = z := by
    intro i j
    have hdvd : (A i j).den ∣ D :=
      (dvd_prod_of_mem (fun j => (A i j).den) (mem_univ j)).trans
        (dvd_prod_of_mem (fun i => ∏ j, (A i j).den) (mem_univ i))
    obtain ⟨e, he⟩ := hdvd
    refine ⟨(A i j).num * e, ?_⟩
    rw [he]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hle : π.ker ≤ latticePreimage A := by
    intro x hx
    rw [AddMonoidHom.mem_ker] at hx
    have hx' : ∀ j, (D : ℤ) ∣ x j := fun j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hx j)
    choose w hw using hx'
    choose z hz using hint
    rw [mem_latticePreimage]
    refine ⟨fun i => ∑ j, z i j * w j, fun i => ?_⟩
    simp only [Matrix.mulVec, dotProduct]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [hw j, ← hz i j]
    push_cast
    ring
  exact AddSubgroup.finiteIndex_of_le hle

theorem sum_sq_mulVec_of_orthogonal (B : Matrix (Fin n) (Fin n) ℝ) (hB : Bᵀ * B = 1)
    (w : Fin n → ℝ) : ∑ i, (B *ᵥ w) i ^ 2 = ∑ j, w j ^ 2 := by
  have h : (B *ᵥ w) ⬝ᵥ (B *ᵥ w) = w ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hB, one_mulVec]
  simpa [dotProduct, sq] using h

theorem transpose_mul_self_map_of_mem {A : Matrix (Fin n) (Fin n) ℚ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℚ) :
    (A.map ((↑) : ℚ → ℝ))ᵀ * A.map ((↑) : ℚ → ℝ) = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℚ).mp hA
  have e : A.map ((↑) : ℚ → ℝ) = A.map (Rat.castHom ℝ) := rfl
  rw [e, ← Matrix.transpose_map, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]

theorem sq_toNat_sub_toNat (a b : Bool) :
    ((a.toNat : ℝ) - b.toNat) ^ 2 = if a ≠ b then 1 else 0 := by
  cases a <;> cases b <;> norm_num

theorem exists_class_errors (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℚ) (hn : 0 < n) :
    ∃ (y : Fin n → ℝ) (ξ : (Fin n → Bool) → Fin n → ℝ),
      (∀ x i, ∃ z : ℤ, (∑ j, (A i j : ℝ) * ((x j).toNat : ℝ)) - y i - ξ x i = z) ∧
      ∑ x, ∑ i, ξ x i ^ 2 ≤
        2 ^ n * Real.sqrt (n * Real.log (latticePreimage A).index / 2) := by
  classical
  set L := latticePreimage A with hL
  have hfi : L.FiniteIndex := latticePreimage_finiteIndex A
  have hidx : 0 < L.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  set v : (Fin n → Bool) → (Fin n → ℤ) := fun x j => ((x j).toNat : ℤ) with hv
  set φ : (Fin n → Bool) → (Fin n → ℤ) ⧸ L := fun x => (v x : (Fin n → ℤ) ⧸ L) with hφ
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ n ≤ L.index * (univ.filter fun x => φ x = c).card := by
    set s := univ.image φ with hs
    have hsne : s.Nonempty := univ_nonempty.image _
    obtain ⟨c, -, hmax⟩ := s.exists_max_image
      (fun c => (univ.filter fun x => φ x = c).card) hsne
    refine ⟨c, ?_⟩
    have h1 := card_eq_sum_card_image φ (univ : Finset (Fin n → Bool))
    have h2 : ∑ c' ∈ s, (univ.filter fun x => φ x = c').card ≤
        s.card * (univ.filter fun x => φ x = c).card := by
      calc _ ≤ ∑ _c' ∈ s, (univ.filter fun x => φ x = c).card := sum_le_sum hmax
        _ = _ := by rw [sum_const, smul_eq_mul]
    have h3 : s.card ≤ L.index := by
      let _ : Fintype ((Fin n → ℤ) ⧸ L) := Fintype.ofFinite _
      rw [AddSubgroup.index, Nat.card_eq_fintype_card]
      exact card_le_univ s
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    calc 2 ^ n = _ := h1
      _ ≤ _ := h2
      _ ≤ _ := Nat.mul_le_mul_right _ h3
  set Γ := univ.filter fun x => φ x = c with hΓ
  have hΓne : Γ.Nonempty := by
    rw [← card_pos]
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    rw [h0, mul_zero] at hc
    have h2 : 0 < 2 ^ n := by positivity
    omega
  have hclass : ∀ x ∈ Γ, ∀ x' ∈ Γ, -v x + v x' ∈ L := by
    intro x hx x' hx'
    rw [hΓ, mem_filter] at hx hx'
    exact QuotientAddGroup.eq.mp (hx.2.trans hx'.2.symm)
  set dist : (Fin n → Bool) → (Fin n → Bool) → ℝ :=
    fun x g => ((univ.filter fun i => x i ≠ g i).card : ℝ) with hdist
  set Z : (Fin n → Bool) → ℝ := fun x => Γ.inf' hΓne (dist x) with hZ
  have hZnn : ∀ x, 0 ≤ Z x := fun x => le_inf' _ _ fun g _ => Nat.cast_nonneg _
  have hZstep : ∀ x x' (i : Fin n), (∀ j, j ≠ i → x' j = x j) → Z x' ≤ Z x + 1 := by
    intro x x' i hxx
    obtain ⟨g, hg, hgZ⟩ := Γ.exists_mem_eq_inf' hΓne (dist x)
    have h1 : Z x' ≤ dist x' g := inf'_le _ hg
    have h2 : dist x' g ≤ dist x g + 1 := by
      simp only [hdist]
      have hsub : (univ.filter fun j => x' j ≠ g j) ⊆
          insert i (univ.filter fun j => x j ≠ g j) := by
        intro j hj
        rw [mem_filter] at hj
        rw [mem_insert, mem_filter]
        by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr ⟨mem_univ j, by rw [← hxx j hji]; exact hj.2⟩
      have := (card_le_card hsub).trans (card_insert_le _ _)
      exact_mod_cast this
    have h3 : Z x = dist x g := hgZ
    linarith
  have hZb : ∀ x i b, |Z (Function.update x i b) - Z x| ≤ 1 := by
    intro x i b
    rw [abs_sub_le_iff]
    constructor
    · have := hZstep x (Function.update x i b) i fun j hj => Function.update_of_ne hj _ _
      linarith
    · have := hZstep (Function.update x i b) x i fun j hj => (Function.update_of_ne hj _ _).symm
      linarith
  have hZΓ : ∀ g ∈ Γ, Z g ≤ 0 := by
    intro g hg
    have h1 : Z g ≤ dist g g := inf'_le _ hg
    have h2 : dist g g = 0 := by
      simp only [hdist]
      rw [filter_false_of_mem fun j _ => not_not.mpr rfl, card_empty, Nat.cast_zero]
    linarith
  set EZ := (∑ x, Z x) / 2 ^ n with hEZ
  have hEZnn : 0 ≤ EZ := div_nonneg (sum_nonneg fun x _ => hZnn x) (by positivity)
  have htail := card_le_cube_lower_tail Z hZb hn hEZnn
  have hΓsub : Γ ⊆ univ.filter fun x => Z x ≤ EZ - EZ := by
    intro g hg
    rw [mem_filter, sub_self]
    exact ⟨mem_univ g, hZΓ g hg⟩
  have hΓcard : (Γ.card : ℝ) ≤ 2 ^ n * Real.exp (-2 * EZ ^ 2 / n) := by
    have := card_le_card hΓsub
    calc (Γ.card : ℝ) ≤ ((univ.filter fun x => Z x ≤ EZ - EZ).card : ℝ) := by
          exact_mod_cast this
      _ ≤ _ := htail
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hidx' : (0 : ℝ) < L.index := by exact_mod_cast hidx
  have hcR : (2 : ℝ) ^ n ≤ L.index * Γ.card := by exact_mod_cast hc
  have h1 : (1 : ℝ) ≤ L.index * Real.exp (-2 * EZ ^ 2 / n) := by
    have h2 : (2 : ℝ) ^ n ≤ 2 ^ n * (L.index * Real.exp (-2 * EZ ^ 2 / n)) := by
      calc (2 : ℝ) ^ n ≤ L.index * Γ.card := hcR
        _ ≤ L.index * (2 ^ n * Real.exp (-2 * EZ ^ 2 / n)) :=
          mul_le_mul_of_nonneg_left hΓcard hidx'.le
        _ = _ := by ring
    have h2pos : (0 : ℝ) < 2 ^ n := by positivity
    by_contra hlt
    rw [not_le] at hlt
    have := mul_lt_mul_of_pos_left hlt h2pos
    linarith
  have hlog : 2 * EZ ^ 2 / n ≤ Real.log L.index := by
    have h2 := Real.log_le_log one_pos h1
    rw [Real.log_one, Real.log_mul hidx'.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    have : -2 * EZ ^ 2 / n = -(2 * EZ ^ 2 / n) := by ring
    linarith
  have hEZle : EZ ≤ Real.sqrt (n * Real.log L.index / 2) := by
    have h2 := (div_le_iff₀ hn').mp hlog
    exact (le_abs_self EZ).trans (Real.abs_le_sqrt (by linarith))
  choose gsel hgsel hgZ using fun x => Γ.exists_mem_eq_inf' hΓne (dist x)
  obtain ⟨x₀, hx₀⟩ := id hΓne
  set B := A.map ((↑) : ℚ → ℝ) with hB
  have hBo : Bᵀ * B = 1 := transpose_mul_self_map_of_mem hA
  refine ⟨fun i => ∑ j, B i j * (v x₀ j : ℝ),
    fun x => B *ᵥ fun j => (v x j : ℝ) - (v (gsel x) j : ℝ), fun x i => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (mem_latticePreimage A _).mp (hclass x₀ hx₀ (gsel x) (hgsel x))
    refine ⟨z i, ?_⟩
    have hzi := congrArg ((↑) : ℚ → ℝ) (hz i)
    simp only [Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
      Pi.add_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg] at hzi
    rw [hzi]
    simp only [Matrix.mulVec, dotProduct, hB, Matrix.map_apply, hv]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  · have hrow : ∀ x, ∑ i, (B *ᵥ fun j => (v x j : ℝ) - (v (gsel x) j : ℝ)) i ^ 2 = Z x := by
      intro x
      rw [sum_sq_mulVec_of_orthogonal B hBo]
      show _ = Γ.inf' hΓne (dist x)
      rw [hgZ x]
      simp only [hdist, hv]
      rw [card_filter]
      push_cast
      refine sum_congr rfl fun j _ => ?_
      rw [← sq_toNat_sub_toNat]
    rw [sum_congr rfl fun x _ => hrow x]
    have : ∑ x, Z x = 2 ^ n * EZ := by
      rw [hEZ]
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hEZle (by positivity)

end B0092
