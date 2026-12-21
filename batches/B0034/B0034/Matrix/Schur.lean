module

public import B0034.Matrix.VectorRank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

namespace B0034

open Finset Matrix B0034.Statements

variable {K : Type*} [Field K] {n : ℕ}

def CutRankLE (A : Matrix (Fin n) (Fin n) K) (k : ℕ) : Prop :=
  ∀ I : Finset (Fin n), (A.submatrix ((↑) : I → Fin n) ((↑) : ↥Iᶜ → Fin n)).rank ≤ k

theorem rank_le_of_support (Y : Matrix (Fin n) (Fin n) K) (S R Z : Finset (Fin n))
    (h : ∀ i j, Y i j ≠ 0 → i ∈ S ∨ j ∈ R ∨ i ∈ Z) : Y.rank ≤ S.card + R.card + Z.card := by
  classical
  obtain ⟨Y₁, hY₁⟩ : ∃ M : Matrix (Fin n) (Fin n) K, ∀ i j, M i j = if i ∈ S then Y i j else 0 :=
    ⟨fun i j => if i ∈ S then Y i j else 0, fun _ _ => rfl⟩
  obtain ⟨Y₂, hY₂⟩ : ∃ M : Matrix (Fin n) (Fin n) K,
      ∀ i j, M i j = if i ∉ S ∧ j ∈ R then Y i j else 0 :=
    ⟨fun i j => if i ∉ S ∧ j ∈ R then Y i j else 0, fun _ _ => rfl⟩
  obtain ⟨Y₃, hY₃⟩ : ∃ M : Matrix (Fin n) (Fin n) K,
      ∀ i j, M i j = if i ∉ S ∧ j ∉ R then Y i j else 0 :=
    ⟨fun i j => if i ∉ S ∧ j ∉ R then Y i j else 0, fun _ _ => rfl⟩
  have hY : Y = Y₁ + Y₂ + Y₃ := by
    ext i j
    rw [Matrix.add_apply, Matrix.add_apply, hY₁, hY₂, hY₃]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ R <;> simp [hi, hj]
  have h1 : Y₁.rank ≤ S.card := rank_le_of_zero_rows Y₁ S fun i hi j => by
    rw [hY₁, ite_eq_right hi]
  have h2 : Y₂.rank ≤ R.card := rank_le_of_zero_cols Y₂ R fun j hj i => by
    rw [hY₂, ite_eq_right fun h => hj h.2]
  have h3 : Y₃.rank ≤ Z.card := rank_le_of_zero_rows Y₃ Z fun i hi j => by
    rw [hY₃]
    by_cases hc : i ∉ S ∧ j ∉ R
    · rw [ite_eq_left hc]
      by_contra hne
      rcases h i j hne with h' | h' | h'
      · exact hc.1 h'
      · exact hc.2 h'
      · exact hi h'
    · rw [ite_eq_right hc]
  have h4 := rank_add_le (Y₁ + Y₂) Y₃
  have h5 := rank_add_le Y₁ Y₂
  rw [hY]
  omega

variable {k : ℕ}

theorem schur_row_eq (A : Matrix (Fin n) (Fin n) K) (eR eS : Fin k → Fin n)
    (hG : IsUnit (A.submatrix eR eS).det) (a : Fin k) (j : Fin n) :
    (A.submatrix id eS * (A.submatrix eR eS)⁻¹ * A.submatrix eR id) (eR a) j = A (eR a) j := by
  have h : (A.submatrix id eS * (A.submatrix eR eS)⁻¹ * A.submatrix eR id).submatrix eR id =
      A.submatrix eR eS * (A.submatrix eR eS)⁻¹ * A.submatrix eR id := by
    ext a j
    rfl
  have h2 := congrFun (congrFun h a) j
  rw [Matrix.mul_nonsing_inv _ hG, Matrix.one_mul] at h2
  exact h2

theorem schur_col_eq (A : Matrix (Fin n) (Fin n) K) (eR eS : Fin k → Fin n)
    (hG : IsUnit (A.submatrix eR eS).det) (i : Fin n) (b : Fin k) :
    (A.submatrix id eS * (A.submatrix eR eS)⁻¹ * A.submatrix eR id) i (eS b) = A i (eS b) := by
  have h : (A.submatrix id eS * (A.submatrix eR eS)⁻¹ * A.submatrix eR id).submatrix id eS =
      A.submatrix id eS * ((A.submatrix eR eS)⁻¹ * A.submatrix eR eS) := by
    rw [Matrix.mul_assoc]
    ext i b
    rfl
  have h2 := congrFun (congrFun h i) b
  rw [Matrix.nonsing_inv_mul _ hG, Matrix.mul_one] at h2
  exact h2

theorem rank_schur_le (A : Matrix (Fin n) (Fin n) K) (eR eS : Fin k → Fin n) :
    (A.submatrix id eS * (A.submatrix eR eS)⁻¹ * A.submatrix eR id).rank ≤ k :=
  (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans (Fintype.card_fin k).le))

theorem schur_offDiag (A : Matrix (Fin n) (Fin n) K) (hcut : CutRankLE A k)
    (eR eS : Fin k → Fin n) (hRS : ∀ a b, eR a ≠ eS b) (hG : IsUnit (A.submatrix eR eS).det)
    {i j : Fin n} (hiS : ∀ b, eS b ≠ i) (hjR : ∀ a, eR a ≠ j)
    (hij : i ≠ j) :
    A i j = (A.submatrix id eS * (A.submatrix eR eS)⁻¹ * A.submatrix eR id) i j := by
  classical
  let _ : Invertible (A.submatrix eR eS) := Matrix.invertibleOfIsUnitDet _ hG
  have hM : Matrix.fromBlocks (A.submatrix eR eS) (A.submatrix eR fun _ : Unit => j)
      (A.submatrix (fun _ : Unit => i) eS) (A.submatrix (fun _ : Unit => i) fun _ : Unit => j) =
      A.submatrix (Sum.elim eR fun _ => i) (Sum.elim eS fun _ => j) := by
    ext x y
    rcases x with a | u <;> rcases y with b | v <;> rfl
  have hR' : ∀ x, (Sum.elim eR fun _ : Unit => i) x ∈ insert i (univ.image eR) := by
    rintro (a | u)
    · exact mem_insert_of_mem (mem_image_of_mem eR (mem_univ a))
    · exact mem_insert_self i _
  have hS' : ∀ y, (Sum.elim eS fun _ : Unit => j) y ∈ (insert i (univ.image eR))ᶜ := by
    rintro (b | v)
    · simp only [Sum.elim_inl, mem_compl, mem_insert, mem_image, mem_univ, true_and, not_or,
        not_exists]
      exact ⟨fun h => hiS b h, fun a h => hRS a b h⟩
    · simp only [Sum.elim_inr, mem_compl, mem_insert, mem_image, mem_univ, true_and, not_or,
        not_exists]
      exact ⟨fun h => hij h.symm, fun a h => hjR a h⟩
  have hrank : (A.submatrix (Sum.elim eR fun _ : Unit => i)
      (Sum.elim eS fun _ : Unit => j)).rank ≤ k := by
    calc (A.submatrix (Sum.elim eR fun _ : Unit => i) (Sum.elim eS fun _ : Unit => j)).rank
        = ((A.submatrix ((↑) : ↥(insert i (univ.image eR)) → Fin n)
            ((↑) : ↥(insert i (univ.image eR))ᶜ → Fin n)).submatrix
            (fun x => ⟨_, hR' x⟩) (fun y => ⟨_, hS' y⟩)).rank := rfl
      _ ≤ _ := Matrix.rank_submatrix_le _ _ _
      _ ≤ k := hcut _
  have hdet : (Matrix.fromBlocks (A.submatrix eR eS) (A.submatrix eR fun _ : Unit => j)
      (A.submatrix (fun _ : Unit => i) eS)
      (A.submatrix (fun _ : Unit => i) fun _ : Unit => j)).det = 0 := by
    by_contra hne
    have h1 := (det_ne_zero_iff_rank_eq _).mp hne
    rw [hM, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1
    omega
  rw [Matrix.det_fromBlocks₁₁, Matrix.det_unique (n := Unit), Matrix.invOf_eq_nonsing_inv] at hdet
  have h2 := (mul_eq_zero.mp hdet).resolve_left hG.ne_zero
  rw [Matrix.sub_apply, sub_eq_zero] at h2
  exact h2

theorem exists_diagonal_rank_sub_le (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A)
    (hcut : CutRankLE A k) :
    ∃ w : Fin n → K, (∀ i, w i ≠ 0) ∧ (A - Matrix.diagonal w).rank ≤ 5 * k := by
  classical
  obtain ⟨I₀, -, hI₀⟩ := exists_max_image univ (fun I : Finset (Fin n) =>
    (A.submatrix ((↑) : I → Fin n) ((↑) : ↥Iᶜ → Fin n)).rank) univ_nonempty
  obtain ⟨R, S, hRX, hSY, hRcard, hSR, hmin⟩ := exists_minor_ne_zero A I₀ I₀ᶜ
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = (A.submatrix ((↑) : I₀ → Fin n) ((↑) : ↥I₀ᶜ → Fin n)).rank :=
    ⟨_, rfl⟩
  have hcut₀ : CutRankLE A k₀ := fun I => by
    rw [hk₀]
    exact hI₀ I (mem_univ I)
  have hk₀k : k₀ ≤ k := by
    rw [hk₀]
    exact hcut I₀
  have hR : R.card = k₀ := hRcard.trans hk₀.symm
  have hS : S.card = k₀ := hSR.trans hR
  obtain ⟨eR, heR⟩ : ∃ e : Fin k₀ → Fin n, e = R.orderEmbOfFin hR := ⟨_, rfl⟩
  obtain ⟨eS, heS⟩ : ∃ e : Fin k₀ → Fin n, e = S.orderEmbOfFin hS := ⟨_, rfl⟩
  have hmemR : ∀ a, eR a ∈ R := fun a => by
    rw [heR]
    exact R.orderEmbOfFin_mem hR a
  have hmemS : ∀ b, eS b ∈ S := fun b => by
    rw [heS]
    exact S.orderEmbOfFin_mem hS b
  have hsurjR : ∀ r ∈ R, ∃ a, eR a = r := fun r hr => by
    have h : r ∈ Set.range (R.orderEmbOfFin hR) := by
      rw [range_orderEmbOfFin]
      exact hr
    obtain ⟨a, ha⟩ := h
    exact ⟨a, by rw [heR]; exact ha⟩
  have hsurjS : ∀ s ∈ S, ∃ b, eS b = s := fun s hs => by
    have h : s ∈ Set.range (S.orderEmbOfFin hS) := by
      rw [range_orderEmbOfFin]
      exact hs
    obtain ⟨b, hb⟩ := h
    exact ⟨b, by rw [heS]; exact hb⟩
  have hG : IsUnit (A.submatrix eR eS).det := by
    rw [heR, heS, ← minor_eq_det A hR hS]
    exact isUnit_iff_ne_zero.mpr hmin
  have hRS : ∀ a b, eR a ≠ eS b := fun a b h => by
    have h1 := hRX (hmemR a)
    have h2 := hSY (hmemS b)
    rw [h] at h1
    exact mem_compl.mp h2 h1
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n) (Fin n) K,
      B = A.submatrix id eS * (A.submatrix eR eS)⁻¹ * A.submatrix eR id := ⟨_, rfl⟩
  have hBrow : ∀ i ∈ R, ∀ j, B i j = A i j := fun i hi j => by
    obtain ⟨a, rfl⟩ := hsurjR i hi
    rw [hB]
    exact schur_row_eq A eR eS hG a j
  have hBcol : ∀ i, ∀ j ∈ S, B i j = A i j := fun i j hj => by
    obtain ⟨b, rfl⟩ := hsurjS j hj
    rw [hB]
    exact schur_col_eq A eR eS hG i b
  have hBoff : ∀ i j, i ∉ R → i ∉ S → j ∉ R → i ≠ j → A i j = B i j :=
    fun i j _ hiS hjR hij => by
      rw [hB]
      exact schur_offDiag A hcut₀ eR eS hRS hG
        (fun b h => hiS (h ▸ hmemS b)) (fun a h => hjR (h ▸ hmemR a)) hij
  have hBrank : B.rank ≤ k₀ := by
    rw [hB]
    exact rank_schur_le A eR eS
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset (Fin n), Z = univ.filter fun i => i ∉ R ∧ i ∉ S ∧ A i i = B i i :=
    ⟨_, rfl⟩
  have hmemZ : ∀ i, i ∈ Z ↔ (i ∉ R ∧ i ∉ S ∧ A i i = B i i) := fun i => by
    rw [hZ, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hZcard : Z.card ≤ 2 * k₀ := by
    have h1 := rank_rows_of_isUnit A hA Z
    have h2 := rank_le_cols (A.submatrix ((↑) : Z → Fin n) id) Z
    have h3 : ((A.submatrix ((↑) : Z → Fin n) id).submatrix id
        ((↑) : ↥Zᶜ → Fin n)).rank ≤ k₀ := hcut₀ Z
    have h4 : (A.submatrix ((↑) : Z → Fin n) id).submatrix id ((↑) : Z → Fin n) =
        B.submatrix ((↑) : Z → Fin n) ((↑) : Z → Fin n) := by
      ext i j
      have hi := (hmemZ i).mp i.2
      have hj := (hmemZ j).mp j.2
      show A i j = B i j
      by_cases hij : (i : Fin n) = j
      · rw [← hij]
        exact hi.2.2
      · exact hBoff i j hi.1 hi.2.1 hj.1 hij
    have h5 : (B.submatrix ((↑) : Z → Fin n) ((↑) : Z → Fin n)).rank ≤ k₀ :=
      (Matrix.rank_submatrix_le _ _ _).trans hBrank
    rw [h4] at h2
    omega
  obtain ⟨w, hw⟩ : ∃ w : Fin n → K,
      ∀ i, w i = if i ∉ R ∧ i ∉ S ∧ A i i ≠ B i i then A i i - B i i else 1 :=
    ⟨fun i => if i ∉ R ∧ i ∉ S ∧ A i i ≠ B i i then A i i - B i i else 1, fun _ => rfl⟩
  have hw0 : ∀ i, w i ≠ 0 := fun i => by
    rw [hw i]
    by_cases hc : i ∉ R ∧ i ∉ S ∧ A i i ≠ B i i
    · rw [ite_eq_left hc]
      exact sub_ne_zero.mpr hc.2.2
    · rw [ite_eq_right hc]
      exact one_ne_zero
  have hsupp : ∀ i j, (A - B - Matrix.diagonal w) i j ≠ 0 → i ∈ S ∨ j ∈ R ∨ i ∈ Z := by
    intro i j hne
    by_contra hcon
    push Not at hcon
    obtain ⟨hiS, hjR, hiZ⟩ := hcon
    apply hne
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases hiR : i ∈ R
    · have hij : i ≠ j := fun h => hjR (h ▸ hiR)
      rw [hBrow i hiR j, sub_self, zero_sub, ite_eq_right hij, neg_zero]
    · by_cases hjS : j ∈ S
      · have hij : i ≠ j := fun h => hiS (h ▸ hjS)
        rw [hBcol i j hjS, sub_self, zero_sub, ite_eq_right hij, neg_zero]
      · by_cases hij : i = j
        · subst hij
          have hiZ' : ¬ (A i i = B i i) := fun h => hiZ ((hmemZ i).mpr ⟨hiR, hiS, h⟩)
          rw [ite_eq_left rfl, hw, ite_eq_left ⟨hiR, hiS, hiZ'⟩]
          ring
        · rw [← hBoff i j hiR hiS hjR hij, sub_self, ite_eq_right hij, sub_zero]
  have hYrank := rank_le_of_support (A - B - Matrix.diagonal w) S R Z hsupp
  have hsplit : A - Matrix.diagonal w = B + (A - B - Matrix.diagonal w) := by abel
  refine ⟨w, hw0, ?_⟩
  rw [hsplit]
  have := rank_add_le B (A - B - Matrix.diagonal w)
  omega

end B0034
