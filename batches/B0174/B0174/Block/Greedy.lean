module

public import B0174.Block.Projection
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

namespace B0174

open Matrix Module Statements Submodule

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

def vanishing (R : Set ι) : Submodule ℂ (ι → ℂ) where
  carrier := {v | ∀ k ∈ R, v k = 0}
  add_mem' := fun ha hb k hk => by simp [ha k hk, hb k hk]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ hv k hk => by simp [hv k hk]

def rowSpace (M : Matrix ι (Fin w) ℂ) (R : Set ι) : Submodule ℂ (Fin w → ℂ) :=
  span ℂ (M '' R)

theorem blockSpan_eq_vanishing {s m : ℕ} (I : Finset (Fin s)) :
    blockSpan (m := m) I = vanishing {k : Fin s × Fin m | k.1 ∉ I} := rfl

omit [DecidableEq ι] in
theorem finrank_rowSpace_eq_rank (M : Matrix ι (Fin w) ℂ) (R : Set ι) :
    finrank ℂ ↥(rowSpace M R) = (M.submatrix (Subtype.val : R → ι) id).rank := by
  have h : Set.range (M.submatrix (Subtype.val : R → ι) id).row = M '' R := by
    ext v
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [rank_eq_finrank_span_row, h]
  rfl

omit [DecidableEq ι] in
theorem finrank_inf_vanishing (M : Matrix ι (Fin w) ℂ) (hM : M.rank = w) (R : Set ι) :
    finrank ℂ ↥(LinearMap.range M.mulVecLin ⊓ vanishing R) + finrank ℂ ↥(rowSpace M R) = w := by
  set MR := M.submatrix (Subtype.val : R → ι) id with hMR
  have hker : LinearMap.ker M.mulVecLin = ⊥ := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have h2 : finrank ℂ ↥(LinearMap.range M.mulVecLin) = w := hM
    rw [h2, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hinj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.mp hker
  have hmap : (LinearMap.ker MR.mulVecLin).map M.mulVecLin =
      LinearMap.range M.mulVecLin ⊓ vanishing R := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf, LinearMap.mem_range]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨⟨c, rfl⟩, fun k hk => ?_⟩
      have := congr_fun hc ⟨k, hk⟩
      simpa [hMR, Matrix.mulVec, dotProduct] using this
    · rintro ⟨⟨c, rfl⟩, hv⟩
      refine ⟨c, ?_, rfl⟩
      funext k
      have := hv k.1 k.2
      simpa [hMR, Matrix.mulVec, dotProduct] using this
  rw [← hmap, finrank_map_of_injective _ hinj, finrank_rowSpace_eq_rank]
  have h := LinearMap.finrank_range_add_finrank_ker MR.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  have : MR.rank = finrank ℂ ↥(LinearMap.range MR.mulVecLin) := rfl
  have h' : (M.submatrix (Subtype.val : R → ι) id).rank = MR.rank := rfl
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem rows_linearIndependent (M : Matrix ι (Fin w) ℂ) (e : Fin w ↪ ι)
    (he : (M.submatrix e id).det ≠ 0) : LinearIndependent ℂ (fun i => M (e i)) := by
  exact linearIndependent_rows_of_det_ne_zero he

omit [Fintype ι] [DecidableEq ι] in
theorem card_filter_mem_le (M : Matrix ι (Fin w) ℂ) (e : Fin w ↪ ι)
    (he : (M.submatrix e id).det ≠ 0) (R : Set ι) [DecidablePred (· ∈ R)] :
    (Finset.univ.filter fun i => e i ∈ R).card ≤ finrank ℂ ↥(rowSpace M R) := by
  set F := Finset.univ.filter fun i => e i ∈ R with hF
  have hli : LinearIndependent ℂ (fun i : F => M (e i)) :=
    (rows_linearIndependent M e he).comp _ Subtype.val_injective
  have h1 := finrank_span_eq_card hli
  have h2 : span ℂ (Set.range fun i : F => M (e i)) ≤ rowSpace M R := by
    refine span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hi : e i ∈ R := (Finset.mem_filter.mp i.2).2
    exact subset_span ⟨e i, hi, rfl⟩
  have h3 := Submodule.finrank_mono h2
  rw [h1, Fintype.card_coe] at h3
  exact h3

omit [Fintype ι] [DecidableEq ι] in
theorem exists_chain_basis (M : Matrix ι (Fin w) ℂ) (R : ℕ → Set ι) (hR : Monotone R)
    (n : ℕ) : ∃ b : Set ι, b ⊆ R n ∧ LinearIndepOn ℂ M b ∧
      ∀ j ≤ n, M '' R j ⊆ span ℂ (M '' (b ∩ R j)) := by
  induction n with
  | zero =>
    obtain ⟨b, hbt, -, hspan, hli⟩ :=
      exists_linearIndepOn_extension (linearIndepOn_empty (R := ℂ) (v := M))
        (Set.empty_subset (R 0))
    refine ⟨b, hbt, hli, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    rwa [Set.inter_eq_self_of_subset_left hbt]
  | succ n ih =>
    obtain ⟨b, hbR, hli, hb⟩ := ih
    obtain ⟨b', hbt, hsub, hspan, hli'⟩ :=
      exists_linearIndepOn_extension hli (hbR.trans (hR (Nat.le_succ n)))
    refine ⟨b', hbt, hli', fun j hj => ?_⟩
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · refine (hb j (by omega)).trans (span_mono (Set.image_mono ?_))
      exact Set.inter_subset_inter_left _ hsub
    · obtain rfl : j = n + 1 := by omega
      rwa [Set.inter_eq_self_of_subset_left hbt]

omit [DecidableEq ι] in
theorem exists_greedy (M : Matrix ι (Fin w) ℂ) (hM : M.rank = w) (R : ℕ → Set ι)
    (hR : Monotone R) (n : ℕ) [∀ j, DecidablePred (· ∈ R j)] :
    ∃ e : Fin w ↪ ι, (M.submatrix e id).det ≠ 0 ∧
      ∀ j ≤ n, (Finset.univ.filter fun i => e i ∈ R j).card = finrank ℂ ↥(rowSpace M (R j)) := by
  classical
  obtain ⟨b, -, hli, hb⟩ := exists_chain_basis M R hR n
  obtain ⟨S, -, hbS, hspan, hliS⟩ :=
    exists_linearIndepOn_extension hli (Set.subset_univ b)
  have hrow : span ℂ (M '' S) = span ℂ (Set.range M) := by
    apply le_antisymm (span_mono (Set.image_subset_range _ _))
    refine span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact hspan ⟨k, Set.mem_univ _, rfl⟩
  have hcard : Fintype.card S = w := by
    have h1 := finrank_span_eq_card hliS.linearIndependent
    have h2 : Set.range (fun x : S => M x) = M '' S := by
      ext x
      exact ⟨fun ⟨⟨a, ha⟩, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
    rw [h2, hrow] at h1
    have h3 : M.rank = finrank ℂ ↥(span ℂ (Set.range M)) := by
      rw [rank_eq_finrank_span_row]
      rfl
    omega
  set f : Fin w ≃ S := (Fintype.equivFinOfCardEq hcard).symm with hf
  set e : Fin w ↪ ι := ⟨fun i => (f i : ι), fun i j h => f.injective (Subtype.ext h)⟩ with he
  have hli_e : LinearIndependent ℂ (fun i => M (e i)) :=
    hliS.linearIndependent.comp f f.injective
  have hdet : (M.submatrix e id).det ≠ 0 := by
    have hrows : LinearIndependent ℂ (M.submatrix e id).row := hli_e
    have hu := Matrix.linearIndependent_row_iff_isUnit.mp hrows
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  refine ⟨e, hdet, fun j hj => le_antisymm (card_filter_mem_le M e hdet (R j)) ?_⟩
  set F := Finset.univ.filter fun i => e i ∈ R j with hF
  have hsub : rowSpace M (R j) ≤ span ℂ (Set.range fun i : F => M (e i)) := by
    refine span_le.mpr ((hb j hj).trans (span_le.mpr ?_))
    rintro _ ⟨x, ⟨hxb, hxR⟩, rfl⟩
    obtain ⟨i, hi⟩ := f.surjective ⟨x, hbS hxb⟩
    have hei : e i = x := by rw [he]; exact congrArg Subtype.val hi
    exact subset_span ⟨⟨i, by simp [hF, hei, hxR]⟩, by simp [hei]⟩
  have h1 := Submodule.finrank_mono hsub
  have h2 := finrank_range_le_card (R := ℂ) (fun i : F => M (e i))
  rw [Fintype.card_coe] at h2
  exact h1.trans h2

end

end B0174
