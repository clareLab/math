module

public import B0174.Linear.Distance
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace B0174

open Module B0038 Statements

noncomputable section

theorem blockSpan_eq_ker {s m : ℕ} (I : Finset (Fin s)) :
    blockSpan (m := m) I = LinearMap.ker (LinearMap.funLeft ℂ ℂ
      (Subtype.val : {x : Fin s × Fin m // x.1 ∉ I} → Fin s × Fin m)) := by
  ext v
  simp only [blockSpan, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, LinearMap.mem_ker]
  constructor
  · intro h
    funext x
    exact h x.1 x.2
  · intro h x hx
    exact congr_fun h ⟨x, hx⟩

theorem finrank_blockSpan {s m : ℕ} (I : Finset (Fin s)) :
    finrank ℂ ↥(blockSpan (m := m) I) = m * I.card := by
  rw [blockSpan_eq_ker]
  have hsurj := LinearMap.funLeft_surjective_of_injective ℂ ℂ
    (Subtype.val : {x : Fin s × Fin m // x.1 ∉ I} → Fin s × Fin m) Subtype.val_injective
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.funLeft ℂ ℂ
    (Subtype.val : {x : Fin s × Fin m // x.1 ∉ I} → Fin s × Fin m))
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h
  have hc : Fintype.card {x : Fin s × Fin m // x.1 ∉ I} = (s - I.card) * m := by
    rw [Fintype.card_subtype]
    have e : (Finset.univ.filter fun x : Fin s × Fin m => x.1 ∉ I) =
        (Finset.univ.filter fun i : Fin s => i ∉ I) ×ˢ Finset.univ := by
      ext x
      simp
    rw [e, Finset.card_product, Finset.filter_not, Finset.card_sdiff_of_subset
      (by simp), Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
    simp
  rw [hc] at h
  have hI : I.card ≤ s := by simpa using Finset.card_le_univ I
  have : (s - I.card) * m + m * I.card = s * m := by
    rw [mul_comm m, ← Nat.add_mul, Nat.sub_add_cancel hI]
  omega

theorem graded_hypothesis_of_blocks {s m h : ℕ} (hs : s = 2 * h)
    (B : Fin 5 → Module.End ℂ (Fin s × Fin m → ℂ)) (C c₀ : ℝ)
    (hblock : ∀ W : Submodule ℂ (Fin s × Fin m → ℂ), ∃ I : Finset (Fin s),
      (symDim W (blockSpan I) : ℝ) ≤
        4 * C * (defect (B 1) W + defect (B 2) W + defect (B 3) W : ℝ) + 2 * c₀)
    (hcross : ∀ I : Finset (Fin s),
      m * min (I.filter fun i : Fin s => (i : ℕ) < h).card
        (h - (I.filter fun i : Fin s => h ≤ (i : ℕ)).card) ≤ defect (B 4) (blockSpan I) ∧
      m * min (I.filter fun i : Fin s => h ≤ (i : ℕ)).card
        (h - (I.filter fun i : Fin s => (i : ℕ) < h).card) ≤ defect (B 4) (blockSpan I))
    (W : Submodule ℂ (Fin s × Fin m → ℂ)) :
    ((min (finrank ℂ W) (finrank ℂ (Fin s × Fin m → ℂ) - finrank ℂ W) : ℕ) : ℝ) / 2 ≤
      (defect (B 4) W : ℝ) + 6 * C * (defect (B 1) W + defect (B 2) W + defect (B 3) W) +
        3 * c₀ := by
  obtain ⟨I, hI⟩ := hblock W
  set D := symDim W (blockSpan (m := m) I) with hD
  have hdimI := finrank_blockSpan (m := m) I
  have hd : finrank ℂ (Fin s × Fin m → ℂ) = s * m := by simp
  have hle := finrank_sub_le_symDim W (blockSpan (m := m) I)
  rw [← hD, hdimI] at hle
  have h23 := defect_le_defect_add_symDim (B 4) (blockSpan (m := m) I) W
  rw [symDim_comm, ← hD] at h23
  set a₁ := (I.filter fun i : Fin s => (i : ℕ) < h).card with ha₁
  set a₂ := (I.filter fun i : Fin s => h ≤ (i : ℕ)).card with ha₂
  have hcard : a₁ + a₂ = I.card := by
    rw [ha₁, ha₂, ← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hi
        rcases Nat.lt_or_ge (i : ℕ) h with h' | h'
        · exact Or.inl ⟨hi, h'⟩
        · exact Or.inr ⟨hi, h'⟩
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      omega
  have ha₁h : a₁ ≤ h := by
    have : a₁ ≤ (Finset.univ.filter fun i : Fin s => (i : ℕ) < h).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I))
    refine this.trans ?_
    have e : (Finset.univ.filter fun i : Fin s => (i : ℕ) < h) =
        (Finset.range h).attachFin (fun i hi => by rw [Finset.mem_range] at hi; omega) := by
      ext i
      simp
    rw [e, Finset.card_attachFin, Finset.card_range]
  have ha₂h : a₂ ≤ h := by
    have hcI : I.card ≤ s := by simpa using Finset.card_le_univ I
    have : a₂ ≤ (Finset.univ.filter fun i : Fin s => h ≤ (i : ℕ)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I))
    refine this.trans ?_
    have e : (Finset.univ.filter fun i : Fin s => h ≤ (i : ℕ)) =
        (Finset.Ico h s).attachFin (fun i hi => by rw [Finset.mem_Ico] at hi; omega) := by
      ext i
      simp
    rw [e, Finset.card_attachFin, Nat.card_Ico]
    omega
  have hcross' : m * I.card ≤ 2 * defect (B 4) (blockSpan (m := m) I) ∨
      m * (s - I.card) ≤ 2 * defect (B 4) (blockSpan (m := m) I) := by
    obtain ⟨c1, c2⟩ := hcross I
    rw [← ha₁, ← ha₂] at c1 c2
    have e : s - I.card = (h - a₂) + (h - a₁) := by omega
    rw [e]
    rcases le_total a₂ a₁ with h12 | h12
    · rcases le_total a₁ (h - a₂) with h3 | h3
      · rw [min_eq_left h3] at c1
        left
        rw [← hcard]
        nlinarith
      · rw [min_eq_right h3] at c1
        right
        have : h - a₁ ≤ h - a₂ := by omega
        nlinarith
    · rcases le_total a₂ (h - a₁) with h3 | h3
      · rw [min_eq_left h3] at c2
        left
        rw [← hcard]
        nlinarith
      · rw [min_eq_right h3] at c2
        right
        have : h - a₂ ≤ h - a₁ := by omega
        nlinarith
  rw [hd]
  have hW := Submodule.finrank_le W
  rw [hd] at hW
  have hcI : I.card ≤ s := by simpa using Finset.card_le_univ I
  have key : min (finrank ℂ W) (s * m - finrank ℂ W) ≤
      2 * defect (B 4) W + 3 * D := by
    have m1 := min_le_left (finrank ℂ W) (s * m - finrank ℂ W)
    have m2 := min_le_right (finrank ℂ W) (s * m - finrank ℂ W)
    have e : m * (s - I.card) = s * m - m * I.card := by
      rw [Nat.mul_sub, mul_comm m s]
    have hmI : m * I.card ≤ s * m := by rw [mul_comm s]; exact Nat.mul_le_mul_left m hcI
    rcases hcross' with c | c
    · omega
    · rw [e] at c
      omega
  have key' : ((min (finrank ℂ W) (s * m - finrank ℂ W) : ℕ) : ℝ) ≤
      2 * defect (B 4) W + 3 * D := by exact_mod_cast key
  linarith

end

end B0174
