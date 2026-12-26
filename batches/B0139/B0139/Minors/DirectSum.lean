module

public import B0034.Basic.Rank
public import B0061.MinorCount
public import Mathlib.Data.Finset.Sum
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace B0139

open Finset Matrix B0034.Statements

variable {K : Type*} [Field K]

theorem exists_perm_eq_orderEmbOfFin_comp {N t : ℕ} (f : Fin t → Fin N)
    (hf : Function.Injective f) :
    ∃ (h : (univ.image f).card = t) (π : Equiv.Perm (Fin t)),
      ∀ a, f a = (univ.image f).orderEmbOfFin h (π a) := by
  classical
  have h : (univ.image f).card = t := by
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  refine ⟨h, ?_⟩
  let g : Fin t → Fin t := fun a =>
    ((univ.image f).orderIsoOfFin h).symm ⟨f a, mem_image_of_mem f (mem_univ a)⟩
  have hge : ∀ a, (univ.image f).orderEmbOfFin h (g a) = f a := by
    intro a
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp only [g, OrderIso.apply_symm_apply]
  have hgi : Function.Injective g := fun a b hab => hf (by rw [← hge a, ← hge b, hab])
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hgi), fun a => (hge a).symm⟩

theorem det_submatrix_eq_sign_mul_minor {N t : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (f g : Fin t → Fin N) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ s : ℤˣ, (A.submatrix f g).det = ((s : ℤ) : K) * minor A (univ.image f) (univ.image g) := by
  classical
  obtain ⟨hI, π, hπ⟩ := exists_perm_eq_orderEmbOfFin_comp f hf
  obtain ⟨hJ, π', hπ'⟩ := exists_perm_eq_orderEmbOfFin_comp g hg
  refine ⟨Equiv.Perm.sign π * Equiv.Perm.sign π', ?_⟩
  have e1 : A.submatrix f g = ((A.submatrix ((univ.image f).orderEmbOfFin hI)
      ((univ.image g).orderEmbOfFin hJ)).submatrix π id).submatrix id π' := by
    ext a b
    simp only [Matrix.submatrix_apply, id]
    rw [hπ, hπ']
  rw [e1, Matrix.det_permute', Matrix.det_permute, B0034.minor_eq_det A hI hJ]
  push_cast
  ring

theorem intCast_unit_ne_zero (s : ℤˣ) : ((s : ℤ) : K) ≠ 0 := by
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

theorem intCast_unit_mul_self (s : ℤˣ) : ((s : ℤ) : K) * ((s : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

theorem minor_submatrix_equiv {N N' : ℕ} (A : Matrix (Fin N) (Fin N) K) (e e' : Fin N' ≃ Fin N)
    (I J : Finset (Fin N')) : ∃ s : ℤˣ, minor (A.submatrix e e') I J =
      ((s : ℤ) : K) * minor A (I.map e.toEmbedding) (J.map e'.toEmbedding) := by
  classical
  by_cases hc : J.card = I.card
  · obtain ⟨s, hs⟩ := det_submatrix_eq_sign_mul_minor A (e ∘ I.orderEmbOfFin rfl)
      (e' ∘ J.orderEmbOfFin hc) (e.injective.comp (I.orderEmbOfFin rfl).injective)
      (e'.injective.comp (J.orderEmbOfFin hc).injective)
    refine ⟨s, ?_⟩
    have hI : univ.image (e ∘ I.orderEmbOfFin rfl) = I.map e.toEmbedding := by
      rw [← Finset.image_image, Finset.image_orderEmbOfFin_univ, Finset.map_eq_image,
        Equiv.coe_toEmbedding]
    have hJ : univ.image (e' ∘ J.orderEmbOfFin hc) = J.map e'.toEmbedding := by
      rw [← Finset.image_image, Finset.image_orderEmbOfFin_univ, Finset.map_eq_image,
        Equiv.coe_toEmbedding]
    rw [B0034.minor_eq_det _ rfl hc, Matrix.submatrix_submatrix, hs, hI, hJ]
  · refine ⟨1, ?_⟩
    rw [B0034.minor_eq_zero_of_card_ne _ hc, B0034.minor_eq_zero_of_card_ne, mul_zero]
    rwa [card_map, card_map]

theorem minorCount_submatrix_equiv {N N' : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (e e' : Fin N' ≃ Fin N) : minorCount (A.submatrix e e') = minorCount A := by
  unfold minorCount
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodCongr e.finsetCongr e'.finsetCongr) ?_)
  intro p
  obtain ⟨s, hs⟩ := minor_submatrix_equiv A e e' p.1 p.2
  rw [hs]
  exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero (intCast_unit_ne_zero s) h⟩

theorem eq_one_or_of_mul_unit (s : ℤˣ) (x : K) (hx : x = 1 ∨ x = -1) :
    ((s : ℤ) : K) * x = 1 ∨ ((s : ℤ) : K) * x = -1 := by
  rcases Int.units_eq_one_or s with h | h <;> rcases hx with hx | hx <;> simp [h, hx]

theorem minor_submatrix_equiv_eq_one_or {N N' : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (e e' : Fin N' ≃ Fin N)
    (hA : ∀ I J, minor A I J ≠ 0 → minor A I J = 1 ∨ minor A I J = -1) (I J : Finset (Fin N'))
    (h : minor (A.submatrix e e') I J ≠ 0) :
    minor (A.submatrix e e') I J = 1 ∨ minor (A.submatrix e e') I J = -1 := by
  obtain ⟨s, hs⟩ := minor_submatrix_equiv A e e' I J
  rw [hs] at h ⊢
  exact eq_one_or_of_mul_unit s _ (hA _ _ (right_ne_zero_of_mul h))

noncomputable def matrixDirectSum {p q : ℕ} (A : Matrix (Fin p) (Fin p) K)
    (B : Matrix (Fin q) (Fin q) K) : Matrix (Fin (p + q)) (Fin (p + q)) K :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem matrixDirectSum_apply {p q : ℕ} (A : Matrix (Fin p) (Fin p) K)
    (B : Matrix (Fin q) (Fin q) K) (u v : Fin p ⊕ Fin q) :
    matrixDirectSum A B (finSumFinEquiv u) (finSumFinEquiv v) = Matrix.fromBlocks A 0 0 B u v := by
  simp [matrixDirectSum]

def finsetSumEquiv (p q : ℕ) : Finset (Fin p) × Finset (Fin q) ≃ Finset (Fin (p + q)) :=
  Finset.sumEquiv.symm.toEquiv.trans finSumFinEquiv.finsetCongr

theorem finsetSumEquiv_apply {p q : ℕ} (I₁ : Finset (Fin p)) (I₂ : Finset (Fin q)) :
    finsetSumEquiv p q (I₁, I₂) = (I₁.disjSum I₂).map finSumFinEquiv.toEmbedding := rfl

theorem card_finsetSumEquiv {p q : ℕ} (I₁ : Finset (Fin p)) (I₂ : Finset (Fin q)) :
    (finsetSumEquiv p q (I₁, I₂)).card = I₁.card + I₂.card := by
  rw [finsetSumEquiv_apply, card_map, card_disjSum]

def disjSumEmbedding {p q a b : ℕ} (I₁ : Finset (Fin p)) (I₂ : Finset (Fin q))
    (h₁ : I₁.card = a) (h₂ : I₂.card = b) : Fin (a + b) → Fin (p + q) :=
  fun x => finSumFinEquiv (Sum.map (I₁.orderEmbOfFin h₁) (I₂.orderEmbOfFin h₂)
    (finSumFinEquiv.symm x))

theorem disjSumEmbedding_injective {p q a b : ℕ} (I₁ : Finset (Fin p)) (I₂ : Finset (Fin q))
    (h₁ : I₁.card = a) (h₂ : I₂.card = b) : Function.Injective (disjSumEmbedding I₁ I₂ h₁ h₂) :=
  finSumFinEquiv.injective.comp ((Sum.map_injective.mpr ⟨(I₁.orderEmbOfFin h₁).injective,
    (I₂.orderEmbOfFin h₂).injective⟩).comp finSumFinEquiv.symm.injective)

theorem image_disjSumEmbedding {p q a b : ℕ} (I₁ : Finset (Fin p)) (I₂ : Finset (Fin q))
    (h₁ : I₁.card = a) (h₂ : I₂.card = b) :
    univ.image (disjSumEmbedding I₁ I₂ h₁ h₂) = finsetSumEquiv p q (I₁, I₂) := by
  classical
  have hmem : ∀ w : Fin a ⊕ Fin b,
      Sum.map (I₁.orderEmbOfFin h₁) (I₂.orderEmbOfFin h₂) w ∈ I₁.disjSum I₂ := by
    rintro (u | u)
    · exact inl_mem_disjSum.mpr (I₁.orderEmbOfFin_mem h₁ u)
    · exact inr_mem_disjSum.mpr (I₂.orderEmbOfFin_mem h₂ u)
  have hsurj : ∀ z ∈ I₁.disjSum I₂,
      ∃ w, Sum.map (I₁.orderEmbOfFin h₁) (I₂.orderEmbOfFin h₂) w = z := by
    rintro (c | c) hc
    · have hc' : c ∈ Set.range (I₁.orderEmbOfFin h₁) := by
        rw [Finset.range_orderEmbOfFin]
        exact inl_mem_disjSum.mp hc
      obtain ⟨u, rfl⟩ := hc'
      exact ⟨Sum.inl u, rfl⟩
    · have hc' : c ∈ Set.range (I₂.orderEmbOfFin h₂) := by
        rw [Finset.range_orderEmbOfFin]
        exact inr_mem_disjSum.mp hc
      obtain ⟨u, rfl⟩ := hc'
      exact ⟨Sum.inr u, rfl⟩
  ext y
  rw [finsetSumEquiv_apply, mem_image, mem_map]
  constructor
  · rintro ⟨x, -, rfl⟩
    exact ⟨_, hmem _, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, rfl⟩ := hsurj z hz
    refine ⟨finSumFinEquiv w, mem_univ _, ?_⟩
    simp only [disjSumEmbedding, Equiv.symm_apply_apply]
    rfl

theorem det_submatrix_disjSumEmbedding {p q a b : ℕ} (A : Matrix (Fin p) (Fin p) K)
    (B : Matrix (Fin q) (Fin q) K) (I₁ J₁ : Finset (Fin p)) (I₂ J₂ : Finset (Fin q))
    (hI₁ : I₁.card = a) (hJ₁ : J₁.card = a) (hI₂ : I₂.card = b) (hJ₂ : J₂.card = b) :
    ((matrixDirectSum A B).submatrix (disjSumEmbedding I₁ I₂ hI₁ hI₂)
      (disjSumEmbedding J₁ J₂ hJ₁ hJ₂)).det = minor A I₁ J₁ * minor B I₂ J₂ := by
  have e1 : ((matrixDirectSum A B).submatrix (disjSumEmbedding I₁ I₂ hI₁ hI₂)
      (disjSumEmbedding J₁ J₂ hJ₁ hJ₂)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (A.submatrix (I₁.orderEmbOfFin hI₁) (J₁.orderEmbOfFin hJ₁)) 0 0
        (B.submatrix (I₂.orderEmbOfFin hI₂) (J₂.orderEmbOfFin hJ₂)) := by
    ext (u | u) (v | v) <;> simp [disjSumEmbedding, matrixDirectSum]
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, e1, Matrix.det_fromBlocks_zero₂₁,
    B0034.minor_eq_det A hI₁ hJ₁, B0034.minor_eq_det B hI₂ hJ₂]

theorem rank_le_card_add_card_compl {m l : Type*} [Fintype m] [Fintype l] [DecidableEq m]
    [DecidableEq l] (M : Matrix m l K) (R : Finset m) (C : Finset l)
    (h : ∀ i ∈ R, ∀ j ∉ C, M i j = 0) : M.rank ≤ C.card + Rᶜ.card := by
  have hsplit : M = Matrix.of (fun i j => if i ∈ R then M i j else 0) +
      Matrix.of (fun i j => if i ∈ R then 0 else M i j) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [hsplit]
  refine (B0034.rank_add_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine B0034.rank_le_of_zero_cols _ C fun j hj i => ?_
    simp only [Matrix.of_apply]
    split_ifs with hi
    · exact h i hi j hj
    · rfl
  · refine B0034.rank_le_of_zero_rows _ Rᶜ fun i hi j => ?_
    simp only [Matrix.of_apply]
    rw [ite_eq_left (by simpa using hi)]

theorem finSumFinEquiv_symm_eq_inl {a b : ℕ} (j : Fin (a + b)) (h : (j : ℕ) < a) :
    ∃ u, finSumFinEquiv.symm j = Sum.inl u :=
  ⟨⟨j, h⟩, (congrArg finSumFinEquiv.symm (Fin.ext rfl : Fin.castAdd b ⟨j, h⟩ = j)).symm.trans
    (finSumFinEquiv_symm_apply_castAdd _)⟩

theorem finSumFinEquiv_symm_eq_inr {a b : ℕ} (j : Fin (a + b)) (h : a ≤ (j : ℕ)) :
    ∃ u, finSumFinEquiv.symm j = Sum.inr u := by
  refine ⟨⟨j - a, by omega⟩, ?_⟩
  have hj : Fin.natAdd a (⟨j - a, by omega⟩ : Fin b) = j := Fin.ext (by simp; omega)
  exact (congrArg finSumFinEquiv.symm hj).symm.trans (finSumFinEquiv_symm_apply_natAdd _)

theorem disjSumEmbedding_castAdd {p q a b : ℕ} (I₁ : Finset (Fin p)) (I₂ : Finset (Fin q))
    (h₁ : I₁.card = a) (h₂ : I₂.card = b) (u : Fin a) :
    disjSumEmbedding I₁ I₂ h₁ h₂ (Fin.castAdd b u) =
      finSumFinEquiv (Sum.inl (I₁.orderEmbOfFin h₁ u)) := by
  simp [disjSumEmbedding]

theorem disjSumEmbedding_natAdd {p q a b : ℕ} (I₁ : Finset (Fin p)) (I₂ : Finset (Fin q))
    (h₁ : I₁.card = a) (h₂ : I₂.card = b) (u : Fin b) :
    disjSumEmbedding I₁ I₂ h₁ h₂ (Fin.natAdd a u) =
      finSumFinEquiv (Sum.inr (I₂.orderEmbOfFin h₂ u)) := by
  simp [disjSumEmbedding]

theorem minor_matrixDirectSum_eq_zero {p q : ℕ} (A : Matrix (Fin p) (Fin p) K)
    (B : Matrix (Fin q) (Fin q) K) (I₁ J₁ : Finset (Fin p)) (I₂ J₂ : Finset (Fin q))
    (hc : I₁.card ≠ J₁.card) :
    minor (matrixDirectSum A B) (finsetSumEquiv p q (I₁, I₂))
      (finsetSumEquiv p q (J₁, J₂)) = 0 := by
  classical
  by_cases hIJ : (finsetSumEquiv p q (J₁, J₂)).card = (finsetSumEquiv p q (I₁, I₂)).card
  · rw [card_finsetSumEquiv, card_finsetSumEquiv] at hIJ
    set f := disjSumEmbedding I₁ I₂ rfl rfl
    set g := disjSumEmbedding J₁ J₂ rfl rfl ∘ finCongr hIJ.symm
    have hf : Function.Injective f := disjSumEmbedding_injective I₁ I₂ rfl rfl
    have hg : Function.Injective g :=
      (disjSumEmbedding_injective J₁ J₂ rfl rfl).comp (finCongr hIJ.symm).injective
    obtain ⟨s, hs⟩ := det_submatrix_eq_sign_mul_minor (matrixDirectSum A B) f g hf hg
    have himg : univ.image g = finsetSumEquiv p q (J₁, J₂) := by
      show univ.image (disjSumEmbedding J₁ J₂ rfl rfl ∘ finCongr hIJ.symm) = _
      rw [← image_disjSumEmbedding J₁ J₂ rfl rfl, ← Finset.image_image,
        Finset.image_univ_of_surjective (finCongr hIJ.symm).surjective]
    have himgf : univ.image f = finsetSumEquiv p q (I₁, I₂) :=
      image_disjSumEmbedding I₁ I₂ rfl rfl
    rw [himgf, himg] at hs
    have hdet : ((matrixDirectSum A B).submatrix f g).det = 0 := by
      by_contra hne
      have hrk := Matrix.rank_of_det_ne_zero hne
      rw [Fintype.card_fin] at hrk
      rcases lt_or_gt_of_ne hc with hlt | hlt
      · set R : Finset (Fin (I₁.card + I₂.card)) := univ.image (Fin.natAdd I₁.card)
        set C : Finset (Fin (I₁.card + I₂.card)) := univ.filter fun j => J₁.card ≤ (j : ℕ)
        have hR : R.card = I₂.card := by
          rw [card_image_of_injective _ (Fin.natAdd_injective _ _), card_univ, Fintype.card_fin]
        have hC : C.card ≤ J₂.card := by
          have h1 : C.map Fin.valEmbedding ⊆ Ico J₁.card (I₁.card + I₂.card) := by
            intro x hx
            obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
            rw [mem_Ico]
            exact ⟨(mem_filter.mp hy).2, y.2⟩
          have h2 := card_le_card h1
          rw [card_map, Nat.card_Ico] at h2
          omega
        have hzero : ∀ i ∈ R, ∀ j ∉ C, ((matrixDirectSum A B).submatrix f g) i j = 0 := by
          intro i hi j hj
          obtain ⟨u, -, rfl⟩ := mem_image.mp hi
          have hj' : ((finCongr hIJ.symm j : Fin (J₁.card + J₂.card)) : ℕ) < J₁.card := by
            have h : ¬ (J₁.card ≤ (j : ℕ)) := fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩)
            simp only [finCongr_apply, Fin.val_cast]
            omega
          obtain ⟨v, hv⟩ := finSumFinEquiv_symm_eq_inl _ hj'
          have hgj : g j = finSumFinEquiv (Sum.inl (J₁.orderEmbOfFin rfl v)) := by
            show disjSumEmbedding J₁ J₂ rfl rfl (finCongr hIJ.symm j) = _
            simp only [disjSumEmbedding, hv, Sum.map_inl]
          rw [Matrix.submatrix_apply, hgj, show f (Fin.natAdd I₁.card u) = _ from
            disjSumEmbedding_natAdd I₁ I₂ rfl rfl u, matrixDirectSum_apply,
            Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have := rank_le_card_add_card_compl _ R C hzero
        rw [hrk, card_compl, Fintype.card_fin, hR] at this
        omega
      · set R : Finset (Fin (I₁.card + I₂.card)) := univ.image (Fin.castAdd I₂.card)
        set C : Finset (Fin (I₁.card + I₂.card)) := univ.filter fun j => (j : ℕ) < J₁.card
        have hR : R.card = I₁.card := by
          rw [card_image_of_injective _ (Fin.castAdd_injective _ _), card_univ, Fintype.card_fin]
        have hC : C.card ≤ J₁.card := by
          have h1 : C.map Fin.valEmbedding ⊆ range J₁.card := by
            intro x hx
            obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
            exact mem_range.mpr (mem_filter.mp hy).2
          have h2 := card_le_card h1
          rw [card_map, card_range] at h2
          exact h2
        have hzero : ∀ i ∈ R, ∀ j ∉ C, ((matrixDirectSum A B).submatrix f g) i j = 0 := by
          intro i hi j hj
          obtain ⟨u, -, rfl⟩ := mem_image.mp hi
          have hj' : J₁.card ≤ ((finCongr hIJ.symm j : Fin (J₁.card + J₂.card)) : ℕ) := by
            have h : ¬ ((j : ℕ) < J₁.card) := fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩)
            simp only [finCongr_apply, Fin.val_cast]
            omega
          obtain ⟨v, hv⟩ := finSumFinEquiv_symm_eq_inr _ hj'
          have hgj : g j = finSumFinEquiv (Sum.inr (J₂.orderEmbOfFin rfl v)) := by
            show disjSumEmbedding J₁ J₂ rfl rfl (finCongr hIJ.symm j) = _
            simp only [disjSumEmbedding, hv, Sum.map_inr]
          rw [Matrix.submatrix_apply, hgj, show f (Fin.castAdd I₂.card u) = _ from
            disjSumEmbedding_castAdd I₁ I₂ rfl rfl u, matrixDirectSum_apply,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have := rank_le_card_add_card_compl _ R C hzero
        rw [hrk, card_compl, Fintype.card_fin, hR] at this
        omega
    rw [hdet] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left (intCast_unit_ne_zero s)
  · exact B0034.minor_eq_zero_of_card_ne _ hIJ

theorem minor_matrixDirectSum {p q : ℕ} (A : Matrix (Fin p) (Fin p) K)
    (B : Matrix (Fin q) (Fin q) K) (I₁ J₁ : Finset (Fin p)) (I₂ J₂ : Finset (Fin q)) :
    ∃ s : ℤˣ, minor (matrixDirectSum A B) (finsetSumEquiv p q (I₁, I₂))
      (finsetSumEquiv p q (J₁, J₂)) = ((s : ℤ) : K) * (minor A I₁ J₁ * minor B I₂ J₂) := by
  classical
  by_cases h1 : I₁.card = J₁.card
  · by_cases h2 : I₂.card = J₂.card
    · obtain ⟨s, hs⟩ := det_submatrix_eq_sign_mul_minor (matrixDirectSum A B)
        (disjSumEmbedding I₁ I₂ rfl rfl) (disjSumEmbedding J₁ J₂ h1.symm h2.symm)
        (disjSumEmbedding_injective _ _ _ _) (disjSumEmbedding_injective _ _ _ _)
      rw [det_submatrix_disjSumEmbedding A B I₁ J₁ I₂ J₂ rfl h1.symm rfl h2.symm,
        image_disjSumEmbedding, image_disjSumEmbedding] at hs
      refine ⟨s, ?_⟩
      rw [hs, ← mul_assoc, intCast_unit_mul_self, one_mul]
    · refine ⟨1, ?_⟩
      rw [B0034.minor_eq_zero_of_card_ne B (Ne.symm h2), mul_zero, mul_zero,
        B0034.minor_eq_zero_of_card_ne]
      rw [card_finsetSumEquiv, card_finsetSumEquiv]
      omega
  · refine ⟨1, ?_⟩
    rw [B0034.minor_eq_zero_of_card_ne A (Ne.symm h1), zero_mul, mul_zero,
      minor_matrixDirectSum_eq_zero A B I₁ J₁ I₂ J₂ h1]

theorem minorCount_matrixDirectSum {p q : ℕ} (A : Matrix (Fin p) (Fin p) K)
    (B : Matrix (Fin q) (Fin q) K) :
    minorCount (matrixDirectSum A B) = minorCount A * minorCount B := by
  unfold minorCount
  let E : (Finset (Fin p) × Finset (Fin p)) × (Finset (Fin q) × Finset (Fin q)) ≃
      Finset (Fin (p + q)) × Finset (Fin (p + q)) :=
    (Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodCongr (finsetSumEquiv p q) (finsetSumEquiv p q))
  have key : ∀ y : (Finset (Fin p) × Finset (Fin p)) × (Finset (Fin q) × Finset (Fin q)),
      (minor A y.1.1 y.1.2 ≠ 0 ∧ minor B y.2.1 y.2.2 ≠ 0) ↔
        minor (matrixDirectSum A B) (E y).1 (E y).2 ≠ 0 := by
    rintro ⟨⟨I₁, J₁⟩, ⟨I₂, J₂⟩⟩
    obtain ⟨s, hs⟩ := minor_matrixDirectSum A B I₁ J₁ I₂ J₂
    show _ ↔ minor (matrixDirectSum A B) (finsetSumEquiv p q (I₁, I₂))
      (finsetSumEquiv p q (J₁, J₂)) ≠ 0
    rw [hs]
    constructor
    · rintro ⟨h1, h2⟩
      exact mul_ne_zero (intCast_unit_ne_zero s) (mul_ne_zero h1 h2)
    · intro h
      have h3 := right_ne_zero_of_mul h
      exact ⟨left_ne_zero_of_mul h3, right_ne_zero_of_mul h3⟩
  rw [Nat.card_congr ((Equiv.subtypeEquiv E key).symm.trans
    (Equiv.subtypeProdEquivProd (p := fun x => minor A x.1 x.2 ≠ 0)
      (q := fun x => minor B x.1 x.2 ≠ 0))),
    Nat.card_prod]

theorem minor_matrixDirectSum_eq_one_or {p q : ℕ} (A : Matrix (Fin p) (Fin p) K)
    (B : Matrix (Fin q) (Fin q) K)
    (hA : ∀ I J, minor A I J ≠ 0 → minor A I J = 1 ∨ minor A I J = -1)
    (hB : ∀ I J, minor B I J ≠ 0 → minor B I J = 1 ∨ minor B I J = -1)
    (I J : Finset (Fin (p + q))) (h : minor (matrixDirectSum A B) I J ≠ 0) :
    minor (matrixDirectSum A B) I J = 1 ∨ minor (matrixDirectSum A B) I J = -1 := by
  obtain ⟨⟨I₁, I₂⟩, rfl⟩ := (finsetSumEquiv p q).surjective I
  obtain ⟨⟨J₁, J₂⟩, rfl⟩ := (finsetSumEquiv p q).surjective J
  obtain ⟨s, hs⟩ := minor_matrixDirectSum A B I₁ J₁ I₂ J₂
  rw [hs] at h ⊢
  have h3 := right_ne_zero_of_mul h
  have hx : minor A I₁ J₁ * minor B I₂ J₂ = 1 ∨ minor A I₁ J₁ * minor B I₂ J₂ = -1 := by
    rcases hA _ _ (left_ne_zero_of_mul h3) with ha | ha <;>
      rcases hB _ _ (right_ne_zero_of_mul h3) with hb | hb <;> simp [ha, hb]
  exact eq_one_or_of_mul_unit s _ hx

end B0139
