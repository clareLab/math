module

public import B0114.Rank.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

namespace B0114

open Matrix

theorem det_ne_zero_of_blockTriangular {K ι β : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [LinearOrder β] (N : Matrix ι ι K) (f : ι → β) (h0 : ∀ x y, f y < f x → N x y = 0)
    (hdiag : ∀ x, (N.toSquareBlock f (f x)).det ≠ 0) : N.det ≠ 0 := by
  rw [Matrix.BlockTriangular.det (fun x y h => h0 x y h)]
  refine Finset.prod_ne_zero_iff.mpr fun a ha => ?_
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
  exact hdiag x

theorem sigma_eq_mk_cast {m : ℕ} {b : Fin m → ℕ} (s : Σ i, Fin (b i)) {i : Fin m}
    (h : s.1 = i) : s = ⟨i, Fin.cast (congrArg b h) s.2⟩ := by
  rcases s with ⟨j, w⟩
  subst h
  rfl

theorem sum_le_rank_of_upper_zero {K : Type*} [Field K] {m : ℕ} {b : Fin m → ℕ}
    (M : Matrix (Σ i, Fin (b i)) (Σ i, Fin (b i)) K)
    (hunit : ∀ i, IsUnit (M.submatrix (Sigma.mk i) (Sigma.mk i))) (I : Finset (Fin m))
    (hI : ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ x y, M ⟨i, x⟩ ⟨j, y⟩ = 0) :
    ∑ i ∈ I, b i ≤ M.rank := by
  classical
  let N : Matrix {x : Σ i, Fin (b i) // x.1 ∈ I} {x : Σ i, Fin (b i) // x.1 ∈ I} K :=
    M.submatrix Subtype.val Subtype.val
  let f : {x : Σ i, Fin (b i) // x.1 ∈ I} → (Fin m)ᵒᵈ := fun x => OrderDual.toDual x.1.1
  have hdet : N.det ≠ 0 := by
    refine det_ne_zero_of_blockTriangular N f (fun x y h => ?_) (fun x => ?_)
    · have hlt : x.1.1 < y.1.1 := OrderDual.toDual_lt_toDual.mp h
      obtain ⟨⟨i, u⟩, hi⟩ := x
      obtain ⟨⟨j, w⟩, hj⟩ := y
      exact hI i hi j hj hlt u w
    · set i := x.1.1 with hi_def
      let g : {z : {x : Σ i, Fin (b i) // x.1 ∈ I} // f z = f x} ≃ Fin (b i) :=
        { toFun := fun z => Fin.cast (congrArg b (OrderDual.toDual_inj.mp z.2)) z.1.1.2
          invFun := fun w => ⟨⟨⟨i, w⟩, x.2⟩, rfl⟩
          left_inv := fun z => by
            apply Subtype.ext
            apply Subtype.ext
            exact (sigma_eq_mk_cast z.1.1 (OrderDual.toDual_inj.mp z.2)).symm
          right_inv := fun w => rfl }
      have hblock : N.toSquareBlock f (f x) =
          (M.submatrix (Sigma.mk i) (Sigma.mk i)).submatrix g g := by
        refine Matrix.ext fun z z' => ?_
        change M z.1.1 z'.1.1 = M ⟨i, g z⟩ ⟨i, g z'⟩
        exact congrArg₂ (fun s t : Σ i, Fin (b i) => M s t)
          (sigma_eq_mk_cast z.1.1 (OrderDual.toDual_inj.mp z.2))
          (sigma_eq_mk_cast z'.1.1 (OrderDual.toDual_inj.mp z'.2))
      rw [hblock, det_submatrix_equiv_self]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp (hunit i)).ne_zero
  have hcard : Fintype.card {x : Σ i, Fin (b i) // x.1 ∈ I} = ∑ i ∈ I, b i := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun x : Σ i, Fin (b i) => x.1 ∈ I) =
        I.sigma fun _ => Finset.univ := by
      ext ⟨i, w⟩
      simp
    rw [this, Finset.card_sigma]
    simp
  calc ∑ i ∈ I, b i = Fintype.card {x : Σ i, Fin (b i) // x.1 ∈ I} := hcard.symm
    _ = N.rank := (rank_of_det_ne_zero hdet).symm
    _ ≤ M.rank := rank_submatrix_le _ _ _

theorem exists_equiv_of_chain {n : ℕ} (J : Finset ℕ) (A : ℕ → Finset (Fin n))
    (hcard : ∀ a ∈ J, (A a).card = a) (hmono : ∀ a ∈ J, ∀ a' ∈ J, a ≤ a' → A a ⊆ A a') :
    ∃ τ : Fin n ≃ Fin n, ∀ a ∈ J, ∀ l, l ∈ A a ↔ (τ l).val < a := by
  classical
  let key : Fin n → ℕ := fun l =>
    if h : (J.filter fun a => l ∈ A a).Nonempty then (J.filter fun a => l ∈ A a).min' h
    else J.sup id + 1
  have hkey : ∀ a ∈ J, ∀ l, l ∈ A a ↔ key l ≤ a := by
    intro a ha l
    have hne : (J.filter fun a => l ∈ A a).Nonempty ∨
        ¬ (J.filter fun a => l ∈ A a).Nonempty := em _
    constructor
    · intro hl
      have hmem : a ∈ J.filter fun a => l ∈ A a := Finset.mem_filter.mpr ⟨ha, hl⟩
      have hne' : (J.filter fun a => l ∈ A a).Nonempty := ⟨a, hmem⟩
      simp only [key, dite_eq_left hne']
      exact Finset.min'_le _ _ hmem
    · intro hk
      rcases hne with hne | hne
      · simp only [key, dite_eq_left hne] at hk
        have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
        exact hmono _ hmem.1 a ha hk hmem.2
      · simp only [key, dite_eq_right hne] at hk
        have : a ≤ J.sup id := Finset.le_sup (f := id) ha
        omega
  let rk : Fin n → Lex (ℕ × Fin n) := fun l => toLex (key l, l)
  have rk_inj : Function.Injective rk := fun l l' h => by
    have := congrArg (fun p => (ofLex p).2) h
    simpa [rk] using this
  let τf : Fin n → Fin n := fun l => ⟨(Finset.univ.filter fun l' => rk l' < rk l).card, by
    calc (Finset.univ.filter fun l' => rk l' < rk l).card ≤ (Finset.univ.erase l).card :=
          Finset.card_le_card fun l' hl' => by
            rw [Finset.mem_filter] at hl'
            exact Finset.mem_erase.mpr ⟨fun h => lt_irrefl (rk l) (h ▸ hl'.2), Finset.mem_univ _⟩
      _ < n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        exact Nat.sub_lt (Fin.pos l) one_pos⟩
  have hmonoτ : ∀ l l', rk l < rk l' → (τf l).val < (τf l').val := by
    intro l l' h
    change (Finset.univ.filter fun x => rk x < rk l).card <
      (Finset.univ.filter fun x => rk x < rk l').card
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans h⟩
    · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
      exact (Finset.mem_filter.mp this).2.false
  have hinj : Function.Injective τf := by
    intro l l' h
    by_contra hne
    rcases lt_or_gt_of_ne (rk_inj.ne hne) with h' | h'
    · exact (hmonoτ l l' h').ne (congrArg Fin.val h)
    · exact (hmonoτ l' l h').ne (congrArg Fin.val h).symm
  let τ : Fin n ≃ Fin n := Equiv.ofBijective τf (Finite.injective_iff_bijective.mp hinj)
  refine ⟨τ, fun a ha l => ?_⟩
  change l ∈ A a ↔ (τf l).val < a
  constructor
  · intro hl
    have hsub : (Finset.univ.filter fun l' => rk l' < rk l) ⊆ (A a).erase l := by
      intro l' hl'
      rw [Finset.mem_filter] at hl'
      refine Finset.mem_erase.mpr ⟨fun h => lt_irrefl (rk l) (h ▸ hl'.2), ?_⟩
      rw [hkey a ha] at hl ⊢
      have : key l' ≤ key l := by
        have h2 := hl'.2
        simp only [rk, Prod.Lex.toLex_lt_toLex] at h2
        rcases h2 with h2 | ⟨h2, -⟩
        · exact h2.le
        · exact h2.le
      exact this.trans hl
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hl, hcard a ha] at this
    change (Finset.univ.filter fun l' => rk l' < rk l).card < a
    have ha0 : 0 < a := Finset.card_pos.mpr ⟨l, hl⟩ |>.trans_eq (hcard a ha)
    omega
  · intro hτ
    by_contra hl
    have hsub : A a ⊆ Finset.univ.filter fun l' => rk l' < rk l := by
      intro l' hl'
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hkey a ha] at hl hl'
      simp only [rk, Prod.Lex.toLex_lt_toLex]
      exact Or.inl (lt_of_le_of_lt hl' (not_le.mp hl))
    have := Finset.card_le_card hsub
    rw [hcard a ha] at this
    change (Finset.univ.filter fun l' => rk l' < rk l).card < a at hτ
    omega

end B0114
