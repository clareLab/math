module

public import B0177.Criteria
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

namespace B0177

open Matrix Set

universe u

variable {R : Type u} [Ring R] [Finite R]

theorem card_range_mulVec_pos {ι κ : Type*} [Fintype κ] (M : Matrix ι κ R) :
    0 < Nat.card (range M.mulVec) :=
  Nat.card_pos_iff.2 ⟨⟨⟨_, 0, rfl⟩⟩, Finite.Set.finite_range _⟩

omit [Finite R] in
theorem card_range_submatrix_equiv {ι κ ι' κ' : Type*} [Fintype κ] [Fintype κ']
    (M : Matrix ι κ R) (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) :
    Nat.card (range (M.submatrix e₁ e₂).mulVec) = Nat.card (range M.mulVec) := by
  have h : range (M.submatrix e₁ e₂).mulVec = (fun w => w ∘ e₁) '' range M.mulVec := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨M *ᵥ (v ∘ e₂.symm), ⟨_, rfl⟩, (submatrix_mulVec_equiv M v e₁ e₂).symm⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨v ∘ e₂, ?_⟩
      rw [submatrix_mulVec_equiv]
      simp [Function.comp_def]
  rw [h, Nat.card_image_of_injective]
  intro w w' hw
  funext i
  simpa using congrFun hw (e₁.symm i)

omit [Finite R] in
theorem card_range_fromBlocks_zero {l m n o : Type*} [Fintype l] [Fintype m]
    (A : Matrix n l R) (B : Matrix o m R) :
    Nat.card (range (fromBlocks A 0 0 B).mulVec) =
      Nat.card (range A.mulVec) * Nat.card (range B.mulVec) := by
  have h : range (fromBlocks A 0 0 B).mulVec =
      (fun q : (n → R) × (o → R) => Sum.elim q.1 q.2) '' (range A.mulVec ×ˢ range B.mulVec) := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(A *ᵥ (x ∘ Sum.inl), B *ᵥ (x ∘ Sum.inr)), ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, ?_⟩
      rw [fromBlocks_mulVec]
      simp
    · rintro ⟨⟨_, _⟩, ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩, rfl⟩
      refine ⟨Sum.elim x y, ?_⟩
      rw [fromBlocks_mulVec]
      simp
  have hinj : Function.Injective (fun q : (n → R) × (o → R) => Sum.elim q.1 q.2) := by
    intro q q' hq
    exact Prod.ext (funext fun i => congrFun hq (Sum.inl i))
      (funext fun i => congrFun hq (Sum.inr i))
  rw [h, Nat.card_image_of_injective hinj]
  simp only [Nat.card_coe_set_eq, Set.ncard_prod]

theorem card_range_fromBlocks_le {l m n o : Type*} [Fintype l] [Fintype m]
    (A : Matrix n l R) (C : Matrix n m R) (B : Matrix o m R) :
    Nat.card (range A.mulVec) * Nat.card (range B.mulVec) ≤
      Nat.card (range (fromBlocks A C 0 B).mulVec) := by
  classical
  let x : (n → R) → (l → R) := Function.invFun A.mulVec
  let y : (o → R) → (m → R) := Function.invFun B.mulVec
  have key : ∀ a ∈ range A.mulVec, ∀ b ∈ range B.mulVec,
      fromBlocks A C 0 B *ᵥ Sum.elim (x a) (y b) = Sum.elim (a + C *ᵥ y b) b := by
    intro a ha b hb
    rw [fromBlocks_mulVec]
    simp [x, y, Function.invFun_eq ha, Function.invFun_eq hb]
  simp only [Nat.card_coe_set_eq]
  rw [← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn (fun q => Sum.elim (q.1 + C *ᵥ y q.2) q.2) ?_ ?_
    (Set.toFinite _)
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact ⟨Sum.elim (x a) (y b), key a ha b hb⟩
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ hq
    have hb : b = b' := funext fun i => congrFun hq (Sum.inr i)
    subst hb
    have ha : a + C *ᵥ y b = a' + C *ᵥ y b := funext fun i => congrFun hq (Sum.inl i)
    exact Prod.ext (add_right_cancel ha) rfl

omit [Ring R] in
theorem log_card_pos [Nontrivial R] : 0 < Real.log (Nat.card R) :=
  Real.log_pos (by exact_mod_cast Finite.one_lt_card)

theorem log_card_range_le {ι κ ι' κ' : Type*} [Fintype κ] [Fintype κ'] (M : Matrix ι κ R)
    (N : Matrix ι' κ' R) (h : Nat.card (range M.mulVec) ≤ Nat.card (range N.mulVec)) :
    Real.log (Nat.card (range M.mulVec)) ≤ Real.log (Nat.card (range N.mulVec)) :=
  Real.log_le_log (by exact_mod_cast card_range_mulVec_pos M) (by exact_mod_cast h)

noncomputable def lengthRank (R : Type u) [Ring R] [Finite R] [Nontrivial R] :
    SylvesterRank R where
  rank M := Real.log (Nat.card (range M.mulVec)) / Real.log (Nat.card R)
  rank_nonneg M := div_nonneg (Real.log_nonneg (Nat.one_le_cast.2 (card_range_mulVec_pos M)))
    log_card_pos.le
  rank_zero m n := by
    have h : range (0 : RM R m n).mulVec = {0} := by
      ext v
      simp [eq_comm]
    rw [h, Nat.card_coe_set_eq, Set.ncard_singleton]
    simp
  rank_one := by
    have h : range (1 : RM R 1 1).mulVec = univ := by
      ext v
      exact ⟨fun _ => trivial, fun _ => ⟨v, one_mulVec v⟩⟩
    rw [h, Nat.card_univ, Nat.card_fun]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, pow_one]
    exact div_self log_card_pos.ne'
  rank_mul_le_left A B := by
    refine div_le_div_of_nonneg_right (log_card_range_le _ _ ?_) log_card_pos.le
    refine Nat.card_mono (Set.toFinite _) ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨B *ᵥ v, mulVec_mulVec v A B⟩
  rank_mul_le_right A B := by
    refine div_le_div_of_nonneg_right (log_card_range_le _ _ ?_) log_card_pos.le
    have h : (A * B).mulVec = A.mulVec ∘ B.mulVec := funext fun v => (mulVec_mulVec v A B).symm
    rw [h, Set.range_comp]
    exact Nat.card_image_le (Set.toFinite _)
  rank_directSum A B := by
    rw [directSum, card_range_submatrix_equiv, card_range_fromBlocks_zero, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (card_range_mulVec_pos A).ne')
        (by exact_mod_cast (card_range_mulVec_pos B).ne'), add_div]
  le_rank_upperTriangular A C B := by
    rw [upperTriangular, card_range_submatrix_equiv, ← add_div]
    refine div_le_div_of_nonneg_right ?_ log_card_pos.le
    rw [← Real.log_mul (by exact_mod_cast (card_range_mulVec_pos A).ne')
        (by exact_mod_cast (card_range_mulVec_pos B).ne')]
    have hpos := Nat.mul_pos (card_range_mulVec_pos A) (card_range_mulVec_pos B)
    have hle := card_range_fromBlocks_le A C B
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)

theorem lengthRank_rank [Nontrivial R] {m n : ℕ} (M : RM R m n) :
    (lengthRank R).rank M = Real.log (Nat.card (range M.mulVec)) / Real.log (Nat.card R) := by
  rfl

end B0177
