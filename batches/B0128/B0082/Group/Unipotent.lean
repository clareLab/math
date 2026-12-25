module

public import B0082.Group.Congruence

@[expose] public section

namespace B0082

open scoped Polynomial
open Matrix

variable {F : Type*} [Field F] {m : ℕ} [hm : Fact (1 < m)]

abbrev elementMatrix (g : CongruenceElement F m) : Matrix (Fin 2) (Fin 2) (Truncated F m) :=
  ((g : GL (Fin 2) (Truncated F m)) : Matrix (Fin 2) (Fin 2) (Truncated F m))

noncomputable def levelOneMap (h : ℕ) (g : CongruenceElement F m) : F × F :=
  (coeffMatrix 1 (elementMatrix g) 0 1 ^ h, coeffMatrix 1 (elementMatrix g) 1 0)

theorem levelOneMap_mul {h : ℕ} (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h)
    (g g' : CongruenceElement F m) :
    levelOneMap h (g * g') = levelOneMap h g + levelOneMap h g' := by
  have := coeffMatrix_one_element_mul g g'
  simp only [levelOneMap, elementMatrix, this, Matrix.add_apply, hfrob, Prod.mk_add_mk]

theorem levelOneMap_one (h : ℕ) (hh : 0 < h) : levelOneMap h (1 : CongruenceElement F m) = 0 := by
  simp only [levelOneMap, elementMatrix, OneMemClass.coe_one, Units.val_one, coeffMatrix_one_one,
    Matrix.zero_apply, zero_pow hh.ne', Prod.mk_zero_zero]

noncomputable def unipotentRow (h : ℕ) (t : F) : CongruenceElement F m :=
  ⟨upperAt h t, by
    have := coeffMatrix_upper (Fact.out : 1 < m) (t ^ h)
    refine ⟨this.1, ?_, ?_⟩ <;> simp [upperAt, this.2]⟩

noncomputable def unipotentColumn (t : F) : CongruenceElement F m :=
  ⟨lowerAt t, by
    have := coeffMatrix_lower (Fact.out : 1 < m) t
    refine ⟨this.1, ?_, ?_⟩ <;> simp [lowerAt, this.2]⟩

theorem coeffMatrix_unipotentRow (h : ℕ) (t : F) :
    coeffMatrix 1 (elementMatrix (unipotentRow (m := m) h t)) = Matrix.single 0 1 (t ^ h) :=
  (coeffMatrix_upper (Fact.out : 1 < m) (t ^ h)).2

theorem coeffMatrix_unipotentColumn (t : F) :
    coeffMatrix 1 (elementMatrix (unipotentColumn (m := m) t)) = Matrix.single 1 0 t :=
  (coeffMatrix_lower (Fact.out : 1 < m) t).2

theorem levelOneMap_unipotentRow (h : ℕ) (t : F) :
    levelOneMap h (unipotentRow (m := m) h t) = ((t ^ h) ^ h, 0) := by
  simp [levelOneMap, coeffMatrix_unipotentRow]

theorem levelOneMap_unipotentColumn {h : ℕ} (hh : 0 < h) (t : F) :
    levelOneMap h (unipotentColumn (m := m) t) = (0, t) := by
  simp [levelOneMap, coeffMatrix_unipotentColumn, zero_pow hh.ne']

theorem unipotentRow_mul {h : ℕ} (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (a b : F) :
    unipotentRow (m := m) h a * unipotentRow h b = unipotentRow h (a + b) :=
  Subtype.ext (upperAt_mul (hfrob a b))

theorem unipotentColumn_mul (a b : F) :
    unipotentColumn (m := m) a * unipotentColumn b = unipotentColumn (a + b) :=
  Subtype.ext (lowerAt_mul a b)

theorem unipotentRow_zero {h : ℕ} (hh : 0 < h) : unipotentRow (m := m) h (0 : F) = 1 :=
  Subtype.ext (upperAt_zero hh)

theorem unipotentColumn_zero : unipotentColumn (m := m) (0 : F) = 1 :=
  Subtype.ext lowerAt_zero

theorem unipotentRow_injective {h : ℕ} (hinv : ∀ a : F, (a ^ h) ^ h = a) :
    Function.Injective (unipotentRow (m := m) h : F → _) := by
  intro a b hab
  have := congrArg (levelOneMap h) hab
  simp only [levelOneMap_unipotentRow, Prod.mk.injEq, and_true] at this
  rw [← hinv a, ← hinv b, this]

theorem unipotentColumn_injective {h : ℕ} (hh : 0 < h) :
    Function.Injective (unipotentColumn (m := m) : F → _) := by
  intro a b hab
  have := congrArg (levelOneMap h) hab
  simp only [levelOneMap_unipotentColumn hh, Prod.mk.injEq, true_and] at this
  exact this

theorem unipotentRow_neg {h : ℕ} (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    (a : F) : unipotentRow (m := m) h (-a) = (unipotentRow h a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [unipotentRow_mul hfrob, neg_add_cancel, unipotentRow_zero hh])

theorem unipotentColumn_neg (a : F) :
    unipotentColumn (m := m) (-a) = (unipotentColumn a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [unipotentColumn_mul, neg_add_cancel, unipotentColumn_zero])

variable (F m) in
noncomputable def rowSubgroup (h : ℕ) : Subgroup (CongruenceElement F m) :=
  Subgroup.closure (Set.range (unipotentRow h))

variable (F m) in
noncomputable def columnSubgroup : Subgroup (CongruenceElement F m) :=
  Subgroup.closure (Set.range unipotentColumn)

theorem mem_rowSubgroup {h : ℕ} (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    {g : CongruenceElement F m} : g ∈ rowSubgroup F m h ↔ ∃ t, unipotentRow h t = g := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨0, unipotentRow_zero hh⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (unipotentRow_mul hfrob a b).symm⟩
    | inv x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨-a, unipotentRow_neg hfrob hh a⟩
  · rintro ⟨t, rfl⟩
    exact Subgroup.subset_closure ⟨t, rfl⟩

theorem mem_columnSubgroup {g : CongruenceElement F m} :
    g ∈ columnSubgroup F m ↔ ∃ t, unipotentColumn t = g := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨0, unipotentColumn_zero⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (unipotentColumn_mul a b).symm⟩
    | inv x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨-a, unipotentColumn_neg a⟩
  · rintro ⟨t, rfl⟩
    exact Subgroup.subset_closure ⟨t, rfl⟩

omit [Field F] in
theorem sum_eq_sum_quotient {G M : Type*} [Group G] [Fintype G] [AddCommMonoid M] [Fintype F]
    {K : Subgroup G} [Fintype (G ⧸ K)] (e : F → G) (he : Function.Injective e)
    (hK : ∀ g, g ∈ K ↔ ∃ t, e t = g) (φ : G → M) :
    ∑ g, φ g = ∑ r : G ⧸ K, ∑ t, φ (r.out * e t) := by
  have key : ∀ g : G, ∃ t, (QuotientGroup.mk g : G ⧸ K).out * e t = g := by
    intro g
    obtain ⟨⟨k, hk⟩, hkg⟩ := QuotientGroup.mk_out_eq_mul K g
    obtain ⟨t, ht⟩ := (hK k⁻¹).1 (K.inv_mem hk)
    exact ⟨t, by rw [hkg, ht, mul_inv_cancel_right]⟩
  choose τ hτ using key
  have hmk : ∀ (r : G ⧸ K) t, (QuotientGroup.mk (r.out * e t) : G ⧸ K) = r := fun r t => by
    rw [QuotientGroup.mk_mul_of_mem _ ((hK _).2 ⟨t, rfl⟩), QuotientGroup.out_eq']
  let E : G ≃ (G ⧸ K) × F :=
    { toFun := fun g => (QuotientGroup.mk g, τ g)
      invFun := fun x => x.1.out * e x.2
      left_inv := fun g => hτ g
      right_inv := fun x => by
        refine Prod.ext (hmk x.1 x.2) ?_
        have h1 := hτ (x.1.out * e x.2)
        rw [hmk] at h1
        exact he (mul_left_cancel h1) }
  rw [Fintype.sum_equiv E φ (fun x => φ (E.symm x)) (fun g => by simp), Fintype.sum_prod_type]
  rfl

theorem eq_of_row_column {h : ℕ} (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    {g g' : CongruenceElement F m}
    (hr : (QuotientGroup.mk g : CongruenceElement F m ⧸ rowSubgroup F m h) = QuotientGroup.mk g')
    (hc : (QuotientGroup.mk g : CongruenceElement F m ⧸ columnSubgroup F m) = QuotientGroup.mk g') :
    g = g' := by
  rw [QuotientGroup.eq] at hr hc
  obtain ⟨a, ha⟩ := (mem_rowSubgroup hfrob hh).1 hr
  obtain ⟨b, hb⟩ := mem_columnSubgroup.1 hc
  have h1 := congrArg (levelOneMap h) (ha.trans hb.symm)
  rw [levelOneMap_unipotentRow, levelOneMap_unipotentColumn hh, Prod.mk.injEq] at h1
  rw [← h1.2, unipotentColumn_zero] at hb
  exact (inv_mul_eq_one.1 hb.symm)

end B0082
