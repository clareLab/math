module

public import B0192.Hughes.ExpansionDescent

@[expose] public section

namespace B0192

noncomputable section

open NatOrdinal

section Trees

variable {U : Type*} [Group U]

theorem RationalMonomial.tree_le_tree_atom (f : RationalTerm U) (m : RationalMonomial U) :
    m.tree ≤ (RationalMonomial.atom f m).tree := by
  rw [RationalMonomial.tree_eq_omegaPow m, RationalMonomial.tree_eq_omegaPow (.atom f m),
    omegaPow_le_omegaPow]
  show m.exponent ≤ omegaPow f.tree + m.exponent
  rw [add_comm]
  exact NatOrdinal.self_le_add _ _

theorem RationalMonomial.tree_lt_tree_atom (f : RationalTerm U) (m : RationalMonomial U) :
    f.tree < (RationalMonomial.atom f m).tree := by
  have h := lt_omegaPow_self (RationalTerm.tree_lt_epsilonZero f)
  rw [RationalMonomial.tree_eq_omegaPow (.atom f m)]
  refine lt_of_lt_of_le h ?_
  rw [omegaPow_le_omegaPow]
  show f.tree ≤ omegaPow f.tree + m.exponent
  exact h.le.trans (NatOrdinal.self_le_add _ _)

theorem RationalTerm.tree_le_tree_add_left (m : RationalMonomial U) (t : RationalTerm U) :
    m.tree ≤ (RationalTerm.add m t).tree := by
  rw [RationalTerm.tree_add]
  exact NatOrdinal.self_le_add _ _

theorem RationalTerm.tree_le_tree_add_right (m : RationalMonomial U) (t : RationalTerm U) :
    t.tree ≤ (RationalTerm.add m t).tree := by
  rw [RationalTerm.tree_add, add_comm]
  exact NatOrdinal.self_le_add _ _

end Trees

section Extended

variable {D : Type*} [DivisionRing D]

theorem extendedAdd_eq_none {x y : Option D} : extendedAdd x y = none ↔ x = none ∨ y = none := by
  cases x <;> cases y <;> simp [extendedAdd]

theorem extendedMul_eq_none {x y : Option D} : extendedMul x y = none ↔ x = none ∨ y = none := by
  cases x <;> cases y <;> simp [extendedMul]

theorem extendedInv_eq_none {x : Option D} : extendedInv x = none ↔ x = none ∨ x = some 0 := by
  cases x with
  | none => simp [extendedInv]
  | some a =>
    by_cases ha : a = 0
    · simp [extendedInv, ha]
    · simp [extendedInv, ha]

theorem extendedMul_some_eq_zero {x : Option D} {a : D} (ha : a ≠ 0) :
    extendedMul x (some a) = some 0 ↔ x = some 0 := by
  cases x with
  | none => simp [extendedMul]
  | some b => simp [extendedMul, ha]

theorem map_subtype_eq_some_zero {K : Subfield D} (x : Option K) :
    x.map K.subtype = some 0 ↔ x = some 0 := by
  cases x with
  | none => simp
  | some a =>
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

end Extended

section Zeros

variable {U : Type*} [Group U] {D₁ D₂ : Type*} [DivisionRing D₁] [DivisionRing D₂]
  (φ₁ : U →* D₁ˣ) (φ₂ : U →* D₂ˣ)

def HasSameZeros (t : RationalTerm U) : Prop :=
  (t.value φ₁ = none ↔ t.value φ₂ = none) ∧ (t.value φ₁ = some 0 ↔ t.value φ₂ = some 0)

variable {φ₁ φ₂}

mutual

theorem RationalTerm.value_eq_none_iff_of_hasSameZeros {T : NatOrdinal}
    (hC : ∀ f : RationalTerm U, f.tree < T → HasSameZeros φ₁ φ₂ f) :
    ∀ t : RationalTerm U, t.tree ≤ T → (t.value φ₁ = none ↔ t.value φ₂ = none)
  | .mono m, h => RationalMonomial.value_eq_none_iff_of_hasSameZeros hC m h
  | .add m t, h => by
    rw [RationalTerm.value_add, RationalTerm.value_add, extendedAdd_eq_none, extendedAdd_eq_none,
      RationalMonomial.value_eq_none_iff_of_hasSameZeros hC m
        ((RationalTerm.tree_le_tree_add_left m t).trans h),
      RationalTerm.value_eq_none_iff_of_hasSameZeros hC t
        ((RationalTerm.tree_le_tree_add_right m t).trans h)]

theorem RationalMonomial.value_eq_none_iff_of_hasSameZeros {T : NatOrdinal}
    (hC : ∀ f : RationalTerm U, f.tree < T → HasSameZeros φ₁ φ₂ f) :
    ∀ m : RationalMonomial U, m.tree ≤ T → (m.value φ₁ = none ↔ m.value φ₂ = none)
  | .unit u, _ => by simp [RationalMonomial.value_unit]
  | .atom f m, h => by
    have hf := hC f ((RationalMonomial.tree_lt_tree_atom f m).trans_le h)
    rw [RationalMonomial.value_atom, RationalMonomial.value_atom, extendedMul_eq_none,
      extendedMul_eq_none, extendedInv_eq_none, extendedInv_eq_none, hf.1, hf.2,
      RationalMonomial.value_eq_none_iff_of_hasSameZeros hC m
        ((RationalMonomial.tree_le_tree_atom f m).trans h)]

end

end Zeros

section Expansion

variable {V : Type*} [Group V] {E₁ E₂ : Type*} [DivisionRing E₁] [DivisionRing E₂]
  (φ₁ : V →* E₁ˣ) (φ₂ : V →* E₂ˣ) (γ : MulAut V) (ν : V)

theorem starSeries_get_congr (S : RationalLaurentSeries V) {N N' : ℤ} (hN : N = N')
    (p : (S.coeff N).isSome) (p' : (S.coeff N').isSome) :
    RationalLaurentSeries.starSeries γ ν S N ((S.coeff N).get p) =
      RationalLaurentSeries.starSeries γ ν S N' ((S.coeff N').get p') := by
  subst hN
  rfl

theorem seriesStar_congr (S : RationalLaurentSeries V)
    (h : ∀ n, (coeffValue φ₁ (S.coeff n) = none ↔ coeffValue φ₂ (S.coeff n) = none) ∧
      (coeffValue φ₁ (S.coeff n) = some 0 ↔ coeffValue φ₂ (S.coeff n) = some 0)) :
    seriesStar φ₁ γ ν S = seriesStar φ₂ γ ν S := by
  classical
  have h1 : ∀ n, coeffValue φ₁ (S.coeff n) = none ↔ coeffValue φ₂ (S.coeff n) = none :=
    fun n => (h n).1
  have h2 : ∀ n, coeffValue φ₁ (S.coeff n) = some 0 ↔ coeffValue φ₂ (S.coeff n) = some 0 :=
    fun n => (h n).2
  have hP : ((∀ n, coeffValue φ₁ (S.coeff n) ≠ none) ∧
      ∃ n, coeffValue φ₁ (S.coeff n) ≠ some 0) ↔
      ((∀ n, coeffValue φ₂ (S.coeff n) ≠ none) ∧ ∃ n, coeffValue φ₂ (S.coeff n) ≠ some 0) := by
    simp only [ne_eq, h1, h2]
  unfold seriesStar
  by_cases hc₁ : (∀ n, coeffValue φ₁ (S.coeff n) ≠ none) ∧
      ∃ n, coeffValue φ₁ (S.coeff n) ≠ some 0
  · have hc₂ := hP.1 hc₁
    rw [dite_eq_left hc₁, dite_eq_left hc₂]
    have hN : leadIndex φ₁ S hc₁.2 = leadIndex φ₂ S hc₂.2 := by
      obtain ⟨a1, a2⟩ := leadIndex_spec φ₁ S hc₁.2
      obtain ⟨b1, b2⟩ := leadIndex_spec φ₂ S hc₂.2
      refine le_antisymm (not_lt.1 fun hlt => b1 ((h2 _).1 (a2 _ hlt)))
        (not_lt.1 fun hlt => a1 ((h2 _).2 (b2 _ hlt)))
    exact congrArg some (starSeries_get_congr γ ν S hN _ _)
  · have hc₂ : ¬((∀ n, coeffValue φ₂ (S.coeff n) ≠ none) ∧
        ∃ n, coeffValue φ₂ (S.coeff n) ≠ some 0) := fun h' => hc₁ (hP.2 h')
    rw [dite_eq_right hc₁, dite_eq_right hc₂]

variable {φ₁ φ₂}

mutual

theorem RationalTerm.expansion_congr {T : NatOrdinal}
    (hC : ∀ d : RationalTerm V, d.tree < T → HasSameZeros φ₁ φ₂ d) :
    ∀ f : RationalTerm (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ), f.tree ≤ T →
      f.expansion φ₁ γ ν = f.expansion φ₂ γ ν
  | .mono m, h => RationalMonomial.expansion_congr hC m h
  | .add m t, h => by
    show optionAdd (RationalMonomial.expansion φ₁ γ ν m) (RationalTerm.expansion φ₁ γ ν t) =
      optionAdd (RationalMonomial.expansion φ₂ γ ν m) (RationalTerm.expansion φ₂ γ ν t)
    rw [RationalMonomial.expansion_congr hC m
        ((RationalTerm.tree_le_tree_add_left m t).trans h),
      RationalTerm.expansion_congr hC t ((RationalTerm.tree_le_tree_add_right m t).trans h)]

theorem RationalMonomial.expansion_congr {T : NatOrdinal}
    (hC : ∀ d : RationalTerm V, d.tree < T → HasSameZeros φ₁ φ₂ d) :
    ∀ m : RationalMonomial (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ), m.tree ≤ T →
      m.expansion φ₁ γ ν = m.expansion φ₂ γ ν
  | .unit _, _ => rfl
  | .atom f m, h => by
    have hf := (RationalMonomial.tree_lt_tree_atom f m).trans_le h
    show optionMul γ (optionStar φ₁ γ ν (RationalTerm.expansion φ₁ γ ν f))
        (RationalMonomial.expansion φ₁ γ ν m) =
      optionMul γ (optionStar φ₂ γ ν (RationalTerm.expansion φ₂ γ ν f))
        (RationalMonomial.expansion φ₂ γ ν m)
    rw [RationalMonomial.expansion_congr hC m
        ((RationalMonomial.tree_le_tree_atom f m).trans h),
      ← RationalTerm.expansion_congr hC f hf.le]
    congr 1
    cases hS : RationalTerm.expansion φ₁ γ ν f with
    | none => rfl
    | some S =>
      refine seriesStar_congr φ₁ φ₂ γ ν S fun n => ?_
      have hb := (RationalTerm.expansionBounded γ φ₁ ν f S hS n).1
      cases hn : S.coeff n with
      | none => simp [coeffValue]
      | some d =>
        rw [hn] at hb
        exact hC d (lt_of_le_of_lt hb hf)

end

end Expansion

end

end B0192
