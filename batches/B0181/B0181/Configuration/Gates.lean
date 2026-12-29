module

public import B0178.Configuration.PartialLinearSpace

@[expose] public section

noncomputable section

open B0178

namespace B0181

inductive GatePoint (Λ A M : Type) : Type
  | zero
  | infinity
  | name (s : Λ)
  | addition (g : A) (i : Fin 4)
  | multiplication (g : M) (i : Fin 5)

namespace GatePoint

variable {Λ A M : Type}

def IsLinePoint : GatePoint Λ A M → Prop
  | zero => True
  | infinity => True
  | name _ => True
  | addition _ _ => False
  | multiplication _ _ => False

def commonLine : Set (GatePoint Λ A M) := {a | IsLinePoint a}

def additionIndices : Fin 6 → Finset (Fin 4) :=
  ![{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}]

def additionEnd (x y z : Λ) : Fin 6 → GatePoint Λ A M :=
  ![name x, name z, infinity, infinity, zero, name y]

def multiplicationIndices : Fin 6 → Finset (Fin 5) :=
  ![{0, 1, 2}, {0, 3, 4}, {1, 3}, {2, 3}, {1, 4}, {2, 4}]

def multiplicationEnd (one x y z : Λ) : Fin 6 → GatePoint Λ A M :=
  ![zero, infinity, name one, name x, name y, name z]

def additionLine (x y z : Λ) (g : A) (k : Fin 6) : Set (GatePoint Λ A M) :=
  insert (additionEnd x y z k) ((fun i => addition g i) '' ↑(additionIndices k))

def multiplicationLine (one x y z : Λ) (g : M) (k : Fin 6) : Set (GatePoint Λ A M) :=
  insert (multiplicationEnd one x y z k)
    ((fun i => multiplication g i) '' ↑(multiplicationIndices k))

theorem not_isLinePoint_addition (g : A) (i : Fin 4) :
    ¬ IsLinePoint (addition g i : GatePoint Λ A M) := fun h => h

theorem not_isLinePoint_multiplication (g : M) (i : Fin 5) :
    ¬ IsLinePoint (multiplication g i : GatePoint Λ A M) := fun h => h

theorem mem_additionLine {x y z : Λ} {g : A} {k : Fin 6} {a : GatePoint Λ A M} :
    a ∈ additionLine x y z g k ↔
      a = additionEnd x y z k ∨ ∃ i ∈ additionIndices k, addition g i = a := by
  simp [additionLine]

theorem mem_multiplicationLine {one x y z : Λ} {g : M} {k : Fin 6} {a : GatePoint Λ A M} :
    a ∈ multiplicationLine one x y z g k ↔ a = multiplicationEnd one x y z k ∨
      ∃ i ∈ multiplicationIndices k, multiplication g i = a := by
  simp [multiplicationLine]

section Generic

variable {n : ℕ} {I : Fin 6 → Finset (Fin n)} {e : Fin 6 → GatePoint Λ A M}
  {pt : Fin n → GatePoint Λ A M}

theorem eq_of_mem_gateLine (hpt : Function.Injective pt) (hpl : ∀ i, ¬ IsLinePoint (pt i))
    (hel : ∀ k, IsLinePoint (e k))
    (hI : ∀ k k' : Fin 6, ∀ i j : Fin n, i ≠ j → i ∈ I k → j ∈ I k → i ∈ I k' → j ∈ I k' →
      k = k')
    (he : ∀ k k' : Fin 6, ∀ i : Fin n, i ∈ I k → i ∈ I k' → e k = e k' → k = k')
    {k k' : Fin 6} {a b : GatePoint Λ A M} (hab : a ≠ b)
    (ha : a = e k ∨ ∃ i ∈ I k, pt i = a) (hb : b = e k ∨ ∃ i ∈ I k, pt i = b)
    (ha' : a = e k' ∨ ∃ i ∈ I k', pt i = a) (hb' : b = e k' ∨ ∃ i ∈ I k', pt i = b) :
    k = k' := by
  have mem' : ∀ {i : Fin n}, (pt i = e k' ∨ ∃ i' ∈ I k', pt i' = pt i) → i ∈ I k' := by
    intro i h
    rcases h with h | ⟨i', hi', h⟩
    · exact (hpl i (h ▸ hel k')).elim
    · rwa [hpt h] at hi'
  have key : ∀ {a b : GatePoint Λ A M}, a ≠ b → (∃ i ∈ I k, pt i = a) →
      (a = e k' ∨ ∃ i ∈ I k', pt i = a) → (b = e k ∨ ∃ j ∈ I k, pt j = b) →
      (b = e k' ∨ ∃ j ∈ I k', pt j = b) → k = k' := by
    rintro a b hab ⟨i, hi, rfl⟩ ha' hb hb'
    have hi' : i ∈ I k' := mem' ha'
    rcases hb with rfl | ⟨j, hj, rfl⟩
    · rcases hb' with h | ⟨j', -, h⟩
      · exact he k k' i hi hi' h
      · exact (hpl j' (h ▸ hel k)).elim
    · exact hI k k' i j (fun h => hab (congrArg pt h)) hi hj hi' (mem' hb')
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact key (Ne.symm hab) hb hb' (Or.inl rfl) ha'
  · exact key hab ha ha' hb hb'

theorem eq_of_isLinePoint_mem_gateLine (hpl : ∀ i, ¬ IsLinePoint (pt i)) {k : Fin 6}
    {a b : GatePoint Λ A M} (ha : a = e k ∨ ∃ i ∈ I k, pt i = a)
    (hb : b = e k ∨ ∃ i ∈ I k, pt i = b) (hal : IsLinePoint a) (hbl : IsLinePoint b) :
    a = b := by
  rcases ha with rfl | ⟨i, -, rfl⟩
  · rcases hb with rfl | ⟨j, -, rfl⟩
    · rfl
    · exact (hpl j hbl).elim
  · exact (hpl i hal).elim

end Generic

theorem isLinePoint_additionEnd (x y z : Λ) (k : Fin 6) :
    IsLinePoint (additionEnd x y z k : GatePoint Λ A M) := by
  fin_cases k <;> exact trivial

theorem isLinePoint_multiplicationEnd (one x y z : Λ) (k : Fin 6) :
    IsLinePoint (multiplicationEnd one x y z k : GatePoint Λ A M) := by
  fin_cases k <;> exact trivial

theorem additionIndices_pair (k k' : Fin 6) (i j : Fin 4) (hij : i ≠ j)
    (hi : i ∈ additionIndices k) (hj : j ∈ additionIndices k) (hi' : i ∈ additionIndices k')
    (hj' : j ∈ additionIndices k') : k = k' := by
  revert hij hi hj hi' hj'
  revert k k' i j
  decide

theorem multiplicationIndices_pair (k k' : Fin 6) (i j : Fin 5) (hij : i ≠ j)
    (hi : i ∈ multiplicationIndices k) (hj : j ∈ multiplicationIndices k)
    (hi' : i ∈ multiplicationIndices k') (hj' : j ∈ multiplicationIndices k') : k = k' := by
  revert hij hi hj hi' hj'
  revert k k' i j
  decide

theorem additionEnd_injOn {x y z : Λ} (hxz : x ≠ z) (hyz : y ≠ z) (k k' : Fin 6) (i : Fin 4)
    (hi : i ∈ additionIndices k) (hi' : i ∈ additionIndices k')
    (h : (additionEnd x y z k : GatePoint Λ A M) = additionEnd x y z k') : k = k' := by
  fin_cases k <;> fin_cases k' <;> fin_cases i <;>
    simp_all [additionIndices, additionEnd, Ne.symm hxz, Ne.symm hyz]

theorem multiplicationEnd_injOn {one x y z : Λ} (hx : x ≠ one) (hy : y ≠ one) (hxz : x ≠ z)
    (hyz : y ≠ z) (k k' : Fin 6) (i : Fin 5) (hi : i ∈ multiplicationIndices k)
    (hi' : i ∈ multiplicationIndices k')
    (h : (multiplicationEnd one x y z k : GatePoint Λ A M) = multiplicationEnd one x y z k') :
    k = k' := by
  fin_cases k <;> fin_cases k' <;> fin_cases i <;>
    simp_all [multiplicationIndices, multiplicationEnd, Ne.symm hx, Ne.symm hy, Ne.symm hxz,
      Ne.symm hyz]

end GatePoint

open GatePoint

structure GateSystem (Λ A M : Type) where
  one : Λ
  summand₁ : A → Λ
  summand₂ : A → Λ
  sum : A → Λ
  factor₁ : M → Λ
  factor₂ : M → Λ
  product : M → Λ

namespace GateSystem

variable {Λ A M : Type} (S : GateSystem Λ A M)

def IsAdmissible : Prop :=
  (∀ g, S.summand₁ g ≠ S.sum g ∧ S.summand₂ g ≠ S.sum g) ∧
    ∀ g, S.factor₁ g ≠ S.one ∧ S.factor₂ g ≠ S.one ∧ S.factor₁ g ≠ S.product g ∧
      S.factor₂ g ≠ S.product g

def additionLines (g : A) (k : Fin 6) : Set (GatePoint Λ A M) :=
  additionLine (S.summand₁ g) (S.summand₂ g) (S.sum g) g k

def multiplicationLines (g : M) (k : Fin 6) : Set (GatePoint Λ A M) :=
  multiplicationLine S.one (S.factor₁ g) (S.factor₂ g) (S.product g) g k

def lines : Set (Set (GatePoint Λ A M)) :=
  {ℓ | ℓ = commonLine ∨ (∃ g k, ℓ = S.additionLines g k) ∨ ∃ g k, ℓ = S.multiplicationLines g k}

variable {S}

theorem isLinePoint_of_mem_additionLines {g : A} {k : Fin 6} {a : GatePoint Λ A M}
    (h : a ∈ S.additionLines g k) (h' : ∀ i, a ≠ addition g i) : IsLinePoint a := by
  rcases mem_additionLine.1 h with rfl | ⟨i, -, rfl⟩
  · exact isLinePoint_additionEnd _ _ _ k
  · exact (h' i rfl).elim

theorem isLinePoint_of_mem_multiplicationLines {g : M} {k : Fin 6} {a : GatePoint Λ A M}
    (h : a ∈ S.multiplicationLines g k) (h' : ∀ i, a ≠ multiplication g i) : IsLinePoint a := by
  rcases mem_multiplicationLine.1 h with rfl | ⟨i, -, rfl⟩
  · exact isLinePoint_multiplicationEnd _ _ _ _ k
  · exact (h' i rfl).elim

theorem eq_of_isLinePoint_mem_additionLines {g : A} {k : Fin 6} {a b : GatePoint Λ A M}
    (ha : a ∈ S.additionLines g k) (hb : b ∈ S.additionLines g k) (hal : IsLinePoint a)
    (hbl : IsLinePoint b) : a = b :=
  eq_of_isLinePoint_mem_gateLine (pt := fun i => addition g i) (fun _ h => h)
    (mem_additionLine.1 ha) (mem_additionLine.1 hb) hal hbl

theorem eq_of_isLinePoint_mem_multiplicationLines {g : M} {k : Fin 6} {a b : GatePoint Λ A M}
    (ha : a ∈ S.multiplicationLines g k) (hb : b ∈ S.multiplicationLines g k)
    (hal : IsLinePoint a) (hbl : IsLinePoint b) : a = b :=
  eq_of_isLinePoint_mem_gateLine (pt := fun i => multiplication g i) (fun _ h => h)
    (mem_multiplicationLine.1 ha) (mem_multiplicationLine.1 hb) hal hbl

theorem isPartialLinearSpace_lines (hS : S.IsAdmissible) : IsPartialLinearSpace S.lines := by
  intro ℓ hℓ ℓ' hℓ' a b hab ha hb ha' hb'
  rcases hℓ with rfl | ⟨g, k, rfl⟩ | ⟨g, k, rfl⟩ <;>
    rcases hℓ' with rfl | ⟨g', k', rfl⟩ | ⟨g', k', rfl⟩
  · rfl
  · exact (hab (eq_of_isLinePoint_mem_additionLines ha' hb' ha hb)).elim
  · exact (hab (eq_of_isLinePoint_mem_multiplicationLines ha' hb' ha hb)).elim
  · exact (hab (eq_of_isLinePoint_mem_additionLines ha hb ha' hb')).elim
  · by_cases hg : g = g'
    · subst hg
      have hk : k = k' := eq_of_mem_gateLine (I := additionIndices)
        (e := additionEnd (S.summand₁ g) (S.summand₂ g) (S.sum g))
        (pt := fun i => addition g i) (fun i j h => by cases h; rfl) (fun _ h => h)
        (isLinePoint_additionEnd _ _ _) additionIndices_pair
        (additionEnd_injOn (hS.1 g).1 (hS.1 g).2) hab (mem_additionLine.1 ha)
        (mem_additionLine.1 hb) (mem_additionLine.1 ha') (mem_additionLine.1 hb')
      rw [hk]
    · have hal : IsLinePoint a := isLinePoint_of_mem_additionLines ha fun i h => by
        subst h
        rcases mem_additionLine.1 ha' with h | ⟨j, -, h⟩
        · exact not_isLinePoint_addition g i (h ▸ isLinePoint_additionEnd _ _ _ k')
        · cases h
          exact hg rfl
      have hbl : IsLinePoint b := isLinePoint_of_mem_additionLines hb fun i h => by
        subst h
        rcases mem_additionLine.1 hb' with h | ⟨j, -, h⟩
        · exact not_isLinePoint_addition g i (h ▸ isLinePoint_additionEnd _ _ _ k')
        · cases h
          exact hg rfl
      exact (hab (eq_of_isLinePoint_mem_additionLines ha hb hal hbl)).elim
  · have hal : IsLinePoint a := isLinePoint_of_mem_additionLines ha fun i h => by
      subst h
      rcases mem_multiplicationLine.1 ha' with h | ⟨j, -, h⟩
      · exact not_isLinePoint_addition g i (h ▸ isLinePoint_multiplicationEnd _ _ _ _ k')
      · cases h
    have hbl : IsLinePoint b := isLinePoint_of_mem_additionLines hb fun i h => by
      subst h
      rcases mem_multiplicationLine.1 hb' with h | ⟨j, -, h⟩
      · exact not_isLinePoint_addition g i (h ▸ isLinePoint_multiplicationEnd _ _ _ _ k')
      · cases h
    exact (hab (eq_of_isLinePoint_mem_additionLines ha hb hal hbl)).elim
  · exact (hab (eq_of_isLinePoint_mem_multiplicationLines ha hb ha' hb')).elim
  · have hal : IsLinePoint a := isLinePoint_of_mem_multiplicationLines ha fun i h => by
      subst h
      rcases mem_additionLine.1 ha' with h | ⟨j, -, h⟩
      · exact not_isLinePoint_multiplication g i (h ▸ isLinePoint_additionEnd _ _ _ k')
      · cases h
    have hbl : IsLinePoint b := isLinePoint_of_mem_multiplicationLines hb fun i h => by
      subst h
      rcases mem_additionLine.1 hb' with h | ⟨j, -, h⟩
      · exact not_isLinePoint_multiplication g i (h ▸ isLinePoint_additionEnd _ _ _ k')
      · cases h
    exact (hab (eq_of_isLinePoint_mem_multiplicationLines ha hb hal hbl)).elim
  · by_cases hg : g = g'
    · subst hg
      have hk : k = k' := eq_of_mem_gateLine (I := multiplicationIndices)
        (e := multiplicationEnd S.one (S.factor₁ g) (S.factor₂ g) (S.product g))
        (pt := fun i => multiplication g i) (fun i j h => by cases h; rfl) (fun _ h => h)
        (isLinePoint_multiplicationEnd _ _ _ _) multiplicationIndices_pair
        (multiplicationEnd_injOn (hS.2 g).1 (hS.2 g).2.1 (hS.2 g).2.2.1 (hS.2 g).2.2.2) hab
        (mem_multiplicationLine.1 ha) (mem_multiplicationLine.1 hb)
        (mem_multiplicationLine.1 ha') (mem_multiplicationLine.1 hb')
      rw [hk]
    · have hal : IsLinePoint a := isLinePoint_of_mem_multiplicationLines ha fun i h => by
        subst h
        rcases mem_multiplicationLine.1 ha' with h | ⟨j, -, h⟩
        · exact not_isLinePoint_multiplication g i
            (h ▸ isLinePoint_multiplicationEnd _ _ _ _ k')
        · cases h
          exact hg rfl
      have hbl : IsLinePoint b := isLinePoint_of_mem_multiplicationLines hb fun i h => by
        subst h
        rcases mem_multiplicationLine.1 hb' with h | ⟨j, -, h⟩
        · exact not_isLinePoint_multiplication g i
            (h ▸ isLinePoint_multiplicationEnd _ _ _ _ k')
        · cases h
          exact hg rfl
      exact (hab (eq_of_isLinePoint_mem_multiplicationLines ha hb hal hbl)).elim

end GateSystem

end B0181
