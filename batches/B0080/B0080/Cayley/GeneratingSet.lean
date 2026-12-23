module

public import B0080.Cayley.Matrix
public import B0080.Heisenberg.Group
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Map

@[expose] public section

namespace B0080

open MonoidAlgebra

open scoped Matrix

noncomputable section

structure MonomialDecomposition (F I J : Type*) where
  index : Type
  [fintype : Fintype index]
  [decidableEq : DecidableEq index]
  row : index → I
  col : index → J
  element : index → F

attribute [instance] MonomialDecomposition.fintype MonomialDecomposition.decidableEq

theorem exists_monomialDecomposition {p : ℕ} [NeZero p] {F I J : Type*} [Monoid F] [Fintype I]
    [Fintype J]
    [DecidableEq I] [DecidableEq J] (M : Matrix I J (MonoidAlgebra (ZMod p) F)) :
    ∃ D : MonomialDecomposition F I J,
      M = entryMatrix D.row D.col fun e => single (D.element e) 1 := by
  let S : AddSubmonoid (Matrix I J (MonoidAlgebra (ZMod p) F)) :=
    { carrier := {A | ∃ D : MonomialDecomposition F I J,
        A = entryMatrix D.row D.col fun e => single (D.element e) 1}
      add_mem' := by
        intro A B ⟨D₁, h₁⟩ ⟨D₂, h₂⟩
        refine ⟨⟨D₁.index ⊕ D₂.index, Sum.elim D₁.row D₂.row, Sum.elim D₁.col D₂.col,
          Sum.elim D₁.element D₂.element⟩, ?_⟩
        rw [h₁, h₂]
        simp [entryMatrix, Fintype.sum_sum_type]
      zero_mem' := ⟨⟨Empty, Empty.elim, Empty.elim, Empty.elim⟩, by simp [entryMatrix]⟩ }
  have hsingle : ∀ i j g, Matrix.single i j (single g (1 : ZMod p)) ∈ S := fun i j g =>
    ⟨⟨Unit, fun _ => i, fun _ => j, fun _ => g⟩, by simp [entryMatrix]⟩
  have hentry : ∀ i j (x : MonoidAlgebra (ZMod p) F), Matrix.single i j x ∈ S := by
    intro i j x
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [Matrix.single_zero]; exact S.zero_mem
    | add x y hx hy => rw [Matrix.single_add]; exact S.add_mem hx hy
    | single g c =>
      have e : single g c = c.val • single g (1 : ZMod p) := by
        rw [MonoidAlgebra.smul_single, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [e, ← Matrix.smul_single]
      exact S.nsmul_mem (hsingle i j g) _
  obtain ⟨D, hD⟩ : M ∈ S := by
    rw [Matrix.matrix_eq_sum_single M]
    exact S.sum_mem fun i _ => S.sum_mem fun j _ => hentry i j _
  exact ⟨D, hD⟩

section Entries

variable {I J E₀ : Type*}

def entryRow (i₀ : E₀ → I) : E₀ ⊕ E₀ ⊕ E₀ → I ⊕ E₀
  | Sum.inl e => Sum.inl (i₀ e)
  | Sum.inr (Sum.inl e) => Sum.inr e
  | Sum.inr (Sum.inr e) => Sum.inr e

def entryCol (j₀ : E₀ → J) : E₀ ⊕ E₀ ⊕ E₀ → J ⊕ E₀
  | Sum.inl e => Sum.inr e
  | Sum.inr (Sum.inl e) => Sum.inl (j₀ e)
  | Sum.inr (Sum.inr e) => Sum.inr e

def entrySign : E₀ ⊕ E₀ ⊕ E₀ → ZMod 2
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def entryLabel {H : Type*} [Mul H] (τ : H) (γ : E₀ → H) : E₀ ⊕ E₀ ⊕ E₀ → H
  | Sum.inl _ => τ
  | Sum.inr (Sum.inl e) => τ * γ e
  | Sum.inr (Sum.inr _) => τ

theorem entryRow_entryCol_injective (i₀ : E₀ → I) (j₀ : E₀ → J) :
    Function.Injective fun e => (entryRow i₀ e, entryCol j₀ e) := by
  rintro (e | e | e) (e' | e' | e') h <;> simp_all [entryRow, entryCol]

theorem map_entryLabel {H H' : Type*} [Monoid H] [Monoid H'] (f : H →* H') (τ : H)
    (γ : E₀ → H) (e : E₀ ⊕ E₀ ⊕ E₀) : f (entryLabel τ γ e) = entryLabel (f τ) (f ∘ γ) e := by
  rcases e with e | e | e <;> simp [entryLabel]

end Entries

section ExponentSum

variable {r : ℕ}

def exponentSum (w : FreeGroup (Fin (r + 1))) : ℤ :=
  Multiplicative.toAdd (FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ)) w)

theorem exponentSum_mul (w w' : FreeGroup (Fin (r + 1))) :
    exponentSum (w * w') = exponentSum w + exponentSum w' := by
  rw [exponentSum, map_mul, toAdd_mul]
  rfl

theorem exponentSum_inv (w : FreeGroup (Fin (r + 1))) : exponentSum w⁻¹ = -exponentSum w := by
  rw [exponentSum, map_inv, toAdd_inv]
  rfl

theorem exponentSum_zpow (z : ℤ) : exponentSum ((FreeGroup.of (0 : Fin (r + 1))) ^ z) = z := by
  rw [exponentSum, map_zpow, FreeGroup.lift_apply_of, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]

theorem exponentSum_pow (m : ℕ) : exponentSum ((FreeGroup.of (0 : Fin (r + 1))) ^ m) = m := by
  rw [← zpow_natCast, exponentSum_zpow]

end ExponentSum

abbrev Coordinate (I J E₀ : Type*) := Option ((I ⊕ E₀) ⊕ (J ⊕ E₀))

section Generators

variable {G : Type*} [Group G] {r : ℕ} {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  [DecidableEq J] (ι : FreeGroup (Fin (r + 1)) →* G)
  (D : MonomialDecomposition (FreeGroup (Fin (r + 1))) I J) (Λ : Finset G) (p : ℕ)

abbrev MatrixEntry := D.index ⊕ D.index ⊕ D.index

instance : Fintype (Coordinate I J D.index → ZMod 2) :=
  inferInstance

instance : DecidableEq (Coordinate I J D.index → ZMod 2) :=
  inferInstance

def coordinateVector (x : (I ⊕ D.index) ⊕ (J ⊕ D.index)) : Coordinate I J D.index → ZMod 2 :=
  Pi.single (some x) 1

def rowVector : MatrixEntry D → Coordinate I J D.index → ZMod 2 :=
  coordinateVector D ∘ Sum.inl ∘ entryRow D.row

def colVector : MatrixEntry D → Coordinate I J D.index → ZMod 2 :=
  coordinateVector D ∘ Sum.inr ∘ entryCol D.col

def entryVector (e : MatrixEntry D) : Coordinate I J D.index → ZMod 2 :=
  rowVector D e + colVector D e

def labelExponent : ℕ :=
  1 + ∑ e, (exponentSum (D.element e)).natAbs

def generatorLabel (e : MatrixEntry D) : FreeGroup (Fin (r + 1)) :=
  entryLabel (FreeGroup.of 0 ^ labelExponent D) D.element e

abbrev PaddingIndex :=
  (MatrixEntry D × Fin ((p - 1) / 2)) ⊕
    ({u : Coordinate I J D.index → ZMod 2 // u ≠ 0} × Fin p)

instance : Fintype (PaddingIndex D p) :=
  inferInstance

def paddingVector : PaddingIndex D p → Coordinate I J D.index → ZMod 2
  | Sum.inl x => entryVector D x.1
  | Sum.inr x => x.1.1

def paddingLabel (x : PaddingIndex D p) (σ : Bool) : FreeGroup (Fin (r + 1)) :=
  FreeGroup.of 0 ^ ((if σ then 1 else -1) *
    (2 * labelExponent D + 1 + (Fintype.equivFin (PaddingIndex D p) x : ℕ) : ℤ))

abbrev CayleyIndex :=
  (↥Λ × ZMod 2) ⊕ (MatrixEntry D × (Coordinate I J D.index → ZMod 2)) ⊕
    (MatrixEntry D × (Coordinate I J D.index → ZMod 2)) ⊕
      (PaddingIndex D p × Bool × ZMod 2 × (Coordinate I J D.index → ZMod 2))

instance : Fintype (PaddingIndex D p × Bool × ZMod 2 × (Coordinate I J D.index → ZMod 2)) :=
  inferInstance

instance : Fintype (MatrixEntry D × (Coordinate I J D.index → ZMod 2)) :=
  inferInstance

def entryGenerator (x : MatrixEntry D × (Coordinate I J D.index → ZMod 2)) :
    G × HeisenbergGroup (Coordinate I J D.index) :=
  (ι (generatorLabel D x.1), ⟨entrySign x.1 + x.2 ⬝ᵥ colVector D x.1, entryVector D x.1, x.2⟩)

def cayleyGenerator : CayleyIndex D Λ p → G × HeisenbergGroup (Coordinate I J D.index)
  | Sum.inl x => (x.1, ⟨x.2, 0, 0⟩)
  | Sum.inr (Sum.inl x) => entryGenerator ι D x
  | Sum.inr (Sum.inr (Sum.inl x)) => (entryGenerator ι D x)⁻¹
  | Sum.inr (Sum.inr (Sum.inr x)) =>
    (ι (paddingLabel D p x.1 x.2.1), ⟨x.2.2.1, paddingVector D p x.1, x.2.2.2⟩)

omit [Fintype I] [Fintype J] in
theorem entryVector_apply_inl (e : MatrixEntry D) (i : I ⊕ D.index) :
    entryVector D e (some (Sum.inl i)) = if entryRow D.row e = i then 1 else 0 := by
  simp [entryVector, rowVector, colVector, coordinateVector, Pi.single_apply, eq_comm]

omit [Fintype I] [Fintype J] in
theorem entryVector_apply_inr (e : MatrixEntry D) (j : J ⊕ D.index) :
    entryVector D e (some (Sum.inr j)) = if entryCol D.col e = j then 1 else 0 := by
  simp [entryVector, rowVector, colVector, coordinateVector, Pi.single_apply, eq_comm]

omit [Fintype I] [Fintype J] in
theorem entryVector_ne_zero (e : MatrixEntry D) : entryVector D e ≠ 0 := by
  intro h
  have h' := congrFun h (some (Sum.inl (entryRow D.row e)))
  rw [entryVector_apply_inl, ite_eq_left rfl, Pi.zero_apply] at h'
  exact absurd h' (by decide)

omit [Fintype I] [Fintype J] in
theorem entryVector_injective : Function.Injective (entryVector D) := by
  intro e e' h
  have hr := congrFun h (some (Sum.inl (entryRow D.row e)))
  have hc := congrFun h (some (Sum.inr (entryCol D.col e)))
  rw [entryVector_apply_inl, entryVector_apply_inl, ite_eq_left rfl] at hr
  rw [entryVector_apply_inr, entryVector_apply_inr, ite_eq_left rfl] at hc
  have hr' : entryRow D.row e' = entryRow D.row e := by
    by_contra hne
    rw [ite_eq_right hne] at hr
    exact absurd hr (by decide)
  have hc' : entryCol D.col e' = entryCol D.col e := by
    by_contra hne
    rw [ite_eq_right hne] at hc
    exact absurd hc (by decide)
  exact entryRow_entryCol_injective D.row D.col (Prod.ext hr'.symm hc'.symm)

omit [Fintype I] [Fintype J] in
theorem paddingVector_ne_zero (x : PaddingIndex D p) : paddingVector D p x ≠ 0 := by
  rcases x with x | x
  · exact entryVector_ne_zero D x.1
  · exact x.1.2

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem exponentSum_generatorLabel (e : MatrixEntry D) :
    1 ≤ exponentSum (generatorLabel D e) ∧
      exponentSum (generatorLabel D e) ≤ 2 * labelExponent D := by
  have hK : (1 : ℤ) ≤ labelExponent D := by
    have : 1 ≤ labelExponent D := Nat.le_add_right 1 _
    exact_mod_cast this
  rcases e with e | e | e
  · simp only [generatorLabel, entryLabel, exponentSum_pow]
    constructor <;> linarith
  · simp only [generatorLabel, entryLabel, exponentSum_mul, exponentSum_pow]
    have hle : (exponentSum (D.element e)).natAbs ≤ ∑ e, (exponentSum (D.element e)).natAbs :=
      Finset.single_le_sum (f := fun e => (exponentSum (D.element e)).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
    have h1 : |exponentSum (D.element e)| ≤ (labelExponent D : ℤ) - 1 := by
      rw [Int.abs_eq_natAbs, labelExponent]
      push_cast
      have : ((exponentSum (D.element e)).natAbs : ℤ) ≤
          ∑ e, ((exponentSum (D.element e)).natAbs : ℤ) := by
        exact_mod_cast hle
      linarith
    constructor <;> linarith [abs_le.mp h1]
  · simp only [generatorLabel, entryLabel, exponentSum_pow]
    constructor <;> linarith

theorem exponentSum_paddingLabel (x : PaddingIndex D p) (σ : Bool) :
    exponentSum (paddingLabel D p x σ) = (if σ then 1 else -1) *
      (2 * labelExponent D + 1 + (Fintype.equivFin (PaddingIndex D p) x : ℕ) : ℤ) := by
  rw [paddingLabel, exponentSum_zpow]

theorem paddingLabel_not (x : PaddingIndex D p) (σ : Bool) :
    paddingLabel D p x (!σ) = (paddingLabel D p x σ)⁻¹ := by
  rw [paddingLabel, paddingLabel, ← zpow_neg]
  congr 1
  cases σ <;> simp

variable {ι}

theorem cayleyGenerator_injective (hι : Function.Injective ι) :
    Function.Injective (cayleyGenerator ι D Λ p) := by
  have hB := exponentSum_generatorLabel D
  have hC := exponentSum_paddingLabel D p
  intro i j h
  rcases i with ⟨l, ε⟩ | ⟨e, v⟩ | ⟨e, v⟩ | ⟨x, σ, ε, v⟩ <;>
    rcases j with ⟨l', ε'⟩ | ⟨e', v'⟩ | ⟨e', v'⟩ | ⟨x', σ', ε', v'⟩
  · simp only [cayleyGenerator, Prod.mk.injEq, HeisenbergGroup.mk.injEq, and_true] at h
    rw [Subtype.ext h.1, h.2]
  · exact absurd (congrArg (fun s => s.2.x) h).symm (entryVector_ne_zero D e')
  · exact absurd (congrArg (fun s => s.2.x) h).symm (entryVector_ne_zero D e')
  · exact absurd (congrArg (fun s => s.2.x) h).symm (paddingVector_ne_zero D p x')
  · exact absurd (congrArg (fun s => s.2.x) h) (entryVector_ne_zero D e)
  · simp only [cayleyGenerator, entryGenerator, Prod.mk.injEq, HeisenbergGroup.mk.injEq] at h
    have he := entryVector_injective D h.2.2.1
    subst he
    rw [h.2.2.2]
  · have h2 := congrArg exponentSum (hι ((congrArg Prod.fst h).trans (map_inv ι _).symm))
    rw [exponentSum_inv] at h2
    linarith [hB e, hB e']
  · exfalso
    have h2 := congrArg exponentSum (hι (congrArg Prod.fst h))
    rw [hC] at h2
    have := hB e
    rcases σ' with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 <;> omega
  · exact absurd (congrArg (fun s => s.2.x) h) (entryVector_ne_zero D e)
  · have h2 := congrArg exponentSum (hι ((map_inv ι _).trans (congrArg Prod.fst h)))
    rw [exponentSum_inv] at h2
    linarith [hB e, hB e']
  · have h' := inv_injective h
    simp only [entryGenerator, Prod.mk.injEq, HeisenbergGroup.mk.injEq] at h'
    have he := entryVector_injective D h'.2.2.1
    subst he
    rw [h'.2.2.2]
  · exfalso
    have h2 := congrArg exponentSum (hι ((map_inv ι _).trans (congrArg Prod.fst h)))
    rw [hC, exponentSum_inv] at h2
    have := hB e
    rcases σ' with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 <;> omega
  · exact absurd (congrArg (fun s => s.2.x) h) (paddingVector_ne_zero D p x)
  · exfalso
    have h2 := congrArg exponentSum (hι (congrArg Prod.fst h))
    rw [hC] at h2
    have := hB e'
    rcases σ with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 <;> omega
  · exfalso
    have h2 := congrArg exponentSum (hι ((congrArg Prod.fst h).trans (map_inv ι _).symm))
    rw [hC, exponentSum_inv] at h2
    have := hB e'
    rcases σ with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 <;> omega
  · simp only [cayleyGenerator, Prod.mk.injEq, HeisenbergGroup.mk.injEq] at h
    have h2 := congrArg exponentSum (hι h.1)
    rw [hC, hC] at h2
    have hσ : σ = σ' := by
      rcases σ with _ | _ <;> rcases σ' with _ | _
      · rfl
      · exfalso
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        omega
      · exfalso
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        omega
      · rfl
    subst hσ
    have hs : (if σ then (1 : ℤ) else -1) ≠ 0 := by
      rcases σ with _ | _ <;> decide
    have h3 := mul_left_cancel₀ hs h2
    have hx : x = x' := (Fintype.equivFin _).injective (Fin.ext (by omega))
    subst hx
    rw [h.2.1, h.2.2.2]

def cayleyGeneratingSet (hι : Function.Injective ι) :
    Finset (G × HeisenbergGroup (Coordinate I J D.index)) :=
  Finset.univ.map ⟨cayleyGenerator ι D Λ p, cayleyGenerator_injective D Λ p hι⟩

theorem mem_cayleyGeneratingSet (hι : Function.Injective ι)
    (s : G × HeisenbergGroup (Coordinate I J D.index)) :
    s ∈ cayleyGeneratingSet D Λ p hι ↔ ∃ i, cayleyGenerator ι D Λ p i = s := by
  rw [cayleyGeneratingSet, Finset.mem_map]
  simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]

theorem inv_mem_cayleyGeneratingSet (hι : Function.Injective ι) (hΛ : ∀ x ∈ Λ, x⁻¹ ∈ Λ)
    (s : G × HeisenbergGroup (Coordinate I J D.index)) (hs : s ∈ cayleyGeneratingSet D Λ p hι) :
    s⁻¹ ∈ cayleyGeneratingSet D Λ p hι := by
  rw [mem_cayleyGeneratingSet] at hs ⊢
  obtain ⟨i, rfl⟩ := hs
  rcases i with ⟨l, ε⟩ | x | x | ⟨x, σ, ε, v⟩
  · refine ⟨Sum.inl (⟨l⁻¹, hΛ l l.2⟩, ε), Prod.ext rfl ?_⟩
    ext <;> simp [cayleyGenerator]
  · exact ⟨Sum.inr (Sum.inr (Sum.inl x)), rfl⟩
  · exact ⟨Sum.inr (Sum.inl x), (inv_inv _).symm⟩
  · refine ⟨Sum.inr (Sum.inr (Sum.inr (x, !σ, ε + v ⬝ᵥ paddingVector D p x, v))),
      Prod.ext ?_ rfl⟩
    simp [cayleyGenerator, paddingLabel_not]

theorem one_notMem_cayleyGeneratingSet (hι : Function.Injective ι) (hΛ : (1 : G) ∉ Λ) :
    (1 : G × HeisenbergGroup (Coordinate I J D.index)) ∉ cayleyGeneratingSet D Λ p hι := by
  rw [mem_cayleyGeneratingSet]
  rintro ⟨i, hi⟩
  rcases i with ⟨l, ε⟩ | ⟨e, v⟩ | ⟨e, v⟩ | ⟨x, σ, ε, v⟩
  · have h1 : (l : G) = 1 := congrArg Prod.fst hi
    exact hΛ (h1 ▸ l.2)
  · exact entryVector_ne_zero D e (congrArg (fun s => s.2.x) hi)
  · exact entryVector_ne_zero D e (congrArg (fun s => s.2.x) hi)
  · exact paddingVector_ne_zero D p x (congrArg (fun s => s.2.x) hi)

theorem closure_cayleyGeneratingSet (hι : Function.Injective ι)
    (hΛ : Subgroup.closure (Λ : Set G) = ⊤) (hp : 0 < p) :
    Subgroup.closure
      (cayleyGeneratingSet D Λ p hι : Set (G × HeisenbergGroup (Coordinate I J D.index))) = ⊤ := by
  set S := cayleyGeneratingSet D Λ p hι
  have hG : (MonoidHom.inl G (HeisenbergGroup (Coordinate I J D.index))).range ≤
      Subgroup.closure (S : Set _) := by
    rw [MonoidHom.range_eq_map, ← hΛ, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨l, hl, rfl⟩
    exact Subgroup.subset_closure ((mem_cayleyGeneratingSet D Λ p hι _).mpr
      ⟨Sum.inl (⟨l, hl⟩, 0), rfl⟩)
  have hP : (MonoidHom.inr G (HeisenbergGroup (Coordinate I J D.index))).range ≤
      Subgroup.closure (S : Set _) := by
    rw [MonoidHom.range_eq_map, ← HeisenbergGroup.closure_x_ne_zero, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨c, hc, rfl⟩
    let x : PaddingIndex D p := Sum.inr (⟨c.x, hc⟩, ⟨0, hp⟩)
    have hmem : (ι (paddingLabel D p x true), c) ∈ Subgroup.closure (S : Set _) :=
      Subgroup.subset_closure ((mem_cayleyGeneratingSet D Λ p hι _).mpr
        ⟨Sum.inr (Sum.inr (Sum.inr (x, true, c.phase, c.z))), rfl⟩)
    have hg := hG ⟨ι (paddingLabel D p x true), rfl⟩
    have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) hmem
    simpa using this
  refine eq_top_iff.mpr fun s _ => ?_
  have := Subgroup.mul_mem _ (hG ⟨s.1, rfl⟩) (hP ⟨s.2, rfl⟩)
  simpa using this

theorem card_le_card_cayleyGeneratingSet (hι : Function.Injective ι) (hp : 0 < p) :
    Fintype.card (Coordinate I J D.index → ZMod 2) ≤ (cayleyGeneratingSet D Λ p hι).card := by
  have hu : (Pi.single none 1 : Coordinate I J D.index → ZMod 2) ≠ 0 := by
    intro h
    have := congrFun h none
    simp at this
  rw [cayleyGeneratingSet, Finset.card_map, Finset.card_univ]
  refine Fintype.card_le_of_injective (fun v => (Sum.inr (Sum.inr (Sum.inr
    (Sum.inr (⟨_, hu⟩, ⟨0, hp⟩), true, 0, v))) : CayleyIndex D Λ p)) ?_
  intro v v' h
  simpa using h

end Generators

end

end B0080
