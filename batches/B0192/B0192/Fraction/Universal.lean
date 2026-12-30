module

public import B0192.Fraction.SingularKernel

@[expose] public section

namespace B0192

universe u

open Matrix LinearRepresentation

section SingularKernel

variable {R : Type*} [Ring R] {D E : Type*} [DivisionRing D] [DivisionRing E]

def Corresponds (f : R →+* D) (g : R →+* E) (x : D) (y : E) : Prop :=
  ∃ ρ : LinearRepresentation R, ρ.IsAdmissible f ∧ ρ.value f = x ∧ ρ.value g = y

variable {f : R →+* D} {g : R →+* E}

theorem isUnit_map_iff_of_fin
    (H : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R), IsUnit (A.map f) ↔ IsUnit (A.map g))
    (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    IsUnit (A.map f) ↔ IsUnit (A.map g) := by
  let e := Fintype.equivFin ι
  have h := H _ (A.submatrix e.symm e.symm)
  rw [isUnit_iff_columnRank_eq, isUnit_iff_columnRank_eq, ← Matrix.submatrix_map,
    ← Matrix.submatrix_map, columnRank_submatrix, columnRank_submatrix, Fintype.card_fin] at h
  rwa [isUnit_iff_columnRank_eq, isUnit_iff_columnRank_eq]

theorem corresponds_map (r : R) : Corresponds f g (f r) (g r) :=
  ⟨ofElement r, isAdmissible_ofElement r, value_ofElement r, value_ofElement r⟩

variable (H : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R),
  IsUnit (A.map f) ↔ IsUnit (A.map g))

include H

theorem isAdmissible_of_isUnit_iff {ρ : LinearRepresentation R} (hρ : ρ.IsAdmissible f) :
    ρ.IsAdmissible g :=
  (H _ ρ.matrix).1 hρ

theorem value_eq_zero_iff_of_isUnit_iff {ρ : LinearRepresentation R} (hρ : ρ.IsAdmissible f) :
    ρ.value f = 0 ↔ ρ.value g = 0 := by
  have hg := isAdmissible_of_isUnit_iff H hρ
  have h : ρ.bordered.IsAdmissible f ↔ ρ.bordered.IsAdmissible g := H _ ρ.bordered.matrix
  rw [isAdmissible_bordered_iff hρ, isAdmissible_bordered_iff hg] at h
  exact not_iff_not.1 h

theorem Corresponds.add {x x' : D} {y y' : E} (h : Corresponds f g x y)
    (h' : Corresponds f g x' y') : Corresponds f g (x + x') (y + y') := by
  obtain ⟨ρ, hρ, rfl, rfl⟩ := h
  obtain ⟨σ, hσ, rfl, rfl⟩ := h'
  exact ⟨ρ.add σ, isAdmissible_add hρ hσ, value_add hρ hσ,
    value_add (isAdmissible_of_isUnit_iff H hρ) (isAdmissible_of_isUnit_iff H hσ)⟩

theorem Corresponds.neg {x : D} {y : E} (h : Corresponds f g x y) :
    Corresponds f g (-x) (-y) := by
  obtain ⟨ρ, hρ, rfl, rfl⟩ := h
  exact ⟨ρ.neg, isAdmissible_neg hρ, value_neg hρ,
    value_neg (isAdmissible_of_isUnit_iff H hρ)⟩

theorem Corresponds.mul {x x' : D} {y y' : E} (h : Corresponds f g x y)
    (h' : Corresponds f g x' y') : Corresponds f g (x * x') (y * y') := by
  obtain ⟨ρ, hρ, rfl, rfl⟩ := h
  obtain ⟨σ, hσ, rfl, rfl⟩ := h'
  exact ⟨ρ.mul σ, isAdmissible_mul hρ hσ, value_mul hρ hσ,
    value_mul (isAdmissible_of_isUnit_iff H hρ) (isAdmissible_of_isUnit_iff H hσ)⟩

theorem Corresponds.inv {x : D} {y : E} (h : Corresponds f g x y) :
    Corresponds f g x⁻¹ y⁻¹ := by
  obtain ⟨ρ, hρ, rfl, rfl⟩ := h
  by_cases hx : ρ.value f = 0
  · have hy := (value_eq_zero_iff_of_isUnit_iff H hρ).1 hx
    rw [hx, hy, inv_zero, inv_zero]
    simpa using corresponds_map (f := f) (g := g) 0
  · have hy : ρ.value g ≠ 0 := fun h => hx ((value_eq_zero_iff_of_isUnit_iff H hρ).2 h)
    exact ⟨ρ.bordered, (isAdmissible_bordered_iff hρ).2 hx, value_bordered hρ hx,
      value_bordered (isAdmissible_of_isUnit_iff H hρ) hy⟩

theorem Corresponds.unique {x : D} {y y' : E} (h : Corresponds f g x y)
    (h' : Corresponds f g x y') : y = y' := by
  obtain ⟨σ, hσ, hx, hy⟩ := h.add H (h'.neg H)
  rw [add_neg_cancel] at hx
  have := (value_eq_zero_iff_of_isUnit_iff H hσ).1 hx
  rw [hy] at this
  exact add_neg_eq_zero.1 this

theorem Corresponds.symm {x : D} {y : E} (h : Corresponds f g x y) : Corresponds g f y x := by
  obtain ⟨ρ, hρ, hx, hy⟩ := h
  exact ⟨ρ, isAdmissible_of_isUnit_iff H hρ, hy, hx⟩

omit H in
theorem exists_corresponds (H : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R),
    IsUnit (A.map f) ↔ IsUnit (A.map g)) (hf : Subfield.closure (Set.range f) = ⊤) (x : D) :
    ∃ y, Corresponds f g x y := by
  let S : Subfield D :=
    { carrier := {x | ∃ y, Corresponds f g x y}
      mul_mem' := fun ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨_, hy.mul H hy'⟩
      one_mem' := ⟨1, by simpa using corresponds_map (f := f) (g := g) 1⟩
      add_mem' := fun ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨_, hy.add H hy'⟩
      zero_mem' := ⟨0, by simpa using corresponds_map (f := f) (g := g) 0⟩
      neg_mem' := fun ⟨y, hy⟩ => ⟨_, hy.neg H⟩
      inv_mem' := fun _ ⟨y, hy⟩ => ⟨_, hy.inv H⟩ }
  have hle : Subfield.closure (Set.range f) ≤ S :=
    Subfield.closure_le.2 (by rintro _ ⟨r, rfl⟩; exact ⟨g r, corresponds_map r⟩)
  rw [hf] at hle
  exact hle (Subfield.mem_top x)

end SingularKernel

theorem exists_ringEquiv_of_isUnit_iff {R : Type*} [Ring R] {D E : Type*} [DivisionRing D]
    [DivisionRing E] (f : R →+* D) (g : R →+* E) (hf : Subfield.closure (Set.range f) = ⊤)
    (hg : Subfield.closure (Set.range g) = ⊤)
    (H : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R), IsUnit (A.map f) ↔ IsUnit (A.map g)) :
    ∃ e : D ≃+* E, ∀ r, e (f r) = g r := by
  have H₁ := isUnit_map_iff_of_fin H
  have H₂ : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R),
      IsUnit (A.map g) ↔ IsUnit (A.map f) := fun ι _ _ A => (H₁ ι A).symm
  choose φ hφ using exists_corresponds H₁ hf
  choose ψ hψ using exists_corresponds H₂ hg
  let e : D ≃+* E :=
    { toFun := φ
      invFun := ψ
      left_inv := fun x => (hψ (φ x)).unique H₂ ((hφ x).symm H₁)
      right_inv := fun y => (hφ (ψ y)).unique H₁ ((hψ y).symm H₂)
      map_mul' := fun x y => (hφ (x * y)).unique H₁ ((hφ x).mul H₁ (hφ y))
      map_add' := fun x y => (hφ (x + y)).unique H₁ ((hφ x).add H₁ (hφ y)) }
  exact ⟨e, fun r => (hφ (f r)).unique H₁ (corresponds_map r)⟩

theorem ringHom_ext_of_closure_eq_top {K L : Type*} [DivisionRing K] [DivisionRing L]
    {s : Set K} (hs : Subfield.closure s = ⊤) {e₁ e₂ : K →+* L} (h : Set.EqOn e₁ e₂ s) :
    e₁ = e₂ := by
  ext x
  have hx : x ∈ Subfield.closure s := by
    rw [hs]
    exact Subfield.mem_top x
  exact RingHom.eqOn_field_closure h hx

namespace DivRep

variable {R : Type u} [Ring R]

theorem isEpic_of_ringEquiv {i j : DivRep R} (hi : i.IsEpic) (e : i.D ≃+* j.D)
    (he : ∀ r, e (i.map r) = j.map r) : j.IsEpic := by
  have hle : Subfield.closure (Set.range i.map) ≤
      (Subfield.closure (Set.range j.map)).comap e.toRingHom := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, Subfield.mem_comap, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [he]
    exact Subfield.subset_closure ⟨r, rfl⟩
  unfold IsEpic at hi ⊢
  rw [hi] at hle
  refine eq_top_iff.2 fun y _ => ?_
  have := hle (Subfield.mem_top (e.symm y))
  simpa using this

theorem existsUnique_ringEquiv_of_isUnit_iff {i j : DivRep R} (hi : i.IsEpic) (hj : j.IsEpic)
    (H : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R),
      IsUnit (A.map i.map) ↔ IsUnit (A.map j.map)) :
    ∃! e : i.D ≃+* j.D, ∀ r, e (i.map r) = j.map r := by
  obtain ⟨e, he⟩ := exists_ringEquiv_of_isUnit_iff i.map j.map hi hj H
  refine ⟨e, he, fun e' he' => ?_⟩
  have h : e'.toRingHom = e.toRingHom := by
    refine ringHom_ext_of_closure_eq_top hi ?_
    rintro _ ⟨r, rfl⟩
    show e' (i.map r) = e (i.map r)
    rw [he, he']
  exact RingEquiv.ext fun x => RingHom.congr_fun h x

theorem existsUnique_ringEquiv_of_rightRank_eq {i j : DivRep R} (hi : i.IsEpic) (hj : j.IsEpic)
    (H : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R),
      rightRank (A.map i.map) = rightRank (A.map j.map)) :
    ∃! e : i.D ≃+* j.D, ∀ r, e (i.map r) = j.map r := by
  refine existsUnique_ringEquiv_of_isUnit_iff hi hj fun n A => ?_
  rw [isUnit_iff_columnRank_eq, isUnit_iff_columnRank_eq, ← rightRank_eq_columnRank,
    ← rightRank_eq_columnRank, H]

theorem IsUniversal.existsUnique_ringEquiv {i j : DivRep R} (hi : i.IsUniversal)
    (hj : j.IsUniversal) : ∃! e : i.D ≃+* j.D, ∀ r, e (i.map r) = j.map r :=
  existsUnique_ringEquiv_of_rightRank_eq hi.2.1 hj.2.1 fun n A =>
    le_antisymm (hj.2.2 i n n A) (hi.2.2 j n n A)

theorem IsUniversal.of_ringEquiv {i j : DivRep R} (hi : i.IsUniversal) (e : i.D ≃+* j.D)
    (he : ∀ r, e (i.map r) = j.map r) : j.IsUniversal := by
  have hmap : j.map = e.toRingHom.comp i.map := RingHom.ext fun r => (he r).symm
  refine ⟨?_, isEpic_of_ringEquiv hi.2.1 e he, fun k m n A => ?_⟩
  · rw [hmap, RingHom.coe_comp]
    exact e.injective.comp hi.1
  · calc rightRank (A.map k.map) ≤ rightRank (A.map i.map) := hi.2.2 k m n A
      _ = rightRank (A.map j.map) := by
        rw [hmap, RingHom.coe_comp, ← Matrix.map_map, rightRank_eq_columnRank,
          rightRank_eq_columnRank, columnRank_map]

end DivRep

namespace CrossedProduct

variable {K G : Type u} [DivisionRing K] [Group G]

theorem isHughesFree_of_ringEquiv (X : CrossedProduct K G) {L : Subgroup G}
    {i j : DivRep (X.sub L)} (hi : X.IsHughesFree L i) (e : i.D ≃+* j.D)
    (he : ∀ s, e (i.map s) = j.map s) : X.IsHughesFree L j := by
  obtain ⟨hL, hinj, hepi, hfree⟩ := hi
  have hmap : j.map = e.toRingHom.comp i.map := RingHom.ext fun r => (he r).symm
  have he' : ∀ s, e.symm (j.map s) = i.map s := fun s => by
    rw [← he, RingEquiv.symm_apply_apply]
  refine ⟨hL, ?_, DivRep.isEpic_of_ringEquiv hepi e he, ?_⟩
  · rw [hmap, RingHom.coe_comp]
    exact e.injective.comp hinj
  intro H hH hne hfg χ hχ t ht
  have key := hfree H hH hne hfg χ hχ t ht
  have hcoef : ∀ c ∈ X.coefficientField j (χ.ker.map H.subtype),
      e.symm c ∈ X.coefficientField i (χ.ker.map H.subtype) := by
    have hle : X.coefficientField j (χ.ker.map H.subtype) ≤
        (X.coefficientField i (χ.ker.map H.subtype)).comap e.symm.toRingHom := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [SetLike.mem_coe, Subfield.mem_comap, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [he']
      exact Subfield.subset_closure ⟨s, hs, rfl⟩
    exact fun c hc => hle hc
  rw [linearIndependent_iff'] at key ⊢
  intro s c hc n hn
  let c' : ℤ → X.coefficientField i (χ.ker.map H.subtype) := fun m =>
    ⟨e.symm (c m), hcoef _ (c m).2⟩
  have hsum : ∑ m ∈ s, c' m • i.map (X.subUnit L ⟨t, hH t.2⟩) ^ m = 0 := by
    apply e.injective
    rw [map_sum, map_zero, ← hc]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Subfield.smul_def, smul_eq_mul, map_mul, map_zpow₀, he, c',
      RingEquiv.apply_symm_apply]
  have := key s c' hsum n hn
  have h0 : e.symm (c n) = 0 := congrArg Subtype.val this
  exact Subtype.ext (by simpa using h0)

theorem isHughesFree_comp_of_isUniversal (X : CrossedProduct K G) {L : Subgroup G}
    {S : Type u} [Ring S] (φ : X.sub L →+* S) {U₀ U : DivRep S} (hU₀ : U₀.IsUniversal)
    (hU : U.IsUniversal) (h : X.IsHughesFree L (U₀.comp φ)) : X.IsHughesFree L (U.comp φ) := by
  obtain ⟨e, he, -⟩ := hU₀.existsUnique_ringEquiv hU
  exact X.isHughesFree_of_ringEquiv h e fun s => he (φ s)

end CrossedProduct

open CrossedProduct MulAction in
theorem graphCombination_of_exists
    (h : ∀ (G K : Type u) [Group G] [DivisionRing K] (T : TreeAction G) (X : CrossedProduct K G)
      (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))),
      IsLocallyIndicable G → (∀ v, X.IsHughesFree _ (i v)) →
        ∃ U : DivRep (X.treeRing T i), U.IsUniversal ∧ X.IsHughesFree ⊤ (X.treeRep T i U)) :
    GraphCombination.{u} := by
  intro G K _ _ T X i hG hi
  obtain ⟨U₀, hU₀, hfree⟩ := h G K T X i hG hi
  exact ⟨⟨U₀, hU₀⟩, fun U hU => X.isHughesFree_comp_of_isUniversal _ hU₀ hU hfree⟩

end B0192
