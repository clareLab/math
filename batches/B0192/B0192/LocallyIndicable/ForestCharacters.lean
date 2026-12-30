module

public import B0192.LocallyIndicable.FreeCharacters
public import B0192.LocallyIndicable.VertexCharacter
public import Mathlib.Algebra.Category.Grp.Injective

public section

namespace B0192

open SimpleGraph

universe u

theorem exists_vertex_of_acyclic {V : Type*} {Γ : SimpleGraph V} (ha : Γ.IsAcyclic)
    (R : Finset V) (hr : R.Nonempty) :
    ∃ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, Γ.Adj x y → Γ.Adj x z → y = z := by
  classical
  let _ := hr.coe_sort
  let T := Γ.induce (R : Set V)
  have ht : T.IsAcyclic :=
    IsAcyclic.comap ⟨fun x => x.val, fun h => h⟩ (fun _ _ h => Subtype.ext h) ha
  have he := ht.ncard_edgeSet_add_one_le_card
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← T.edgeFinset_card] at he
  have hl : T.minDegree ≤ 1 := by
    by_contra! h
    have := T.sum_degrees_eq_twice_card_edges
    have hle : ∑ _v : (R : Set V), 2 ≤ ∑ v, T.degree v := by
      gcongr
      exact le_trans h (T.minDegree_le_degree _)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    omega
  obtain ⟨x, hx⟩ := T.exists_minimal_degree_vertex
  have hh : (T.neighborFinset x).card ≤ 1 := by
    rw [card_neighborFinset_eq_degree, ← hx]
    exact hl
  refine ⟨x.val, x.2, fun y hy z hz hy' hz' => ?_⟩
  have h₁ : (⟨y, hy⟩ : R) ∈ T.neighborFinset x := (T.mem_neighborFinset x _).mpr hy'
  have h₂ : (⟨z, hz⟩ : R) ∈ T.neighborFinset x := (T.mem_neighborFinset x _).mpr hz'
  exact congrArg Subtype.val (Finset.card_le_one.mp hh _ h₁ _ h₂)

variable {G : Type u} [Group G]

theorem exists_isAddOn_of_character {A : Subgroup G} (χ : A →* Multiplicative ℚ) :
    ∃ φ : G → ℚ, IsAddOn A φ ∧ ∀ x : A, φ x = (χ x).toAdd := by
  classical
  let φ (x : G) := if h : x ∈ A then (χ ⟨x, h⟩).toAdd else 0
  have he (x : A) : φ x = (χ x).toAdd := dite_eq_left x.2
  refine ⟨φ, fun x hx y hy => ?_, he⟩
  have h := he ((⟨x, hx⟩ : A) * ⟨y, hy⟩)
  rw [map_mul, toAdd_mul, ← he, ← he] at h
  exact h

theorem exists_extension_of_commutative {A B : Subgroup G} (h : B ≤ A)
    (hc : ∀ a b : A, a * b = b * a) {f : G → ℚ} (hf : IsAddOn B f) :
    ∃ g : G → ℚ, IsAddOn A g ∧ ∀ x ∈ B, g x = f x := by
  let i := Subgroup.inclusion h
  let hi := Subgroup.inclusion_injective h
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := hc }
  let _ : CommGroup B := { (inferInstance : Group B) with
    mul_comm := fun a b => hi (by rw [map_mul, map_mul, hc]) }
  let j := (MonoidHom.toAdditive i).toIntLinearMap
  let q : Additive B →+ ℚ :=
    { toFun := fun b => f b.toMul.val
      map_zero' := hf.map_one
      map_add' := fun a b => hf _ a.toMul.2 _ b.toMul.2 }
  let _ : Module.Injective ℤ ℚ := (Module.Baer.of_divisible ℚ).injective
  obtain ⟨p, hp⟩ := Module.Injective.extension_property ℤ ℚ (Additive B) (Additive A)
    j (fun _ _ e => hi e) q.toIntLinearMap
  let χ : A →* Multiplicative ℚ := MonoidHom.mk' (fun a => Multiplicative.ofAdd
    (p (Additive.ofMul a))) (fun a b => by rw [ofMul_mul, map_add, ofAdd_add])
  obtain ⟨g, hg, he⟩ := exists_isAddOn_of_character χ
  exact ⟨g, hg, fun x hx =>
    (he (i ⟨x, hx⟩)).trans (DFunLike.congr_fun hp (Additive.ofMul (⟨x, hx⟩ : B)))⟩

theorem exists_isAddOn_vanishing {A B : Subgroup G} (h : B ≤ A)
    (ha : IsResiduallyFree A) (hn : ¬ ∀ x y : A, x * y = y * x)
    (hc : ∀ x y : B, x * y = y * x) :
    ∃ g : G → ℚ, IsAddOn A g ∧ (∀ x ∈ B, g x = 0) ∧ ∃ x ∈ A, g x ≠ 0 := by
  let C := B.subgroupOf A
  have he (x y : C) : x * y = y * x := Subtype.ext (Subtype.ext
    (congrArg (fun z : B => z.val) (hc ⟨x.val.val, x.2⟩ ⟨y.val.val, y.2⟩)))
  obtain ⟨χ, hχ, a, hn'⟩ := ha.vanishing_character hn C he
  obtain ⟨g, hg, hh⟩ := exists_isAddOn_of_character χ
  refine ⟨g, hg, fun x hx => ?_, a, a.2, ?_⟩
  · let c : C := ⟨⟨x, h hx⟩, hx⟩
    exact (hh c.val).trans (congrArg Multiplicative.toAdd (hχ c))
  rw [hh]
  exact fun h0 => hn' (Multiplicative.toAdd.injective h0)

end B0192
