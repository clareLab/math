module

public import B0096.Cubical.Quotient
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Tactic.Group

@[expose] public section

namespace B0096

open CategoryTheory

theorem freeGroupoid_lift_map_of {V : Type*} [Quiver V] {D : Type*} [Groupoid D] (φ : V ⥤q D)
    {x y : V} (f : x ⟶ y) :
    (Quiver.FreeGroupoid.lift φ).map ((Quiver.FreeGroupoid.of V).map f) = φ.map f := by
  change 𝟙 _ ≫ φ.map f = φ.map f
  exact Category.id_comp _

theorem inv_eq_of_eq {C : Type*} [Groupoid C] {a b a' b' : C} (f : a ⟶ b) (f' : a' ⟶ b')
    (ha : a = a') (hb : b = b') (h : f = eqToHom ha ≫ f' ≫ eqToHom hb.symm) :
    inv f = eqToHom hb ≫ inv f' ≫ eqToHom ha.symm := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  rw [h]

theorem eqToHom_singleObj {G : Type*} [Group G] {a b : SingleObj G} (h : a = b) :
    (eqToHom h : a ⟶ b) = (1 : G) := by
  subst h
  rfl

namespace PrecubicalSet

noncomputable section

variable (X : PrecubicalSet)

def edgeClass (e : X.cube 1) : X.pointObj (X.face 0 false e) ⟶ X.pointObj (X.face 0 true e) :=
  (CategoryTheory.Quotient.functor X.SquareRel).map (X.edgeHom e)

def vertexOf (a : CategoryTheory.Quotient X.SquareRel) : X.cube 0 :=
  a.as.as

theorem pointObj_vertexOf (a : CategoryTheory.Quotient X.SquareRel) :
    X.pointObj (X.vertexOf a) = a :=
  rfl

theorem vertexOf_pointObj (v : X.cube 0) : X.vertexOf (X.pointObj v) = v :=
  rfl

def IsSimplyConnected : Prop :=
  ∀ (v : X.cube 0) (m : X.pointObj v ⟶ X.pointObj v), m = 𝟙 _

variable {X}

theorem edgeClass_congr {e e' : X.cube 1} (h : e = e') :
    X.edgeClass e = eqToHom (by rw [h]) ≫ X.edgeClass e' ≫ eqToHom (by rw [h]) := by
  subst h
  simp

theorem hom_induction {motive : ∀ {a b : CategoryTheory.Quotient X.SquareRel}, (a ⟶ b) → Prop}
    (edge : ∀ e : X.cube 1, motive (X.edgeClass e))
    (inv_edge : ∀ e : X.cube 1, motive (inv (X.edgeClass e)))
    (id : ∀ v : X.cube 0, motive (𝟙 (X.pointObj v)))
    (comp : ∀ {a b c : CategoryTheory.Quotient X.SquareRel} (f : a ⟶ b) (g : b ⟶ c),
      motive f → motive g → motive (f ≫ g))
    {a b : CategoryTheory.Quotient X.SquareRel} (f : a ⟶ b) : motive f := by
  refine CategoryTheory.Quotient.induction (r := X.SquareRel) (P := @motive) ?_ f
  intro x y f
  refine Quiver.FreeGroupoid.hom_rec
    (motive := fun {x y} f => motive ((CategoryTheory.Quotient.functor X.SquareRel).map f))
    ?_ ?_ ?_ ?_ f
  · intro x y f
    obtain ⟨e, rfl, rfl⟩ := f
    exact edge e
  · intro x y f
    obtain ⟨e, rfl, rfl⟩ := f
    rw [CategoryTheory.Functor.map_inv]
    exact inv_edge e
  · intro x
    rw [CategoryTheory.Functor.map_id]
    exact id x
  · intro x y z f g hf hg
    rw [CategoryTheory.Functor.map_comp]
    exact comp _ _ hf hg

theorem square_eq (y : X.cube 2) :
    X.edgeClass (X.face 1 false y) ≫
        eqToHom (congrArg X.pointObj (X.face_face_zero true false y)) ≫
        X.edgeClass (X.face 0 true y) =
      eqToHom (congrArg X.pointObj (X.face_face_zero false false y)) ≫
        X.edgeClass (X.face 0 false y) ≫
        eqToHom (congrArg X.pointObj (X.face_face_zero false true y).symm) ≫
        X.edgeClass (X.face 1 true y) ≫
        eqToHom (congrArg X.pointObj (X.face_face_zero true true y)) := by
  have h := CategoryTheory.Quotient.sound X.SquareRel (SquareRel.square y)
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map] at h
  exact h

section Lift

variable {D : Type*} [Groupoid D] (vertexMap : X.cube 0 → D)
  (edgeMap : ∀ e : X.cube 1, vertexMap (X.face 0 false e) ⟶ vertexMap (X.face 0 true e))

def edgePrefunctor : X.Vertex ⥤q D where
  obj := vertexMap
  map e := eqToHom (congrArg vertexMap e.2.1.symm) ≫ edgeMap e.1 ≫
    eqToHom (congrArg vertexMap e.2.2)

variable (hmap : ∀ y : X.cube 2,
  edgeMap (X.face 1 false y) ≫ eqToHom (congrArg vertexMap (X.face_face_zero true false y)) ≫
      edgeMap (X.face 0 true y) =
    eqToHom (congrArg vertexMap (X.face_face_zero false false y)) ≫ edgeMap (X.face 0 false y) ≫
      eqToHom (congrArg vertexMap (X.face_face_zero false true y).symm) ≫
      edgeMap (X.face 1 true y) ≫ eqToHom (congrArg vertexMap (X.face_face_zero true true y)))

theorem freeGroupoid_lift_edgeHom (e : X.cube 1) :
    (Quiver.FreeGroupoid.lift (edgePrefunctor vertexMap edgeMap)).map (X.edgeHom e) =
      edgeMap e := by
  refine (freeGroupoid_lift_map_of (edgePrefunctor vertexMap edgeMap) (x := X.face 0 false e)
    (y := X.face 0 true e) ⟨e, rfl, rfl⟩).trans ?_
  change eqToHom _ ≫ edgeMap e ≫ eqToHom _ = edgeMap e
  simp

def liftGroupoid : CategoryTheory.Quotient X.SquareRel ⥤ D :=
  CategoryTheory.Quotient.lift X.SquareRel
    (Quiver.FreeGroupoid.lift (edgePrefunctor vertexMap edgeMap)) (by
      rintro _ _ _ _ ⟨y⟩
      simp only [CategoryTheory.Functor.map_comp, eqToHom_map, freeGroupoid_lift_edgeHom]
      exact hmap y)

theorem liftGroupoid_obj (v : X.cube 0) :
    (liftGroupoid vertexMap edgeMap hmap).obj (X.pointObj v) = vertexMap v :=
  rfl

theorem liftGroupoid_map_edgeClass (e : X.cube 1) :
    (liftGroupoid vertexMap edgeMap hmap).map (X.edgeClass e) = edgeMap e := by
  exact freeGroupoid_lift_edgeHom vertexMap edgeMap e

end Lift

variable {Z : PrecubicalSet}

def Hom.groupoidMap (f : Hom Z X) :
    CategoryTheory.Quotient Z.SquareRel ⥤ CategoryTheory.Quotient X.SquareRel :=
  liftGroupoid (fun v => X.pointObj (f.app 0 v))
    (fun e => eqToHom (congrArg X.pointObj (f.map_face 0 false e)) ≫ X.edgeClass (f.app 1 e) ≫
      eqToHom (congrArg X.pointObj (f.map_face 0 true e).symm))
    (by
      intro y
      rw [edgeClass_congr (f.map_face 1 false y), edgeClass_congr (f.map_face 0 true y),
        edgeClass_congr (f.map_face 0 false y), edgeClass_congr (f.map_face 1 true y)]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      rw [reassoc_of% (X.square_eq (f.app (1 + 1) y))]
      simp only [eqToHom_trans, eqToHom_trans_assoc])

theorem Hom.groupoidMap_obj (f : Hom Z X) (v : Z.cube 0) :
    f.groupoidMap.obj (Z.pointObj v) = X.pointObj (f.app 0 v) :=
  rfl

theorem Hom.groupoidMap_edgeClass (f : Hom Z X) (e : Z.cube 1) :
    f.groupoidMap.map (Z.edgeClass e) =
      eqToHom (congrArg X.pointObj (f.map_face 0 false e)) ≫ X.edgeClass (f.app 1 e) ≫
        eqToHom (congrArg X.pointObj (f.map_face 0 true e).symm) :=
  liftGroupoid_map_edgeClass _ _ _ e

section Covering

variable {G : Type} [Group G] [∀ n, MulAction G (Z.cube n)] (hG : IsEquivariantFace Z G)
  (hfree : ∀ (g : G) (v : Z.cube 0), g • v = v → g = 1)

def coordinate (z : Z.cube 0) : G :=
  (MulAction.mem_orbit_iff.1 (MulAction.mem_orbit_symm.1 (MulAction.orbitRel_apply.1
    (Quotient.mk_out (s := MulAction.orbitRel G (Z.cube 0)) z)))).choose

theorem coordinate_smul_out (z : Z.cube 0) :
    coordinate (G := G) z • (Quotient.mk (MulAction.orbitRel G (Z.cube 0)) z).out = z :=
  (MulAction.mem_orbit_iff.1 (MulAction.mem_orbit_symm.1 (MulAction.orbitRel_apply.1
    (Quotient.mk_out (s := MulAction.orbitRel G (Z.cube 0)) z)))).choose_spec

theorem mk_smul (g : G) (z : Z.cube 0) :
    Quotient.mk (MulAction.orbitRel G (Z.cube 0)) (g • z) =
      Quotient.mk (MulAction.orbitRel G (Z.cube 0)) z :=
  Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g, rfl⟩))

include hfree

theorem coordinate_eq {z : Z.cube 0} {g : G}
    (h : g • (Quotient.mk (MulAction.orbitRel G (Z.cube 0)) z).out = z) : coordinate z = g := by
  have e : (g⁻¹ * coordinate z) • (Quotient.mk (MulAction.orbitRel G (Z.cube 0)) z).out =
      (Quotient.mk (MulAction.orbitRel G (Z.cube 0)) z).out := by
    rw [mul_smul, coordinate_smul_out, inv_smul_eq_iff, h]
  have := hfree _ _ e
  rw [inv_mul_eq_one] at this
  exact this.symm

theorem coordinate_smul (h : G) (z : Z.cube 0) : coordinate (h • z) = h * coordinate z := by
  apply coordinate_eq hfree
  rw [mk_smul, mul_smul, coordinate_smul_out]

theorem coordinate_out (v : MulAction.orbitRel.Quotient G (Z.cube 0)) :
    coordinate (G := G) v.out = 1 := by
  apply coordinate_eq hfree
  rw [one_smul]
  exact congrArg Quotient.out (Quotient.out_eq v)

omit hfree

def edgeElement (e : (quotient hG).cube 1) : G :=
  (coordinate (G := G) (Z.face 0 false e.out))⁻¹ * coordinate (Z.face 0 true e.out)

include hfree

theorem edgeElement_mk (e : Z.cube 1) :
    edgeElement hG (Quotient.mk _ e) =
      (coordinate (G := G) (Z.face 0 false e))⁻¹ * coordinate (Z.face 0 true e) := by
  obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1
    (Quotient.mk_out (s := MulAction.orbitRel G (Z.cube 1)) e))
  change (coordinate (G := G) (Z.face 0 false
      (Quotient.mk (MulAction.orbitRel G (Z.cube 1)) e).out))⁻¹ *
    coordinate (Z.face 0 true (Quotient.mk (MulAction.orbitRel G (Z.cube 1)) e).out) = _
  rw [← hh, hG, hG, coordinate_smul hfree, coordinate_smul hfree]
  group

def coveringFunctor : CategoryTheory.Quotient (quotient hG).SquareRel ⥤ SingleObj G :=
  liftGroupoid (fun _ => SingleObj.star G) (fun e => ((edgeElement hG e)⁻¹ : G)) (by
    intro y
    induction y using Quotient.inductionOn with
    | h y =>
    simp only [eqToHom_singleObj, SingleObj.comp_as_mul, mul_one, one_mul]
    change (edgeElement hG (Quotient.mk _ (Z.face 0 true y)))⁻¹ *
        (edgeElement hG (Quotient.mk _ (Z.face 1 false y)))⁻¹ =
      (edgeElement hG (Quotient.mk _ (Z.face 1 true y)))⁻¹ *
        (edgeElement hG (Quotient.mk _ (Z.face 0 false y)))⁻¹
    rw [edgeElement_mk hG hfree, edgeElement_mk hG hfree, edgeElement_mk hG hfree,
      edgeElement_mk hG hfree, Z.face_face_zero true false y, Z.face_face_zero false false y,
      ← Z.face_face_zero false true y, ← Z.face_face_zero true true y]
    group)

theorem coveringFunctor_edgeClass (e : (quotient hG).cube 1) :
    ((coveringFunctor hG hfree).map ((quotient hG).edgeClass e) : G) = (edgeElement hG e)⁻¹ :=
  liftGroupoid_map_edgeClass _ _ _ e

theorem coveringFunctor_map_groupoidMap_edgeClass (e : Z.cube 1) :
    ((coveringFunctor hG hfree).map ((quotientMap hG).groupoidMap.map (Z.edgeClass e)) : G) =
      (coordinate (Z.face 0 true e))⁻¹ * coordinate (Z.face 0 false e) := by
  erw [Hom.groupoidMap_edgeClass, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_singleObj, SingleObj.comp_as_mul,
    SingleObj.comp_as_mul, coveringFunctor_edgeClass, edgeElement_mk hG hfree]
  group

theorem coveringFunctor_map_groupoidMap {a b : CategoryTheory.Quotient Z.SquareRel} (m : a ⟶ b) :
    ((coveringFunctor hG hfree).map ((quotientMap hG).groupoidMap.map m) : G) =
      (coordinate (Z.vertexOf b))⁻¹ * coordinate (Z.vertexOf a) := by
  induction m using hom_induction with
  | edge e => exact coveringFunctor_map_groupoidMap_edgeClass hG hfree e
  | inv_edge e =>
    rw [CategoryTheory.Functor.map_inv, CategoryTheory.Functor.map_inv, SingleObj.inv_as_inv,
      coveringFunctor_map_groupoidMap_edgeClass hG hfree e]
    exact (fun a b => by group : ∀ a b : G, (a⁻¹ * b)⁻¹ = b⁻¹ * a) _ _
  | id v =>
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, SingleObj.id_as_one]
    exact (inv_mul_cancel _).symm
  | comp f g hf hg =>
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      SingleObj.comp_as_mul]
    erw [hf, hg]
    group

omit hfree in
theorem exists_lift_hom {a b : CategoryTheory.Quotient (quotient hG).SquareRel} (m : a ⟶ b)
    (z : Z.cube 0) (hz : Quotient.mk _ z = (quotient hG).vertexOf a) :
    ∃ (z' : Z.cube 0) (m' : Z.pointObj z ⟶ Z.pointObj z')
      (h1 : (quotientMap hG).groupoidMap.obj (Z.pointObj z) = a)
      (h2 : (quotientMap hG).groupoidMap.obj (Z.pointObj z') = b),
      (quotientMap hG).groupoidMap.map m' = eqToHom h1 ≫ m ≫ eqToHom h2.symm := by
  induction m using hom_induction generalizing z with
  | edge e =>
    have hs : Quotient.mk _ (Z.face 0 false e.out) =
        (Quotient.mk (MulAction.orbitRel G (Z.cube 0)) z) := by
      rw [hz]
      exact congrArg ((quotient hG).face 0 false) (Quotient.out_eq e)
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1
      (MulAction.orbitRel_apply.1 (Quotient.exact hs.symm))
    obtain ⟨x, rfl, rfl⟩ : ∃ x : Z.cube 1, (quotientMap hG).app 1 x = e ∧
        Z.face 0 false x = z := by
      refine ⟨g • e.out, ?_, by rw [hG, hg]⟩
      change Quotient.mk _ (g • e.out) = e
      conv_rhs => rw [← Quotient.out_eq e]
      exact Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g, rfl⟩))
    exact ⟨Z.face 0 true x, Z.edgeClass x, rfl, rfl, Hom.groupoidMap_edgeClass _ x⟩
  | inv_edge e =>
    have hs : Quotient.mk _ (Z.face 0 true e.out) =
        (Quotient.mk (MulAction.orbitRel G (Z.cube 0)) z) := by
      rw [hz]
      exact congrArg ((quotient hG).face 0 true) (Quotient.out_eq e)
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1
      (MulAction.orbitRel_apply.1 (Quotient.exact hs.symm))
    obtain ⟨x, rfl, rfl⟩ : ∃ x : Z.cube 1, (quotientMap hG).app 1 x = e ∧
        Z.face 0 true x = z := by
      refine ⟨g • e.out, ?_, by rw [hG, hg]⟩
      change Quotient.mk _ (g • e.out) = e
      conv_rhs => rw [← Quotient.out_eq e]
      exact Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g, rfl⟩))
    refine ⟨Z.face 0 false x, inv (Z.edgeClass x), rfl, rfl, ?_⟩
    exact (CategoryTheory.Functor.map_inv _ _).trans
      (inv_eq_of_eq _ _ _ _ (Hom.groupoidMap_edgeClass (quotientMap hG) x))
  | id v =>
    change Quotient.mk _ z = v at hz
    subst hz
    exact ⟨z, 𝟙 _, rfl, rfl, rfl⟩
  | comp f g hf hg =>
    obtain ⟨z', m', h1, h2, hm'⟩ := hf z hz
    obtain ⟨z'', m'', h1', h2', hm''⟩ := hg z' (congrArg (quotient hG).vertexOf h2)
    refine ⟨z'', m' ≫ m'', h1, h2', ?_⟩
    rw [CategoryTheory.Functor.map_comp, hm', hm'']
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

def coveringHom (v : (quotient hG).cube 0) : (quotient hG).FundamentalGroup v →* G where
  toFun m := ((coveringFunctor hG hfree).map m.asIso.hom : G)
  map_one' := (coveringFunctor hG hfree).map_id _
  map_mul' m₁ m₂ := by
    change ((coveringFunctor hG hfree).map (m₂.asIso.hom ≫ m₁.asIso.hom) : G) = _
    rw [CategoryTheory.Functor.map_comp, SingleObj.comp_as_mul]

omit hfree in
theorem isConnected_quotient (hconn : Z.IsConnected) : (quotient hG).IsConnected := by
  intro u v
  obtain ⟨m⟩ := hconn u.out v.out
  have hu : (quotientMap hG).groupoidMap.obj (Z.pointObj u.out) = (quotient hG).pointObj u :=
    congrArg (quotient hG).pointObj (Quotient.out_eq u)
  have hv : (quotientMap hG).groupoidMap.obj (Z.pointObj v.out) = (quotient hG).pointObj v :=
    congrArg (quotient hG).pointObj (Quotient.out_eq v)
  exact ⟨eqToHom hu.symm ≫ (quotientMap hG).groupoidMap.map m ≫ eqToHom hv⟩

theorem coveringHom_injective (hsc : Z.IsSimplyConnected) (v : (quotient hG).cube 0) :
    Function.Injective (coveringHom hG hfree v) := by
  rw [injective_iff_map_eq_one]
  intro m hm
  have hm1 : ((coveringFunctor hG hfree).map m.asIso.hom : G) = 1 := hm
  obtain ⟨z', m', h1, h2, hm'⟩ := exists_lift_hom hG m.asIso.hom v.out (Quotient.out_eq v)
  have hF := coveringFunctor_map_groupoidMap hG hfree m'
  rw [hm'] at hF
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_singleObj,
    SingleObj.comp_as_mul, mul_one, hm1] at hF
  have h0 : coordinate (G := G) v.out = 1 := coordinate_out hfree v
  have hc : coordinate (G := G) z' = 1 := by
    have h := hF.symm
    erw [h0, mul_one, inv_eq_one] at h
    exact h
  have hz' : Quotient.mk _ z' = v := congrArg (quotient hG).vertexOf h2
  have hzz : z' = v.out := by
    rw [← coordinate_smul_out (G := G) z', hc, one_smul, hz']
  subst hzz
  rw [hsc _ m', CategoryTheory.Functor.map_id] at hm'
  have hm2 : m.asIso.hom = 𝟙 _ := by
    have h := hm'.symm
    rw [← Category.assoc, comp_eqToHom_iff, eqToHom_comp_iff] at h
    simpa using h
  exact Aut.ext (Iso.ext hm2)

theorem coveringHom_surjective (hconn : Z.IsConnected) (v : (quotient hG).cube 0) :
    Function.Surjective (coveringHom hG hfree v) := by
  intro g
  obtain ⟨m⟩ := hconn v.out (g⁻¹ • v.out)
  have hu : (quotientMap hG).groupoidMap.obj (Z.pointObj v.out) = (quotient hG).pointObj v :=
    congrArg (quotient hG).pointObj (Quotient.out_eq v)
  have hv : (quotientMap hG).groupoidMap.obj (Z.pointObj (g⁻¹ • v.out)) =
      (quotient hG).pointObj v :=
    congrArg (quotient hG).pointObj ((mk_smul g⁻¹ v.out).trans (Quotient.out_eq v))
  let f := eqToHom hu.symm ≫ (quotientMap hG).groupoidMap.map m ≫ eqToHom hv
  refine ⟨Aut.of ⟨f, Groupoid.inv f, Groupoid.comp_inv f, Groupoid.inv_comp f⟩, ?_⟩
  have hF := coveringFunctor_map_groupoidMap hG hfree m
  change ((coveringFunctor hG hfree).map f : G) = g
  simp only [f, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_singleObj,
    SingleObj.comp_as_mul, mul_one, one_mul]
  erw [hF]
  erw [coordinate_smul hfree, coordinate_out hfree]
  group

theorem nonempty_mulEquiv_fundamentalGroup (hconn : Z.IsConnected) (hsc : Z.IsSimplyConnected)
    (v : (quotient hG).cube 0) : Nonempty (G ≃* (quotient hG).FundamentalGroup v) :=
  ⟨(MulEquiv.ofBijective (coveringHom hG hfree v)
    ⟨coveringHom_injective hG hfree hsc v, coveringHom_surjective hG hfree hconn v⟩).symm⟩

end Covering

end

end PrecubicalSet

end B0096
