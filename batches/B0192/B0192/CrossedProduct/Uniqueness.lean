module

public import B0192.CrossedProduct.Linnell
public import B0192.Hughes.Uniqueness

@[expose] public section

namespace B0192

universe u

noncomputable section

namespace CrossedProduct

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G) {L : Subgroup G}

theorem homogeneousValue_mul (u v : X.homogeneousUnits L) :
    X.homogeneousValue (u * v) = X.homogeneousValue u * X.homogeneousValue v :=
  rfl

theorem homogeneousValue_one : X.homogeneousValue (1 : X.homogeneousUnits L) = 1 :=
  rfl

theorem exists_scalar (u : (⊥ : Subgroup L).comap (X.degree L)) :
    ∃ a : K, X.homogeneousValue (u : X.homogeneousUnits L) = X.coeff a := by
  obtain ⟨c, -, hc⟩ := X.exists_unit_one
  have h1 : X.degreeFun (u : X.homogeneousUnits L) = 1 :=
    congrArg Subtype.val (Subgroup.mem_bot.1 u.2)
  refine ⟨(mem_homogeneousUnits.1 (u : X.homogeneousUnits L).2).choose * c, ?_⟩
  rw [X.homogeneousValue_eq, h1, hc, map_mul]

def scalarFun (u : (⊥ : Subgroup L).comap (X.degree L)) : K :=
  (X.exists_scalar u).choose

theorem homogeneousValue_eq_scalar (u : (⊥ : Subgroup L).comap (X.degree L)) :
    X.homogeneousValue (u : X.homogeneousUnits L) = X.coeff (X.scalarFun u) :=
  (X.exists_scalar u).choose_spec

theorem coeff_injective : Function.Injective X.coeff := by
  have := X.nontrivial
  exact X.coeff.injective

def scalarHom (L : Subgroup G) : (⊥ : Subgroup L).comap (X.degree L) →* Kˣ where
  toFun u := Units.mk0 (X.scalarFun u) fun h =>
    X.val_ne_zero ((u : X.homogeneousUnits L) : (X.sub L)ˣ) (by
      show X.homogeneousValue (u : X.homogeneousUnits L) = 0
      rw [X.homogeneousValue_eq_scalar, h, map_zero])
  map_one' := Units.ext (X.coeff_injective (by
    show X.coeff (X.scalarFun 1) = X.coeff 1
    rw [← X.homogeneousValue_eq_scalar, map_one]
    rfl))
  map_mul' u v := Units.ext (X.coeff_injective (by
    show X.coeff (X.scalarFun (u * v)) = X.coeff (X.scalarFun u * X.scalarFun v)
    rw [← X.homogeneousValue_eq_scalar, map_mul, ← X.homogeneousValue_eq_scalar,
      ← X.homogeneousValue_eq_scalar]
    rfl))

theorem unitHom_eq_scalar (i : DivRep (X.sub L)) (u : (⊥ : Subgroup L).comap (X.degree L)) :
    (X.unitHom i u : i.D) = (i.map.comp (X.restrictCoeff L)) (X.scalarHom L u) := by
  rw [X.coe_unitHom]
  refine congrArg i.map (Subtype.ext ?_)
  exact X.homogeneousValue_eq_scalar u

theorem unitClosure_top (i : DivRep (X.sub L)) (hi : i.IsEpic) :
    unitClosure (X.degree L) (X.unitHom i) ⊤ = ⊤ := by
  rw [← Subgroup.subgroupOf_self L, X.unitClosure_eq_coefficientField i le_rfl]
  refine eq_top_iff.2 (hi.symm.trans_le (Subfield.closure_mono ?_))
  rintro _ ⟨x, rfl⟩
  exact ⟨x, x.2, rfl⟩

theorem ringHom_ext_of_homogeneous {D : Type*} [Ring D] {f g : X.sub L →+* D}
    (h : ∀ u : X.homogeneousUnits L, f ((u : (X.sub L)ˣ) : X.sub L) =
      g ((u : (X.sub L)ˣ) : X.sub L)) : f = g := by
  classical
  refine RingHom.ext fun x => ?_
  obtain ⟨F, hF⟩ := X.sub_subset_termSet L x.2
  have hterm : ∀ (g : L) (a : K), X.coeff a * (X.unit g : X.R) ∈ X.sub L := fun g a =>
    mul_mem (X.coeff_mem_sub L a) (X.unit_mem_sub g.2)
  have hx : x = F.sum fun g a => (⟨X.coeff a * X.unit g, hterm g a⟩ : X.sub L) := by
    refine Subtype.ext ?_
    rw [← hF]
    exact (map_finsuppSum (X.sub L).subtype F
      (fun g a => (⟨X.coeff a * X.unit g, hterm g a⟩ : X.sub L))).symm
  rw [hx, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun c _ => ?_
  show f ⟨X.coeff (F c) * X.unit (c : G), hterm c (F c)⟩ =
    g ⟨X.coeff (F c) * X.unit (c : G), hterm c (F c)⟩
  by_cases ha : F c = 0
  · have h0 : (⟨X.coeff (F c) * X.unit (c : G), hterm c (F c)⟩ : X.sub L) = 0 :=
      Subtype.ext (by
        show X.coeff (F c) * (X.unit c : X.R) = 0
        rw [ha, map_zero, zero_mul])
    rw [h0, map_zero, map_zero]
  · exact h (X.termUnit L (F c) ha c.2)

theorem exists_ringHom_of_isHughesFree {i j : DivRep (X.sub L)} (hi : X.IsHughesFree L i)
    (hj : X.IsHughesFree L j) : ∃ θ : i.D →+* j.D, ∀ s, θ (i.map s) = j.map s := by
  obtain ⟨θ, hθ⟩ := exists_ringHom_of_isFinitelyPowerIndependent (X.degree L)
    (X.degree_negOne L) (X.unitHom i) (X.unitHom j) (X.unitHom_negOne i) (X.unitHom_negOne j)
    (X.degree_surjective L) hi.1 (X.isFinitelyPowerIndependent_of_isHughesFree hi)
    (X.isFinitelyPowerIndependent_of_isHughesFree hj) (X.scalarHom L)
    (i.map.comp (X.restrictCoeff L)) (j.map.comp (X.restrictCoeff L))
    (X.unitHom_eq_scalar i) (X.unitHom_eq_scalar j) (X.unitClosure_top i hi.2.2.1)
  refine ⟨θ, fun s => ?_⟩
  have h := X.ringHom_ext_of_homogeneous (f := θ.comp i.map) (g := j.map) hθ
  exact congrArg (fun F => F s) h

theorem ringHom_eq_of_isEpic {i : DivRep (X.sub L)} (hi : i.IsEpic) {D : Type*}
    [DivisionRing D] {f g : i.D →+* D} (h : ∀ s, f (i.map s) = g (i.map s)) : f = g := by
  refine RingHom.ext fun x => ?_
  have hx : x ∈ Subfield.closure (Set.range i.map) := by
    rw [hi]
    exact Subfield.mem_top x
  exact RingHom.eqOn_field_closure (s := Set.range i.map)
    (fun _ ⟨s, hs⟩ => hs ▸ h s) hx

theorem exists_unique_ringEquiv_of_isHughesFree {i j : DivRep (X.sub L)}
    (hi : X.IsHughesFree L i) (hj : X.IsHughesFree L j) :
    ∃! e : i.D ≃+* j.D, ∀ s, e (i.map s) = j.map s := by
  obtain ⟨θ, hθ⟩ := X.exists_ringHom_of_isHughesFree hi hj
  obtain ⟨θ', hθ'⟩ := X.exists_ringHom_of_isHughesFree hj hi
  have h1 : θ'.comp θ = RingHom.id i.D := X.ringHom_eq_of_isEpic hi.2.2.1 fun s => by
    rw [RingHom.comp_apply, hθ, hθ', RingHom.id_apply]
  have h2 : θ.comp θ' = RingHom.id j.D := X.ringHom_eq_of_isEpic hj.2.2.1 fun s => by
    rw [RingHom.comp_apply, hθ', hθ, RingHom.id_apply]
  refine ⟨RingEquiv.ofRingHom θ θ' h2 h1, hθ, fun e he => ?_⟩
  have h3 : e.toRingHom = θ := X.ringHom_eq_of_isEpic hi.2.2.1 fun s => by
    show e (i.map s) = θ (i.map s)
    rw [he, hθ]
  exact RingEquiv.ext fun x => congrArg (fun F : i.D →+* j.D => F x) h3

end CrossedProduct

end

end B0192
