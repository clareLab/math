module

public import B0145.FourFactors.Digits
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0145.FourFactors

open Statements B0017.Statements

def scale (a : Fin 4) (w : W) : W := (a * w.1, a * w.2.1, a * w.2.2.1, a * w.2.2.2)

def bitSmul (t : Fin 2) (c : V) : V := (t * c.1, t * c.2.1, t * c.2.2.1, t * c.2.2.2)

def e0 : V := (1, 0, 0, 0)
def e1 : V := (0, 1, 0, 0)
def e2 : V := (0, 0, 1, 0)
def e3 : V := (0, 0, 0, 1)

theorem bitSmul_decomp : ∀ u : V,
    u = bitSmul u.1 e0 + bitSmul u.2.1 e1 + bitSmul u.2.2.1 e2 + bitSmul u.2.2.2 e3 := by decide

theorem bitSmul_zero : ∀ c : V, bitSmul 0 c = 0 := by decide

theorem bitSmul_one : ∀ c : V, bitSmul 1 c = c := by decide

theorem map_bitSmul (A : V →+ V) (t : Fin 2) (c : V) : A (bitSmul t c) = bitSmul t (A c) := by
  fin_cases t
  · change A (bitSmul 0 c) = bitSmul 0 (A c)
    rw [bitSmul_zero, bitSmul_zero, map_zero]
  · change A (bitSmul 1 c) = bitSmul 1 (A c)
    rw [bitSmul_one, bitSmul_one]

theorem apply_eq (A : V →+ V) (u : V) :
    A u = bitSmul u.1 (A e0) + bitSmul u.2.1 (A e1) + bitSmul u.2.2.1 (A e2) +
      bitSmul u.2.2.2 (A e3) := by
  conv_lhs => rw [bitSmul_decomp u]
  rw [map_add, map_add, map_add, map_bitSmul, map_bitSmul, map_bitSmul, map_bitSmul]

theorem scale_zero (w : W) : scale 0 w = 0 := by
  simp only [scale, zero_mul]
  rfl

theorem scale_add (a b : Fin 4) (w : W) : scale (a + b) w = scale a w + scale b w := by
  simp only [scale, add_mul]
  rfl

theorem low_scale (a : Fin 4) (c : V) : low (scale a (lift c)) = bitSmul (lo a) c := by
  have one : ∀ (x : Fin 4) (b : Fin 2), lo (x * digit b) = lo x * b := by decide
  exact Prod.ext (one _ _) (Prod.ext (one _ _) (Prod.ext (one _ _) (one _ _)))

theorem scale_up (t : Fin 2) (c : V) : scale (dbl t) (lift c) = up (bitSmul t c) := by
  have one : ∀ (x b : Fin 2), dbl x * digit b = dbl (x * b) := by decide
  exact Prod.ext (one _ _) (Prod.ext (one _ _) (Prod.ext (one _ _) (one _ _)))

theorem up_zero : up 0 = 0 := rfl

theorem lift_zero : lift 0 = 0 := rfl

def liftMap (A : V →+ V) : W →+ W where
  toFun y := scale y.1 (lift (A e0)) + scale y.2.1 (lift (A e1)) + scale y.2.2.1 (lift (A e2)) +
    scale y.2.2.2 (lift (A e3))
  map_zero' := by
    change scale 0 _ + scale 0 _ + scale 0 _ + scale 0 _ = 0
    rw [scale_zero, scale_zero, scale_zero, scale_zero, add_zero, add_zero, add_zero]
  map_add' x y := by
    change scale (x.1 + y.1) _ + scale (x.2.1 + y.2.1) _ + scale (x.2.2.1 + y.2.2.1) _ +
      scale (x.2.2.2 + y.2.2.2) _ = _
    rw [scale_add, scale_add, scale_add, scale_add]
    abel

theorem low_liftMap (A : V →+ V) (y : W) : low (liftMap A y) = A (low y) := by
  change low (scale y.1 _ + scale y.2.1 _ + scale y.2.2.1 _ + scale y.2.2.2 _) = _
  rw [low_add, low_add, low_add, low_scale, low_scale, low_scale, low_scale, apply_eq A (low y)]
  rfl

theorem liftMap_up (A : V →+ V) (v : V) : liftMap A (up v) = up (A v) := by
  change scale (dbl v.1) _ + scale (dbl v.2.1) _ + scale (dbl v.2.2.1) _ +
    scale (dbl v.2.2.2) _ = _
  rw [scale_up, scale_up, scale_up, scale_up, ← up_add, ← up_add, ← up_add, apply_eq A v]

theorem liftMap_injective (A : V ≃+ V) : Function.Injective (liftMap A.toAddMonoidHom) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hl : low y = 0 := by
    apply A.injective
    rw [map_zero]
    have := low_liftMap A.toAddMonoidHom y
    rw [hy] at this
    exact this.symm
  have hy' : y = up (high y) := by
    conv_lhs => rw [← lift_low_add_up_high y]
    rw [hl, lift_zero, zero_add]
  rw [hy', liftMap_up] at hy
  have hh : A (high y) = 0 := up_injective (hy.trans up_zero.symm)
  rw [hy', show high y = 0 from A.injective (hh.trans (map_zero A).symm), up_zero]

noncomputable def liftEquiv (A : V ≃+ V) : W ≃+ W :=
  AddEquiv.ofBijective (liftMap A.toAddMonoidHom)
    ⟨liftMap_injective A, Finite.surjective_of_injective (liftMap_injective A)⟩

theorem low_liftEquiv (A : V ≃+ V) (y : W) : low (liftEquiv A y) = A (low y) :=
  low_liftMap A.toAddMonoidHom y

variable {E : Type} [AddCommGroup E]

noncomputable def autEquiv (E : Type) [AddCommGroup E] (A : V ≃+ V) : W × E ≃+ W × E :=
  AddEquiv.prodCongr (liftEquiv A) (AddEquiv.refl E)

theorem proj_autEquiv (A : V ≃+ V) (x : W × E) : proj (autEquiv E A x) = A (proj x) :=
  low_liftEquiv A x.1

noncomputable def transport (A : V ≃+ V) (H : AddSubgroup (W × E)) : AddSubgroup (W × E) :=
  H.map (autEquiv E A).toAddMonoidHom

theorem reduction_transport (A : V ≃+ V) (H : AddSubgroup (W × E)) :
    reduction (transport A H) = (reduction H).map A.toAddMonoidHom := by
  rw [reduction, reduction, transport, AddSubgroup.map_map, AddSubgroup.map_map]
  congr 1
  exact AddMonoidHom.ext fun x => proj_autEquiv A x

theorem mem_transport (A : V ≃+ V) (H : AddSubgroup (W × E)) (x : W × E) :
    autEquiv E A x ∈ transport A H ↔ x ∈ H :=
  AddSubgroup.mem_map_iff_mem (autEquiv E A).injective

theorem linearizable_of_transport {I : Type} (A : V ≃+ V) (H : I → AddSubgroup (W × E))
    (lin : GF2Linearizable4 fun i => transport A (H i)) : GF2Linearizable4 H := by
  obtain ⟨m, f, U, h⟩ := lin
  exact ⟨m, (autEquiv E A).toEquiv.trans f, U, fun i x => (h i _).trans (mem_transport A _ x)⟩

theorem card_map_equiv {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (e : G ≃+ G')
    (K : AddSubgroup G) : Nat.card ↥(K.map e.toAddMonoidHom) = Nat.card K :=
  Nat.card_congr (K.equivMapOfInjective e.toAddMonoidHom e.injective).toEquiv.symm

theorem logIndex_map {I G G' : Type} [AddCommGroup G] [AddCommGroup G'] (p : ℕ) (e : G ≃+ G')
    (H : I → AddSubgroup G) : logIndex p (fun i => (H i).map e.toAddMonoidHom) = logIndex p H := by
  funext s
  have card : Nat.card ↥(s.inf fun i => (H i).map e.toAddMonoidHom) = Nat.card ↥(s.inf H) := by
    refine (Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ?_)).symm
    simp only [Finset.inf_eq_iInf, AddSubgroup.mem_iInf]
    exact forall_congr' fun i => forall_congr' fun _ =>
      (AddSubgroup.mem_map_iff_mem e.injective).symm
  rw [logIndex, logIndex, card, Nat.card_congr e.toEquiv]

end B0145.FourFactors
