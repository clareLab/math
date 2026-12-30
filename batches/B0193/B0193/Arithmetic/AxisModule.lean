module

public import B0193.Arithmetic.AxisRestriction
public import B0193.Arithmetic.OrdinaryBaseChange
public import B0193.Arithmetic.UnramifiedFiniteGeneration
import Mathlib.Algebra.Module.TransferInstance

public section

open scoped MvPowerSeries.WithPiTopology

namespace B0193

private theorem module_transport {p : ℕ} [Fact p.Prime] {K Ω : Type}
    [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (E : IntermediateField K Ω) (H : Subgroup (Ω ≃ₐ[K] Ω)) (h : H ≤ E.fixingSubgroup)
    (L : Subgroup (Ω ≃ₐ[E] Ω))
    (hl : L = H.comap (E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom)) :
    let f := E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom
    ∃ e : unramifiedModule E Ω p L ≃+ unramifiedModule K Ω p H,
      Continuous e ∧ Continuous e.symm ∧ ∀ (x : L) (y : H), f x.val = y.val →
        e (.ofMul (QuotientGroup.mk x)) = .ofMul (QuotientGroup.mk y) := by
  subst L
  intro f
  obtain ⟨e, ce, ci, he⟩ := ordinary_base_change p K Ω E H h
  refine ⟨e, ce, ci, fun x y hxy => ?_⟩
  have eq : (⟨f x.val, x.property⟩ : H) = y := Subtype.ext hxy
  rw [he, eq]

theorem axis_module : Statements.AxisModule := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq sq Y j
  let E := axisField q 0
  let f := E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom
  obtain ⟨he, hfin, _⟩ := axis_fixed_field p K Ω D q cq 0
  let : NumberField E := NumberField.of_module_finite K E
  let : IsAlgClosure E Ω :=
    ⟨IsAlgClosure.isAlgClosed K, ⟨fun x =>
      IsAlgebraic.tower_top E (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic K x)⟩⟩
  obtain ⟨π, ⟨cπ, sπ, eπ, hk, _⟩, _⟩ := axis_restriction p K Ω D q cq sq 0
  let r : (Ω ≃ₐ[E] Ω) →* Multiplicative (Fin 1 → PadicInt p) :=
    { toFun := fun g => .ofAdd fun _ => (π g).toAdd
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  have cr : Continuous r := continuous_ofAdd.comp
    (continuous_pi fun _ => continuous_toAdd.comp cπ)
  have sr : Function.Surjective r := by
    intro x
    obtain ⟨g, hg⟩ := sπ (.ofAdd (x.toAdd 0))
    refine ⟨g, Multiplicative.toAdd.injective (funext fun i => ?_)⟩
    change (π g).toAdd = x.toAdd i
    rw [hg, Subsingleton.elim i (0 : Fin 1)]
    rfl
  have hr : r.ker = q.ker.comap f := by
    rw [← hk]
    apply SetLike.ext
    intro g
    constructor
    · exact fun h => congrArg (fun x : Multiplicative (Fin 1 → PadicInt p) =>
        Multiplicative.ofAdd (x.toAdd 0)) (show r g = 1 from h)
    · intro h
      change Multiplicative.ofAdd (fun _ : Fin 1 => (π g).toAdd) = 1
      rw [show π g = 1 from h]
      rfl
  have hq : q.ker ≤ E.fixingSubgroup := by
    rw [he]
    intro x hx
    exact ⟨1, (map_one _).trans (MonoidHom.mem_ker.mp hx).symm⟩
  obtain ⟨e, ce, ci, ew⟩ := module_transport (p := p) E q.ker hq r.ker hr
  let Z := unramifiedModule E Ω p r.ker
  let w := fun x : r.ker => (Additive.ofMul (QuotientGroup.mk x) : Z)
  obtain ⟨_, _, μ, ⟨cμ, _, act, fg⟩, _⟩ := unramified_finite_generation p 1 E Ω r cr sr
  let R := Series p 1
  let : Module R Z := μ
  let : ContinuousSMul R Z := cμ
  let : Module R Y := e.symm.module R
  let : Module.Finite R Z := fg
  refine ⟨e.symm.module R, ⟨?_⟩, Module.Finite.equiv (e.symm.linearEquiv R).symm, ?_⟩
  · exact ce.comp (continuous_fst.smul (ci.comp continuous_snd))
  intro g hg x
  have hge : g ∈ E.fixingSubgroup := by
    rw [he]
    exact ⟨.ofAdd 1, by simp [axisHom, hg]⟩
  let t := E.fixingSubgroupEquiv ⟨g, hge⟩
  have ht : π t = .ofAdd 1 := by
    apply axis_injective p D 0
    rw [eπ, show f t = g from rfl, hg]
    simp [axisHom]
  have ht' : r t = .ofAdd (Pi.single 0 1) := by
    apply Multiplicative.toAdd.injective
    funext i
    change (π t).toAdd = (Pi.single 0 1 : Fin 1 → PadicInt p) i
    rw [ht, Subsingleton.elim i (0 : Fin 1), Pi.single_eq_same]
    rfl
  let z : r.ker := ⟨E.fixingSubgroupEquiv (Subgroup.inclusion hq x), by
    rw [hr]
    exact x.property⟩
  have hz : e (w z) = j x := ew z x rfl
  change e (((1 : R) + MvPowerSeries.X 0) • e.symm (j x)) = _
  rw [← hz, e.symm_apply_apply, act 0 t ht']
  exact ew (MulAut.conjNormal t z) (MulAut.conjNormal g x) rfl

end B0193
