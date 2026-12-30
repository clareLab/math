module

public import B0192.Topology.CompactApproximation
public import B0192.Sylvester.Ultraproduct

public section

namespace B0192

open Filter FundamentalInclusion

universe u

theorem exists_injective_of_eventually {P G I : Type u} [Group P] [Group G]
    (l : Ultrafilter I) (p : P →* G) (hp : Function.Surjective p)
    (D : I → Type u) [∀ i, DivisionRing (D i)] (f : ∀ i, P →* D i)
    (hk : ∀ x ∈ p.ker, ∀ᶠ i in l, f i x = 1)
    (he : ∀ x y, (∀ᶠ i in l, f i x = f i y) → p x = p y) :
    ∃ (E : Type u) (_ : DivisionRing E) (ρ : G →* E), Function.Injective ρ := by
  let _ := ultraproductDivisionRing l D
  let q := reducedMap (l : Filter I) D
  let a : P →* ReducedProduct l D :=
    { toFun := fun x => q (fun i => f i x)
      map_one' := by
        change q (fun i => f i 1) = 1
        rw [← map_one q, reducedMap_eq]
        exact Eventually.of_forall fun i => map_one (f i)
      map_mul' := by
        intro x y
        change q (fun i => f i (x * y)) = q (fun i => f i x) * q (fun i => f i y)
        rw [← map_mul q, reducedMap_eq]
        exact Eventually.of_forall fun i => map_mul (f i) x y }
  have ha (x y : P) : a x = a y ↔ p x = p y := by
    change q (fun i => f i x) = q (fun i => f i y) ↔ _
    rw [reducedMap_eq]
    refine ⟨he x y, fun h => ?_⟩
    have hm : x * y⁻¹ ∈ p.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    refine (hk _ hm).mono fun i hi => ?_
    have ht := congrArg (fun z => z * f i y) hi
    rw [← map_mul, inv_mul_cancel_right, one_mul] at ht
    exact ht
  choose s hs using hp
  let ρ : G →* ReducedProduct l D :=
    { toFun := fun x => a (s x)
      map_one' := by rw [← map_one a, ha, hs, map_one]
      map_mul' := fun x y => by rw [← map_mul a, ha, hs, map_mul, hs, hs] }
  refine ⟨_, inferInstance, ρ, fun x y h => ?_⟩
  exact (hs x).symm.trans (((ha _ _).mp h).trans (hs y))

theorem exists_injective_of_compact {X : Type u} [TopologicalSpace X] {o : X}
    (h : SeparatesCompactLoops X o) :
    ∃ (D : Type u) (_ : DivisionRing D) (ρ : FundamentalGroup X o →* D),
      Function.Injective ρ := by
  obtain ⟨P, I, t, p, l, C, ho, q, hp, hc, he, hk⟩ := exists_compact_approximation o
    (fun C _ => IsCompact C) (fun B hb ht => ⟨B, hb, le_rfl, ht, ht⟩)
  choose D d ρ hr using fun i => h (C i) (ho i) (hc i)
  let _ : ∀ i, DivisionRing (D i) := d
  refine exists_injective_of_eventually l p hp D (fun i => (ρ i).comp (q i)) ?_ ?_
  · intro x hx
    refine (hk x hx).mono fun i hi => ?_
    rw [MonoidHom.comp_apply, hi, map_one]
  intro x y hxy
  obtain ⟨i, hx, hy, hi⟩ := ((he x).and ((he y).and hxy)).exists
  exact hx.symm.trans ((hr i (q i x) (q i y) hi).trans hy)

end B0192
