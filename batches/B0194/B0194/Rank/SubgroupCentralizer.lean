module

public import B0194.Rank.IndicableExtension
public import B0194.Rank.RetractCentralizer

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra SemidirectProduct

universe u v w

theorem LocallyIndicable.exists_centralizer_extension {G : Type u} [Group G]
    (hl : LocallyIndicable G) :
    ∃ (M : Type u) (_ : Group M) (V : Subgroup M), LocallyIndicable M ∧ Nonempty (G ≃* V) ∧
      ∀ H : Subgroup V, ∃ c : M, (∀ t : V, Commute t.val c ↔ t ∈ H) ∧
        ∀ (E : Type v) (D : Type w) [DivisionRing E] [DivisionRing D]
          (φ : MonoidAlgebra E M →+* D), IsHughesFree E M D φ →
          ∀ x ∈ Subfield.closure (Set.range (φ.comp (mapDomainRingHom E V.subtype))),
          Commute x (φ (single c 1)) ↔ x ∈ Subfield.closure
            {y | ∃ t : V, t ∈ H ∧ ∃ e : E, y = φ (single t.val e)} := by
  let M := SemidirectExtension.Extension G
  let j : G →* M := inr
  let V := j.range
  let p : M →* V :=
    { toFun := fun x => j.rangeRestrict x.right
      map_one' := j.rangeRestrict.map_one
      map_mul' := fun x y => j.rangeRestrict.map_mul x.right y.right }
  have hp (t : V) : p t = t := by
    obtain ⟨x, rfl⟩ := j.rangeRestrict_surjective t
    rfl
  have hm := SemidirectExtension.locallyIndicable hl
  have hj : Function.Injective j.rangeRestrict := fun _ _ he =>
    inr_injective (congrArg Subtype.val he)
  refine ⟨M, inferInstance, V, hm, ⟨MulEquiv.ofBijective j.rangeRestrict
    ⟨hj, j.rangeRestrict_surjective⟩⟩, fun H => ?_⟩
  obtain ⟨c, hc, he⟩ := SemidirectExtension.exists_centralizer (H.comap j.rangeRestrict)
  have ht (t : V) : Commute t.val c ↔ t ∈ H := by
    obtain ⟨x, rfl⟩ := j.rangeRestrict_surjective t
    exact he x
  have hd : p c = 1 := by
    change j.rangeRestrict c.right = 1
    rw [hc, map_one]
  refine ⟨c, ht, ?_⟩
  intro E D _ _ φ hf x hx
  simpa only [ht] using hf.centralizer_retract hm p hp c hd x hx

end B0194
