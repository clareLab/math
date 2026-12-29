module

public import B0188.ProP.FiniteGeneration
public import B0183.ProP.NoetherianApproximation
public import Mathlib.Logic.Equiv.List

@[expose] public section

open B0176 B0183

namespace B0188

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type v}
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X)

include hG in
theorem FreeProPBasis.eq_of_perm_quotient {H : Type*} [Group H]
    {U V : OpenNormalSubgroup G} {f g : G →* H}
    (hf : f.ker = U.toSubgroup) (hg : g.ker = V.toSubgroup)
    (he : ∀ i, f (b.generators i) = g (b.generators i)) : f = g := by
  let W := U ⊓ V
  let F := QuotientGroup.lift W.toSubgroup f
    (show W.toSubgroup ≤ f.ker by rw [hf]; exact inf_le_left)
  let L := QuotientGroup.lift W.toSubgroup g
    (show W.toSubgroup ≤ g.ker by rw [hg]; exact inf_le_right)
  have heq : Set.EqOn F L (Set.range fun i =>
      (QuotientGroup.mk (b.generators i) : GroupQuotient W)) := by
    rintro _ ⟨i, rfl⟩
    exact he i
  exact MonoidHom.ext fun x => MonoidHom.eqOn_closure heq
    (b.mem_closure hG W (QuotientGroup.mk x))

include hG b in
theorem FreeProPBasis.countable_openNormalSubgroups [Countable X] :
    Countable (OpenNormalSubgroup G) := by
  classical
  let V := fun n : ℕ => {U : OpenNormalSubgroup G // U.toSubgroup.index = n}
  have hv (n : ℕ) : Countable (V n) := by
    choose f hf using fun U : V n => exists_perm_quotient U.val n U.property
    let s (U : V n) := (b.converges U.val).toFinset
    let φ := fun U : V n => (s U).image fun i => (i, f U (b.generators i))
    apply Function.Injective.countable (f := φ)
    intro U W he
    have hc (A B : V n) (h : φ A = φ B) (i : X) (hi : f A (b.generators i) ≠ 1) :
        f A (b.generators i) = f B (b.generators i) := by
      have hm : i ∈ s A := by
        rw [show s A = (b.converges A.val).toFinset from rfl, Set.Finite.mem_toFinset]
        change b.generators i ∉ A.val.toSubgroup
        rw [← hf, MonoidHom.mem_ker]
        exact hi
      have hx : (i, f A (b.generators i)) ∈ φ B := h ▸ Finset.mem_image_of_mem _ hm
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx
      obtain ⟨rfl, hj⟩ := Prod.mk.inj hj
      exact hj.symm
    have hfg : f U = f W := by
      apply FreeProPBasis.eq_of_perm_quotient hG b (hf U) (hf W)
      intro i
      by_cases hu : f U (b.generators i) = 1
      · by_cases hw : f W (b.generators i) = 1
        · exact hu.trans hw.symm
        exact (hc W U he.symm i hw).symm
      exact hc U W he i hu
    apply Subtype.ext
    exact SetLike.ext fun x => show x ∈ U.val.toSubgroup ↔ x ∈ W.val.toSubgroup by
      rw [← hf U, ← hf W, hfg]
  let F : (Σ n, V n) → OpenNormalSubgroup G := fun z => z.2.val
  exact Function.Surjective.countable (f := F) fun U => ⟨⟨_, U, rfl⟩, rfl⟩

include hG b in
theorem FreeProPBasis.exists_chain_iff_countable :
    Nonempty (SeparatingChain G) ↔ Countable X := by
  constructor
  · exact fun h => b.countable_of_chain hG h.some
  intro hc
  have := FreeProPBasis.countable_openNormalSubgroups hG b
  have : Nonempty (OpenNormalSubgroup G) :=
    ⟨{ toOpenSubgroup := ⟨⊤, isOpen_univ⟩
       isNormal' := (inferInstance : (⊤ : Subgroup G).Normal) }⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (OpenNormalSubgroup G)
  apply hG.exists_separatingChain
  exact ⟨f, fun U => by obtain ⟨i, rfl⟩ := hf U; exact ⟨i, le_rfl⟩⟩

end B0188
