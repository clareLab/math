module

public import B0192.Criteria.Powers.Presentation
public import B0192.Criteria.Powers.FreeProduct

@[expose] public section

namespace B0192

open MonoidAlgebra

universe u

variable {I J P G Q k : Type u} [Group P] [Group G] [Group Q] [Field k]

def HasTriangularDerivatives (k : Type u) [Field k] (p : FreeGroup I →* G)
    (π : G →* Q) (w : J → FreeGroup I) : Prop :=
  ∀ S : Finset J, S.Nonempty → ∃ j ∈ S, ∃ d : FreeGroup I → MonoidAlgebra k G,
    (∀ a b, d (a * b) = d a + of k G (p a) * d b) ∧
    d (w j) ≠ 0 ∧ Set.InjOn π ↑(d (w j)).coeff.support ∧ ∀ i ∈ S, i ≠ j → d (w i) = 0

def extendedRelators (w : J → FreeGroup I) (v : FreeGroup I) : Option J → FreeGroup I
  | none => v
  | some j => w j

def relatorExponents (J : Type u) (n : ℕ) : Option J → ℕ
  | none => n
  | some _ => 1

theorem ker_add_power_relation {s : FreeGroup I →* P} {w : J → FreeGroup I}
    (hs : Function.Surjective s) (hw : s.ker = Subgroup.normalClosure (Set.range w))
    (p : P →* G) (v : FreeGroup I) (n : ℕ)
    (hp : p.ker = Subgroup.normalClosure {s v ^ n}) :
    (p.comp s).ker = Subgroup.normalClosure
      (Set.range fun j => extendedRelators w v j ^ relatorExponents J n j) := by
  let N := Subgroup.normalClosure
    (Set.range fun j => extendedRelators w v j ^ relatorExponents J n j)
  let f := QuotientGroup.mk' N
  have hh (j : J) : f (w j) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_normalClosure ⟨some j, pow_one _⟩
  obtain ⟨r, hr⟩ := lift_of_relations hs hw f hh
  have h : p.ker ≤ r.ker := by
    rw [hp]
    apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, ← map_pow, hr]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨none, rfl⟩)
  apply le_antisymm
  · intro x hx
    apply (QuotientGroup.eq_one_iff _).mp
    change f x = 1
    rw [← hr]
    exact h (show s x ∈ p.ker from hx)
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨_ | j, rfl⟩
  · change s (v ^ n) ∈ p.ker
    rw [map_pow, hp]
    exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  have he : w j ∈ s.ker := by
    rw [hw]
    exact Subgroup.subset_normalClosure (Set.mem_range_self _)
  change p (s (w j ^ 1)) = 1
  rw [pow_one, MonoidHom.mem_ker.mp he, map_one]

theorem isCoherent_of_power_relation [Finite J] {s : FreeGroup I →* P}
    {w : J → FreeGroup I} (hs : Function.Surjective s)
    (hw : s.ker = Subgroup.normalClosure (Set.range w))
    (p : P →* G) (hp : Function.Surjective p) (v : FreeGroup I) (n : ℕ) (hn : 0 < n)
    (hk : p.ker = Subgroup.normalClosure {s v ^ n})
    {F : Type} [Group F] [Finite F] (q : G →* F) (ho : orderOf (q (p (s v))) = n)
    (he : IsHughesFreeEmbeddable q.ker) (π : G →* Q) (hq : IsLocallyIndicable Q)
    (h : HasTriangularDerivatives k (p.comp s) π w)
    (D : P → MonoidAlgebra k G) (hd : ∀ a b, D (a * b) = D a + of k G (p a) * D b)
    (hv : D (s v) ≠ 0) (hi : Set.InjOn π ↑(D (s v)).coeff.support) (H : Subgroup G) :
    IsCoherent (MonoidAlgebra k H) := by
  classical
  have heq (j : J) : s (w j) = 1 := by
    rw [← MonoidHom.mem_ker, hw]
    exact Subgroup.subset_normalClosure (Set.mem_range_self _)
  refine powerPresentationCoherence I (Option J) G Q k (p.comp s) (extendedRelators w v)
    (relatorExponents J n) (hp.comp hs) ?_ (ker_add_power_relation hs hw p v n hk)
    F q ?_ he π hq ?_ H
  · rintro (_ | j)
    · exact hn
    exact Nat.one_pos
  · rintro (_ | j)
    · exact ho
    simp [extendedRelators, relatorExponents, heq]
  intro S hS
  by_cases hm : none ∈ S
  · refine ⟨none, hm, D ∘ s, ?_, hv, hi, ?_⟩
    · intro a b
      simp only [Function.comp_apply, map_mul s, hd, MonoidHom.comp_apply]
    have h1 : D 1 = 0 := by simpa only [one_mul, map_one, left_eq_add] using hd 1 1
    rintro (_ | j) _ hne
    · exact (hne rfl).elim
    exact (congrArg D (heq j)).trans h1
  let _ := Fintype.ofFinite J
  let T := Finset.univ.filter fun j => some j ∈ S
  have ht (j) : j ∈ T ↔ some j ∈ S := by simp [T]
  have hu : T.Nonempty := by
    obtain ⟨_ | j, hj⟩ := hS
    · exact (hm hj).elim
    exact ⟨j, (ht j).mpr hj⟩
  obtain ⟨j, hj, d, hD, hne, hin, hz⟩ := h T hu
  refine ⟨some j, (ht j).mp hj, d, hD, hne, hin, ?_⟩
  rintro (_ | a) ha hne'
  · exact (hm ha).elim
  exact hz a ((ht a).mpr ha) (fun h' => hne' (congrArg some h'))

end B0192
