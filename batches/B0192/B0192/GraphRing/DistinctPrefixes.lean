module

public import B0192.Tree.TranslationAction
public import B0192.Tree.TranslatedRelations
public import B0192.GraphRing.LetterDeletion

public section

namespace B0192

open FreeGroup (mk)

universe u

variable {A B P G : Type u} [Group A] [Group B] [Group P] [Group G]
  {l : A →* P} {r : B →* P}

theorem distinct_prefixes_of_factor_injections
    (hi : ∀ (A B : Type u) [Group A] [Group B] (w : Monoid.Coprod A B),
      IsLocallyIndicable A → IsLocallyIndicable B → IsMixed w → ¬ IsProperPower w →
      HasFactorInjections w)
    (h : IsAmalgam l r 1 1) (p : P →* G) (hp : Function.Surjective p)
    (hg : IsLocallyIndicable G) (L : List (A × B))
    (hk : p.ker = Subgroup.normalClosure {alternatingProduct l r L})
    (hx : ∀ x ∈ L, p (l x.1) ≠ 1 ∧ p (r x.2) ≠ 1) :
    ((alternatingEdges (p.comp l) (p.comp r) 1 L).map Prod.fst).Nodup := by
  classical
  let E (g : G) := alternatingEdges (p.comp l) (p.comp r) g L
  let w (g : G) := mk (E g)
  let S := ((E 1).map Prod.fst).toFinset
  have hw : alternatingProduct (p.comp l) (p.comp r) L = 1 := by
    have he (M : List (A × B)) : alternatingProduct (p.comp l) (p.comp r) M =
        p (alternatingProduct l r M) := by
      induction M with
      | nil => exact (map_one _).symm
      | cons x M ih => simp only [alternatingProduct_cons, ih, map_mul, MonoidHom.comp_apply]
    rw [he, ← MonoidHom.mem_ker, hk]
    exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  have hc (g : G) : FreeGroup.IsCyclicallyReduced (E g) :=
    alternatingEdges_cyclicallyReduced _ _ g L hx hw
  have he (a : G) : E a = (E 1).map (fun p => (a * p.1, p.2)) := by
    simpa only [mul_one] using alternatingEdges_translate (p.comp l) (p.comp r) a 1 L
  have hm (x : G × Bool) (hx : x ∈ E 1) : x.1 ∈ S :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hr (a : G) : w a ∈ letterSubgroup (translatedLetters S a) := by
    apply mk_mem_letterSubgroup
    intro x h
    rw [he] at h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact ⟨y.1, hm _ hy, rfl⟩
  have hf (a : G) (x : G) (hx : x ∈ S) : FreeOn {w a} {a * x}ᶜ := by
    have ht : (w a).toWord = E a := by
      unfold w
      rw [FreeGroup.toWord_mk, (hc a).isReduced.reduce_eq]
    apply freeOn_of_factor_injections hi _ (by rw [ht]; exact hc a)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    refine ⟨y.2, ?_⟩
    rw [ht, he]
    exact List.mem_map.mpr ⟨y, hy, rfl⟩
  let q := QuotientGroup.mk' (Subgroup.normalClosure (Set.range w))
  have hq (a : G) : q (w a) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨a, rfl⟩)
  obtain ⟨f, ho, hl, hr'⟩ := exists_edge_labels p q h hp L hk hq
  by_cases hn : S.Nonempty
  · have hs (x : G × Bool) (hx : x ∈ E 1) : FreeOn {w 1} {x.1}ᶜ := by
      simpa only [one_mul] using hf 1 _ (hm x hx)
    refine nodup_of_prefix_values (E 1) (hc 1).isReduced hs q f ?_ ?_
    · intro U V x b he
      simpa only [ho, one_mul] using alternatingEdges_prefix (p.comp l) (p.comp r)
        q f hl hr' L 1 U V x b he
    intro M hM hz
    have hh : mk M ∈ letterSubgroup (translatedLetters S 1) := by
      apply mk_mem_letterSubgroup
      exact fun y hy => ⟨y.1, hm y (hM y hy), one_mul _⟩
    exact (normalClosure_translated_relations hg w S hn hr hf 1 _ hh).mp
      ((QuotientGroup.eq_one_iff _).mp hz)
  have ht : E 1 = [] := by
    by_contra ht
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ ht
    exact hn ⟨_, hm y hy⟩
  change ((E 1).map Prod.fst).Nodup
  rw [ht]
  exact List.nodup_nil

end B0192
