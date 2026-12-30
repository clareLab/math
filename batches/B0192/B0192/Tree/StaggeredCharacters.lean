module

public import B0192.Tree.EdgeRelator
public import B0192.Tree.StaggeredRelators

public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {G : Type u} [Group G] {T : TreeAction G}
  {R : ℕ → Set G} {D : ℕ → SimpleGraph T.V} {n : ℕ}

theorem IsStaggered.conjugates_subset (h : T.IsStaggered R D n) :
    Group.conjugatesOfSet (relatorsBefore R n) ⊆ relatorsBefore R n := by
  intro b hb
  obtain ⟨a, ⟨i, hi, ha⟩, he⟩ := Group.mem_conjugatesOfSet_iff.mp hb
  exact ⟨i, hi, h.closed i hi a ha b he⟩

theorem IsStaggered.detects_insert (h : T.IsStaggered R D (n + 1))
    (hf : DetectsCharacters (relatorsBefore R (n + 1))) {w : G} (hw : w ∈ R n) :
    DetectsCharacters (insert w (relatorsBefore R n)) := by
  intro χ hc
  apply hf
  rintro k ⟨i, hi, hk⟩
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with he | hl
  · subst i
    obtain ⟨a, ha⟩ := isConj_iff.mp (h.conjugate n (Nat.lt_succ_self n) w hw k hk)
    rw [← ha, map_mul, map_mul, map_inv, hc w (Set.mem_insert _ _), mul_one, mul_inv_cancel]
  exact hc k (Set.mem_insert_of_mem _ ⟨i, hl, hk⟩)

theorem trivial_of_detects_empty (hl : IsLocallyIndicable G) [IsMulFG G]
    (hd : DetectsCharacters (∅ : Set G)) : ∀ g : G, g = 1 := by
  by_cases h : (⊤ : Subgroup G) = ⊥
  · intro g
    exact Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top g)
  have hf : (⊤ : Subgroup G).FG :=
    IsMulFG.of_surjective Subgroup.topEquiv.symm.toMonoidHom Subgroup.topEquiv.symm.surjective
  obtain ⟨χ, hs⟩ := hl ⊤ h hf
  obtain ⟨x, hx⟩ := hs (Multiplicative.ofAdd 1)
  let e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
  have he := hd (χ.comp e.symm.toMonoidHom) (fun _ h => h.elim) (e x)
  change χ (e.symm (e x)) = 1 at he
  rw [e.symm_apply_apply] at he
  exact (one_ne_zero (ofAdd_eq_one.mp (hx.symm.trans he))).elim

end B0192.TreeAction
