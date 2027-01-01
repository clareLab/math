module

public import B0206.Dual.Ancestors

@[expose] public section

namespace B0206.Dual

open B0206

variable (S : ForestShape)

def blockTop (U : Finset S.Node) (v : S.Node) : S.Node :=
  if v ∈ U then v else
    match _hp : S.parent v with
    | none => v
    | some w => blockTop U w
termination_by S.rank v
decreasing_by exact S.rank_lt v w _hp

variable {S}

theorem blockTop_of_mem {U : Finset S.Node} {v : S.Node} (h : v ∈ U) : blockTop S U v = v := by
  rw [blockTop, ite_eq_left h]

theorem blockTop_of_parent_eq_none {U : Finset S.Node} {v : S.Node} (h : v ∉ U)
    (hp : S.parent v = none) : blockTop S U v = v := by
  rw [blockTop, ite_eq_right h]
  split <;> simp_all

theorem blockTop_of_parent_eq_some {U : Finset S.Node} {v w : S.Node} (h : v ∉ U)
    (hp : S.parent v = some w) : blockTop S U v = blockTop S U w := by
  rw [blockTop, ite_eq_right h]
  split <;> simp_all

theorem isAncestor_blockTop (U : Finset S.Node) (v : S.Node) : S.IsAncestor (blockTop S U v) v := by
  by_cases h : v ∈ U
  · rw [blockTop_of_mem h]
    exact isAncestor_refl S v
  · cases hp : S.parent v with
    | none =>
      rw [blockTop_of_parent_eq_none h hp]
      exact isAncestor_refl S v
    | some w =>
      rw [blockTop_of_parent_eq_some h hp]
      exact isAncestor_trans S (isAncestor_blockTop U w) (isAncestor_of_parent S hp)
termination_by S.rank v
decreasing_by exact S.rank_lt v w hp

theorem blockTop_mem_or_parent_eq_none (U : Finset S.Node) (v : S.Node) :
    blockTop S U v ∈ U ∨ S.parent (blockTop S U v) = none := by
  by_cases h : v ∈ U
  · rw [blockTop_of_mem h]
    exact Or.inl h
  · cases hp : S.parent v with
    | none =>
      rw [blockTop_of_parent_eq_none h hp]
      exact Or.inr hp
    | some w =>
      rw [blockTop_of_parent_eq_some h hp]
      exact blockTop_mem_or_parent_eq_none U w
termination_by S.rank v
decreasing_by exact S.rank_lt v w hp

theorem blockTop_blockTop (U : Finset S.Node) (v : S.Node) :
    blockTop S U (blockTop S U v) = blockTop S U v := by
  by_cases h : blockTop S U v ∈ U
  · exact blockTop_of_mem h
  · exact blockTop_of_parent_eq_none h ((blockTop_mem_or_parent_eq_none U v).resolve_left h)

theorem not_mem_of_between {U : Finset S.Node} {x v : S.Node} (hx : S.IsAncestor x v)
    (htx : S.IsAncestor (blockTop S U v) x) (hne : x ≠ blockTop S U v) : x ∉ U := by
  by_cases h : v ∈ U
  · rw [blockTop_of_mem h] at htx hne
    exact absurd (isAncestor_antisymm S hx htx) hne
  · cases hp : S.parent v with
    | none =>
      rw [blockTop_of_parent_eq_none h hp] at htx hne
      exact absurd (isAncestor_antisymm S hx htx) hne
    | some w =>
      rw [blockTop_of_parent_eq_some h hp] at htx hne
      by_cases hxv : x = v
      · subst hxv
        exact h
      · exact not_mem_of_between (isAncestor_of_isAncestor_parent S hp hx hxv) htx hne
termination_by S.rank v
decreasing_by exact S.rank_lt v w hp

theorem isAncestor_blockTop_of_mem {U : Finset S.Node} {c v : S.Node} (hc : c ∈ U)
    (hcv : S.IsAncestor c v) : S.IsAncestor c (blockTop S U v) := by
  rcases isAncestor_total S hcv (isAncestor_blockTop U v) with h | h
  · exact h
  · by_cases hct : c = blockTop S U v
    · rw [hct]
      exact isAncestor_refl S _
    · exact absurd hc (not_mem_of_between hcv h hct)

theorem blockTop_eq_of {U : Finset S.Node} {b : S.Node} (hb : b ∈ U ∨ S.parent b = none)
    (x : S.Node) (hbx : S.IsAncestor b x)
    (hfree : ∀ y, S.IsAncestor b y → S.IsAncestor y x → y ≠ b → y ∉ U) :
    blockTop S U x = b := by
  by_cases hxb : x = b
  · subst hxb
    by_cases h : x ∈ U
    · exact blockTop_of_mem h
    · exact blockTop_of_parent_eq_none h (hb.resolve_left h)
  · have hx : x ∉ U := hfree x hbx (isAncestor_refl S x) hxb
    obtain ⟨p, hp, hbp⟩ := exists_parent_of_isAncestor S hbx (Ne.symm hxb)
    rw [blockTop_of_parent_eq_some hx hp]
    exact blockTop_eq_of hb p hbp fun y h1 h2 h3 =>
      hfree y h1 (isAncestor_trans S h2 (isAncestor_of_parent S hp)) h3
termination_by S.rank x
decreasing_by exact S.rank_lt x p hp

theorem blockTop_eq_of_between {U : Finset S.Node} {x v : S.Node}
    (htx : S.IsAncestor (blockTop S U v) x) (hx : S.IsAncestor x v) :
    blockTop S U x = blockTop S U v :=
  blockTop_eq_of (blockTop_mem_or_parent_eq_none U v) x htx fun _ h1 h2 h3 =>
    not_mem_of_between (isAncestor_trans S h2 hx) h1 h3

theorem blockTop_of_subset {U U' : Finset S.Node} (hU : U' ⊆ U) (v : S.Node) :
    blockTop S U' v = blockTop S U' (blockTop S U v) := by
  set t := blockTop S U v
  have htv : S.IsAncestor t v := isAncestor_blockTop U v
  refine blockTop_eq_of (blockTop_mem_or_parent_eq_none U' t) v
    (isAncestor_trans S (isAncestor_blockTop U' t) htv) fun y h1 h2 h3 => ?_
  rcases isAncestor_total S h2 htv with hyt | hty
  · exact not_mem_of_between hyt h1 h3
  · by_cases hyt : y = t
    · subst hyt
      exact not_mem_of_between (isAncestor_refl S _) h1 h3
    · exact fun hy => not_mem_of_between h2 hty hyt (hU hy)

theorem not_mem_of_mem_segment_child {U : Finset S.Node} {v w c x : S.Node}
    (hv : blockTop S U v = w) (hc : S.parent c = some w)
    (hx : x ∈ S.segment c v) : x ∉ U := by
  rw [mem_segment] at hx
  have hwc : S.IsAncestor w c := isAncestor_of_parent S hc
  have hwx : S.IsAncestor w x := isAncestor_trans S hwc hx.1
  have hxw : x ≠ w := by
    rintro rfl
    have := isAncestor_antisymm S hx.1 hwc
    subst this
    have := S.rank_lt _ _ hc
    omega
  subst hv
  exact not_mem_of_between hx.2 hwx hxw

theorem not_mem_of_mem_segment_top {U : Finset S.Node} {v x : S.Node}
    (hv : blockTop S U v ∉ U) (hx : x ∈ S.segment (blockTop S U v) v) : x ∉ U := by
  rw [mem_segment] at hx
  by_cases hxt : x = blockTop S U v
  · rw [hxt]
    exact hv
  · exact not_mem_of_between hx.2 hx.1 hxt

noncomputable def children (U : Finset S.Node) (w : S.Node) : Finset S.Node := by
  classical exact Finset.univ.filter fun c =>
    blockTop S U c ≠ w ∧ ∃ p, S.parent c = some p ∧ blockTop S U p = w

theorem mem_children {U : Finset S.Node} {w c : S.Node} :
    c ∈ children U w ↔ blockTop S U c ≠ w ∧ ∃ p, S.parent c = some p ∧ blockTop S U p = w := by
  simp [children]

theorem mem_of_mem_children {U : Finset S.Node} {w c : S.Node} (h : c ∈ children U w) : c ∈ U := by
  rw [mem_children] at h
  obtain ⟨hcw, p, hp, hpw⟩ := h
  by_contra hc
  exact hcw (by rw [blockTop_of_parent_eq_some hc hp, hpw])

theorem eq_of_mem_children {U : Finset S.Node} {w w' c : S.Node} (h : c ∈ children U w)
    (h' : c ∈ children U w') : w = w' := by
  rw [mem_children] at h h'
  obtain ⟨-, p, hp, rfl⟩ := h
  obtain ⟨-, p', hp', rfl⟩ := h'
  rw [hp, Option.some.injEq] at hp'
  rw [hp']

theorem isAncestor_of_mem_children {U : Finset S.Node} {w c : S.Node} (h : c ∈ children U w) :
    S.IsAncestor w c := by
  rw [mem_children] at h
  obtain ⟨-, p, hp, rfl⟩ := h
  exact isAncestor_trans S (isAncestor_blockTop U p) (isAncestor_of_parent S hp)

theorem not_isAncestor_of_mem_children {U : Finset S.Node} {w c : S.Node}
    (h : c ∈ children U w) : ¬ S.IsAncestor c w := by
  intro hcw
  rw [mem_children] at h
  obtain ⟨-, p, hp, rfl⟩ := h
  have hpc : S.IsAncestor p c := isAncestor_of_parent S hp
  have hcp : S.IsAncestor c p := isAncestor_trans S hcw (isAncestor_blockTop U p)
  have := isAncestor_antisymm S hcp hpc
  subst this
  have := S.rank_lt _ _ hp
  omega

theorem not_isAncestor_of_mem_children_of_blockTop {U : Finset S.Node} {w c v : S.Node}
    (h : c ∈ children U w) (hv : blockTop S U v = w) : ¬ S.IsAncestor c v := by
  intro hcv
  have := isAncestor_blockTop_of_mem (mem_of_mem_children h) hcv
  rw [hv] at this
  exact not_isAncestor_of_mem_children h this

theorem exists_mem_children_isAncestor {U : Finset S.Node} {w : S.Node}
    (hw : blockTop S U w = w) (v : S.Node) (hwv : S.IsAncestor w v) (hv : blockTop S U v ≠ w) :
    ∃ c ∈ children U w, S.IsAncestor c v := by
  have hvw : v ≠ w := by
    rintro rfl
    exact hv hw
  obtain ⟨p, hp, hwp⟩ := exists_parent_of_isAncestor S hwv (Ne.symm hvw)
  by_cases hpw : blockTop S U p = w
  · exact ⟨v, mem_children.2 ⟨hv, p, hp, hpw⟩, isAncestor_refl S v⟩
  · obtain ⟨c, hc, hcp⟩ := exists_mem_children_isAncestor hw p hwp hpw
    exact ⟨c, hc, isAncestor_trans S hcp (isAncestor_of_parent S hp)⟩
termination_by S.rank v
decreasing_by exact S.rank_lt v p hp

theorem eq_of_mem_children_isAncestor {U : Finset S.Node} {w c c' v : S.Node}
    (hc : c ∈ children U w) (hc' : c' ∈ children U w) (hcv : S.IsAncestor c v)
    (hcv' : S.IsAncestor c' v) : c = c' := by
  have key : ∀ {a b : S.Node}, a ∈ children U w → b ∈ children U w → S.IsAncestor a b →
      a = b := by
    intro a b ha hb hab
    by_contra hne
    obtain ⟨-, p, hp, hpw⟩ := mem_children.1 hb
    have hap : S.IsAncestor a p := isAncestor_of_isAncestor_parent S hp hab hne
    have haw := isAncestor_blockTop_of_mem (mem_of_mem_children ha) hap
    rw [hpw] at haw
    exact not_isAncestor_of_mem_children ha haw
  rcases isAncestor_total S hcv hcv' with h | h
  · exact key hc hc' h
  · exact (key hc' hc h).symm

theorem pairwiseDisjoint_children (U W : Finset S.Node) :
    (W : Set S.Node).PairwiseDisjoint (children U) := by
  intro w _ w' _ hne
  exact Finset.disjoint_left.2 fun c h1 h2 => hne (eq_of_mem_children h1 h2)

theorem sum_card_children_le (U W : Finset S.Node) :
    ∑ w ∈ W, (children U w).card ≤ U.card := by
  classical
  rw [← Finset.card_biUnion (pairwiseDisjoint_children U W)]
  exact Finset.card_le_card (Finset.biUnion_subset.2 fun w _ c hc => mem_of_mem_children hc)

noncomputable def blockWeight (U : Finset S.Node) (w : S.Node) : ℕ := (children U w).card + 1

noncomputable def tops (U : Finset S.Node) : Finset S.Node := by
  classical exact Finset.univ.filter fun w => blockTop S U w = w

theorem mem_tops {U : Finset S.Node} {w : S.Node} : w ∈ tops U ↔ blockTop S U w = w := by
  simp [tops]

theorem subset_tops (U : Finset S.Node) : U ⊆ tops U := fun _ h =>
  mem_tops.2 (blockTop_of_mem h)

theorem blockTop_mem_tops (U : Finset S.Node) (v : S.Node) : blockTop S U v ∈ tops U :=
  mem_tops.2 (blockTop_blockTop U v)

theorem sum_blockWeight_le (U : Finset S.Node) :
    ∑ w ∈ U, (blockWeight U w : ℝ) ≤ 2 * U.card := by
  have h := sum_card_children_le U U
  have h' : ∑ w ∈ U, blockWeight U w ≤ 2 * U.card := by
    simp only [blockWeight, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  exact_mod_cast h'

theorem one_le_blockWeight (U : Finset S.Node) (w : S.Node) : 1 ≤ blockWeight U w := by
  simp [blockWeight]

theorem sum_eq_sum_tops {M : Type*} [AddCommMonoid M] (U : Finset S.Node) (f : S.Node → M) :
    ∑ v, f v = ∑ w ∈ tops U, ∑ v ∈ Finset.univ.filter (fun v => blockTop S U v = w), f v := by
  classical
  rw [Finset.sum_fiberwise_of_maps_to fun v _ => blockTop_mem_tops U v]

end B0206.Dual
