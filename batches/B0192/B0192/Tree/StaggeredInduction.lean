module

public import B0192.Tree.StaggeredCharacters
public import B0192.CrossedProduct.Transfer

public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {G : Type u} [Group G] {T : TreeAction G}
  {R : ℕ → Set G} {D : ℕ → SimpleGraph T.V} {n : ℕ}

theorem IsStaggered.generation [IsMulFG G] (h : T.IsStaggered R D n)
    (hl : IsLocallyIndicable G) (hd : DetectsCharacters (relatorsBefore R n))
    (U : Subgroup G) (hu : relatorsBefore R n ⊆ U) :
    U = ⊤ ∧ ∀ v, ∀ g : G, (D n).Reachable v (g • v) → g = 1 := by
  induction n generalizing G with
  | zero =>
    have he : DetectsCharacters (∅ : Set G) := by
      apply hd.mono
      rintro _ ⟨i, hi, _⟩
      omega
    have hh := trivial_of_detects_empty hl he
    exact ⟨eq_top_iff.mpr fun g _ => (hh g).symm ▸ U.one_mem, fun _ g _ => hh g⟩
  | succ n ih =>
    have ht : relatorsBefore R n ⊆ relatorsBefore R (n + 1) := by
      rintro g ⟨i, hi, hg⟩
      exact ⟨i, by omega, hg⟩
    by_cases hw : (R n).Nonempty
    · obtain ⟨w, hw⟩ := hw
      have hn := Nat.lt_succ_self n
      obtain ⟨x, y, he, hf, hx, hy, hs, ho⟩ := h.path n hn w hw
      refine edge_relator_reduction (T := T) he hf _ ho w (h.detects_insert hd hw)
        (h.nonpower n hn w hw) (h.le n hn.le) (h.invariant n hn.le) hx hy
        (h.decreasing n hn) (h.invariant (n + 1) le_rfl) hs U (hu ⟨n, hn, hw⟩) ?_
      intro v hv
      let K := T.componentStabilizer x y v
      let _ : IsMulFG K := componentStabilizer_fg (T := T) he hf v
      obtain ⟨r, hr, _⟩ := exists_component_retraction (T := T) he hf v
      have hli := isLocallyIndicable_of_injective K.subtype K.subtype_injective hl
      have hD : DetectsCharacters (relatorsBefore (fun i => K.subtype ⁻¹' R i) n) := by
        apply hv.mono
        intro a ha
        obtain ⟨i, hi, hh⟩ := h.truncate.conjugates_subset ha
        exact ⟨i, hi, hh⟩
      have hU : relatorsBefore (fun i => K.subtype ⁻¹' R i) n ⊆ U.comap K.subtype := by
        rintro a ⟨i, hi, ha⟩
        exact hu (ht ⟨i, hi, ha⟩)
      obtain ⟨hk, hj⟩ := ih (h.truncate.restrict K r hr) hli hD (U.comap K.subtype) hU
      constructor
      · intro a ha
        have hm : (⟨a, ha⟩ : K) ∈ U.comap K.subtype := by rw [hk]; exact Subgroup.mem_top _
        exact hm
      intro g hg
      have hm : g ∈ K := (T.mem_componentStabilizer x y v g).mpr (hg.symm.mono inf_le_right)
      exact congrArg Subtype.val (hj v ⟨g, hm⟩ (hg.mono inf_le_left))
    have hc : DetectsCharacters (relatorsBefore R n) := by
      apply hd.mono
      rintro g ⟨i, hi, hg⟩
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with he | hh
      · exact (hw ⟨g, he ▸ hg⟩).elim
      exact ⟨i, hh, hg⟩
    obtain ⟨he, hf⟩ := ih h.truncate hl hc U (ht.trans hu)
    exact ⟨he, fun v g hg => hf v g (hg.mono (h.decreasing n (Nat.lt_succ_self n)))⟩


end B0192.TreeAction
