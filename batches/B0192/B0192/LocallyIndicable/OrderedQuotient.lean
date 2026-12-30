module

public import B0192.LocallyIndicable.ConjugateCharacters

public section

namespace B0192

universe u

variable {P G : Type u} [Group P] [Group G]

theorem exists_conjugates_of_mem_normalClosure {w x : P} (hx : x ∈ Subgroup.normalClosure {w}) :
    ∃ A : Finset P, ∀ H : Subgroup P, (∀ a ∈ A, a * w * a⁻¹ ∈ H) → x ∈ H := by
  classical
  obtain ⟨F, hf, he⟩ := exists_finset_subset_of_mem_closure
    (show x ∈ Subgroup.closure (Group.conjugatesOfSet {w}) from hx)
  have hc (z : F) : ∃ a : P, a * w * a⁻¹ = z.val := by
    obtain ⟨y, hy, hz⟩ := Group.mem_conjugatesOfSet_iff.mp (hf z.2)
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact isConj_iff.mp hz
  choose v hv using hc
  refine ⟨Finset.univ.image v, fun H h => (Subgroup.closure_le H).mpr ?_ he⟩
  intro z hz
  let t : F := ⟨z, hz⟩
  have hm := h _ (Finset.mem_image_of_mem v (Finset.mem_univ t))
  rw [hv t] at hm
  exact hm

theorem ordered_quotient_criterion (p : P →* G) (hp : Function.Surjective p)
    (w : P) (hk : p.ker = Subgroup.normalClosure {w}) (Q : P → Prop)
    (S : Finset P) (hs : S.Nonempty) :
    (IsLocallyIndicable G ∧ ∀ x ∈ p.ker, Q x → x = 1) ↔
      ∀ (H : Subgroup P) (A : Finset P) (d : P → ℕ), H.FG →
        (∀ a ∈ A, a * w * a⁻¹ ∈ H) → StrictlyOrderedTranslates H A S d →
        DetectsCharacters (conjugateRelators H w A) →
          H ≤ p.ker ∧ ∀ x ∈ H, Q x → x = 1 := by
  constructor
  · rintro ⟨hg, hq⟩ H A d hf _ _ hc
    have hl : H ≤ p.ker := by
      apply hc.le_ker hf p hg
      rintro x ⟨a, _, he⟩
      rw [← MonoidHom.mem_ker, hk, he]
      exact Subgroup.Normal.conj_mem w (Subgroup.subset_normalClosure (Set.mem_singleton w)) a
    exact ⟨hl, fun x hx => hq _ (hl hx)⟩
  intro h
  constructor
  · apply (isLocallyIndicable_iff_ordered_relators p hp w hk).mpr
    intro T _ hn A ha
    refine ⟨S, fun H hl hf d hd => ?_⟩
    obtain ⟨B, hb, ho, ht⟩ := exists_ordered_transversal H A S hs d hd
    have he : ¬ DetectsCharacters (conjugateRelators H w A) := by
      intro hc
      exact hn (hl.trans (h H B d hf (fun b h' => hl (ha b (hb h'))) ho
        (hc.of_transversal ht)).1)
    unfold DetectsCharacters at he
    push Not at he
    obtain ⟨χ, hχ, x, hx⟩ := he
    obtain ⟨α, hs, hα⟩ := exists_surjective_same_kernel χ x hx
    exact ⟨α, hs, fun y a ha he => (hα y).mp (hχ y ⟨a, ha, he⟩)⟩
  intro x hx hq
  rw [hk] at hx
  obtain ⟨A, ha⟩ := exists_conjugates_of_mem_normalClosure hx
  obtain ⟨H, B, d, hf, hb, hm, ho, hc⟩ := exists_subgroup_detecting_characters w A S hs
  exact (h H B d hf (fun b h' => hm b (hb h')) ho hc).2 x (ha H hm) hq

end B0192
