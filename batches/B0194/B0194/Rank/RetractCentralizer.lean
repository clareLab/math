module

public import B0194.Rank.DivisionCentralizer

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra

variable {M E D : Type*} [Group M] [DivisionRing E] [DivisionRing D]
  {φ : MonoidAlgebra E M →+* D} {G : Subgroup M}

theorem mem_subgroupDivisionClosure_iff {x : D} :
    x ∈ subgroupDivisionClosure φ G ↔
      x ∈ Subfield.closure (Set.range (φ.comp (mapDomainRingHom E G.subtype))) := by
  let ψ := φ.comp (mapDomainRingHom E G.subtype)
  let K := Subfield.closure (Set.range ψ)
  constructor
  · have hh : divisionClosure ψ.range ≤ K.toSubring := by
      refine sInf_le ⟨fun _ h => Subfield.subset_closure h, ?_⟩
      intro a b ha hab _
      rw [eq_inv_of_mul_eq_one_right hab]
      exact K.inv_mem ha
    exact fun h => hh h
  intro h
  let T := divisionClosure ψ.range
  induction h using Subfield.closure_induction with
  | mem _ h => exact le_divisionClosure ψ.range h
  | one => exact T.one_mem
  | add _ _ _ _ h k => exact T.add_mem h k
  | neg _ _ h => exact T.neg_mem h
  | mul _ _ _ _ h k => exact T.mul_mem h k
  | inv y _ hy =>
    by_cases hz : y = 0
    · rw [hz, inv_zero]
      exact T.zero_mem
    exact inv_mem_divisionClosure _ hy (mul_inv_cancel₀ hz) (inv_mul_cancel₀ hz)

theorem IsHughesFree.centralizer_retract (hf : IsHughesFree E M D φ)
    (hl : LocallyIndicable M) (p : M →* G) (hp : ∀ t : G, p t = t) (c : M) (hd : p c = 1)
    (x : D) (hx : x ∈ Subfield.closure (Set.range (φ.comp (mapDomainRingHom E G.subtype)))) :
    Commute x (φ (single c 1)) ↔
      x ∈ Subfield.closure {y | ∃ t : G, Commute t.val c ∧ ∃ e : E, y = φ (single t.val e)} := by
  constructor
  · have hc := cyclicInvariant_all φ (divisionRank D) (divisionRank_faithful D)
      (divisionRank_isUnit D) (fun H hn hg => by
        obtain ⟨χ, hχ⟩ := hl H hn hg
        exact ⟨χ, hχ, hf.cyclicInvariant φ χ hg hχ⟩)
    refine mem_of_commute_of_retraction φ p hp
      (locallyIndicable_of_injective G.subtype G.subtype_injective hl) hc c hd _ ?_
      (mem_subgroupDivisionClosure_iff.mpr hx)
    intro t ht e
    refine Subfield.subset_closure ⟨t, ?_, e, rfl⟩
    have hu : groupUnit φ (t.val * c) = groupUnit φ (c * t.val) := by
      rw [map_mul, map_mul]
      exact ht
    have he : single (t.val * c) (1 : E) = single (c * t.val) 1 := hf.1 hu
    change t.val * c = c * t.val
    by_contra hn
    have h := congrArg (fun z : MonoidAlgebra E M => z.coeff (t.val * c)) he
    simp [show c * t.val ≠ t.val * c from Ne.symm hn] at h
  intro h
  clear hx
  induction h using Subfield.closure_induction with
  | mem y hy =>
    obtain ⟨t, ht, e, rfl⟩ := hy
    unfold Commute SemiconjBy
    rw [← map_mul, ← map_mul, single_mul_single, single_mul_single, ht.eq, mul_one, one_mul]
  | one => exact Commute.one_left _
  | add _ _ _ _ h k => exact h.add_left k
  | neg _ _ h => exact h.neg_left
  | mul _ _ _ _ h k => exact h.mul_left k
  | inv _ _ h => exact h.inv_left₀

end B0194
