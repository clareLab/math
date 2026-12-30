module

public import B0194.Groups.AmalgamatedStabilizers

@[expose] public noncomputable section

namespace B0194.AmalgamatedProduct

open Monoid CoprodI
open scoped Classical

universe u

variable {G H : Type u} [Group G] [Group H] {K : Type*} [Group K]
  (φ : Bool → H →* G) (f : Bool → K →* G)

abbrev FreeProduct (K : Type*) [Group K] := CoprodI (fun _ : Bool => K)

def freeMap : FreeProduct K →* GroupProduct φ :=
  CoprodI.lift fun b => (factor φ b).comp (f b)

theorem freeMap_of (b : Bool) (x : K) :
    freeMap φ f (CoprodI.of (i := b) x) = factor φ b (f b x) :=
  CoprodI.lift_of (M := fun _ : Bool => K) (fun b => (factor φ b).comp (f b)) (i := b) x

theorem reduced_word (hf : ∀ b, ∀ x : K, x ≠ 1 → f b x ∉ (φ b).range)
    (w : CoprodI.Word (fun _ : Bool => K)) :
    ∃ v : CoprodI.Word (fun _ : Bool => G), PushoutI.Reduced φ v ∧ v.fstIdx = w.fstIdx ∧
      PushoutI.ofCoprodI v.prod = freeMap φ f w.prod := by
  induction w using CoprodI.Word.consRecOn with
  | empty =>
    refine ⟨CoprodI.Word.empty, ?_, rfl, ?_⟩
    · intro a ha
      cases ha
    rw [CoprodI.Word.prod_empty, CoprodI.Word.prod_empty, map_one, map_one]
  | cons b x w hw hx ih =>
    obtain ⟨v, hv, he, hp⟩ := ih
    have hn : f b x ≠ 1 := fun h => hf b x hx (h.symm ▸ (φ b).range.one_mem)
    have ht : v.fstIdx ≠ some b := by rwa [he]
    refine ⟨CoprodI.Word.cons (i := b) (f b x) v ht hn, ?_, ?_, ?_⟩
    · intro a ha
      rw [CoprodI.Word.cons_toList, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hf b x hx
      exact hv a ha
    · rw [CoprodI.Word.fstIdx_cons, CoprodI.Word.fstIdx_cons]
    rw [CoprodI.Word.prod_cons, CoprodI.Word.prod_cons, map_mul, PushoutI.ofCoprodI_of,
      map_mul, freeMap_of, hp]

theorem freeMap_injective (hi : ∀ b, Function.Injective (φ b))
    (hf : ∀ b, ∀ x : K, x ≠ 1 → f b x ∉ (φ b).range) : Function.Injective (freeMap φ f) := by
  have he (z : FreeProduct K) (h : freeMap φ f z = 1) : z = 1 := by
    let e : FreeProduct K ≃ CoprodI.Word (fun _ : Bool => K) := CoprodI.Word.equiv
    obtain ⟨w, rfl⟩ := e.symm.surjective z
    change freeMap φ f w.prod = 1 at h
    change w.prod = 1
    obtain ⟨v, hv, ht, hp⟩ := reduced_word φ f hf w
    have hm : PushoutI.ofCoprodI v.prod ∈ (edge φ).range := by rw [hp, h]; exact Subgroup.one_mem _
    have hz := PushoutI.Reduced.eq_empty_of_mem_range hi hv hm
    rw [hz] at ht
    induction w using CoprodI.Word.consRecOn with
    | empty => exact CoprodI.Word.prod_empty
    | cons b x w hw hx _ =>
      rw [CoprodI.Word.fstIdx_cons] at ht
      cases ht
  intro x y h
  exact mul_inv_eq_one.mp (he (x * y⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel]))

end B0194.AmalgamatedProduct
