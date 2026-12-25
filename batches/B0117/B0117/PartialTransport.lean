module

public import B0117.PartialLabelling
public import B0117.TopWeight

@[expose] public section

namespace B0117

open B0055

open Finset Function

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

omit [Field K] [Module K V] in
theorem transport_comp_perm_eq {C : Finset (Fin d)} {s : ℕ} {e : Fin s → Fin d}
    (he : Injective e) {f : (Fin d → V) → K} (hf : IsSymmetricOn C f) {τ : Equiv.Perm (Fin s)}
    (hτ : ∀ j, e j ∉ C → τ j = j) (z : Fin s → V) :
    transport e f (z ∘ τ) = transport e f z := by
  let σ : Equiv.Perm (Fin d) := τ.extendDomain (Equiv.ofInjective e he)
  have hσ : ∀ j, σ (e j) = e (τ j) := fun j => by
    have := Equiv.Perm.extendDomain_apply_image τ (Equiv.ofInjective e he) j
    simpa [σ] using this
  have hσ' : ∀ i, i ∉ C → σ i = i := fun i hi => by
    by_cases hr : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hr
      rw [hσ, hτ j hi]
    · have hi' : i ∉ Set.range e := fun ⟨j, hj⟩ => hr ⟨j, hj⟩
      exact Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.ofInjective e he) hi'
  have key : Function.extend e (z ∘ τ) 0 = Function.extend e z 0 ∘ σ := by
    funext i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      simp only [comp_apply, hσ, he.extend_apply]
    · have hi' : σ i = i := Equiv.Perm.extendDomain_apply_not_subtype τ
        (Equiv.ofInjective e he) (fun ⟨j, hj⟩ => hi ⟨j, hj⟩)
      simp only [comp_apply, hi', extend_apply' _ _ _ hi]
  simp only [transport]
  rw [key, hf σ hσ']

omit [Field K] [Module K V] in
theorem transport_comp_perm_eq' {s : ℕ} {e : Fin s → Fin d} (he : Injective e)
    (τ : Equiv.Perm (Fin s)) (f : (Fin d → V) → K) (z : Fin s → V) :
    transport (fun j => e (τ j)) f z = transport e f (z ∘ τ.symm) := by
  have he' : Injective fun j => e (τ j) := he.comp τ.injective
  simp only [transport]
  congr 1
  funext i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hi
    have : e j = e (τ (τ.symm j)) := by rw [Equiv.apply_symm_apply]
    rw [he.extend_apply, this, he'.extend_apply (f := fun j => e (τ j)), comp_apply]
  · have hi' : ¬∃ j, e (τ j) = i := fun ⟨j, hj⟩ => hi ⟨τ j, hj⟩
    rw [extend_apply' _ _ _ hi', extend_apply' _ _ _ hi]

omit [Field K] [Module K V] in
theorem transport_orderEmbOfFin_isSymmetricOn {S B : Finset (Fin d)}
    (hS : IsUpperSet (S : Set (Fin d))) {s : ℕ} (hB : B.card = s) {f : (Fin d → V) → K}
    (hf : IsSymmetricOn (B ∩ S) f) :
    IsSymmetricOn (univ.filter fun j : Fin s => (B \ S).card ≤ j.val)
      (transport (B.orderEmbOfFin hB) f) := by
  intro τ hτ z
  refine transport_comp_perm_eq (B.orderEmbOfFin hB).injective hf (fun j hj => hτ j ?_) z
  have hjS : B.orderEmbOfFin hB j ∉ S := fun h => hj (mem_inter.2 ⟨orderEmbOfFin_mem B hB j, h⟩)
  simpa using (orderEmbOfFin_notMem_iff hS hB j).1 hjS

omit [Module K V] in
theorem transportLinear_perm_of_fix {S B : Finset (Fin d)} (hS : IsUpperSet (S : Set (Fin d)))
    {s : ℕ} {f : (Fin d → V) → K} (hf : IsSymmetricOn (B ∩ S) f) {σ : Equiv.Perm (Fin d)}
    (hσ : ∀ x, x ∉ S → σ x = x) :
    transportLinear s (B.map σ.toEmbedding) (fun h => f (h ∘ σ)) = transportLinear s B f := by
  by_cases hB : B.card = s
  · have hB' : (B.map σ.toEmbedding).card = s := by rw [card_map, hB]
    obtain ⟨τ, hτ1, hτ2⟩ := exists_perm_orderEmbOfFin_map hS hσ hB hB'
    rw [transportLinear_of_card hB', transportLinear_of_card hB,
      transport_comp_perm ((B.map σ.toEmbedding).orderEmbOfFin hB').injective]
    have e : (fun j => σ.symm ((B.map σ.toEmbedding).orderEmbOfFin hB' j)) =
        fun j => B.orderEmbOfFin hB (τ j) := by
      funext j
      rw [hτ2, Equiv.symm_apply_apply]
    rw [e]
    funext z
    rw [transport_comp_perm_eq' (B.orderEmbOfFin hB).injective τ f z]
    refine transport_comp_perm_eq (B.orderEmbOfFin hB).injective hf (fun j hj => ?_) z
    have hjS : B.orderEmbOfFin hB j ∉ S := fun h =>
      hj (mem_inter.2 ⟨orderEmbOfFin_mem B hB j, h⟩)
    have hj' := (orderEmbOfFin_notMem_iff hS hB j).1 hjS
    rw [Equiv.symm_apply_eq, hτ1 j hj']
  · have hB' : (B.map σ.toEmbedding).card ≠ s := by rw [card_map]; exact hB
    rw [transportLinear_of_card_ne hB', transportLinear_of_card_ne hB]

noncomputable def transportLinearSdiff (S : Finset (Fin d)) (s p : ℕ) (B : Finset (Fin d)) :
    ((Fin d → V) → K) →ₗ[K] ((Fin s → V) → K) :=
  if (B \ S).card = p then transportLinear s B else 0

omit [Module K V] in
theorem transportLinearSdiff_of_eq {S B : Finset (Fin d)} {s p : ℕ} (hp : (B \ S).card = p)
    (f : (Fin d → V) → K) : transportLinearSdiff S s p B f = transportLinear s B f := by
  rw [transportLinearSdiff, ite_eq_left hp]

omit [Module K V] in
theorem transportLinearSdiff_of_ne {S B : Finset (Fin d)} {s p : ℕ} (hp : (B \ S).card ≠ p)
    (f : (Fin d → V) → K) : transportLinearSdiff S s p B f = 0 := by
  rw [transportLinearSdiff, ite_eq_right hp, LinearMap.zero_apply]

omit [Module K V] in
theorem transportLinearSdiff_perm {S B : Finset (Fin d)} (hS : IsUpperSet (S : Set (Fin d)))
    {s p : ℕ} {f : (Fin d → V) → K} (hf : IsSymmetricOn (B ∩ S) f) {σ : Equiv.Perm (Fin d)}
    (hσ : ∀ x, x ∉ S → σ x = x) :
    transportLinearSdiff S s p (B.map σ.toEmbedding) (fun h => f (h ∘ σ)) =
      transportLinearSdiff S s p B f := by
  by_cases hp : (B \ S).card = p
  · rw [transportLinearSdiff_of_eq (by rw [map_sdiff_of_fix hσ]; exact hp),
      transportLinearSdiff_of_eq hp, transportLinear_perm_of_fix hS hf hσ]
  · rw [transportLinearSdiff_of_ne (by rw [map_sdiff_of_fix hσ]; exact hp),
      transportLinearSdiff_of_ne hp]

theorem decompOn_blockEval_transportSdiff {S : Finset (Fin d)} {W : Set V}
    {B' B : Finset (Fin d)} {s p M : ℕ} {u : (Fin d → V) → K} (hu : IsMultilinearOn B' u)
    (hd : DecompOn W B' u M) (hB : B.card = s) :
    DecompOn W B (blockEval (transportLinearSdiff S s p B' u) B) M := by
  by_cases hp : (B' \ S).card = p
  · rw [transportLinearSdiff_of_eq hp]
    exact decompOn_blockEval_transport hu hd hB
  · rw [transportLinearSdiff_of_ne hp]
    refine (DecompOn.zero.mono (Nat.zero_le M)).congr fun h _ => ?_
    simp [blockEval]

end B0117
