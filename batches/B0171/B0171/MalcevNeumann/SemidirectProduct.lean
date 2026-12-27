module

public import B0171.MalcevNeumann.PositiveCone
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public section

namespace B0171

open Function SemidirectProduct

variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)

theorem isPositiveCone_semidirectProduct {PN : Set N} {PH : Set H} (hN : IsPositiveCone PN)
    (hH : IsPositiveCone PH) (hinv : ∀ h a, a ∈ PN → φ h a ∈ PN) :
    IsPositiveCone {g : N ⋊[φ] H | g.right ∈ PH ∨ (g.right = 1 ∧ g.left ∈ PN)} where
  mul_mem a ha b hb := by
    simp only [Set.mem_ofPred_eq, mul_left, mul_right] at ha hb ⊢
    rcases ha with ha | ⟨ha1, ha2⟩ <;> rcases hb with hb | ⟨hb1, hb2⟩
    · exact Or.inl (hH.mul_mem _ ha _ hb)
    · exact Or.inl (by rw [hb1, mul_one]; exact ha)
    · exact Or.inl (by rw [ha1, one_mul]; exact hb)
    · refine Or.inr ⟨by rw [ha1, hb1, one_mul], ?_⟩
      rw [ha1, map_one, MulAut.one_apply]
      exact hN.mul_mem _ ha2 _ hb2
  one_notMem := by
    simp only [Set.mem_ofPred_eq, one_left, one_right, true_and, not_or]
    exact ⟨hH.one_notMem, hN.one_notMem⟩
  mem_or_inv_mem g hg := by
    simp only [Set.mem_ofPred_eq, inv_left, inv_right, inv_eq_one]
    by_cases hr : g.right = 1
    · have hl : g.left ≠ 1 := by
        intro hl
        exact hg (SemidirectProduct.ext hl hr)
      rcases hN.mem_or_inv_mem _ hl with h | h
      · exact Or.inl (Or.inr ⟨hr, h⟩)
      · refine Or.inr (Or.inr ⟨hr, ?_⟩)
        rw [hr, inv_one, map_one, MulAut.one_apply]
        exact h
    · rcases hH.mem_or_inv_mem _ hr with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
  conj_mem a ha k := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rcases ha with ha | ⟨ha1, ha2⟩
    · left
      simpa using hH.conj_mem _ ha k.right
    · right
      refine ⟨by simp [ha1], ?_⟩
      have := hN.conj_mem _ (hinv k.right _ ha2) k.left
      simp only [mul_left, mul_right, inv_left, ha1, mul_one]
      convert this using 2
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

theorem exists_surjective_semidirectProduct
    (hN : ∀ K : Subgroup N, K ≠ ⊥ → ∃ α : K →* Multiplicative ℤ, Surjective α)
    (hH : ∀ K : Subgroup H, K ≠ ⊥ → ∃ α : K →* Multiplicative ℤ, Surjective α)
    (K : Subgroup (N ⋊[φ] H)) (hK : K ≠ ⊥) : ∃ α : K →* Multiplicative ℤ, Surjective α := by
  by_cases hmap : K.map (rightHom : N ⋊[φ] H →* H) = ⊥
  · have hright : ∀ k ∈ K, (k : N ⋊[φ] H).right = 1 := by
      intro k hk
      have : rightHom k ∈ K.map (rightHom : N ⋊[φ] H →* H) := Subgroup.mem_map_of_mem _ hk
      rw [hmap, Subgroup.mem_bot] at this
      simpa using this
    have hinl : ∀ k ∈ K, inl (k : N ⋊[φ] H).left = k := fun k hk =>
      SemidirectProduct.ext (by simp) (by simp [hright k hk])
    let ψ : K →* K.comap (inl : N →* N ⋊[φ] H) :=
      { toFun := fun k => ⟨(k : N ⋊[φ] H).left, by
          show inl (k : N ⋊[φ] H).left ∈ K
          rw [hinl k k.2]
          exact k.2⟩
        map_one' := rfl
        map_mul' := fun a b => by
          apply Subtype.ext
          simp [hright a a.2] }
    have hψ : Surjective ψ := by
      intro n
      refine ⟨⟨inl (n : N), n.2⟩, Subtype.ext ?_⟩
      simp [ψ]
    have hne : K.comap (inl : N →* N ⋊[φ] H) ≠ ⊥ := by
      obtain ⟨k, hk1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hK
      intro hbot
      apply hk1
      have : (k : N ⋊[φ] H).left ∈ K.comap (inl : N →* N ⋊[φ] H) := by
        show inl (k : N ⋊[φ] H).left ∈ K
        rw [hinl k k.2]
        exact k.2
      rw [hbot, Subgroup.mem_bot] at this
      simpa [this] using (hinl k k.2).symm
    obtain ⟨α, hα⟩ := hN _ hne
    exact ⟨α.comp ψ, hα.comp hψ⟩
  · obtain ⟨α, hα⟩ := hH _ hmap
    exact ⟨α.comp ((rightHom : N ⋊[φ] H →* H).subgroupMap K),
      hα.comp (MonoidHom.subgroupMap_surjective _ K)⟩

end B0171
