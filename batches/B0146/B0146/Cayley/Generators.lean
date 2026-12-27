module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.GroupTheory.Finiteness

@[expose] public section

namespace B0146

theorem exists_symmetric_generators_avoiding {G : Type*} [Group G] [Group.FG G] [Infinite G]
    (E : Finset G) :
    ∃ T : Finset G, Subgroup.closure (T : Set G) = ⊤ ∧ (∀ t ∈ T, t⁻¹ ∈ T) ∧ (1 : G) ∉ T ∧
      T.Nonempty ∧ ∀ t ∈ T, t ∉ E ∧ t⁻¹ ∉ E := by
  classical
  obtain ⟨_, X, -, hX⟩ := Group.fg_iff'.mp (inferInstance : Group.FG G)
  set E' : Finset G := insert 1 (E ∪ E.image (·⁻¹)) with hE'
  have h1 : (1 : G) ∈ E' := Finset.mem_insert_self _ _
  have hsymm : ∀ g, g ∈ E' → g⁻¹ ∈ E' := by
    intro g hg
    simp only [hE', Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hg ⊢
    rcases hg with rfl | h | ⟨e, he, rfl⟩
    · exact Or.inl inv_one
    · exact Or.inr (Or.inr ⟨g, h, rfl⟩)
    · exact Or.inr (Or.inl (by rwa [inv_inv]))
  have hE : ∀ g, g ∈ E → g ∈ E' := fun g hg =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)
  obtain ⟨g₀, hg₀⟩ := Infinite.exists_notMem_finset E'
  have hchoice : ∀ x : G, ∃ g, g ∉ E' ∧ g ∉ E'.image (x * ·) := by
    intro x
    obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset (E' ∪ E'.image (x * ·))
    exact ⟨g, fun h => hg (Finset.mem_union_left _ h), fun h => hg (Finset.mem_union_right _ h)⟩
  choose g hgE hgx using hchoice
  set T₀ : Finset G := insert g₀ (X.biUnion fun x => {g x, (g x)⁻¹ * x}) with hT₀
  have hT₀E : ∀ t ∈ T₀, t ∉ E' := by
    intro t ht
    simp only [hT₀, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton] at ht
    rcases ht with rfl | ⟨x, -, rfl | rfl⟩
    · exact hg₀
    · exact hgE x
    · intro h
      refine hgx x (Finset.mem_image.mpr ⟨((g x)⁻¹ * x)⁻¹, hsymm _ h, ?_⟩)
      simp only [mul_inv_rev, inv_inv, mul_inv_cancel_left]
  set T : Finset G := T₀ ∪ T₀.image (·⁻¹) with hT
  have hTE : ∀ t ∈ T, t ∉ E' := by
    intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · exact hT₀E t h
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      exact fun h' => hT₀E s hs (inv_inv s ▸ hsymm _ h')
  have hTinv : ∀ t ∈ T, t⁻¹ ∈ T := by
    intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      rw [inv_inv]
      exact Finset.mem_union_left _ hs
  have hT₀T : ∀ t ∈ T₀, t ∈ T := fun t ht => Finset.mem_union_left _ ht
  refine ⟨T, ?_, hTinv, fun h => hTE 1 h h1, ⟨g₀, hT₀T _ (Finset.mem_insert_self _ _)⟩,
    fun t ht => ⟨fun h => hTE t ht (hE t h), fun h => hTE t⁻¹ (hTinv t ht) (hE _ h)⟩⟩
  rw [eq_top_iff, ← hX, Subgroup.closure_le]
  intro x hx
  have hgx : g x ∈ T₀ := Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_insert_self _ _⟩)
  have hgx' : (g x)⁻¹ * x ∈ T₀ := Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  have e : x = g x * ((g x)⁻¹ * x) := by rw [mul_inv_cancel_left]
  rw [e]
  exact Subgroup.mul_mem _ (Subgroup.subset_closure (hT₀T _ hgx))
    (Subgroup.subset_closure (hT₀T _ hgx'))

end B0146
