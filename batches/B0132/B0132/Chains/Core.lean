module

public import B0132.Statements.Main
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace B0132

open B0080

variable {F G : Type*} [Group F] [Group G] (ι : F →* G)

theorem isResidualChain_normalCore {c : ℕ → Subgroup F} (hc : IsDescendingChain c) :
    IsResidualChain fun j => (c j).normalCore := by
  refine ⟨fun j => Subgroup.normalCore_normal (c j), fun j => ?_,
    fun i j hij => Subgroup.normalCore_mono (hc.2.1 hij), ?_⟩
  · have := hc.1 j
    exact inferInstanceAs ((c j).normalCore.FiniteIndex)
  · rw [eq_bot_iff, ← hc.2.2]
    exact iInf_mono fun j => Subgroup.normalCore_le _

theorem range_sup_map_sup (H : Subgroup F) (K : Subgroup G) :
    ι.range ⊔ (H.map ι ⊔ K) = ι.range ⊔ K :=
  le_antisymm
    (sup_le le_sup_left (sup_le ((Subgroup.map_le_range ι H).trans le_sup_left) le_sup_right))
    (sup_le_sup_left le_sup_right _)

theorem comap_map_sup {H : Subgroup F} {K : Subgroup G} [K.Normal] (hK : K.comap ι ≤ H) :
    (H.map ι ⊔ K).comap ι = H := by
  apply le_antisymm
  · intro f hf
    have hf' : ι f ∈ (↑(H.map ι ⊔ K) : Set G) := hf
    rw [Subgroup.mul_normal, Set.mem_mul] at hf'
    obtain ⟨_, ⟨h, hh, rfl⟩, k, hk, he⟩ := hf'
    have hk' : h⁻¹ * f ∈ K.comap ι := by
      rw [Subgroup.mem_comap, map_mul, map_inv, ← he, inv_mul_cancel_left]
      exact hk
    have hm := H.mul_mem hh (hK hk')
    rwa [mul_inv_cancel_left] at hm
  · intro f hf
    exact Subgroup.mem_comap.mpr (Subgroup.mem_sup_left (Subgroup.mem_map_of_mem ι hf))

theorem relIndex_map_sup (H : Subgroup F) [H.FiniteIndex] (K : Subgroup G) [K.Normal]
    (hK : K.comap ι = H.normalCore) :
    (H.map ι ⊔ K).relIndex (ι.range ⊔ (H.map ι ⊔ K)) = H.index := by
  rw [range_sup_map_sup]
  have h1 : K.relIndex (H.map ι ⊔ K) * (H.map ι ⊔ K).relIndex (ι.range ⊔ K) =
      K.relIndex (ι.range ⊔ K) :=
    Subgroup.relIndex_mul_relIndex _ _ _ le_sup_right
      (sup_le_sup_right (Subgroup.map_le_range ι H) K)
  have e1 : K.relIndex ι.range = H.normalCore.index := by
    rw [MonoidHom.range_eq_map, ← Subgroup.relIndex_comap, hK, Subgroup.relIndex_top_right]
  have e2 : K.relIndex (H.map ι) = H.normalCore.relIndex H := by
    rw [← Subgroup.relIndex_comap, hK]
  rw [Subgroup.relIndex_sup_right, Subgroup.relIndex_sup_right, e1, e2] at h1
  have h2 := Subgroup.relIndex_mul_index (Subgroup.normalCore_le H)
  have hne : H.normalCore.relIndex H ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2
    exact Subgroup.FiniteIndex.index_ne_zero h2.symm
  rw [← h2] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) h1

theorem exists_descendingChain_extension (p : ℕ) (hp : p.Prime)
    (h : ∀ c : ℕ → Subgroup F, IsResidualChain c →
      ∃ c' : ℕ → Subgroup G, IsResidualChain c' ∧ (∀ j, (c' j).comap ι = c j) ∧
        ⨅ j, (ι.range ⊔ c' j) = ι.range ∧
        ∀ j, (∃ e, (c j).index = p ^ e) → ∃ e, (c' j).index = p ^ e)
    {c : ℕ → Subgroup F} (hc : IsDescendingChain c) :
    ∃ c' : ℕ → Subgroup G, IsDescendingChain c' ∧ (∀ j, (c' j).comap ι = c j) ∧
      ⨅ j, (ι.range ⊔ c' j) = ι.range ∧
      (∀ j, (c' j).relIndex (ι.range ⊔ c' j) = (c j).index) ∧
      ∀ j, (∃ e, (c j).normalCore.index = p ^ e) → ∃ e, (c' j).index = p ^ e := by
  obtain ⟨K, hK, hcomap, hrange, hidx⟩ := h _ (isResidualChain_normalCore hc)
  have hcomap' : ∀ j, (K j).comap ι = (c j).normalCore := hcomap
  have hn := hK.1
  have hfc := hc.1
  have hle : ∀ j, (K j).comap ι ≤ c j := fun j =>
    (hcomap' j).le.trans (Subgroup.normalCore_le _)
  have hsup : ∀ j, ι.range ⊔ ((c j).map ι ⊔ K j) = ι.range ⊔ K j := fun j =>
    range_sup_map_sup ι (c j) (K j)
  refine ⟨fun j => (c j).map ι ⊔ K j, ⟨fun j => ?_, fun i j hij => ?_, ?_⟩,
    fun j => comap_map_sup ι (hle j), ?_, fun j => relIndex_map_sup ι (c j) (K j) (hcomap' j),
    fun j hj => ?_⟩
  · have := hK.2.1 j
    exact Subgroup.finiteIndex_of_le le_sup_right
  · exact sup_le_sup (Subgroup.map_mono (hc.2.1 hij)) (hK.2.2.1 hij)
  · rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [Subgroup.mem_iInf] at hg
    have hg' : g ∈ ι.range := by
      rw [← hrange, Subgroup.mem_iInf]
      intro j
      rw [← hsup j]
      exact Subgroup.mem_sup_right (hg j)
    obtain ⟨f, rfl⟩ := hg'
    have hf : f ∈ ⨅ j, c j :=
      Subgroup.mem_iInf.mpr fun j => (comap_map_sup ι (hle j)).le (hg j)
    rw [hc.2.2, Subgroup.mem_bot] at hf
    rw [hf, map_one]
  · simp only [hsup]
    exact hrange
  · obtain ⟨e, he⟩ := hidx j hj
    have hd := Subgroup.index_dvd_of_le (show K j ≤ (c j).map ι ⊔ K j from le_sup_right)
    rw [he] at hd
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hd
    exact ⟨m, hm⟩

end B0132
