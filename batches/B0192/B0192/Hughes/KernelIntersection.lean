module

public import B0192.Hughes.CyclicQuotient
public import B0192.Hughes.UnitMaps

public section

namespace B0192

variable {U G D : Type*} [Group U] [Group G] [DivisionRing D] {deg : U →* G}
  {φ : U →* Dˣ} {H M L : Subgroup G}

theorem kernelSubgroup_eq_of_divisor {P : Subgroup G} (hp : P ≤ H)
    {α : H →* Multiplicative ℤ} {β : P →* Multiplicative ℤ} {m : ℕ} (hm : 0 < m)
    (he : ∀ g (hg : g ∈ P),
      Multiplicative.toAdd (α ⟨g, hp hg⟩) = m * Multiplicative.toAdd (β ⟨g, hg⟩)) :
    kernelSubgroup β = P ⊓ kernelSubgroup α := by
  ext g
  have hz (x : Multiplicative ℤ) : x = 1 ↔ Multiplicative.toAdd x = 0 := by
    rw [← ofAdd_eq_one, ofAdd_toAdd]
  have h (hg : g ∈ P) : α ⟨g, hp hg⟩ = 1 ↔ β ⟨g, hg⟩ = 1 := by
    rw [hz, hz, he g hg]
    exact mul_eq_zero.trans (or_iff_right (by omega))
  rw [Subgroup.mem_inf, mem_kernelSubgroup, mem_kernelSubgroup]
  exact ⟨fun ⟨hg, hb⟩ => ⟨hg, hp hg, (h hg).mpr hb⟩,
    fun ⟨hg, _, ha⟩ => ⟨hg, (h hg).mp ha⟩⟩

theorem IsCosetIndependent.of_inter_kernel (hd : Function.Surjective deg) (hl : L ≤ H)
    (α : H →* Multiplicative ℤ) (hi : IsCosetIndependent deg φ H (L ⊓ kernelSubgroup α)) :
    IsCosetIndependent deg φ H L := by
  by_cases h : ∃ g, ∃ hg : g ∈ L, α ⟨g, hl hg⟩ ≠ 1
  · obtain ⟨m, x, hx, β, hm, hb, he⟩ := exists_divisor_hom hl α h
    obtain ⟨t, rfl⟩ := hd x
    rw [← kernelSubgroup_eq_of_divisor hl hm he] at hi
    exact hi.of_cyclic_quotient hl hx hb
  · have hle : L ≤ kernelSubgroup α := fun g hg =>
      mem_kernelSubgroup.mpr ⟨hl hg, not_not.mp fun hn => h ⟨g, hg, hn⟩⟩
    rw [inf_eq_left.mpr hle] at hi
    exact hi

theorem IsCosetIndependent.of_finite_intersection (hi : IsCosetIndependent deg φ H M)
    (hd : Function.Surjective deg) (s : Finset (H →* Multiplicative ℤ)) (hl : L ≤ H)
    (hm : M ≤ L) (he : ∀ g ∈ L, g ∈ M ↔ ∀ a ∈ s, g ∈ kernelSubgroup a) :
    IsCosetIndependent deg φ H L := by
  classical
  induction s using Finset.induction_on generalizing L with
  | empty =>
    have h : L ≤ M := fun g hg => (he g hg).mpr (by simp)
    rw [← le_antisymm hm h]
    exact @hi
  | @insert a s _ ih =>
    apply IsCosetIndependent.of_inter_kernel hd hl a
    refine ih (inf_le_left.trans hl) (le_inf hm ?_) ?_
    · exact fun g hg => (he g (hm hg)).mp hg a (Finset.mem_insert_self _ _)
    · intro g hg
      rw [he g hg.1, Finset.forall_mem_insert]
      exact and_iff_right hg.2

theorem IsCosetIndependent.along {α : H →* Multiplicative ℤ}
    (hi : IsCosetIndependent deg φ H (kernelSubgroup α)) :
    IsPowerIndependentAlong deg φ α := by
  intro P hp β m hm he t ht hb s c hc
  have hk : kernelSubgroup β ≤ kernelSubgroup α := by
    rw [kernelSubgroup_eq_of_divisor hp hm he]
    exact inf_le_right
  refine hi s (fun j => t ^ j) (fun j => by rw [map_zpow]; exact hp (P.zpow_mem ht j))
    ?_ c (fun j => unitClosure_mono deg φ hk (hc j))
  intro a _ b _ hab
  rw [← zpow_sub, map_zpow] at hab
  have h : deg t ^ (a - b) ∈ kernelSubgroup β := by
    rw [kernelSubgroup_eq_of_divisor hp hm he]
    exact ⟨P.zpow_mem ht _, hab⟩
  exact sub_eq_zero.mp ((zpow_mem_kernelSubgroup_iff β ht hb _).mp h)

end B0192
