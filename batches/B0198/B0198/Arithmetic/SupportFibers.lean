module

public import B0198.Arithmetic.SquareClassSupport

public section

namespace B0198.Arithmetic

open scoped Classical

variable {K : Type*} [Field K] [NumberField K] (S : Finset (PrimeIdeal K))

theorem outsideParity_surjective_on_support (hS : outsidePrincipal S)
    (s : Finset (PrimeIdeal K)) :
    ∃ a : SquareClass K, ∀ p : {p : PrimeIdeal K // p ∉ S},
      outsideParity S a p = Multiplicative.ofAdd (if p.val ∈ s then 1 else 0) := by
  let f (p : PrimeIdeal K) : ℤ := if p ∈ s then 1 else 0
  have hf : (Function.support f).Finite := by
    refine s.finite_toSet.subset ?_
    intro p hp
    by_contra hn
    exact hp (ite_eq_right hn)
  obtain ⟨x, hx⟩ := hS.exists_ord f hf
  refine ⟨QuotientGroup.mk x, ?_⟩
  intro p
  change valuationParity p.val (QuotientGroup.mk x) = _
  rw [valuationParity_mk, hx p.val p.property]
  by_cases hp : p.val ∈ s <;> simp [f, hp]

theorem exists_localization_iff (hS : outsidePrincipal S)
    (a : SquareClass K) (ξ : LocalClasses S) :
    (∃ b : SquareClass K, outsideParity S b = outsideParity S a ∧ localize S b = ξ) ↔
      ∃ u : sUnits S, localize S a * localize S (QuotientGroup.mk u.val) = ξ := by
  let g := localizationHom S
  constructor
  · rintro ⟨b, hb, rfl⟩
    have he : a⁻¹ * b ∈ (outsideParity S).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hb, inv_mul_cancel]
    obtain ⟨u, hu⟩ := (outsideParity_ker_eq hS _).mp he
    refine ⟨u, ?_⟩
    change g a * g (QuotientGroup.mk u.val) = g b
    rw [hu, ← map_mul, mul_inv_cancel_left]
  · rintro ⟨u, rfl⟩
    let x : SquareClass K := QuotientGroup.mk u.val
    have hx : outsideParity S x = 1 :=
      (outsideParity_ker_eq hS x).mpr ⟨u, rfl⟩
    exact ⟨a * x, by rw [map_mul, hx, mul_one], map_mul g a x⟩

theorem joint_fiber_card {G H L : Type*} [Group G] [Group H] [Group L]
    (f : G →* H) (g : G →* L) (hf : Finite f.ker) :
    ∃ c : ℕ, 0 < c ∧ ∀ (a : G) (ξ : L),
      Nat.card {b : G // f b = f a ∧ g b = ξ} =
        if ∃ b : G, f b = f a ∧ g b = ξ
          then c else 0 := by
  let F := f.prod g
  have hk : F.ker ≤ f.ker := by
    intro x hx
    exact congrArg Prod.fst (MonoidHom.mem_ker.mp hx)
  have : Finite F.ker :=
    Finite.of_injective (Subgroup.inclusion hk) (Subgroup.inclusion_injective hk)
  refine ⟨Nat.card F.ker, Nat.card_pos, ?_⟩
  intro a ξ
  split
  · rename_i h
    obtain ⟨b, hb, rfl⟩ := h
    rw [← hb]
    have he : {x : G | f x = f b ∧
        g x = g b} = F ⁻¹' {F b} := by
      ext x
      rw [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff]
      rfl
    change Nat.card ↥{x : G | f x = f b ∧
      g x = g b} = _
    rw [he]
    exact Nat.card_congr (F.fiberEquivKer b)
  · rename_i h
    have : IsEmpty {b : G // f b = f a ∧
        g b = ξ} := ⟨fun b => h ⟨b.val, b.property⟩⟩
    exact Nat.card_of_isEmpty

theorem support_fiber_card :
    ∃ c : ℕ, 0 < c ∧ ∀ (a : SquareClass K) (ξ : LocalClasses S),
      Nat.card {b : SquareClass K // outsideParity S b = outsideParity S a ∧ localize S b = ξ} =
        if ∃ b : SquareClass K, outsideParity S b = outsideParity S a ∧ localize S b = ξ
          then c else 0 :=
  joint_fiber_card (L := LocalClasses S) (outsideParity S) (localizationHom S)
    (finite_outsideParity_ker S)

end B0198.Arithmetic
