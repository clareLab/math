module

public import B0198.Moment.Means.CupReciprocity

@[expose] public section

namespace B0198.Moment.Means

theorem crossed_one {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]
    (z : G → M) (hz : ∀ g h, z (g * h) = z g + g • z h) : z 1 = 0 := by
  have h := hz 1 1
  rw [one_mul, one_smul] at h
  exact left_eq_add.mp h

theorem crossed_conj {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]
    (z : G → M) (hz : ∀ g h, z (g * h) = z g + g • z h) (τ : G) (hτ : ∀ x : M, τ • x = x)
    (k : G) : z (k * τ * k⁻¹) = k • z τ := by
  have h1 := hz (k * τ) k⁻¹
  have h2 := hz k τ
  have h3 := hz k k⁻¹
  rw [mul_inv_cancel, crossed_one z hz] at h3
  rw [h1, h2, mul_smul, hτ]
  calc z k + k • z τ + k • z k⁻¹ = k • z τ + (z k + k • z k⁻¹) := by abel
    _ = k • z τ := by rw [← h3, add_zero]

theorem dual_crossed_conj {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]
    (w : G → (M →+ ZMod 2)) (hw : ∀ g h x, w (g * h) x = w g x + w h (g⁻¹ • x)) (τ : G)
    (hτ : ∀ x : M, τ • x = x) (k : G) (x : M) : w (k * τ * k⁻¹) x = w τ (k⁻¹ • x) := by
  let _ := contragredient G M
  have hc : ∀ g h, w (g * h) = w g + g • w h := fun g h => AddMonoidHom.ext fun x => hw g h x
  have hτ' : ∀ f : M →+ ZMod 2, τ • f = f := by
    intro f
    refine AddMonoidHom.ext fun y => ?_
    change f (τ⁻¹ • y) = f y
    rw [← hτ (τ⁻¹ • y), smul_inv_smul]
  rw [crossed_conj w hc τ hτ' k]
  rfl

theorem row_additive {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]
    (u : G → M) (w : G → (M →+ ZMod 2)) (hu : ∀ g h, u (g * h) = u g + g • u h)
    (hw : ∀ g h x, w (g * h) x = w g x + w h (g⁻¹ • x)) (H : Subgroup G) (l : M →+ ZMod 2)
    (m : M) (hm : ∀ g ∈ H, g • m = m) (hl : ∀ g ∈ H, ∀ x, l (g • x) = l x) (g h : G)
    (hg : g ∈ H) : l (u (g * h)) + w (g * h) m = (l (u g) + w g m) + (l (u h) + w h m) := by
  rw [hu, hw, map_add, hl g hg, hm g⁻¹ (H.inv_mem hg)]
  abel

theorem row_conj {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]
    (u : G → M) (w : G → (M →+ ZMod 2)) (hu : ∀ g h, u (g * h) = u g + g • u h)
    (hw : ∀ g h x, w (g * h) x = w g x + w h (g⁻¹ • x)) (τ : G) (hτ : ∀ x : M, τ • x = x)
    (l : M →+ ZMod 2) (m : M) (k : G) :
    l (u (k * τ * k⁻¹)) + w (k * τ * k⁻¹) m = l (k • u τ) + w τ (k⁻¹ • m) := by
  rw [crossed_conj u hu τ hτ k, dual_crossed_conj w hw τ hτ k m]

theorem row_conj_zero {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]
    (u : G → M) (w : G → (M →+ ZMod 2)) (hu : ∀ g h, u (g * h) = u g + g • u h)
    (hw : ∀ g h x, w (g * h) x = w g x + w h (g⁻¹ • x)) (I : Subgroup G)
    (hI : ∀ g ∈ I, ∀ x : M, g • x = x) (hu0 : ∀ g ∈ I, u g = 0) (hw0 : ∀ g ∈ I, w g = 0)
    (l : M →+ ZMod 2) (m : M) (k g : G) (hg : g ∈ I) :
    l (u (k * g * k⁻¹)) + w (k * g * k⁻¹) m = 0 := by
  rw [row_conj u w hu hw g (hI g hg) l m k, hu0 g hg, hw0 g hg]
  simp

end B0198.Moment.Means
