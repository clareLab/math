module

public import B0198.Moment.Local.Conditions

public section

namespace B0198.Moment.Local

open Topology Filter

variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [DistribMulAction G M]

theorem cup_isLocallyConstant [IsTopologicalGroup G]
    (stab : ∀ x : M, IsOpen (MulAction.stabilizer G x : Set G))
    {u : G → M} {w : G → (M →+ ZMod 2)} (uc : IsLocallyConstant u)
    (wc : IsLocallyConstant w) :
    IsLocallyConstant (Function.uncurry fun g h => w g (g • u h)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  rintro ⟨g, h⟩
  have h1 : ∀ᶠ p in 𝓝 (g, h), w p.1 = w g :=
    (continuous_fst.tendsto (g, h)).eventually (wc.eventually_eq g)
  have h2 : ∀ᶠ p in 𝓝 (g, h), u p.2 = u h :=
    (continuous_snd.tendsto (g, h)).eventually (uc.eventually_eq h)
  have o : IsOpen ((fun k => g⁻¹ * k) ⁻¹' (MulAction.stabilizer G (u h) : Set G)) :=
    (stab (u h)).preimage (continuous_const.mul continuous_id)
  have m : g ∈ (fun k => g⁻¹ * k) ⁻¹' (MulAction.stabilizer G (u h) : Set G) := by
    change g⁻¹ * g ∈ MulAction.stabilizer G (u h)
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  have h3' : ∀ᶠ k in 𝓝 g, k • u h = g • u h := by
    refine mem_of_superset (o.mem_nhds m) fun k hk => ?_
    have e : (g⁻¹ * k) • u h = u h := hk
    rw [mul_smul, inv_smul_eq_iff] at e
    exact e
  have h3 : ∀ᶠ p in 𝓝 (g, h), p.1 • u h = g • u h :=
    (continuous_fst.tendsto (g, h)).eventually h3'
  filter_upwards [h1, h2, h3] with p a b c
  change w p.1 (p.1 • u p.2) = w g (g • u h)
  rw [a, b, c]

omit [TopologicalSpace G] in
theorem cup_cocycle {u : G → M} {w : G → (M →+ ZMod 2)}
    (ucr : ∀ g h, u (g * h) = u g + g • u h)
    (wcr : ∀ g h x, w (g * h) x = w g x + w h (g⁻¹ • x)) (g h k : G) :
    w g (g • u h) + w (g * h) ((g * h) • u k) = w h (h • u k) + w g (g • u (h * k)) := by
  rw [wcr, ucr, smul_add, map_add, mul_smul, inv_smul_smul]
  abel

end B0198.Moment.Local
