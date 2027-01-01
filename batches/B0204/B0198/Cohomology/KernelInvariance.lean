module

public import B0198.Cohomology.OddCharacter

public section

namespace B0198.Cohomology

variable {G Q A : Type} [Group G] [TopologicalSpace G] [Group Q] [AddCommGroup A]
  [DistribMulAction G A] [DistribMulAction Q A] {π : G →* Q}

theorem factors_left (odd : ∀ U : Subgroup π.ker, IsOpen (U : Set π.ker) → Odd U.index)
    (act : ∀ (g : G) (a : A), g • a = π g • a)
    {n : ℕ} (ha : ∀ a : A, (2 ^ n : ℕ) • a = 0)
    {c : G → G → A} (hc : IsTwoCocycle c) (hz : ∀ g, ∀ h : π.ker, c g h = 0)
    {g h : G} (e : π g = π h) (k : G) : c g k = c h k := by
  have zero (u : π.ker) : c u k = 0 := by
    refine odd_character_zero odd ha (fun t => c t k)
      (hc.1.comp_continuous (continuous_subtype_val.prodMk continuous_const)) ?_ u
    intro x y
    have d := hc.2 x.val y.val k
    have h' : π (y.val * k) = π k := by
      rw [map_mul, MonoidHom.mem_ker.mp y.property, one_mul]
    rw [hz _ y, zero_add, trivial_ker act x] at d
    rw [factors_right hc hz _ h', add_comm] at d
    exact d
  let l : π.ker := ⟨g⁻¹ * h, by rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]⟩
  have d := hc.2 g l.val k
  have h' : π (l.val * k) = π k := by
    rw [map_mul, MonoidHom.mem_ker.mp l.property, one_mul]
  rw [hz _ l, zero_add, zero l, smul_zero, zero_add, factors_right hc hz _ h'] at d
  simpa only [l, mul_inv_cancel_left] using d.symm

end B0198.Cohomology
