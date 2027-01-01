module

public import B0199.Realizations.Isotropy

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  (A : CyclicRealization p F L)

section Lattice

variable {A}

theorem lattice_smul (hT : TorsionP A) {z : ℚ_[p]} (hz : ‖z‖ ≤ 1)
    {x : SpaceP p (2 * A.dimension)} (hx : x ∈ A.lattice) : z • x ∈ A.lattice := by
  obtain ⟨⟨M, hM⟩, -⟩ := hT
  have hx' : x ∈ (M : SpaceP p (2 * A.dimension) → _) '' {x | ∀ i, ‖x i‖ ≤ 1} := by
    rw [← hM]
    exact hx
  obtain ⟨y, hy, rfl⟩ := hx'
  have : z • M y = M (z • y) := (map_smul M z y).symm
  change z • M y ∈ (A.lattice : Set _)
  rw [hM, this]
  refine ⟨z • y, fun i => ?_, rfl⟩
  rw [Pi.smul_apply, smul_eq_mul]
  exact norm_mul_le_one p hz (hy i)

theorem latticeO_add (x y : SpaceP p (2 * A.dimension * (p - 1))) (hx : x ∈ A.latticeO)
    (hy : y ∈ A.latticeO) : x + y ∈ A.latticeO := fun j => by
  rw [map_add, Pi.add_apply]
  exact A.lattice.add_mem (hx j) (hy j)

theorem latticeO_smul (hT : TorsionP A) {z : ℚ_[p]} (hz : ‖z‖ ≤ 1)
    {x : SpaceP p (2 * A.dimension * (p - 1))} (hx : x ∈ A.latticeO) : z • x ∈ A.latticeO :=
  fun j => by
    rw [map_smul, Pi.smul_apply]
    exact lattice_smul hT hz (hx j)

theorem latticeO_sub (x y : SpaceP p (2 * A.dimension * (p - 1))) (hx : x ∈ A.latticeO)
    (hy : y ∈ A.latticeO) : x - y ∈ A.latticeO := fun j => by
  rw [map_sub, Pi.sub_apply]
  exact A.lattice.sub_mem (hx j) (hy j)

theorem latticeO_sum {ι : Type} (s : Finset ι) (x : ι → SpaceP p (2 * A.dimension * (p - 1)))
    (hx : ∀ i ∈ s, x i ∈ A.latticeO) : ∑ i ∈ s, x i ∈ A.latticeO := fun j => by
  rw [map_sum, Finset.sum_apply]
  exact A.lattice.sum_mem fun i hi => hx i hi j

theorem tensorMap_rep_mem (hT : TorsionP A) (g : Gal(L/F))
    {x : SpaceP p (2 * A.dimension * (p - 1))} (hx : x ∈ A.latticeO) :
    tensorMap p (A.rep g) x ∈ A.latticeO := fun j => by
  rw [tensorColumns_tensorMap]
  exact hT.2.1 g _ (hx j)

theorem norm_companionP_le_one (k j : Fin (p - 1)) : ‖companionP p k j‖ ≤ 1 := by
  unfold companionP
  split_ifs <;> simp

theorem zetaOp_mem (hT : TorsionP A) {x : SpaceP p (2 * A.dimension * (p - 1))}
    (hx : x ∈ A.latticeO) : zetaOp p (2 * A.dimension) x ∈ A.latticeO := fun k => by
  rw [zetaOp, tensorColumns_coefficientMap]
  exact A.lattice.sum_mem fun j _ => lattice_smul hT (norm_companionP_le_one k j) (hx j)

theorem zetaOp_pow_mem (hT : TorsionP A) (n : ℕ) {x : SpaceP p (2 * A.dimension * (p - 1))}
    (hx : x ∈ A.latticeO) : (zetaOp p (2 * A.dimension) ^ n) x ∈ A.latticeO := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp]
    exact ih (zetaOp_mem hT hx)

theorem twistAt_apply (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p))
    (g : decomposition L v) (x : SpaceP p (2 * A.dimension * (p - 1))) :
    A.twistAt v ψ g x = (zetaOp p (2 * A.dimension) ^ (Multiplicative.toAdd (ψ g)).val)
      (tensorMap p (A.rep g) x) := rfl

theorem twistAt_mem (hT : TorsionP A) (v : Place F)
    (ψ : decomposition L v →* Multiplicative (ZMod p)) (g : decomposition L v)
    {x : SpaceP p (2 * A.dimension * (p - 1))} (hx : x ∈ A.latticeO) :
    A.twistAt v ψ g x ∈ A.latticeO := by
  rw [twistAt_apply]
  exact zetaOp_pow_mem hT _ (tensorMap_rep_mem hT g hx)

theorem zetaOp_pow_mod (n : ℕ) :
    zetaOp p (2 * A.dimension) ^ (n % p) = zetaOp p (2 * A.dimension) ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, zetaOp_pow_prime, one_pow, one_mul]

theorem twistAt_mul (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p))
    (g h : decomposition L v) (x : SpaceP p (2 * A.dimension * (p - 1))) :
    A.twistAt v ψ (g * h) x = A.twistAt v ψ g (A.twistAt v ψ h x) := by
  rw [twistAt_apply, twistAt_apply, twistAt_apply, map_mul, toAdd_mul, ZMod.val_add,
    zetaOp_pow_mod, pow_add, Subgroup.coe_mul, map_mul, tensorMap_mul]
  simp only [mul_apply_eq_comp]
  congr 1
  exact (pow_intertwine p (fun y => (zetaOp_tensorMap p (A.rep g) y).symm) _ _).symm

theorem twistAt_one (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p))
    (x : SpaceP p (2 * A.dimension * (p - 1))) : A.twistAt v ψ 1 x = x := by
  rw [twistAt_apply, map_one, toAdd_one, ZMod.val_zero, pow_zero, OneMemClass.coe_one,
    map_one, tensorMap_one]
  rfl

theorem weilD_twistAt (hP : PolarisationP A) (v : Place F)
    (ψ : decomposition L v →* Multiplicative (ZMod p)) (g : decomposition L v)
    (x y : SpaceP p (2 * A.dimension * (p - 1))) :
    weilD p A.weil (A.twistAt v ψ g x) (A.twistAt v ψ g y) =
      (cyclotomicP p L g.1 : ℚ_[p]) * weilD p A.weil x y := by
  rw [twistAt_apply, twistAt_apply]
  have hz : ∀ n (a b : SpaceP p (2 * A.dimension * (p - 1))),
      weilD p A.weil ((zetaOp p _ ^ n) a) ((zetaOp p _ ^ n) b) = weilD p A.weil a b := by
    intro n
    induction n with
    | zero => exact fun a b => rfl
    | succ n ih =>
      intro a b
      rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, weilD_zetaOp]
  rw [hz]
  exact weilD_tensorMap p A.weil (A.rep g) _ (hP.2.2.1 g) x y

theorem dualLatticeO_add (x y : SpaceP p (2 * A.dimension * (p - 1))) (hx : x ∈ A.dualLatticeO)
    (hy : y ∈ A.dualLatticeO) : x + y ∈ A.dualLatticeO := fun z hz => by
  rw [map_add]
  exact norm_add_le_one p (hx z hz) (hy z hz)

theorem dualLatticeO_smul {c : ℚ_[p]} (hc : ‖c‖ ≤ 1) {x : SpaceP p (2 * A.dimension * (p - 1))}
    (hx : x ∈ A.dualLatticeO) : c • x ∈ A.dualLatticeO := fun z hz => by
  rw [map_smul, smul_eq_mul]
  exact norm_mul_le_one p hc (hx z hz)

theorem dualLatticeO_sub (x y : SpaceP p (2 * A.dimension * (p - 1))) (hx : x ∈ A.dualLatticeO)
    (hy : y ∈ A.dualLatticeO) : x - y ∈ A.dualLatticeO := by
  rw [sub_eq_add_neg, ← neg_one_smul ℚ_[p] y]
  exact dualLatticeO_add x _ hx (dualLatticeO_smul (by simp) hy)

theorem twistAt_mem_dual (hT : TorsionP A) (hP : PolarisationP A) (v : Place F)
    (ψ : decomposition L v →* Multiplicative (ZMod p)) (g : decomposition L v)
    {x : SpaceP p (2 * A.dimension * (p - 1))} (hx : x ∈ A.dualLatticeO) :
    A.twistAt v ψ g x ∈ A.dualLatticeO := by
  intro y hy
  have hy0 : A.twistAt v ψ g⁻¹ y ∈ A.latticeO := twistAt_mem hT v ψ g⁻¹ hy
  have hyy : A.twistAt v ψ g (A.twistAt v ψ g⁻¹ y) = y := by
    rw [← twistAt_mul, mul_inv_cancel, twistAt_one]
  rw [← hyy, weilD_twistAt hP, norm_mul, norm_cyclotomicP, one_mul]
  exact hx _ hy0

end Lattice

section Cup

variable {A}

theorem cup_vanishes_of_kummer (hT : TorsionP A) (hP : PolarisationP A) (hD : TateDualityP A)
    (hK : KummerLevelsP A) : ∃ N : ℕ, ∀ (v : Place F)
    (ψ : decomposition L v →* Multiplicative (ZMod p)), IsLocallyConstant ψ →
    ∀ z₁ z₂ : cocyclesP p (A.twistAt v ψ), Submodule.Quotient.mk z₁ ∈ A.twistKummer v ψ →
      Submodule.Quotient.mk z₂ ∈ A.twistKummer v ψ → (∀ d, z₁.1 d ∈ A.latticeO) →
      (∀ d, z₂.1 d ∈ A.dualLatticeO) → ∀ n : ℕ, 0 < n →
      ∃ b : decomposition L v → ZMod (p ^ n), IsLocallyConstant b ∧ ∀ g h,
        reductionP p n ((p : ℚ_[p]) ^ (2 * N) *
          weilD p A.weil (z₁.1 g) (A.twistAt v ψ g (z₂.1 h))) =
          b g + PadicInt.toZModPow n (cyclotomicP p L g.1) * b h - b (g * h) := by
  obtain ⟨N, hN⟩ := hK
  refine ⟨N, fun v ψ hψ z₁ z₂ hz₁ hz₂ hl₁ hl₂ n hn => ?_⟩
  obtain ⟨u, hu, hu'⟩ := (hN v ψ hψ n hn).1 z₁ hz₁ hl₁
  obtain ⟨w, hw, hw'⟩ := (hN v ψ hψ n hn).2.1 z₂ hz₂ hl₂
  obtain ⟨hlev₁, hlev₂, hiff₁, -⟩ := hD v ψ hψ n hn
  obtain ⟨b, hb, hbe⟩ := ((hiff₁ u (hlev₁ u hu)).mp hu) w hw
  refine ⟨b, hb, fun g h => ?_⟩
  rw [← hbe g h]
  have hpN : ‖(p : ℚ_[p]) ^ N‖ ≤ 1 := norm_p_pow_le_one p N
  obtain ⟨t₁, ht₁, he₁⟩ := hu' g
  obtain ⟨t₂, ht₂, he₂⟩ := hw' h
  have hug : u g ∈ A.latticeO := (hlev₁ u hu).2.1 g
  have hwh : w h ∈ A.dualLatticeO := (hlev₂ w hw).2.1 h
  have ha₂ : (p : ℚ_[p]) ^ N • z₂.1 h ∈ A.dualLatticeO := dualLatticeO_smul hpN (hl₂ h)
  have hsplit : (p : ℚ_[p]) ^ (2 * N) * weilD p A.weil (z₁.1 g) (A.twistAt v ψ g (z₂.1 h)) -
      weilD p A.weil (u g) (A.twistAt v ψ g (w h)) = (p : ℚ_[p]) ^ n *
        (weilD p A.weil t₁ (A.twistAt v ψ g ((p : ℚ_[p]) ^ N • z₂.1 h)) +
          weilD p A.weil (u g) (A.twistAt v ψ g t₂)) := by
    have e₁ : (p : ℚ_[p]) ^ N • z₁.1 g = u g + (p : ℚ_[p]) ^ n • t₁ := by
      rw [← he₁]; abel
    have e₂ : (p : ℚ_[p]) ^ N • z₂.1 h = w h + (p : ℚ_[p]) ^ n • t₂ := by
      rw [← he₂]; abel
    have hl : (p : ℚ_[p]) ^ (2 * N) * weilD p A.weil (z₁.1 g) (A.twistAt v ψ g (z₂.1 h)) =
        weilD p A.weil ((p : ℚ_[p]) ^ N • z₁.1 g)
          (A.twistAt v ψ g ((p : ℚ_[p]) ^ N • z₂.1 h)) := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [two_mul, pow_add]
      ring
    rw [hl, e₁, e₂]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  refine reductionP_eq_of_sub p ?_ ?_ hsplit
  · exact (twistAt_mem_dual hT hP v ψ g hwh) _ hug
  · exact norm_add_le_one p
      ((twistAt_mem_dual hT hP v ψ g ha₂) _ ht₁)
      ((twistAt_mem_dual hT hP v ψ g ht₂) _ hug)

end Cup

end B0199.Cyclic
