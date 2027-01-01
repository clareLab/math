module

public import B0198.Ranks.ComplexMultiplication

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField

section Lattice

variable {n : ℕ}

def matrixUnit (i l : Fin n) : Space n →ₗ[ℚ_[2]] Space n :=
  LinearMap.single ℚ_[2] (fun _ => ℚ_[2]) i ∘ₗ LinearMap.proj l

theorem matrixUnit_apply (i l : Fin n) (x : Space n) : matrixUnit i l x = Pi.single i (x l) :=
  rfl

theorem matrixUnit_integral (i l : Fin n) {y : Space n} (hy : y ∈ integralPoints n) :
    matrixUnit i l y ∈ integralPoints n := by
  intro j
  rw [matrixUnit_apply]
  by_cases h : j = i
  · subst h
    simpa using hy l
  · simp [h]

theorem eq_smul_of_commute (φ : Module.End ℚ_[2] (Space n))
    (h : ∀ i l x, φ (matrixUnit i l x) = matrixUnit i l (φ x)) :
    ∃ c : ℚ_[2], φ = c • LinearMap.id := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, LinearMap.ext fun x => funext fun i => i.elim0⟩
  let i0 : Fin n := ⟨0, hn⟩
  refine ⟨φ (Pi.single i0 1) i0, LinearMap.pi_ext fun i x => ?_⟩
  have h1 := h i i0 (Pi.single i0 x)
  simp only [matrixUnit_apply, Pi.single_eq_same] at h1
  rw [h1]
  have h2 : Pi.single i0 x = x • (Pi.single i0 1 : Space n) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h2, map_smul, Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply, LinearMap.id_apply,
    ← Pi.single_smul, smul_eq_mul, mul_comm]

theorem exists_pow_smul_mem_image (M : Space n ≃ₗ[ℚ_[2]] Space n) (x : Space n) :
    ∃ N : ℕ, (2 : ℚ_[2]) ^ N • x ∈ M '' integralPoints n := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∑ i, ‖M.symm x i‖ < 2 ^ N := pow_unbounded_of_one_lt _ (by norm_num)
  refine ⟨N, (2 : ℚ_[2]) ^ N • M.symm x, fun i => ?_, by simp⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_two_pow]
  have : ‖M.symm x i‖ ≤ 2 ^ N :=
    le_trans (Finset.single_le_sum (f := fun i => ‖M.symm x i‖) (fun i _ => norm_nonneg _)
      (Finset.mem_univ i)) hN.le
  calc (1 / 2 : ℝ) ^ N * ‖M.symm x i‖ ≤ (1 / 2) ^ N * 2 ^ N := by gcongr
    _ = 1 := by rw [← mul_pow]; norm_num

theorem eq_zero_of_mem_pow (M : Space n ≃ₗ[ℚ_[2]] Space n) {w : Space n}
    (h : ∀ k : ℕ, ∃ y ∈ M '' integralPoints n, w = (2 : ℚ_[2]) ^ k • y) : w = 0 := by
  have hz : ∀ i, M.symm w i = 0 := by
    intro i
    by_contra h0
    have hpos : 0 < ‖M.symm w i‖ := norm_pos_iff.mpr h0
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨_, ⟨z, hz, rfl⟩, hw⟩ := h k
    have : M.symm w i = (2 : ℚ_[2]) ^ k * z i := by
      rw [hw, map_smul, LinearEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
    rw [this, norm_mul, norm_two_pow] at hk
    have := hz i
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  have : M.symm w = 0 := funext hz
  simpa using congrArg M this

end Lattice

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  {𝒜 : RealizationClass} {w : RootNumbers}

def latticeMap {A : AbelianRealization F L} (f : Module.End ℚ_[2] (Space (2 * A.dimension)))
    (hf : ∀ x ∈ A.lattice, f x ∈ A.lattice) : A.lattice →+ A.lattice where
  toFun z := ⟨f z.1, hf z.1 z.2⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f a.1 b.1)

theorem commute_of_fullSpan {A : AbelianRealization F L} {E : WeierstrassCurve F}
    (hR : Realizes A E) (hT : ∀ g, ∀ x ∈ A.lattice, A.rep g x ∈ A.lattice) {m : ℕ}
    (hm : ∀ (k : ℕ) (f : torsion L E k →+ torsion L E k),
      2 ^ m • f ∈ AddSubgroup.closure (Set.range (torsionAction L E k)))
    (f g : Module.End ℚ_[2] (Space (2 * A.dimension))) (hf : ∀ x ∈ A.lattice, f x ∈ A.lattice)
    (hg : ∀ x ∈ A.lattice, g x ∈ A.lattice) (hfc : ∀ σ x, f (A.rep σ x) = A.rep σ (f x))
    (k : ℕ) (x : Space (2 * A.dimension)) (hx : x ∈ A.lattice) :
    ∃ y ∈ A.lattice, (2 : ℚ_[2]) ^ m • (f (g x) - g (f x)) = (2 : ℚ_[2]) ^ k • y := by
  obtain ⟨π, hsurj, hker, hcomp⟩ := hR.2.2 k
  let Tf := latticeMap f hf
  let Tg := latticeMap g hg
  have hk : ∀ Th : A.lattice →+ A.lattice, π.ker ≤ (π.comp Th).ker := by
    intro Th z hz
    obtain ⟨y, rfl⟩ := (hker z).mp hz
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, map_nsmul]
    exact (hker _).mpr ⟨Th y, rfl⟩
  let ind := fun Th : A.lattice →+ A.lattice => π.liftOfSurjective hsurj ⟨π.comp Th, hk Th⟩
  have hind : ∀ Th z, ind Th (π z) = π (Th z) := fun Th z =>
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z
  have hτ : ∀ σ, (ind Tf).comp (torsionAction L E k σ) = (torsionAction L E k σ).comp (ind Tf) := by
    intro σ
    refine AddMonoidHom.ext fun z => ?_
    obtain ⟨z0, rfl⟩ := hsurj z
    have h1 := hcomp σ z0 (hT σ z0 z0.2)
    have h2 := hcomp σ (Tf z0) (hT σ _ (Tf z0).2)
    simp only [AddMonoidHom.comp_apply]
    rw [← h1, hind, hind, ← h2]
    congr 1
    exact Subtype.ext (hfc σ z0)
  let C : AddSubgroup (torsion L E k →+ torsion L E k) :=
    { carrier := {h | (ind Tf).comp h = h.comp (ind Tf)}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *
        rw [AddMonoidHom.comp_add, AddMonoidHom.add_comp, ha, hb]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, AddMonoidHom.comp_zero, AddMonoidHom.zero_comp]
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        rw [AddMonoidHom.comp_neg, AddMonoidHom.neg_comp, ha] }
  have hcl : AddSubgroup.closure (Set.range (torsionAction L E k)) ≤ C :=
    (AddSubgroup.closure_le C).mpr (by rintro _ ⟨σ, rfl⟩; exact hτ σ)
  have h2m : (ind Tf).comp (2 ^ m • ind Tg) = (2 ^ m • ind Tg).comp (ind Tf) := hcl (hm k (ind Tg))
  let x' : A.lattice := ⟨x, hx⟩
  have he := DFunLike.congr_fun h2m (π x')
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.nsmul_apply, hind, ← map_nsmul π] at he
  rw [map_nsmul Tf] at he
  have he2 : π (2 ^ m • Tf (Tg x') - 2 ^ m • Tg (Tf x')) = 0 := by
    rw [map_sub, he, sub_self]
  obtain ⟨y, hy⟩ := (hker _).mp he2
  refine ⟨y, y.2, ?_⟩
  have := congrArg Subtype.val hy
  simp only [AddSubgroup.coe_sub, AddSubgroup.coe_nsmul] at this
  rw [smul_sub]
  simpa [← Nat.cast_smul_eq_nsmul ℚ_[2], Tf, Tg, latticeMap] using this

theorem not_complexMultiplication (hE : LatticeTheorems 𝒜 w) {A : AbelianRealization F L}
    (hA : A ∈ 𝒜 F L) {E : WeierstrassCurve F} [E.IsElliptic] (hR : Realizes A E)
    (hfs : HasFullSpan L E) : ¬ComplexMultiplication E := by
  rintro ⟨t, n0, hcm⟩
  obtain ⟨u, hu⟩ := (hE.ellipticEndomorphisms F L E A hA hR).2 t n0 hcm
  obtain ⟨m, hm⟩ := hfs
  have hTor := hE.torsion F L A hA
  obtain ⟨M, hM⟩ := hTor.1
  have hT : ∀ g, ∀ x ∈ A.lattice, A.rep g x ∈ A.lattice := hTor.2
  obtain ⟨j, hj⟩ := exists_pow_smul_mem _ hTor.1 (A.endAction u)
  let ψ := (2 : ℚ_[2]) ^ j • A.endAction u
  have hψT : ∀ x ∈ A.lattice, ψ x ∈ A.lattice := hj
  have hψc : ∀ σ x, ψ (A.rep σ x) = A.rep σ (ψ x) := fun σ x => by
    simp only [ψ, LinearMap.smul_apply, map_smul]
    rw [show A.endAction u (A.rep σ x) = A.rep σ (A.endAction u x) from
      LinearMap.congr_fun ((hE.equivariance F L A hA) u σ) x]
  have hlat : ∀ x, x ∈ A.lattice ↔ x ∈ M '' integralPoints (2 * A.dimension) := fun x => by
    rw [← hM]
    rfl
  let Eil := fun i l : Fin (2 * A.dimension) =>
    M.toLinearMap ∘ₗ matrixUnit i l ∘ₗ M.symm.toLinearMap
  have hET : ∀ i l, ∀ x ∈ A.lattice, Eil i l x ∈ A.lattice := by
    intro i l x hx
    rw [hlat] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨matrixUnit i l y, matrixUnit_integral i l hy, by simp [Eil]⟩
  have hcT : ∀ i l, ∀ x ∈ A.lattice, ψ (Eil i l x) = Eil i l (ψ x) := by
    intro i l x hx
    have h0 : (2 : ℚ_[2]) ^ m • (ψ (Eil i l x) - Eil i l (ψ x)) = 0 := by
      apply eq_zero_of_mem_pow M
      intro k
      obtain ⟨y, hy, hyeq⟩ := commute_of_fullSpan hR hT hm ψ (Eil i l) hψT (hET i l) hψc k x hx
      exact ⟨y, (hlat y).mp hy, hyeq⟩
    rw [smul_eq_zero] at h0
    exact sub_eq_zero.mp (h0.resolve_left (pow_ne_zero _ two_ne_zero))
  have hcV : ∀ i l x, ψ (Eil i l x) = Eil i l (ψ x) := by
    intro i l x
    obtain ⟨N, hN⟩ := exists_pow_smul_mem_image M x
    have := hcT i l _ ((hlat _).mpr hN)
    rw [map_smul, map_smul, map_smul, map_smul] at this
    exact smul_right_injective _ (pow_ne_zero N two_ne_zero) this
  obtain ⟨c, hc⟩ := eq_smul_of_commute (M.symm.toLinearMap ∘ₗ ψ ∘ₗ M.toLinearMap) fun i l x => by
    have := congrArg M.symm (hcV i l (M x))
    simpa [Eil] using this
  have hψ : ψ = c • 1 := LinearMap.ext fun x => by
    have := LinearMap.congr_fun hc (M.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.smul_apply, LinearMap.id_apply] at this
    have h3 : ψ x = c • x := by simpa using congrArg M this
    exact h3
  have hli := linearIndependent_endAction A (hE.faltings F L A hA) u hcm.1 hu
  obtain ⟨-, h2⟩ := LinearIndependent.pair_iff.mp hli (-c) ((2 : ℚ_[2]) ^ j) (by
    rw [neg_smul, ← hψ]
    abel)
  exact pow_ne_zero j two_ne_zero h2

end B0198.Twists
