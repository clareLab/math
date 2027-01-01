module

public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCoboundary
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteFrobenius
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedSquareRoot
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField Topology Filter B0198.Twists
open scoped Pointwise

theorem primeAbove_spec {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : PrimeIdeal F) :
    (primeAbove L p).IsPrime ∧ (primeAbove L p).LiesOver p.asIdeal := by
  obtain ⟨Q, hQ⟩ := (inferInstance : Nonempty (p.asIdeal.primesOver (𝓞 L)))
  exact Classical.epsilon_spec (p := fun P : Ideal (𝓞 L) => P.IsPrime ∧ P.LiesOver p.asIdeal)
    ⟨Q, hQ⟩

open scoped Classical in
theorem quadraticCharacter_smul {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] {n : ℕ} (ρ : Representation ℚ_[2] Gal(L/F) (Space n))
    (a : SquareClass F) (g : Gal(L/F)) :
    B0198.Twists.twist ρ (quadraticCharacter L a) g =
      (if g (squareRoot L a) = squareRoot L a then (1 : ℚ_[2]) else -1) • ρ g := by
  unfold B0198.Twists.twist
  change (((if g (squareRoot L a) = squareRoot L a then 1 else -1 : ℤˣ) : ℤ) : ℚ_[2]) • ρ g = _
  split_ifs <;> simp

open scoped Classical in
theorem continuous_squareRoot_sign {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (a : SquareClass F) :
    Continuous fun g : Gal(L/F) =>
      if g (squareRoot L a) = squareRoot L a then (1 : ℚ_[2]) else -1 := by
  set z := squareRoot L a
  have open_stabilizer :
      IsOpen ((MulAction.stabilizer Gal(L/F) z : Subgroup Gal(L/F)) : Set Gal(L/F)) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    apply (krullTopology_mem_nhds_one_iff F L _).mpr
    refine ⟨IntermediateField.adjoin F {z},
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) z),
      fun g hg => ?_⟩
    have := (IntermediateField.mem_fixingSubgroup_iff _ g).mp hg z
      (IntermediateField.mem_adjoin_simple_self F z)
    exact MulAction.mem_stabilizer_iff.mpr this
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have ev : ∀ᶠ g' in 𝓝 g, g⁻¹ * g' ∈ MulAction.stabilizer Gal(L/F) z :=
    Filter.Tendsto.eventually ((continuous_const.mul continuous_id).tendsto g)
      (open_stabilizer.mem_nhds (by simp))
  filter_upwards [ev] with g' hg'
  have e : g' z = g z := by
    have h := MulAction.mem_stabilizer_iff.mp hg'
    rw [mul_smul, inv_smul_eq_iff] at h
    simpa [AlgEquiv.smul_def] using h
  simp [e]

theorem unramified_local_condition : Statements.UnramifiedLocalCondition := by
  classical
  intro F L _ _ _ _ _ n ρ S a p cont unram signs hpS odd even u
  have over := primeAbove_spec (L := L) p
  obtain ⟨φ, hφ⟩ := absolute_frobenius F L p (primeAbove L p) over.1 over.2
  set z := squareRoot L a
  let σ : Gal(L/F) → Space n →ₗ[ℚ_[2]] Space n := B0198.Twists.twist ρ (quadraticCharacter L a)
  have σapp : ∀ g y, σ g y = (if g z = z then (1 : ℚ_[2]) else -1) • ρ g y := by
    intro g y
    change B0198.Twists.twist ρ (quadraticCharacter L a) g y = _
    rw [quadraticCharacter_smul]
    rfl
  have h1 : ∀ y, σ 1 y = y := by
    intro y
    rw [σapp]
    simp
  have hmul : ∀ g h y, σ (g * h) y = σ g (σ h y) := by
    intro g h y
    change B0198.Twists.twist ρ (quadraticCharacter L a) (g * h) y =
      B0198.Twists.twist ρ (quadraticCharacter L a) g
        (B0198.Twists.twist ρ (quadraticCharacter L a) h y)
    unfold B0198.Twists.twist
    simp only [map_mul, Units.val_mul, Int.cast_mul, mul_smul, LinearMap.smul_apply,
      mul_apply_eq_comp, map_smul]
    exact smul_comm _ _ _
  have hcont : ∀ y, Continuous fun g => σ g y := by
    intro y
    have e : (fun g => σ g y) =
        fun g => (if g z = z then (1 : ℚ_[2]) else -1) • ρ g y := funext fun g => σapp g y
    rw [e]
    exact (continuous_squareRoot_sign a).smul
      (cont.comp (continuous_id.prodMk continuous_const))
  have htriv : ∀ g ∈ (primeAbove L p).inertia Gal(L/F), ∀ y, σ g y = y := by
    intro g hg y
    have fixed := unramified_square_root F L p (primeAbove L p) odd over.1 over.2
      (Quotient.out a) even z (squareRoot_sq L a) g hg
    rw [σapp, ite_eq_left_of_eq_true _ _ (eq_true fixed), one_smul,
      unram p hpS _ over.1 over.2 g hg]
    rfl
  have hfix : ∀ y, σ φ y = y → y = 0 := by
    intro y hy
    rw [σapp] at hy
    apply signs p hpS _ over.1 over.2 φ hφ y
    split_ifs at hy with h
    · left
      simpa using hy
    · right
      have e : -(ρ φ y) = y := by simpa using hy
      exact neg_eq_iff_eq_neg.mp e
  have key := unramified_coboundary F L p (primeAbove L p) over.1 over.2 φ hφ σ h1 hmul hcont
    htriv hfix (fun g => u.1 g) (u.2.1.comp continuous_subtype_val) (fun g h => u.2.2 g h)
  have loc : restrictionH1 (decomposition L (.inl p)) (B0198.Twists.twist ρ
      (quadraticCharacter L a)) (localTwist L ρ (.inl p)
        ((quadraticCharacter L a).comp (decomposition L (.inl p)).subtype))
      (fun _ => rfl) (Submodule.Quotient.mk u) = 0 ↔
      ∃ x, ∀ g : MulAction.stabilizer Gal(L/F) (primeAbove L p), u.1 g = σ g.1 x - x := by
    unfold restrictionH1
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  rw [loc]
  exact key.trans ⟨fun h g hg => h ⟨g, Ideal.inertia_le_stabilizer _ hg⟩ hg,
    fun h g hg => h g.1 hg⟩

end B0198.RamifiedCharacters
