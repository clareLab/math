module

public import B0198.Moment.Means.ReferencePrimeAgreement
public import B0198.RamifiedCharacters.Arithmetic.DecompositionByFrobenius

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField
open B0198.RamifiedCharacters (Binary Extension procyclicSubgroup)
open scoped Pointwise

def cocycleKernel {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M] (W : G → M)
    (hW : ∀ g h, W (g * h) = W g + g • W h) : Subgroup G where
  carrier := {g | W g = 0}
  one_mem' := by
    have e := hW 1 1
    rw [one_mul, one_smul] at e
    change W 1 = 0
    simpa using e
  mul_mem' := by
    intro g h hg hh
    change W (g * h) = 0
    rw [hW, hg, hh, smul_zero, add_zero]
  inv_mem' := by
    intro g hg
    change W g⁻¹ = 0
    have e := hW g g⁻¹
    have h1 : W 1 = 0 := by
      have e' := hW 1 1
      rw [one_mul, one_smul] at e'
      simpa using e'
    rw [mul_inv_cancel, h1, hg, zero_add] at e
    have := congrArg (fun x => g⁻¹ • x) e
    simpa using this.symm

variable {D : Datum}

theorem prefixCocycle_pow_four (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) {g : Gal(D.L/D.F)}
    (hg : g ∈ residueKernel (lowLattice_stable d)) : f (g ^ 4) = 0 := by
  have hη2 : ∀ i, η i (g ^ 2) = 0 := fun i => by
    rw [pow_two, hη]
    exact CharTwo.add_self_eq_zero _
  have hg2 : g ^ 2 ∈ residueKernel (lowLattice_stable d) := pow_mem hg 2
  have hres := (mem_residueKernel_iff (lowLattice_stable d) (g ^ 2)).mp hg2
  rw [show g ^ 4 = g ^ 2 * g ^ 2 by group, hf, prefixAction_of_trivial η hη2 hres]
  funext e
  exact residue_add_self _

theorem extensionAction_pow_four (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) {g : Gal(D.L/D.F)}
    (hg : g ∈ residueKernel (lowLattice_stable d)) (x : Extension (PrefixRing D d.lattice k)) :
    extensionAction d η f (g ^ 4) x = x := by
  refine extensionAction_of_trivial d η f (fun i => ?_) (pow_mem hg 4)
    (prefixCocycle_pow_four d η hη f hf hg) x
  rw [show g ^ 4 = g ^ 2 * g ^ 2 by group, hη, pow_two, hη]
  exact CharTwo.add_self_eq_zero _

theorem eq_on_decomposition_of_tame (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (htame : Local.TameGeneratorVanishing) (d : LowDatum D) {k : ℕ} (hk : 0 < k)
    {P : Fin k → PrimeIdeal D.F × PrimeIdeal D.F} {E : Set Gal(D.L/D.F)}
    {f : Gal(D.L/D.F) → PrefixRing D d.lattice k}
    (hf : PrefixProblem d E P (fun i => twistDifference d (P i).1 (P i).2) f)
    (hP : ∀ i, (P i).1 ∉ enlargedSet D ∧ (P i).2 ∉ enlargedSet D)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D)
    {Y Y' : Gal(D.L/D.F) → Extension (PrefixRing D d.lattice k)}
    (hYl : IsLocallyConstant Y) (hY'l : IsLocallyConstant Y')
    (hY : ∀ g h, Y (g * h) = Y g +
      extensionAction d (fun i => twistDifference d (P i).1 (P i).2) f g (Y h))
    (hY' : ∀ g h, Y' (g * h) = Y' g +
      extensionAction d (fun i => twistDifference d (P i).1 (P i).2) f g (Y' h))
    (hτ : Y (selTau D.L q) = Y' (selTau D.L q)) (hφ : Y (selPhi D.L q) = Y' (selPhi D.L q)) :
    ∀ g ∈ decomposition D.L (.inl q), Y g = Y' g := by
  have hη : ∀ i g h, twistDifference d (P i).1 (P i).2 (g * h) =
      twistDifference d (P i).1 (P i).2 g + twistDifference d (P i).1 (P i).2 h :=
    fun i => twistDifference_mul hsec hbig d (hP i).1 (hP i).2
  have hηl : ∀ i, IsLocallyConstant (twistDifference d (P i).1 (P i).2) :=
    fun i => isLocallyConstant_twistDifference hsec hbig d (hP i).1 (hP i).2
  let _ := extensionDistribAction d hk _ hη f hf.2.1
  have : Finite (Residue D d.lattice 1) := residue_finite (lowLattice_isStable d)
  have hodd := odd_of_not_mem_enlargedSet hbig hq
  have hS : q ∉ D.S := fun h => hq ((hbig D).1 h)
  have hopen : ∀ x : Extension (PrefixRing D d.lattice k),
      IsOpen (MulAction.stabilizer Gal(D.L/D.F) x : Set Gal(D.L/D.F)) := by
    intro x
    refine Subgroup.isOpen_mono (H₁ := prefixKernel d _ hη f hf.2.1) (fun g hg => ?_)
      (isOpen_prefixKernel d _ hη hηl f hf.2.1 hf.1)
    have hg' : g ∈ (residualField D d.lattice).fixingSubgroup ∧
        (∀ i, twistDifference d (P i).1 (P i).2 g = 0) ∧ f g = 0 := hg
    obtain ⟨h1, h2, h3⟩ := hg'
    rw [fixingSubgroup_residualField (lowLattice_isStable d)] at h1
    exact MulAction.mem_stabilizer_iff.mpr (extensionAction_of_trivial d _ f h2 h1 h3 x)
  have hWl : IsLocallyConstant (Y - Y') := IsLocallyConstant.comp₂ hYl hY'l fun a b => a - b
  have hW : ∀ g h, (Y - Y') (g * h) = (Y - Y') g + g • (Y - Y') h := fun g h => by
    change Y (g * h) - Y' (g * h) = (Y g - Y' g) + g • (Y h - Y' h)
    rw [hY g h, hY' g h, smul_sub]
    change _ = _ + (extensionAction d _ f g (Y h) - extensionAction d _ f g (Y' h))
    abel
  have hinert := (htame D.F D.L q hodd (selTau D.L q) (selTau_spec q hodd).1
    (selTau_spec q hodd).2 (Extension (PrefixRing D d.lattice k))
    (ZModModule.isAddPGroup 2 _) hopen (fun g hg => ⟨2, fun x => by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
      exact extensionAction_pow_four d _ hη f hf.2.1 (inertia_le_residueKernel d q hS g hg) x⟩)
    (Y - Y') hWl hW (by
      change Y (selTau D.L q) - Y' (selTau D.L q) = 0
      rw [hτ, sub_self])).1
  let H := cocycleKernel (Y - Y') hW
  have hφH : selPhi D.L q ∈ H := by
    change Y (selPhi D.L q) - Y' (selPhi D.L q) = 0
    rw [hφ, sub_self]
  have hclosed : IsClosed (H : Set Gal(D.L/D.F)) := hWl.isClosed_fiber 0
  have hproc : procyclicSubgroup (selPhi D.L q) ≤ H :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).mpr hφH) hclosed
  obtain ⟨hP₀, hl₀⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  intro g hg
  obtain ⟨s, hs, t, ht, rfl⟩ := (B0198.RamifiedCharacters.decomposition_by_frobenius D.F D.L q
    (primeAbove D.L q) hP₀ hl₀ (selPhi D.L q) (selPhi_spec q).1 g).mp hg
  have hst : s * t ∈ H := H.mul_mem (hinert s hs) (hproc ht)
  exact sub_eq_zero.mp hst

end B0198.Moment.Means
