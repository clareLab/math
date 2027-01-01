module

public import B0198.Moment.Means.TableCount
public import B0198.Moment.Means.Positions
public import B0198.Moment.Means.DecompositionCocycles
public import B0198.RamifiedCharacters.Core.LocalColumnLaws
public import B0198.RamifiedCharacters.Core.LevelFields
public import B0198.RamifiedCharacters.Core.LiftSets
public import B0198.RamifiedCharacters.Core.RepresentativeFiniteness
public import B0198.Moment.Cube.QuadraticBits

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField

variable {D : Datum}

section Twisted

variable {d : LowDatum D}

theorem twistedAction_mul_apply (m : ℕ) (a : SquareClass D.F) (g h : Gal(D.L/D.F))
    (x : Residue D d.lattice m) :
    twistedAction D d.lattice m a (g * h) x =
      twistedAction D d.lattice m a g (twistedAction D d.lattice m a h x) := by
  obtain ⟨y, rfl⟩ := B0198.Moment.exists_toResidue m x
  rw [B0198.Moment.twistedAction_toResidue (lowLattice_isStable d),
    B0198.Moment.twistedAction_toResidue (lowLattice_isStable d),
    B0198.Moment.twistedAction_toResidue (lowLattice_isStable d)]
  congr 1
  exact Subtype.ext (B0198.Moment.twist_mul a g h y)

theorem twistedAction_congr {m : ℕ} {a a' : SquareClass D.F} {g : Gal(D.L/D.F)}
    (h : quadraticBit D.L a g = quadraticBit D.L a' g) (x : Residue D d.lattice m) :
    twistedAction D d.lattice m a g x = twistedAction D d.lattice m a' g x := by
  unfold twistedAction
  rw [quadraticCharacter_eq_of_bit h]

def twistedRestrictionSet (d : LowDatum D) (m : ℕ) (v : Place D.F) :
    Set (decomposition D.L v → Residue D d.lattice m) :=
  {r | ∃ (a : SquareClass D.F) (θ : Gal(D.L/D.F) → Residue D d.lattice m), IsLocallyConstant θ ∧
    (∀ g h, θ (g * h) = θ g + twistedAction D d.lattice m a g (θ h)) ∧ r = fun g => θ g.1}

theorem isOpen_twistedStabilizer (d : LowDatum D) (m : ℕ) (a : SquareClass D.F)
    (p : PrimeIdeal D.F) (x : Residue D d.lattice m) :
    IsOpen {g : decomposition D.L (.inl p) | twistedAction D d.lattice m a g.1 x = x} := by
  set W : Set (decomposition D.L (.inl p)) := Subtype.val ⁻¹'
    ((reductionKernel (lowLattice_isStable d) m : Set Gal(D.L/D.F)) ∩
      {g | quadraticCharacter D.L a g = 1})
  have hW : IsOpen W := continuous_subtype_val.isOpen_preimage _
    ((isOpen_reductionKernel (lowLattice_isStable d) m).inter
      ((isLocallyConstant_quadraticCharacter a).isOpen_fiber 1))
  rw [isOpen_iff_forall_mem_open]
  intro s hs
  refine ⟨(fun g => s⁻¹ * g) ⁻¹' W, fun g hg => ?_,
    hW.preimage (continuous_const.mul continuous_id), ?_⟩
  · have hw := hg.1
    have hq := hg.2
    change twistedAction D d.lattice m a g.1 x = x
    have e : g.1 = s.1 * (s⁻¹ * g).1 := by
      change g.1 = s.1 * (s.1⁻¹ * g.1)
      group
    rw [e, twistedAction_mul_apply, twistedAction_eq_self (lowLattice_isStable d) hw hq]
    exact hs
  · change s⁻¹ * s ∈ W
    rw [inv_mul_cancel]
    exact ⟨Subgroup.one_mem _, map_one _⟩

theorem twistedRestrictionSet_finite (d : LowDatum D) (m : ℕ) (v : Place D.F) :
    (twistedRestrictionSet d (m + 1) v).Finite := by
  have : Finite (Residue D d.lattice (m + 1)) := residue_finite_succ (lowLattice_isStable d) m
  cases v with
  | inr w =>
    have := (finite_decomposition_infinite (L := D.L) w).1
    exact Set.toFinite _
  | inl p =>
    have hQ := finite_decompositionCocycles (L := D.L) p (M := ZMod 2) (N := 1)
      (fun x => by fin_cases x <;> rfl) (fun _ => AddMonoidHom.id _) (fun _ => rfl)
      (fun x => by simp)
    let rep : (decomposition D.L (.inl p) → ZMod 2) → SquareClass D.F := fun χ =>
      Classical.epsilon fun a => (fun g : decomposition D.L (.inl p) => quadraticBit D.L a g.1) = χ
    let act : SquareClass D.F → decomposition D.L (.inl p) →
        Residue D d.lattice (m + 1) →+ Residue D d.lattice (m + 1) := fun a g =>
      AddMonoidHom.mk' (twistedAction D d.lattice (m + 1) a g.1)
        (twistedAction_add (lowLattice_isStable d) (m + 1) a g.1)
    have hfin : ∀ a, {z : decomposition D.L (.inl p) → Residue D d.lattice (m + 1) |
        IsLocallyConstant z ∧ ∀ g h, z (g * h) = z g + act a g (z h)}.Finite := fun a =>
      finite_decompositionCocycles p (N := m + 1) (fun x => by
          rw [← Nat.cast_smul_eq_nsmul (ZMod (2 ^ (m + 1))) (2 ^ (m + 1)) x, ZMod.natCast_self,
            zero_smul])
        (act a) (fun x => B0198.Moment.twistedAction_one d (m + 1) a x)
        (fun x => isOpen_twistedStabilizer d (m + 1) a p x)
    refine (hQ.biUnion fun χ _ => hfin (rep χ)).subset ?_
    rintro _ ⟨a, θ, hθ, hθm, rfl⟩
    have hχ : (fun g : decomposition D.L (.inl p) => quadraticBit D.L a g.1) ∈
        {z : decomposition D.L (.inl p) → ZMod 2 | IsLocallyConstant z ∧
          ∀ g h, z (g * h) = z g + (AddMonoidHom.id (ZMod 2)) (z h)} :=
      ⟨(isLocallyConstant_quadraticBit a).comp_continuous continuous_subtype_val,
        fun g h => quadraticBit_mul a g.1 h.1⟩
    refine Set.mem_biUnion hχ ⟨hθ.comp_continuous continuous_subtype_val, fun g h => ?_⟩
    have hrep : (fun g : decomposition D.L (.inl p) => quadraticBit D.L (rep _) g.1) =
        fun g => quadraticBit D.L a g.1 :=
      Classical.epsilon_spec (p := fun a' => (fun g : decomposition D.L (.inl p) =>
        quadraticBit D.L a' g.1) = fun g => quadraticBit D.L a g.1) ⟨a, rfl⟩
    change θ (g.1 * h.1) = θ g.1 + twistedAction D d.lattice (m + 1) (rep _) g.1 (θ h.1)
    rw [hθm, twistedAction_congr (congrFun hrep g)]

end Twisted

section Inactive

def inactiveWitness (d : LowDatum D) (m : ℕ) (a : SquareClass D.F)
    (θ : Gal(D.L/D.F) → Residue D d.lattice m) (q : PrimeIdeal D.F) : Space D.n :=
  Classical.epsilon fun y : Space D.n => ∃ hL : ∀ g : decomposition D.L (.inl q),
      B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 y - y ∈ Lat D d.lattice,
      ∀ g : decomposition D.L (.inl q), θ g.1 = toResidue D d.lattice m ⟨_, hL g⟩

open scoped Classical in
def inactiveColour (d : LowDatum D) (m : ℕ) (a : SquareClass D.F)
    (θ : Gal(D.L/D.F) → Residue D d.lattice m) (q : PrimeIdeal D.F) :
    Residue D d.lattice (m + 1) × ZMod 2 :=
  (if h : (2 : ℚ_[2]) • inactiveWitness d m a θ q ∈ Lat D d.lattice then
    toResidue D d.lattice (m + 1) ⟨_, h⟩ else 0, quadraticBit D.L a (selPhi D.L q))

theorem inactiveWitness_spec {d : LowDatum D} {m : ℕ} {a : SquareClass D.F}
    {θ : Gal(D.L/D.F) → Residue D d.lattice m} (hθ : θ ∈ representatives d m a)
    {q : PrimeIdeal D.F} (hqS : q ∉ D.S) :
    ∃ hL : ∀ g : decomposition D.L (.inl q), B0198.Twists.twist D.ρ (quadraticCharacter D.L a)
        g.1 (inactiveWitness d m a θ q) - inactiveWitness d m a θ q ∈ Lat D d.lattice,
      ∀ g : decomposition D.L (.inl q), θ g.1 = toResidue D d.lattice m ⟨_, hL g⟩ :=
  Classical.epsilon_spec (coboundary_of_mem_localAllowed (v := .inl q) (fun h => hqS h)
    (hθ.2.2 (.inl q)))

theorem two_smul_inactiveWitness {d : LowDatum D} {m : ℕ} {a : SquareClass D.F}
    {θ : Gal(D.L/D.F) → Residue D d.lattice m} (hθ : θ ∈ representatives d m a)
    {q : PrimeIdeal D.F} (hqS : q ∉ D.S) (hodd : (2 : 𝓞 D.F) ∉ q.asIdeal)
    (hτ : quadraticCharacter D.L a (selTau D.L q) = -1) :
    (2 : ℚ_[2]) • inactiveWitness d m a θ q ∈ Lat D d.lattice := by
  obtain ⟨hL, -⟩ := inactiveWitness_spec hθ hqS
  have hτI := (selTau_spec (L := D.L) q hodd).1
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hρ : D.ρ (selTau D.L q) = 1 := D.unram q hqS _ over.1 over.2 _ hτI
  have h := hL ⟨selTau D.L q, Ideal.inertia_le_stabilizer _ hτI⟩
  have e : B0198.Twists.twist D.ρ (quadraticCharacter D.L a) (selTau D.L q)
      (inactiveWitness d m a θ q) - inactiveWitness d m a θ q =
        -((2 : ℚ_[2]) • inactiveWitness d m a θ q) := by
    simp only [B0198.Twists.twist, LinearMap.smul_apply, hρ, hτ, one_apply_eq_self,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul]
    rw [two_smul]
    abel
  rw [e] at h
  exact neg_mem_iff.mp h

theorem bit_eq_on_decomposition (htame : Local.TameGeneratorVanishing) {a a' : SquareClass D.F}
    {q : PrimeIdeal D.F} (hodd : (2 : 𝓞 D.F) ∉ q.asIdeal)
    (hφ : quadraticBit D.L a (selPhi D.L q) = quadraticBit D.L a' (selPhi D.L q))
    (hτ : quadraticBit D.L a (selTau D.L q) = quadraticBit D.L a' (selTau D.L q)) :
    ∀ g ∈ decomposition D.L (.inl q), quadraticBit D.L a g = quadraticBit D.L a' g := by
  have hlc : IsLocallyConstant fun g => quadraticBit D.L a g - quadraticBit D.L a' g :=
    (isLocallyConstant_quadraticBit a).comp₂ (isLocallyConstant_quadraticBit a') (· - ·)
  have hadd : ∀ g h : Gal(D.L/D.F), quadraticBit D.L a (g * h) - quadraticBit D.L a' (g * h) =
      (quadraticBit D.L a g - quadraticBit D.L a' g) +
        (quadraticBit D.L a h - quadraticBit D.L a' h) := by
    intro g h
    rw [quadraticBit_mul, quadraticBit_mul]
    ring
  have h0 : quadraticBit D.L a (selTau D.L q) - quadraticBit D.L a' (selTau D.L q) = 0 := by
    rw [hτ, sub_self]
  have hin := homomorphism_inertia_eq_zero htame D.F D.L q hodd (selTau_spec q hodd).1
    (selTau_spec q hodd).2 _ hlc hadd h0
  intro g hg
  have := cocycle_eq_zero_on_decomposition (fun _ => AddMonoidHom.id (ZMod 2)) (fun _ => rfl) q
    _ hlc hadd hin (by rw [hφ, sub_self]) g hg
  exact sub_eq_zero.mp this

theorem inactive_eq {d : LowDatum D} {m : ℕ} {a a' : SquareClass D.F}
    {θ θ' : Gal(D.L/D.F) → Residue D d.lattice m} (hθ : θ ∈ representatives d m a)
    (hθ' : θ' ∈ representatives d m a') {q : PrimeIdeal D.F} (hqS : q ∉ D.S)
    (hodd : (2 : 𝓞 D.F) ∉ q.asIdeal) (hτ : quadraticCharacter D.L a (selTau D.L q) = -1)
    (hτ' : quadraticCharacter D.L a' (selTau D.L q) = -1)
    (hψ : ∀ g ∈ decomposition D.L (.inl q), quadraticBit D.L a g = quadraticBit D.L a' g)
    (hcol : (inactiveColour d m a θ q).1 = (inactiveColour d m a' θ' q).1) :
    ∀ g ∈ decomposition D.L (.inl q), θ g = θ' g := by
  obtain ⟨hL, hy⟩ := inactiveWitness_spec hθ hqS
  obtain ⟨hL', hy'⟩ := inactiveWitness_spec hθ' hqS
  have h2 := two_smul_inactiveWitness hθ hqS hodd hτ
  have h2' := two_smul_inactiveWitness hθ' hqS hodd hτ'
  set y := inactiveWitness d m a θ q
  set y' := inactiveWitness d m a' θ' q
  unfold inactiveColour at hcol
  rw [dite_eq_left h2, dite_eq_left h2'] at hcol
  obtain ⟨z, hz, ez⟩ := (B0198.Moment.mem_scaled_iff (m + 1) _).mp
    ((B0198.Moment.toResidue_eq_iff (m + 1) _ _).mp hcol)
  have ey : y' - y = (2 : ℚ_[2]) ^ m • z := by
    have e2 : (2 : ℚ_[2]) • (y' - y) = (2 : ℚ_[2]) • ((2 : ℚ_[2]) ^ m • z) := by
      rw [smul_sub, smul_smul, ← pow_succ']
      exact ez
    exact smul_right_injective _ two_ne_zero e2
  intro g hg
  have hy1 := hy ⟨g, hg⟩
  have hy2 := hy' ⟨g, hg⟩
  rw [hy1, hy2, B0198.Moment.toResidue_eq_iff, B0198.Moment.mem_scaled_iff]
  have htw : B0198.Twists.twist D.ρ (quadraticCharacter D.L a') g =
      B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g := by
    simp only [B0198.Twists.twist, quadraticCharacter_eq_of_bit (hψ g hg)]
  refine ⟨B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g z - z,
    sub_mem (twist_mem_lat (lowLattice_isStable d) a g hz) hz, ?_⟩
  change B0198.Twists.twist D.ρ (quadraticCharacter D.L a') g y' - y' -
    (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g y - y) = _
  rw [htw]
  have e3 : B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g y' - y' -
      (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g y - y) =
        B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g (y' - y) - (y' - y) := by
    rw [map_sub]
    abel
  rw [e3, ey, map_smul, smul_sub]

end Inactive

end B0198.Moment.Means
