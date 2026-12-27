module

public import B0163.Projective.StableType
public import Mathlib.Algebra.Group.Pi.Hom

@[expose] public section

namespace B0163

open Matrix Statements

variable {G : Type*} [Group G] {k : ℕ}

structure BlockAction (N : Subgroup G) (α : NormalisedCocycle G) (d : Fin k → ℕ) where
  pos : ∀ i, 0 < d i
  ψ : G → BlockAlgebra d ≃ₐ[ℂ] BlockAlgebra d
  ψ_mul : ∀ g l b, ψ (g * l) b = ψ g (ψ l b)
  R : G → (BlockAlgebra d)ˣ
  R_mul : ∀ n ∈ N, ∀ n' ∈ N, (R n : BlockAlgebra d) * R n' =
    ((α.α n n' : ℂˣ) : ℂ) • (R (n * n') : BlockAlgebra d)
  ψ_inner : ∀ n ∈ N, ∀ b, ψ n b = (R n : BlockAlgebra d) * b * ((R n)⁻¹ : (BlockAlgebra d)ˣ)
  ψ_R : ∀ g, ∀ n ∈ N, ψ g (R n) =
    ((conjugateScalar α g n : ℂˣ) : ℂ) • (R (g * n * g⁻¹) : BlockAlgebra d)

namespace BlockAction

variable {N : Subgroup G} {α : NormalisedCocycle G} {d : Fin k → ℕ} (A : BlockAction N α d)

theorem ψ_one (b : BlockAlgebra d) : A.ψ 1 b = b := by
  set x := (A.ψ 1).symm b
  calc A.ψ 1 b = A.ψ 1 (A.ψ 1 x) := by rw [AlgEquiv.apply_symm_apply]
    _ = A.ψ (1 * 1) x := (A.ψ_mul 1 1 x).symm
    _ = b := by rw [mul_one, AlgEquiv.apply_symm_apply]

theorem exists_perm (g : G) (i : Fin k) : ∃ j, A.ψ g (blockUnit i) = blockUnit j :=
  exists_blockUnit_eq (A.ψ g) (fun i => (A.pos i).ne') i

noncomputable def perm (g : G) (i : Fin k) : Fin k := Classical.choose (A.exists_perm g i)

theorem ψ_blockUnit (g : G) (i : Fin k) : A.ψ g (blockUnit i) = blockUnit (A.perm g i) :=
  Classical.choose_spec (A.exists_perm g i)

omit A in
theorem blockUnit_injective (hd : ∀ i, 0 < d i) :
    Function.Injective (blockUnit : Fin k → BlockAlgebra d) := by
  intro i j h
  by_contra hij
  have h1 := congrFun h i
  simp only [blockUnit, Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
  have : Nonempty (Fin (d i)) := ⟨⟨0, hd i⟩⟩
  exact one_ne_zero h1

theorem perm_mul (g l : G) (i : Fin k) : A.perm (g * l) i = A.perm g (A.perm l i) := by
  apply blockUnit_injective A.pos
  rw [← ψ_blockUnit, A.ψ_mul, ψ_blockUnit, ψ_blockUnit]

theorem perm_one (i : Fin k) : A.perm 1 i = i := by
  apply blockUnit_injective A.pos
  rw [← ψ_blockUnit, A.ψ_one]

theorem perm_injective (g : G) : Function.Injective (A.perm g) := by
  intro i j h
  have := congrArg (A.perm g⁻¹) h
  rwa [← perm_mul, ← perm_mul, inv_mul_cancel, perm_one, perm_one] at this

theorem blockUnit_comm (i : Fin k) (x : BlockAlgebra d) : blockUnit i * x = x * blockUnit i := by
  rw [blockUnit_mul, mul_blockUnit]

theorem perm_of_mem {n : G} (hn : n ∈ N) (i : Fin k) : A.perm n i = i := by
  apply blockUnit_injective A.pos
  rw [← ψ_blockUnit, A.ψ_inner n hn, ← blockUnit_comm, mul_assoc, Units.mul_inv, mul_one]

def stabiliser (B : Fin k) : Subgroup G where
  carrier := {g | A.perm g B = B}
  mul_mem' {g l} hg hl := by
    simp only [Set.mem_ofPred_eq] at *
    rw [A.perm_mul, hl, hg]
  one_mem' := A.perm_one B
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← hg]
    rw [← A.perm_mul, inv_mul_cancel, A.perm_one]

theorem mem_stabiliser {B : Fin k} {g : G} : g ∈ A.stabiliser B ↔ A.perm g B = B := Iff.rfl

theorem le_stabiliser (B : Fin k) : N ≤ A.stabiliser B := fun _ hn => A.perm_of_mem hn B

theorem ψ_eq_single_of_perm (g : G) (i : Fin k) (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    A.ψ g (Pi.single i M) = Pi.single (A.perm g i) (A.ψ g (Pi.single i M) (A.perm g i)) :=
  image_single_eq (A.ψ g) i _ (A.ψ_blockUnit g i) M

theorem ψ_apply_eq {g : G} {B : Fin k} (hg : A.perm g B = B) (b : BlockAlgebra d) :
    A.ψ g b B = A.ψ g (Pi.single B (b B)) B := by
  have hb : b = Pi.single B (b B) + (1 - blockUnit B) * b := by
    rw [sub_mul, one_mul, blockUnit_mul]
    abel
  have hc : A.ψ g ((1 - blockUnit B) * b) B = 0 := by
    rw [map_mul, map_sub, map_one, A.ψ_blockUnit, hg, Pi.mul_apply, Pi.sub_apply, Pi.one_apply,
      blockUnit, Pi.single_eq_same, sub_self, Matrix.zero_mul]
  conv_lhs => rw [hb]
  rw [map_add, Pi.add_apply, hc, add_zero]

noncomputable def blockHom {g : G} {B : Fin k} (hg : A.perm g B = B) :
    Matrix (Fin (d B)) (Fin (d B)) ℂ →ₐ[ℂ] Matrix (Fin (d B)) (Fin (d B)) ℂ where
  toFun M := A.ψ g (Pi.single B M) B
  map_one' := by
    change A.ψ g (blockUnit B) B = 1
    rw [A.ψ_blockUnit, hg, blockUnit, Pi.single_eq_same]
  map_mul' M M' := by
    change A.ψ g (Pi.single B (M * M')) B = A.ψ g (Pi.single B M) B * A.ψ g (Pi.single B M') B
    have e : (Pi.single B (M * M') : BlockAlgebra d) = Pi.single B M * Pi.single B M' := by
      funext j
      by_cases hj : j = B
      · subst hj
        simp
      · simp [Pi.single_eq_of_ne hj]
    rw [e, map_mul, Pi.mul_apply]
  map_zero' := by
    change A.ψ g (Pi.single B 0) B = 0
    rw [Pi.single_zero, map_zero, Pi.zero_apply]
  map_add' M M' := by
    change A.ψ g (Pi.single B (M + M')) B = A.ψ g (Pi.single B M) B + A.ψ g (Pi.single B M') B
    rw [Pi.single_add, map_add, Pi.add_apply]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Pi.single_smul, map_smul, Pi.smul_apply,
      show (Pi.single B (1 : Matrix (Fin (d B)) (Fin (d B)) ℂ) : BlockAlgebra d) = blockUnit B
        from rfl, A.ψ_blockUnit, hg, blockUnit, Pi.single_eq_same]

theorem blockHom_apply {g : G} {B : Fin k} (hg : A.perm g B = B) (M : Matrix (Fin (d B))
    (Fin (d B)) ℂ) : A.blockHom hg M = A.ψ g (Pi.single B M) B :=
  rfl

open Classical in
noncomputable def blockConj (B : Fin k) (g : G) :
    Matrix (Fin (d B)) (Fin (d B)) ℂ →ₐ[ℂ] Matrix (Fin (d B)) (Fin (d B)) ℂ :=
  if hg : A.perm g B = B then A.blockHom hg else AlgHom.id ℂ _

theorem blockConj_apply {B : Fin k} {g : G} (hg : A.perm g B = B) (M : Matrix (Fin (d B))
    (Fin (d B)) ℂ) : A.blockConj B g M = A.ψ g (Pi.single B M) B := by
  rw [blockConj, dite_eq_left hg, blockHom_apply]

def blockUnits (B : Fin k) (g : G) : GL (Fin (d B)) ℂ :=
  Units.map (Pi.evalMonoidHom (fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ) B) (A.R g)

theorem blockUnits_val (B : Fin k) (g : G) :
    (A.blockUnits B g : Matrix (Fin (d B)) (Fin (d B)) ℂ) = (A.R g : BlockAlgebra d) B :=
  rfl

theorem blockUnits_inv_val (B : Fin k) (g : G) :
    (((A.blockUnits B g)⁻¹ : GL (Fin (d B)) ℂ) : Matrix (Fin (d B)) (Fin (d B)) ℂ) =
      (((A.R g)⁻¹ : (BlockAlgebra d)ˣ) : BlockAlgebra d) B :=
  rfl

noncomputable def invariantBlock (B : Fin k) :
    InvariantBlock N α (A.stabiliser B) (d B) where
  le := A.le_stabiliser B
  pos := A.pos B
  θ := A.blockConj B
  θ_mul g hg l hl M := by
    rw [A.blockConj_apply ((A.stabiliser B).mul_mem hg hl), A.blockConj_apply hg,
      A.blockConj_apply hl, A.ψ_mul, A.ψ_apply_eq hg]
  R := A.blockUnits B
  R_mul n hn n' hn' := by
    rw [blockUnits_val, blockUnits_val, blockUnits_val, ← Pi.mul_apply, A.R_mul n hn n' hn',
      Pi.smul_apply]
  θ_inner n hn M := by
    rw [A.blockConj_apply (A.perm_of_mem hn B), A.ψ_inner n hn, blockUnits_val,
      blockUnits_inv_val, Pi.mul_apply, Pi.mul_apply, Pi.single_eq_same]
  θ_R g hg n hn := by
    rw [A.blockConj_apply hg, blockUnits_val, blockUnits_val, ← A.ψ_apply_eq hg, A.ψ_R g n hn,
      Pi.smul_apply]

theorem invariantBlock_θ {B : Fin k} {g : G} (hg : g ∈ A.stabiliser B) (M : Matrix (Fin (d B))
    (Fin (d B)) ℂ) : (A.invariantBlock B).θ g M = A.ψ g (Pi.single B M) B :=
  A.blockConj_apply hg M

theorem invariantBlock_R (B : Fin k) (g : G) :
    ((A.invariantBlock B).R g : Matrix (Fin (d B)) (Fin (d B)) ℂ) = (A.R g : BlockAlgebra d) B :=
  rfl

end BlockAction

end B0163
