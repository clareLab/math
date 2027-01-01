module

public import B0198.RamifiedCharacters.Arithmetic.PrescribedInertia
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  {p : PrimeIdeal F} {P : Ideal (𝓞 L)}

local notation "D" => MulAction.stabilizer Gal(L/F) P

omit [NumberField F] [IsAlgClosure F L] in
theorem frobenius_difference {q : ℕ} (y z : D)
    (hy : ∀ a : 𝓞 L, y.val • a - a ^ q ∈ P)
    (hz : ∀ a : 𝓞 L, z.val • a - a ^ q ∈ P) :
    (y * z⁻¹).val ∈ P.inertia Gal(L/F) := by
  apply Ideal.mem_inertia.mpr
  intro a
  change y.val • (z.val⁻¹ • a) - a ∈ P
  simpa only [smul_inv_smul, sub_sub_sub_cancel_right] using
    P.sub_mem (hy (z.val⁻¹ • a)) (hz (z.val⁻¹ • a))

theorem inertia_values (odd : (2 : 𝓞 F) ∉ p.asIdeal) (pr : P.IsPrime)
    (lies : P.LiesOver p.asIdeal) (x : D) (hx : x.val ∈ P.inertia Gal(L/F))
    (mx : ∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z)
    (f : D → Binary) (cf : IsLocallyConstant f)
    (hf : ∀ g h : D, g.val ∈ P.inertia Gal(L/F) → f (g * h) = f g + f h)
    (g : D) (hg : g.val ∈ P.inertia Gal(L/F)) (ng : f g ≠ 0) : f x = 1 := by
  let I := P.inertia Gal(L/F)
  let i : I → D := fun a => ⟨a.val, Ideal.inertia_le_stabilizer _ a.property⟩
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  exact inertia_character_value p P odd pr lies ⟨x.val, hx⟩ mx (f ∘ i)
    (fun s t => hf (i s) (i t) s.property) (cf.comp_continuous ci) ⟨⟨g.val, hg⟩, ng⟩

theorem inertia_pairing (odd : (2 : 𝓞 F) ∉ p.asIdeal) (pr : P.IsPrime)
    (lies : P.LiesOver p.asIdeal) (x y t s : D)
    (hx : x.val ∈ P.inertia Gal(L/F)) (ht : t.val ∈ P.inertia Gal(L/F))
    (mx : ∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z)
    (mt : ∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ t.val z ≠ z)
    (hs : (y * s⁻¹).val ∈ P.inertia Gal(L/F))
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [DistribMulAction D M] [DistribMulAction D N]
    (um : ∀ g : D, g.val ∈ P.inertia Gal(L/F) → ∀ m : M, g • m = m)
    (un : ∀ g : D, g.val ∈ P.inertia Gal(L/F) → ∀ z : N, g • z = z)
    (B : M →+ N →+ Binary) (c : D → M) (d : D → N)
    (cc : IsLocallyConstant c) (cd : IsLocallyConstant d)
    (hc : ∀ g h, c (g * h) = c g + g • c h) (hd : ∀ g h, d (g * h) = d g + g • d h)
    (n : ℕ) :
    B (c y) (d x) + B (c x) (d y) + n • B (c x) (d x) =
    B (c s) (d t) + B (c t) (d s) + n • B (c t) (d t) := by
  have eq (f : D → Binary) (cf : IsLocallyConstant f)
      (hf : ∀ g h : D, g.val ∈ P.inertia Gal(L/F) → f (g * h) = f g + f h) :
      f x = f t := by
    apply (binary_eq _ _).mpr
    constructor
    · intro h
      by_contra ne
      exact zero_ne_one (h.symm.trans (inertia_values odd pr lies x hx mx f cf hf t ht ne))
    · intro h
      by_contra ne
      exact zero_ne_one (h.symm.trans (inertia_values odd pr lies t ht mt f cf hf x hx ne))
  have left (a : N) : B (c x) a = B (c t) a := by
    apply eq (fun g => B (c g) a) (cc.comp fun m => B m a)
    intro g h hg
    rw [hc, um g hg, map_add, AddMonoidHom.add_apply]
  have right (a : M) : B a (d x) = B a (d t) := by
    apply eq (fun g => B a (d g)) (cd.comp (B a))
    intro g h hg
    rw [hd, un g hg, map_add]
  let f (g : D) := B (c g) (d t) + B (c t) (d g)
  have cf : IsLocallyConstant f := cc.comp₂ cd fun m a => B m (d t) + B (c t) a
  have hf (g h : D) (hg : g.val ∈ P.inertia Gal(L/F)) : f (g * h) = f g + f h := by
    unfold f
    rw [hc, hd, um g hg, un g hg, map_add, AddMonoidHom.add_apply, map_add, add_add_add_comm]
  have z : f (y * s⁻¹) = 0 := by
    by_contra ne
    have e := inertia_values odd pr lies t ht mt f cf hf _ hs ne
    exact (by decide : ∀ a : Binary, a + a ≠ 1) _ e
  have h := hf (y * s⁻¹) s hs
  rw [inv_mul_cancel_right, z, zero_add] at h
  rw [right, left, left, right]
  exact congrArg (· + n • B (c t) (d t)) h

end B0198.RamifiedCharacters
