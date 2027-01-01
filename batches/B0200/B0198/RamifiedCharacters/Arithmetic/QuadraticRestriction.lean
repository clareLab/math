module

public import B0198.RamifiedCharacters.Arithmetic.DecompositionCohomology
public import B0198.RamifiedCharacters.Arithmetic.InertiaPairing
public import B0198.RamifiedCharacters.Arithmetic.NonsquareResidues
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  {p : PrimeIdeal F} {P : Ideal (𝓞 L)}

local notation "D" => MulAction.stabilizer Gal(L/F) P

theorem unramified_character_zero (pr : P.IsPrime) (lies : P.LiesOver p.asIdeal)
    (y : D) (act : ∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P)
    (v : D → Binary) (cv : IsLocallyConstant v) (hv : ∀ g h, v (g * h) = v g + v h)
    (unr : ∀ g : D, g.val ∈ P.inertia Gal(L/F) → v g = 0) (vy : v y = 0) (g : D) :
    v g = 0 := by
  have : CompactSpace D := isCompact_iff_compactSpace.mp
    (decomposition_closed (F := F) P).isCompact
  obtain ⟨s, hs, t, ht, eq⟩ :=
    (decomposition_by_frobenius F L p P pr lies y.val act g.val).mp g.property
  have e := procyclic_image (D).subtype continuous_subtype_val y
  obtain ⟨b, hb, eb⟩ : t ∈ (D).subtype '' (procyclicSubgroup y : Set D) := e.symm ▸ ht
  let a : D := ⟨s, Ideal.inertia_le_stabilizer _ hs⟩
  have ab : g = a * b := Subtype.ext (eq.trans (congrArg (s * ·) eb.symm))
  have cl : IsClosed {z : D | v z = 0} := isOpen_compl_iff.mp (cv {x | x ≠ 0})
  have sub : (procyclicSubgroup y : Set D) ⊆ {z : D | v z = 0} := by
    rw [procyclic_closure]
    apply closure_minimal _ cl
    rintro _ ⟨n, rfl⟩
    change v (y ^ n) = 0
    induction n with
    | zero => simpa using (hv 1 1).symm
    | succ n ih => rw [pow_succ, hv, ih, vy, add_zero]
  rw [ab, hv, unr a hs, zero_add]
  exact sub hb

theorem inertia_character_zero (odd : (2 : 𝓞 F) ∉ p.asIdeal) (pr : P.IsPrime)
    (lies : P.LiesOver p.asIdeal) (x : D) (hx : x.val ∈ P.inertia Gal(L/F))
    (u v : D → Binary) (cu : IsLocallyConstant u) (cv : IsLocallyConstant v)
    (hu : ∀ g h, u (g * h) = u g + u h) (hv : ∀ g h, v (g * h) = v g + v h)
    (ux : u x = 0) (vx : v x = 1) (g : D) (hg : g.val ∈ P.inertia Gal(L/F)) :
    u g = 0 := by
  obtain ⟨τ, mt⟩ := (inertia_generator F L p P odd pr lies).1
  let t : D := ⟨τ.val, Ideal.inertia_le_stabilizer _ τ.property⟩
  by_contra ng
  have a := inertia_values odd pr lies t τ.property mt u cu (fun i j _ => hu i j) g hg ng
  have b := inertia_values odd pr lies t τ.property mt v cv (fun i j _ => hv i j)
    x hx (by rw [vx]; exact one_ne_zero)
  have c := inertia_values odd pr lies t τ.property mt (fun i => u i + v i)
    (cu.comp₂ cv (· + ·)) (by
      intro i j _
      rw [hu, hv, add_add_add_comm]) x hx (by rw [ux, vx, zero_add]; exact one_ne_zero)
  rw [a, b] at c
  exact (by decide : (1 : Binary) + 1 ≠ 1) c

theorem quadratic_restriction : Statements.QuadraticRestriction := by
  intro F L _ _ _ _ _ S odd
  obtain ⟨χ, cχ, hχ, spec⟩ := unramified_quadratic_character (L := L) S odd
  refine ⟨χ, cχ, hχ, ?_⟩
  intro p hp P pr lies
  obtain ⟨ui, fy⟩ := spec p hp P pr lies
  refine ⟨ui, fy, ?_⟩
  intro H A _ _ ann w cw hw
  obtain ⟨x, y, u, v, hx, act, cu, cv, hu, hv, ux, uy, vx, _, rep⟩ :=
    decomposition_cohomology F L p P (odd p hp) pr lies
  have unr := inertia_character_zero (odd p hp) pr lies x hx u v cu cv hu hv ux vx
  have eq (g : H) : u g = χ g.val := by
    apply sub_eq_zero.mp
    apply unramified_character_zero pr lies y act (fun a => u a - χ a.val)
      (cu.comp₂ (cχ.comp_continuous continuous_subtype_val) (· - ·)) _ _ _ g
    · intro a b
      rw [hu, Subgroup.coe_mul, hχ, add_sub_add_comm]
    · intro a ha
      rw [unr a ha, ui a.val ha, sub_zero]
    · rw [uy, fy y.val act, sub_self]
  obtain ⟨b, cb, hb⟩ := (rep ann w cw hw).2
  exact ⟨b, cb, fun g h eg eh => hb g h ((eq g).trans eg) ((eq h).trans eh)⟩

end B0198.RamifiedCharacters
