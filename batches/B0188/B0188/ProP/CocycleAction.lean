module

public import B0188.ProP.InducedCocycle

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open LinearMap Module

universe u v w z

variable {k : Type u} [Field k] {G : Type v} [Group G] {Q : Type w} [Group Q]
  {V : Type z} [AddCommGroup V] [Module k V]
  (π : G →* Q) (r : Q →* G) (hr : Function.RightInverse r π)
  (ρ : G →* Module.End k V)

def kernelConjugate (j : Q) (n : π.ker) : π.ker :=
  ⟨(r j)⁻¹ * n.val * r j, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp n.property,
      mul_one, inv_mul_cancel]⟩

theorem kernelConjugate_mul (i j : Q) (n : π.ker) :
    kernelConjugate π r (i * j) n = kernelConjugate π r j (kernelConjugate π r i n) := by
  apply Subtype.ext
  simp only [kernelConjugate, map_mul, mul_inv_rev, mul_assoc]

def conjugationRepresentation : Q →* Module.End k (π.ker → V) where
  toFun j :=
    { toFun := fun z n => ρ (r j) (z (kernelConjugate π r j n))
      map_add' := fun x y => by funext n; simp
      map_smul' := fun s x => by funext n; simp }
  map_one' := by
    refine LinearMap.ext fun z => funext fun n => ?_
    have he : kernelConjugate π r 1 n = n := Subtype.ext (by simp [kernelConjugate])
    change ρ (r 1) (z (kernelConjugate π r 1 n)) = z n
    rw [he, map_one, map_one]
    rfl
  map_mul' i j := by
    refine LinearMap.ext fun z => funext fun n => ?_
    change ρ (r (i * j)) (z (kernelConjugate π r (i * j) n)) = _
    rw [kernelConjugate_mul, map_mul, map_mul]
    rfl

include hr in
theorem inducedCocycle_section (z : π.ker → V) (hz : z 1 = 0) (i j : Q) :
    inducedCocycle π r hr ρ z (r i) j = 0 := by
  have he : cosetCorrection π r hr (r i) j = 1 := by
    apply Subtype.ext
    simp only [cosetCorrection, hr _, map_mul, Subgroup.coe_one, mul_assoc, inv_mul_cancel]
  rw [inducedCocycle, he, hz, map_zero]

include hr in
theorem inducedCocycle_kernel (z : π.ker → V) (n : π.ker) (j : Q) :
    inducedCocycle π r hr ρ z n.val j = conjugationRepresentation π r ρ j z n := by
  have he : cosetCorrection π r hr n.val j = kernelConjugate π r j n := by
    apply Subtype.ext
    simp only [cosetCorrection, kernelConjugate, MonoidHom.mem_ker.mp n.property, one_mul]
  rw [inducedCocycle, he, MonoidHom.mem_ker.mp n.property, one_mul]
  rfl

theorem conjugationRepresentation_pow {p : ℕ} [Fact p.Prime] [CharP k p]
    [Nontrivial V] (j : Q) (l : ℕ)
    (z : π.ker → V) (hz : ∀ n, z (kernelConjugate π r (j ^ (p ^ l)) n) = z n) :
    ((conjugationRepresentation π r ρ j - 1) ^ (p ^ l)) z =
      fun n => (ρ (r (j ^ (p ^ l))) - 1) (z n) := by
  let T := conjugationRepresentation π r ρ
  have : CharP (Module.End k (π.ker → V)) p :=
    charP_of_injective_algebraMap (algebraMap k (Module.End k (π.ker → V))).injective p
  have ht (a : ℕ) : (T j - 1) ^ (p ^ a) = T (j ^ (p ^ a)) - 1 := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ, pow_mul, ih, sub_pow_char_of_commute (p := p) (h := Commute.one_right _),
        one_pow, ← map_pow, ← pow_mul]
  change ((T j - 1) ^ (p ^ l)) z = _
  rw [ht]
  funext n
  change ρ (r (j ^ (p ^ l))) (z (kernelConjugate π r (j ^ (p ^ l)) n)) - z n = _
  rw [hz]
  rfl

end B0188
