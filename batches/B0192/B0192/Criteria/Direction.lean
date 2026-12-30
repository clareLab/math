module

public import B0192.CrossedProduct.LinnellHughesFree
public import B0192.GraphRing.Characters
public import B0192.Hughes.Expansion

public section

namespace B0192

universe u

variable {U G D : Type*} [Group U] [Group G] [DivisionRing D]
  {deg : U →* G} {φ : U →* Dˣ} {H : Subgroup G} {α : H →* Multiplicative ℤ}

theorem isPowerIndependentAlong_of_linearIndependent {s : U}
    (hs : deg s ∈ H) (ha : α ⟨deg s, hs⟩ = Multiplicative.ofAdd 1)
    (hi : LinearIndependent (unitClosure deg φ (kernelSubgroup α))
      (fun j : ℤ => (φ s : D) ^ j)) :
    IsPowerIndependentAlong deg φ α := by
  intro P hp β m hm he t ht hb S c hc hz j hj
  have hk := kernelSubgroup_le_kernelSubgroup β α hp he
  let f (n : ℤ) := (m : ℤ) * n
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ (by omega : (m : ℤ) ≠ 0) h
  have hd (n : ℤ) : deg (t ^ n * s ^ (-f n)) ∈ kernelSubgroup α :=
    zpow_mul_zpow_mem_kernelSubgroup deg β ht hb α hs ha hp he n
  let b (n : ℤ) := c n * (φ (t ^ n * s ^ (-f n)) : D)
  have hc' (n) : b n ∈ unitClosure deg φ (kernelSubgroup α) :=
    Subfield.mul_mem _ (unitClosure_mono deg φ hk (hc n)) (unit_mem_unitClosure deg φ (hd n))
  have hz' : ∑ n ∈ S, b n * (φ s : D) ^ f n = 0 := by
    rw [← hz]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold b
    rw [mul_assoc, ← Units.val_zpow_eq_zpow_val, ← map_zpow, ← Units.val_mul, ← map_mul,
      mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  have h := sum_eq_zero_of_linearIndependent (hi.comp f hf) S b hc' hz' j hj
  exact (mul_eq_zero.mp h).resolve_right (Units.ne_zero _)

namespace CrossedProduct

variable {K A : Type u} [DivisionRing K] [Group A] (X : CrossedProduct K A)
  {L : Subgroup A} (i : DivRep (X.sub L))

theorem unitClosure_map_subtype (M : Subgroup L) :
    unitClosure (X.degree L) (X.unitHom i) M =
      X.coefficientField i (M.map L.subtype) := by
  have h := X.unitClosure_eq_coefficientField i (Subgroup.map_subtype_le M)
  rw [show (M.map L.subtype).subgroupOf L = M from
    Subgroup.comap_map_eq_self_of_injective L.subtype_injective _] at h
  exact h

end CrossedProduct

end B0192
