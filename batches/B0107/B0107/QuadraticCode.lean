module

public import B0107.Basic.Identity
public import B0107.SideInformation

@[expose] public section

namespace B0107

open Finset

def broadcastCoefficient {k : ℕ} : Option (Coordinate k) → Point k → Coordinate k → ZMod 2
  | none, x, i => 1 + x i
  | some j, _, i => if i = j then 1 else 0

def broadcastBilinear {k : ℕ} (o : Option (Coordinate k)) :
    LinearMap.BilinForm (ZMod 2) (Message k (ZMod 2)) :=
  LinearMap.mk₂ (ZMod 2)
    (fun z w => ∑ x, ∑ i, broadcastCoefficient o x i * z x i * w x (i + 1))
    (fun _ _ _ => by simp only [Pi.add_apply, mul_add, add_mul, sum_add_distrib])
    (fun a _ _ => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
    (fun _ _ _ => by simp only [Pi.add_apply, mul_add, sum_add_distrib])
    (fun a _ _ => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

theorem quadraticBroadcast_eq_bilinear {k : ℕ} (o : Option (Coordinate k))
    (z : Message k (ZMod 2)) : quadraticBroadcast z o = broadcastBilinear o z z := by
  cases o with
  | none => rfl
  | some j =>
    change _ = ∑ x, ∑ i, (if i = j then 1 else 0) * z x i * z x (i + 1)
    simp [quadraticBroadcast]

theorem sum_cycleForm {k : ℕ} (y : Point k) (z : Message k (ZMod 2)) :
    ∑ x, cycleForm (agreement x y) (z x) =
      quadraticBroadcast z none + ∑ i, y i * quadraticBroadcast z (some i) := by
  simp only [cycleForm, agreement, quadraticBroadcast, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun i x => y i * (z x i * z x (i + 1))),
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem decoding_formula {k : ℕ} (y : Point k) (z : Message k (ZMod 2)) :
    z y 0 = quadraticBroadcast z none + ∑ i, y i * quadraticBroadcast z (some i) +
      ∑ x, cycleForm (agreement x y) (representative y (sideInformation y z) x) := by
  set w := representative y (sideInformation y z)
  have hblock : ∀ x, cycleForm (agreement x y) (z x) =
      cycleForm (agreement x y) (w x) + z x (pivot y x) * (if x = y then 1 else 0) := by
    intro x
    rw [← prod_agreement, ← cycleForm_add_mul]
    congr 1
    funext i
    rw [← agreementProduct_eq_prod]
    exact eq_representative_add y z x i
  have hsum : ∑ x, cycleForm (agreement x y) (z x) =
      ∑ x, cycleForm (agreement x y) (w x) + z y 0 := by
    simp only [hblock, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ite_true, pivot_self]
  rw [sum_cycleForm] at hsum
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination -hsum - (∑ x, cycleForm (agreement x y) (w x)) * h2

theorem quadratic_broadcast : Statements.QuadraticBroadcast := by
  intro k
  refine ⟨by rw [Fintype.card_option, ZMod.card],
    fun o => ⟨LinearMap.BilinMap.toQuadraticMap (broadcastBilinear o), fun z => ?_⟩,
    ⟨fun y s e => e none + ∑ i, y i * e (some i) +
      ∑ x, cycleForm (agreement x y) (representative y s x), fun y z => ?_⟩,
    fun y => ⟨representative y, decoding_formula y⟩⟩
  · rw [LinearMap.BilinMap.toQuadraticMap_apply, quadraticBroadcast_eq_bilinear]
  · exact (decoding_formula y z).symm

end B0107
