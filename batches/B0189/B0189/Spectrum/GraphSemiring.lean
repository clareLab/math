module

public import B0189.Spectrum.GraphLaws

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

namespace GraphClass

def liftOperation (op : Graph → Graph → Graph)
    (hc : ∀ G H, graphClass (op G H) = graphClass (op H G))
    (hm : ∀ {G H} K, ClassicalCohomomorphism G H → ClassicalCohomomorphism (op G K) (op H K)) :
    GraphClass → GraphClass → GraphClass := by
  have he {G H} (K) (h : classicalSetoid.r G H) : graphClass (op G K) = graphClass (op H K) :=
    graphClass_eq.mpr ⟨hm K h.1, hm K h.2⟩
  refine Quotient.lift₂ (fun G H => graphClass (op G H)) ?_
  intro G H G' H' h h'
  exact (he H h).trans ((hc _ _).trans ((he G' h').trans (hc _ _)))

instance : Add GraphClass := ⟨liftOperation disjointUnion sum_comm classical_sum⟩
instance : Mul GraphClass := ⟨liftOperation strongProduct prod_comm classical_product⟩
instance : Zero GraphClass := ⟨graphClass (edgeless 0)⟩
instance : One GraphClass := ⟨graphClass (edgeless 1)⟩

theorem add_commute (x y : GraphClass) : x + y = y + x := by
  obtain ⟨G, rfl⟩ := exists_graph x
  obtain ⟨H, rfl⟩ := exists_graph y
  exact sum_comm G H

theorem mul_commute (x y : GraphClass) : x * y = y * x := by
  obtain ⟨G, rfl⟩ := exists_graph x
  obtain ⟨H, rfl⟩ := exists_graph y
  exact prod_comm G H

theorem distribute (x y z : GraphClass) : (x + y) * z = x * z + y * z := by
  obtain ⟨G, rfl⟩ := exists_graph x
  obtain ⟨H, rfl⟩ := exists_graph y
  obtain ⟨K, rfl⟩ := exists_graph z
  exact prod_sum G H K

instance : CommSemiring GraphClass where
  add_assoc x y z := by
    obtain ⟨G, rfl⟩ := exists_graph x
    obtain ⟨H, rfl⟩ := exists_graph y
    obtain ⟨K, rfl⟩ := exists_graph z
    exact sum_assoc G H K
  add_comm := add_commute
  add_zero x := by obtain ⟨G, rfl⟩ := exists_graph x; exact sum_zero G
  zero_add x := by rw [add_commute]; obtain ⟨G, rfl⟩ := exists_graph x; exact sum_zero G
  nsmul := nsmulRec
  natCast n := graphClass (edgeless n)
  natCast_zero := rfl
  natCast_succ n := (sum_edgeless n 1).symm
  mul_assoc x y z := by
    obtain ⟨G, rfl⟩ := exists_graph x
    obtain ⟨H, rfl⟩ := exists_graph y
    obtain ⟨K, rfl⟩ := exists_graph z
    exact prod_assoc G H K
  mul_comm := mul_commute
  mul_one x := by obtain ⟨G, rfl⟩ := exists_graph x; exact prod_one G
  one_mul x := by rw [mul_commute]; obtain ⟨G, rfl⟩ := exists_graph x; exact prod_one G
  mul_zero x := by obtain ⟨G, rfl⟩ := exists_graph x; exact prod_zero G
  zero_mul x := by rw [mul_commute]; obtain ⟨G, rfl⟩ := exists_graph x; exact prod_zero G
  right_distrib := distribute
  left_distrib x y z := by rw [mul_commute, distribute, mul_commute y, mul_commute z]

theorem class_power (G : Graph) (n : ℕ) :
    graphClass (strongPower G n) = graphClass G ^ n := by
  induction n with
  | zero => rw [strongPower, pow_zero]; rfl
  | succ n ih =>
    rw [strongPower, pow_succ, ← ih]
    rfl

end GraphClass

end B0189

end
