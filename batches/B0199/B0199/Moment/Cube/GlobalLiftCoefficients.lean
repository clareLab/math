module

public import B0199.Moment.Cube.GlobalLiftSums
public import B0199.Moment.Cube.GlobalLiftField

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius)

variable {D : Datum} {d : LowDatum D} {m : ℕ}

def liftCoefficient (v : Cube (Position m) → Residue D d.lattice (m - 1))
    (y z : PrefixRingP D d.lattice (m - 2)) (J : Finset (Position m)) : SpaceP D.p D.n :=
  if J.card ≤ m - 2 then mobius (fun ε => residueLift D d.lattice (v ε)) J
  else if J = univ.erase (posB m) then (lam D ^ (m - 1)) (residueLift D d.lattice (y univ))
  else if J = univ.erase (posA m) then (lam D ^ (m - 1)) (residueLift D d.lattice (z univ))
  else 0

def globalLift (v : Cube (Position m) → Residue D d.lattice (m - 1))
    (y z : PrefixRingP D d.lattice (m - 2)) : BoolVal D m :=
  fun ε => ∑ J ∈ (cornerSet ε).powerset, liftCoefficient v y z J

theorem card_univ_position (hm : 3 ≤ m) : (univ : Finset (Position m)).card = m := by
  rw [card_univ]
  exact Local.card_position hm

theorem card_erase_position (hm : 3 ≤ m) (s : Position m) : (univ.erase s).card = m - 1 := by
  rw [card_erase_of_mem (mem_univ s), card_univ_position hm]

theorem univ_ne_erase (s : Position m) : (univ : Finset (Position m)) ≠ univ.erase s := by
  intro h
  have hs := mem_univ s
  rw [h] at hs
  simp at hs

theorem erase_ne_erase {s t : Position m} (h : s ≠ t) :
    (univ : Finset (Position m)).erase s ≠ univ.erase t := by
  intro e
  have ht : t ∈ univ.erase s := mem_erase.mpr ⟨Ne.symm h, mem_univ t⟩
  rw [e] at ht
  simp at ht

theorem lamPow_mem_lamPowSet (k : ℕ) {x : SpaceP D.p D.n} (hx : x ∈ Lat D d.lattice) :
    (lam D ^ k) x ∈ Algebra.lamPowSet D.Z (latSub D d.lattice) k :=
  (mem_lamPowSet_iff k _).mpr ⟨x, hx, rfl⟩

variable (v : Cube (Position m) → Residue D d.lattice (m - 1))
  (y z : PrefixRingP D d.lattice (m - 2))

theorem mobius_globalLift (J : Finset (Position m)) :
    mobius (globalLift v y z) J = liftCoefficient v y z J :=
  mobius_sum_powerset (liftCoefficient v y z) J

variable {v y z}

theorem liftCoefficient_mem (hm : 3 ≤ m)
    (hdiv : ∀ J : Finset (Position m), J.card ≤ m - 1 →
      mobius (fun ε => residueLift D d.lattice (v ε)) J ∈
        Algebra.lamPowSet D.Z (latSub D d.lattice) J.card)
    (J : Finset (Position m)) :
    liftCoefficient v y z J ∈ Algebra.lamPowSet D.Z (latSub D d.lattice) J.card := by
  unfold liftCoefficient
  split_ifs with h1 h2 h3
  · exact hdiv J (by omega)
  · rw [h2, card_erase_position hm]
    exact lamPow_mem_lamPowSet _ (residueLift_mem _)
  · rw [h3, card_erase_position hm]
    exact lamPow_mem_lamPowSet _ (residueLift_mem _)
  · exact zero_mem _

theorem liftCoefficient_sub_mem (hm : 3 ≤ m)
    (hdiv : ∀ J : Finset (Position m), J.card ≤ m - 1 →
      mobius (fun ε => residueLift D d.lattice (v ε)) J ∈
        Algebra.lamPowSet D.Z (latSub D d.lattice) J.card)
    (htop : mobius (fun ε => residueLift D d.lattice (v ε)) univ ∈
      Algebra.lamPowSet D.Z (latSub D d.lattice) (m - 1))
    (J : Finset (Position m)) :
    liftCoefficient v y z J - mobius (fun ε => residueLift D d.lattice (v ε)) J ∈
      Algebra.lamPowSet D.Z (latSub D d.lattice) (m - 1) := by
  by_cases h1 : J.card ≤ m - 2
  · rw [liftCoefficient, ite_eq_left_of_eq_true _ _ (eq_true h1), sub_self]
    exact zero_mem _
  · have hmob : mobius (fun ε => residueLift D d.lattice (v ε)) J ∈
        Algebra.lamPowSet D.Z (latSub D d.lattice) (m - 1) := by
      by_cases h2 : J.card ≤ m - 1
      · have h := hdiv J h2
        rwa [show J.card = m - 1 by omega] at h
      · have hle := card_le_univ J
        rw [Local.card_position hm] at hle
        have hJ : J = univ := eq_univ_of_card J (by rw [Local.card_position hm]; omega)
        rw [hJ]
        exact htop
    refine sub_mem ?_ hmob
    unfold liftCoefficient
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    split_ifs
    · exact lamPow_mem_lamPowSet _ (residueLift_mem _)
    · exact lamPow_mem_lamPowSet _ (residueLift_mem _)
    · exact zero_mem _

variable (hm : 3 ≤ m)
  (hdiv : ∀ J : Finset (Position m), J.card ≤ m - 1 →
    mobius (fun ε => residueLift D d.lattice (v ε)) J ∈
      Algebra.lamPowSet D.Z (latSub D d.lattice) J.card)
  (htop : mobius (fun ε => residueLift D d.lattice (v ε)) univ ∈
    Algebra.lamPowSet D.Z (latSub D d.lattice) (m - 1))
include hm hdiv htop

theorem globalLift_sub_mem (ε : Cube (Position m)) :
    globalLift v y z ε - residueLift D d.lattice (v ε) ∈
      Algebra.lamPowSet D.Z (latSub D d.lattice) (m - 1) := by
  have e : globalLift v y z ε - residueLift D d.lattice (v ε) =
      ∑ J ∈ (cornerSet ε).powerset,
        (liftCoefficient v y z J - mobius (fun ε => residueLift D d.lattice (v ε)) J) := by
    rw [sum_sub_distrib, ← Algebra.cube_eq_sum_mobius (fun ε => residueLift D d.lattice (v ε)) ε]
    rfl
  rw [e]
  exact sum_mem fun J _ => liftCoefficient_sub_mem hm hdiv htop J

theorem globalLift_mem (ε : Cube (Position m)) : globalLift v y z ε ∈ Lat D d.lattice := by
  have h := ((mem_lamPowSet_iff (T := d.lattice) _ _).mp
    (globalLift_sub_mem (y := y) (z := z) hm hdiv htop ε)).mem
  have h2 := add_mem h (residueLift_mem (v ε))
  rwa [sub_add_cancel] at h2

theorem toResidue_globalLift (ε : Cube (Position m)) :
    toResidue D d.lattice (m - 1) (globalLift v y z ε) = v ε := by
  conv_rhs => rw [← toResidue_residueLift (v ε)]
  exact (toResidue_eq_iff (globalLift_mem (y := y) (z := z) hm hdiv htop ε)
    (residueLift_mem _)).mpr ((mem_lamPowSet_iff (T := d.lattice) _ _).mp
      (globalLift_sub_mem (y := y) (z := z) hm hdiv htop ε))

omit htop in
theorem normalised_globalLift :
    Algebra.NormalisedB D.Z (latSub D d.lattice) (globalLift v y z) := fun J => by
  rw [mobius_globalLift]
  exact liftCoefficient_mem hm hdiv J

omit hdiv htop in
theorem mobius_globalLift_univ : mobius (globalLift v y z) univ = 0 := by
  have h1 : ¬(univ : Finset (Position m)).card ≤ m - 2 := by rw [card_univ_position hm]; omega
  rw [mobius_globalLift, liftCoefficient, ite_eq_right_of_eq_false _ _ (eq_false h1),
    ite_eq_right_of_eq_false _ _ (eq_false (univ_ne_erase _)),
    ite_eq_right_of_eq_false _ _ (eq_false (univ_ne_erase _))]

omit hdiv htop in
theorem mobius_globalLift_erase (s : Position m) (hA : s ≠ posA m) (hB : s ≠ posB m) :
    mobius (globalLift v y z) (univ.erase s) = 0 := by
  have h1 : ¬(univ.erase s).card ≤ m - 2 := by rw [card_erase_position hm]; omega
  rw [mobius_globalLift, liftCoefficient, ite_eq_right_of_eq_false _ _ (eq_false h1),
    ite_eq_right_of_eq_false _ _ (eq_false (erase_ne_erase hB)),
    ite_eq_right_of_eq_false _ _ (eq_false (erase_ne_erase hA))]

omit hm hdiv htop in
theorem boolResidue_globalLift_small (J : Finset (Position m)) (hJ : J.card ≤ m - 2) :
    boolResidue D d.lattice (globalLift v y z) J = toResidue D d.lattice 1
      ((Ring.inverse (lam D) ^ J.card) (mobius (fun ε => residueLift D d.lattice (v ε)) J)) := by
  refine (boolResidue_of_coefficients (liftCoefficient v y z) J).trans ?_
  rw [liftCoefficient, ite_eq_left_of_eq_true _ _ (eq_true hJ)]

omit hdiv htop in
theorem boolResidue_globalLift_eraseB :
    boolResidue D d.lattice (globalLift v y z) (univ.erase (posB m)) = y univ := by
  refine (boolResidue_of_coefficients (liftCoefficient v y z) _).trans ?_
  have h1 : ¬(univ.erase (posB m)).card ≤ m - 2 := by rw [card_erase_position hm]; omega
  rw [liftCoefficient, ite_eq_right_of_eq_false _ _ (eq_false h1),
    ite_eq_left_of_eq_true _ _ (eq_true rfl),
    card_erase_position hm]
  rw [show (Ring.inverse (lam D) ^ (m - 1)) ((lam D ^ (m - 1)) (residueLift D d.lattice (y univ)))
    = residueLift D d.lattice (y univ) from lamInv_pow_lam_pow _ _, toResidue_residueLift]

omit hdiv htop in
theorem boolResidue_globalLift_eraseA :
    boolResidue D d.lattice (globalLift v y z) (univ.erase (posA m)) = z univ := by
  refine (boolResidue_of_coefficients (liftCoefficient v y z) _).trans ?_
  have h1 : ¬(univ.erase (posA m)).card ≤ m - 2 := by rw [card_erase_position hm]; omega
  have h2 : univ.erase (posA m) ≠ univ.erase (posB m) := erase_ne_erase (by simp [posA, posB])
  rw [liftCoefficient, ite_eq_right_of_eq_false _ _ (eq_false h1),
    ite_eq_right_of_eq_false _ _ (eq_false h2),
    ite_eq_left_of_eq_true _ _ (eq_true rfl), card_erase_position hm]
  rw [show (Ring.inverse (lam D) ^ (m - 1)) ((lam D ^ (m - 1)) (residueLift D d.lattice (z univ)))
    = residueLift D d.lattice (z univ) from lamInv_pow_lam_pow _ _, toResidue_residueLift]

end B0199.Moment.Cube
