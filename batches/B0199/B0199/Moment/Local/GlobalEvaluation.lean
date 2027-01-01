module

public import B0199.Moment.Local.GlobalIdentity

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ} {Q : Cube.CubeData D d m}
  {K : Cube.ControlData D d m} {C : Gal(D.L/D.F) → Cube.BoolVal D m}

theorem card_insertAB (J : Finset (Fin (m - 2))) :
    (insert (Cube.posA m) (insert (Cube.posB m) (emb J))).card = J.card + 2 := by
  have hA : Cube.posA m ∉ insert (Cube.posB m) (emb J) := by
    simp [posA_ne_posB, posA_not_mem_emb]
  rw [card_insert_of_notMem hA, card_insert_of_notMem (posB_not_mem_emb J)]
  simp [emb]

theorem sqActRes_insertAB {T : Set (SpaceP D.p D.n)} (g : Gal(D.L/D.F))
    (c : Cube.Position m → ZMod D.p) (R : Finset (Cube.Position m) → Residue D T 1)
    (J : Finset (Fin (m - 2))) :
    sqActRes T g c R (insert (Cube.posA m) (insert (Cube.posB m) (emb J))) =
      sqActRes T g (fun i => c (Sum.inl i))
          (fun I => R (insert (Cube.posA m) (insert (Cube.posB m) (emb I)))) J +
        (c (Cube.posB m)).val • sqActRes T g (fun i => c (Sum.inl i))
          (fun I => R (insert (Cube.posA m) (emb I))) J +
        (c (Cube.posA m)).val • (sqActRes T g (fun i => c (Sum.inl i))
          (fun I => R (insert (Cube.posB m) (emb I))) J +
          (c (Cube.posB m)).val • sqActRes T g (fun i => c (Sum.inl i))
            (fun I => R (emb I)) J) := by
  have hA : (Sum.inr 0 : Cube.Position m) ∉ insert (Sum.inr 1) (emb J) := by simp [emb]
  have hB : (Sum.inr 1 : Cube.Position m) ∉ emb J := by simp [emb]
  change sqActRes T g c R (insert (Sum.inr 0) (insert (Sum.inr 1) (emb J))) = _
  rw [sqActRes_insert g c R 0 _ hA, sqActRes_insert g c _ 1 _ hB, sqActRes_insert g c R 1 _ hB,
    sqActRes_emb, sqActRes_emb, sqActRes_emb, sqActRes_emb]
  rfl

theorem sqActRes_insertA {T : Set (SpaceP D.p D.n)} (g : Gal(D.L/D.F))
    (c : Cube.Position m → ZMod D.p) (R : Finset (Cube.Position m) → Residue D T 1)
    (J : Finset (Fin (m - 2))) :
    sqActRes T g c R (insert (Cube.posA m) (emb J)) =
      sqActRes T g (fun i => c (Sum.inl i)) (fun I => R (insert (Cube.posA m) (emb I))) J +
        (c (Cube.posA m)).val • sqActRes T g (fun i => c (Sum.inl i)) (fun I => R (emb I)) J := by
  have hA : (Sum.inr 0 : Cube.Position m) ∉ emb J := by simp [emb]
  change sqActRes T g c R (insert (Sum.inr 0) (emb J)) = _
  rw [sqActRes_insert g c R 0 _ hA, sqActRes_emb, sqActRes_emb]
  rfl

theorem sqActRes_insertB {T : Set (SpaceP D.p D.n)} (g : Gal(D.L/D.F))
    (c : Cube.Position m → ZMod D.p) (R : Finset (Cube.Position m) → Residue D T 1)
    (J : Finset (Fin (m - 2))) :
    sqActRes T g c R (insert (Cube.posB m) (emb J)) =
      sqActRes T g (fun i => c (Sum.inl i)) (fun I => R (insert (Cube.posB m) (emb I))) J +
        (c (Cube.posB m)).val • sqActRes T g (fun i => c (Sum.inl i)) (fun I => R (emb I)) J := by
  have hB : (Sum.inr 1 : Cube.Position m) ∉ emb J := by simp [emb]
  change sqActRes T g c R (insert (Sum.inr 1) (emb J)) = _
  rw [sqActRes_insert g c R 1 _ hB, sqActRes_emb, sqActRes_emb]
  rfl

theorem coeff_funs (h : Gal(D.L/D.F)) :
    (fun I => K.coeff h (insert (Cube.posA m) (insert (Cube.posB m) (emb I)))) = K.mixed h ∧
    (fun I => K.coeff h (insert (Cube.posA m) (emb I))) = K.Y h ∧
    (fun I => K.coeff h (insert (Cube.posB m) (emb I))) = K.Z h ∧
    (fun I => K.coeff h (emb I)) = K.F h :=
  ⟨funext fun I => coeff_insertAB K h I, funext fun I => coeff_insertA K h I,
    funext fun I => coeff_insertB K h I, funext fun I => coeff_emb K h I⟩

variable (hBC : Algebra.BooleanCoefficients)
include hBC

theorem residue_dCube_AB (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (g h : Gal(D.L/D.F)) (J : Finset (Fin (m - 2))) :
    Cube.boolResidue D d.lattice (dCube Q C g h)
      (insert (Cube.posA m) (insert (Cube.posB m) (emb J))) = mixedDefect Q K g h J := by
  obtain ⟨e1, e2, e3, e4⟩ := coeff_funs (K := K) h
  rw [boolResidue_dCube hBC hGL hRH, sqActRes_insertAB, coeff_insertAB, coeff_insertAB,
    e1, e2, e3, e4, ← (hRH.2.2.2 g).1, ← (hRH.2.2.2 g).2]
  simp only [← prefixAct_eq, mixedDefect, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    ← zmod_smul_residue, smul_add, mul_smul]
  abel

theorem residue_dCube_A (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (g h : Gal(D.L/D.F)) :
    Cube.boolResidue D d.lattice (dCube Q C g h) (insert (Cube.posA m) (emb univ)) = 0 := by
  obtain ⟨-, e2, -, e4⟩ := coeff_funs (K := K) h
  obtain ⟨-, -, hY, -, -, -⟩ := hRH.2.2.1 g h
  rw [boolResidue_dCube hBC hGL hRH, sqActRes_insertA, coeff_insertA, coeff_insertA, e2, e4,
    ← (hRH.2.2.2 g).1, hY]
  simp only [← prefixAct_eq, Pi.add_apply, Pi.smul_apply]
  abel

theorem residue_dCube_B (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (g h : Gal(D.L/D.F)) :
    Cube.boolResidue D d.lattice (dCube Q C g h) (insert (Cube.posB m) (emb univ)) = 0 := by
  obtain ⟨-, -, e3, e4⟩ := coeff_funs (K := K) h
  obtain ⟨-, -, -, hZ, -, -⟩ := hRH.2.2.1 g h
  rw [boolResidue_dCube hBC hGL hRH, sqActRes_insertB, coeff_insertB, coeff_insertB, e3, e4,
    ← (hRH.2.2.2 g).2, hZ]
  simp only [← prefixAct_eq, Pi.add_apply, Pi.smul_apply]
  abel

theorem residue_action_emb (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (g k : Gal(D.L/D.F)) (J : Finset (Fin (m - 2))) :
    Cube.boolResidue D d.lattice (Q.cubeAction g (C k)) (emb J) = Q.prefixAct g (K.F k) J := by
  obtain ⟨-, -, h3⟩ := cubeAction_spec hBC (lattice_stable d) Q g (C k) (global_mem hGL k)
    (global_normalised hGL k)
  have hCk : Cube.boolResidue D d.lattice (C k) = K.coeff k := funext fun J => hRH.1 k J
  rw [h3, hCk, sqActRes_emb, (coeff_funs (K := K) k).2.2.2]
  rfl

variable (hOC : Algebra.OperatorCoefficients) (hBR : Algebra.BooleanExpansion)
include hOC hBR

theorem evaluation_dCube (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (g h k : Gal(D.L/D.F)) :
    Cube.torsionValue D.p (Algebra.topPairing (Cube.scaledForm D d.lattice) D.Z m
      (dCube Q C g h) (Q.cubeAction (g * h) (C k))) =
      Cube.prefixForm D d.lattice (m - 2) (mixedDefect Q K g h) (Q.prefixAct (g * h) (K.F k)) := by
  have hT := lattice_stable d
  have hm := Q.three_le
  obtain ⟨hAm, hAn, -⟩ := cubeAction_spec hBC hT Q (g * h) (C k) (global_mem hGL k)
    (global_normalised hGL k)
  have hdn := dCube_normalised hBC hGL g h
  rw [topPairing_evaluation hOC hBR hT hm _ _ (mem_of_normalised hdn) hAm hdn
    (dCube_high hGL g h) hAn, evaluation_sum hOC hT hm]
  have hu : Cube.boolResidue D d.lattice (dCube Q C g h) univ = mixedDefect Q K g h univ := by
    rw [univ_position]
    exact residue_dCube_AB hBC hGL hRH g h univ
  have hi : ∀ i, Cube.boolResidue D d.lattice (dCube Q C g h) (univ.erase (Sum.inl i)) =
      mixedDefect Q K g h (univ.erase i) := fun i => by
    rw [erase_inl]
    exact residue_dCube_AB hBC hGL hRH g h _
  have h0 : Cube.boolResidue D d.lattice (Q.cubeAction (g * h) (C k)) ∅ =
      Q.prefixAct (g * h) (K.F k) ∅ := by
    rw [empty_position]
    exact residue_action_emb hBC hGL hRH _ k ∅
  have hs : ∀ i, Cube.boolResidue D d.lattice (Q.cubeAction (g * h) (C k)) {Sum.inl i} =
      Q.prefixAct (g * h) (K.F k) {i} := fun i => by
    rw [singleton_inl]
    exact residue_action_emb hBC hGL hRH _ k _
  rw [erase_posA, erase_posB, residue_dCube_A hBC hGL hRH, residue_dCube_B hBC hGL hRH,
    rf_zero_left hOC hT, rf_zero_left hOC hT, hu, h0]
  simp only [hi, hs]
  rw [prefix_sum hOC hT]
  · ring
  · intro J hJ
    rw [← residue_dCube_AB hBC hGL hRH]
    exact boolResidue_of_high (dCube_high hGL g h) (by rw [card_insertAB]; omega)

variable (hCI : Algebra.CochainIdentity)
include hCI

theorem global_identity (hGL : Cube.IsGlobalLift Q K C) (hRH : Cube.ValueHyp Q C K)
    (g h k : Gal(D.L/D.F)) :
    Cube.torsionValue D.p (Algebra.topPairing (Cube.scaledForm D d.lattice) D.Z m
      (dCube Q C g h) (Q.cubeAction (g * h) (C k))) =
      cyclotomicModP D g * Hval Q K h k - Hval Q K (g * h) k + Hval Q K g (h * k) -
        Hval Q K g h := by
  rw [evaluation_dCube hBC hOC hBR hGL hRH, dH_eq hOC hCI hRH]

end B0199.Moment.Local
