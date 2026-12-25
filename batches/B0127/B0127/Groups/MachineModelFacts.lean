module

public import B0127.Groups.MachineModelRelations

@[expose] public section

namespace B0127.Groups

open Machines Function

variable {K : ℕ} {P : Program}

local notation "End" => Module.End (ZMod 2) (ModelSpace K P)

def vecPreserving : Subgroup (MulAut (ModelGroup K P)) where
  carrier := {σ | (∀ v, ∃ w, σ (vecElt v) = vecElt w) ∧ ∀ v, ∃ w, σ⁻¹ (vecElt v) = vecElt w}
  one_mem' := ⟨fun v => ⟨v, rfl⟩, fun v => ⟨v, rfl⟩⟩
  mul_mem' {σ τ} hσ hτ := by
    refine ⟨fun v => ?_, fun v => ?_⟩
    · obtain ⟨w, hw⟩ := hτ.1 v
      obtain ⟨w', hw'⟩ := hσ.1 w
      exact ⟨w', by rw [MulAut.mul_apply, hw, hw']⟩
    · obtain ⟨w, hw⟩ := hσ.2 v
      obtain ⟨w', hw'⟩ := hτ.2 w
      exact ⟨w', by rw [mul_inv_rev, MulAut.mul_apply, hw, hw']⟩
  inv_mem' {σ} hσ := ⟨hσ.2, by rw [inv_inv]; exact hσ.1⟩

theorem conj_inr_mem_vecPreserving (u : operatorGroup (K := K) (P := P)) :
    MulAut.conj (SemidirectProduct.inr u : ModelGroup K P) ∈ vecPreserving :=
  ⟨fun v => ⟨_, conj_inr_vecElt u v⟩, fun v => ⟨_, conj_inv_inr_vecElt u v⟩⟩

theorem modelElements_commutationRelations :
    (modelElements (K := K) (P := P)).CommutationRelations where
  gen_gen c d := by
    rw [modelElements_gen, modelElements_gen]
    exact (gUnit_commute _ _).map MulAut.conj
  gen_gen' c d := by
    rw [modelElements_gen, modelElements_gen']
    exact (gUnit_commute _ _).map MulAut.conj
  gen'_gen' c d := by
    rw [modelElements_gen', modelElements_gen']
    exact (gUnit_commute _ _).map MulAut.conj
  A_A μ ν := sUnit_commute μ ν
  A_mul_self μ := by
    show SemidirectProduct.inr (sUnit μ) * SemidirectProduct.inr (sUnit μ) = 1
    rw [← map_mul, ← map_one (SemidirectProduct.inr (G := operatorGroup (K := K) (P := P)))]
    exact congrArg _ (Subtype.ext (Units.ext (one_add_mul_self (fixOpFor_mul_self μ))))
  A_gen μ c h := by
    rw [modelElements_gen]
    exact sUnit_commute_gUnit h false
  A_gen' μ c h := by
    rw [modelElements_gen']
    exact sUnit_commute_gUnit h true
  A_x q u μ h := by
    show MulAut.conj (SemidirectProduct.inr (sUnit μ)) (vecElt (xVec q u)) =
      vecElt (xVec q u) * vecElt (xVec q (insert μ u))
    rw [conj_sUnit_xVec, fixOpFor_xVec_of_notMem q h, vecElt_add]
  A_x_fixed q u μ h := by
    show MulAut.conj (SemidirectProduct.inr (sUnit μ)) (vecElt (xVec q u)) = vecElt (xVec q u)
    rw [conj_sUnit_xVec, fixOpFor_xVec_of_mem q h, add_zero]
  unfixed q u c h := by
    rw [modelElements_gen', modelElements_gen]
    show MulAut.conj _ (vecElt (xVec q u)) = vecElt (xVec q u) * MulAut.conj _ (vecElt (xVec q u))
    have hp := supportProj_xVec_of_pos (p := coordPred (P := P) c)
      ((coordPred_pointOf c q u).mpr h)
    rw [conj_gUnit_xVec, conj_gUnit_xVec,
      piecewiseOp_apply_of_pos (genVal_commute_supportProj (shiftInvariant_coordPred c) _ _) hp,
      piecewiseOp_apply_of_pos (genVal_commute_supportProj (shiftInvariant_coordPred c) _ _) hp]
    show vecElt ((genBlock (coordOf c) + 1) (xVec q u)) = _
    rw [LinearMap.add_apply, one_apply_eq_self, vecElt_add]
    exact (vecElt_commute _ _).eq
  fixed q u c h := by
    rw [modelElements_gen', modelElements_gen]
    have hp := supportProj_xVec_of_neg (p := coordPred (P := P) c)
      (fun k => (coordPred_pointOf c q u).mp k h)
    refine ⟨?_, ?_⟩
    · show MulAut.conj _ (vecElt (xVec q u)) = vecElt (xVec q u)
      rw [conj_gUnit_xVec,
        piecewiseOp_apply_of_neg (genVal_commute_supportProj (shiftInvariant_coordPred c) _ _) hp]
    · show MulAut.conj _ (vecElt (xVec q u)) = vecElt (xVec q u)
      rw [conj_gUnit_xVec,
        piecewiseOp_apply_of_neg (genVal_commute_supportProj (shiftInvariant_coordPred c) _ _) hp]
  transfer q u i hn hi := by
    have h₁ := supportProj_xVec_of_pos (p := coordPred (P := P) (.inl i))
      ((coordPred_pointOf (.inl i) q u).mpr hi)
    have h₂ := supportProj_xVec_of_pos (p := coordPred (P := P) (.inr i))
      ((coordPred_pointOf (.inr i) q u).mpr hn)
    refine ⟨?_, ?_⟩
    · show MulAut.conj (SemidirectProduct.inr (gUnit (.inl i, false))) (vecElt (xVec q u)) =
        MulAut.conj (SemidirectProduct.inr (gUnit (.inr i, false))) (vecElt (xVec q u))
      rw [conj_gUnit_xVec, conj_gUnit_xVec,
        piecewiseOp_apply_of_pos (genVal_commute_supportProj
          (shiftInvariant_coordPred (.inl i)) _ _) h₁,
        piecewiseOp_apply_of_pos (genVal_commute_supportProj
          (shiftInvariant_coordPred (.inr i)) _ _) h₂]
      rfl
    · show MulAut.conj (SemidirectProduct.inr (gUnit (.inl i, true))) (vecElt (xVec q u)) =
        MulAut.conj (SemidirectProduct.inr (gUnit (.inr i, true))) (vecElt (xVec q u))
      rw [conj_gUnit_xVec, conj_gUnit_xVec,
        piecewiseOp_apply_of_pos (genVal_commute_supportProj
          (shiftInvariant_coordPred (.inl i)) _ _) h₁,
        piecewiseOp_apply_of_pos (genVal_commute_supportProj
          (shiftInvariant_coordPred (.inr i)) _ _) h₂]
      rfl
  br α _ q u q' u' := by
    have hmem : commutingHom (fun c => MulAut.conj ((modelElements (K := K) (P := P)).gen c))
        (fun c d => by
          rw [modelElements_gen, modelElements_gen]
          exact (gUnit_commute _ _).map MulAut.conj)
        (Multiplicative.ofAdd α) ∈ vecPreserving :=
      commutingHom_mem fun c _ => by
        rw [modelElements_gen]
        exact conj_inr_mem_vecPreserving _
    obtain ⟨w, hw⟩ := hmem.1 (xVec q u)
    show Commute ((commutingHom (fun c => MulAut.conj ((modelElements (K := K) (P := P)).gen c)) _
      (Multiplicative.ofAdd α)) (vecElt (xVec q u))) (vecElt (xVec q' u'))
    rw [hw]
    exact vecElt_commute _ _

noncomputable def vecW (w : ExtConfig K) : ModelGroup K P :=
  vecElt (basisVec (fun _ => 0, .inr (Quot.mk _ w)))

theorem vecW_eq_of_move {a b : ExtConfig K} (h : Move P a b) : vecW (P := P) a = vecW b := by
  rw [vecW, vecW, Quot.sound h]

theorem matStar_col (j : Fin 3) : (matA + matAInv + matBInv + 1) j 0 = 0 := by
  revert j
  decide

theorem starSum_eq (i : Fin K) :
    genBlock (P := P) i + genBlockInv i + genBlockInv' i + 1 =
      blockOp i (matA + matAInv + matBInv + 1) 1 := by
  rw [genBlock, genBlockInv, genBlockInv', ← blockOp_one (P := P) i, blockOp_add, blockOp_add,
    blockOp_add, add_zero, star_shift_sum]

theorem starA_vecElt {i : Fin K} {ι : Fin K → Fin 3} {ω : ConfigPoint K P} (hι : ι i = 0)
    (hω : i ∉ fixedSet ω) :
    (modelElements (K := K) (P := P)).starA i (vecElt (basisVec (ι, ω))) =
      vecElt (basisVec (ι, shift i ω)) := by
  have hp : supportProj (coordPred (P := P) (.inl i)) (basisVec (ι, ω)) = basisVec (ι, ω) :=
    supportProj_basisVec_of_pos (i := (ι, ω)) hω
  have hs := shiftInvariant_coordPred (P := P) (.inl i)
  unfold MachineElements.starA
  show vecElt _ * MulAut.conj (SemidirectProduct.inr (gUnit (.inl i, false))) (vecElt _) *
    (MulAut.conj (SemidirectProduct.inr (gUnit (.inl i, false))))⁻¹ (vecElt _) *
    (MulAut.conj (SemidirectProduct.inr (gUnit (.inl i, true))))⁻¹ (vecElt _) = _
  rw [conj_inr_vecElt, conj_inv_inr_vecElt, conj_inv_inr_vecElt]
  show vecElt _ * vecElt (((h2Unit (.inl i, false) : Endˣ) : End) _) *
    vecElt ((((h2Unit (.inl i, false))⁻¹ : Endˣ) : End) _) *
    vecElt ((((h2Unit (.inl i, true))⁻¹ : Endˣ) : End) _) = _
  rw [h2Unit_val, h2Unit_inv_val, h2Unit_inv_val]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [piecewiseOp_apply_of_pos (genVal_commute_supportProj hs _ _) hp,
    piecewiseOp_apply_of_pos (X := genBlockInv (coordOf (.inl i)))
      (blockOp_commute_of_shiftInvariant hs _ _ _) hp,
    piecewiseOp_apply_of_pos (X := genBlockInv' (coordOf (.inl i)))
      (blockOp_commute_of_shiftInvariant hs _ _ _) hp,
    ← vecElt_add, ← vecElt_add, ← vecElt_add]
  congr 1
  have e : ∀ v : ModelSpace K P, v + genVal (coordOf (.inl i)) false v +
      genBlockInv (coordOf (.inl i)) v + genBlockInv' (coordOf (.inl i)) v =
      (genBlock (P := P) i + genBlockInv i + genBlockInv' i + 1 : End) v := by
    intro v
    simp only [LinearMap.add_apply, one_apply_eq_self]
    show v + genBlock i v + genBlockInv i v + genBlockInv' i v = _
    abel
  rw [e, starSum_eq, blockOp, LinearMap.add_apply, mul_apply_eq_comp, coordAction_one,
    one_apply_eq_self, pointAction_basisVec, coordAction_basisVec]
  rw [Finset.sum_eq_zero fun j _ => by simp only [hι, matStar_col, zero_smul], zero_add]

theorem starFix_vecElt {c : Fin K} {ι : Fin K → Fin 3} {ω : ConfigPoint K P}
    (hω : c ∉ fixedSet ω) :
    (modelElements (K := K) (P := P)).starFix (some c) (vecElt (basisVec (ι, ω))) =
      vecElt (basisVec (ι, fixPoint c ω)) := by
  unfold MachineElements.starFix
  show vecElt _ * MulAut.conj (SemidirectProduct.inr (sUnit (some c))) (vecElt _) = _
  rw [conj_inr_vecElt, ← vecElt_add]
  show vecElt (basisVec (ι, ω) + (1 + fixOp c) (basisVec (ι, ω))) = _
  rw [LinearMap.add_apply, one_apply_eq_self, ← add_assoc, vec_add_self, zero_add,
    fixOp_basisVec, ite_eq_left hω]

theorem starA_vecW {c : Fin K} {w : ExtConfig K} (h : c ∉ w.2.2) :
    (modelElements (K := K) (P := P)).starA c (vecW w) = vecW (shiftW c w) := by
  rw [vecW, starA_vecElt rfl h, vecW]
  show vecElt (basisVec (_, .inr (Quot.mk _ (shiftCfg c w)))) = _
  rw [shiftCfg_of_notMem h]

theorem starFix_vecW {c : Fin K} {w : ExtConfig K} (h : c ∉ w.2.2) :
    (modelElements (K := K) (P := P)).starFix (some c) (vecW w) = vecW (fixCfg c w) := by
  rw [vecW, starFix_vecElt h]
  rfl

theorem fixedSetOf_singleton_none : fixedSetOf ({none} : Finset (Option (Fin K))) = ∅ := by
  ext d
  simp [fixedSetOf]

theorem modelElements_X (q : ℕ) :
    (modelElements (K := K) (P := P)).X q = vecW (q, 0, ∅) := by
  show vecElt (basisVec (fun _ => 0, pointOf q {none})) = _
  unfold pointOf
  rw [ite_eq_left (Finset.mem_singleton_self none), fixedSetOf_singleton_none]
  rfl

theorem modelElements_machineRelations : (modelElements (K := K) (P := P)).MachineRelations P :=
  { modelElements_commutationRelations with
    inc := fun q c j hc hP => by
      rw [modelElements_X, modelElements_X, starA_vecW (Finset.notMem_empty _)]
      exact vecW_eq_of_move (Move.inc (c := ⟨c, hc⟩) 0 ∅ hP)
    dec_pos := fun q c j l hc hP => by
      rw [modelElements_X, modelElements_X, starA_vecW (Finset.notMem_empty _)]
      exact vecW_eq_of_move (Move.decPos (c := ⟨c, hc⟩) 0 ∅ hP)
    dec_zero := fun q c j l hc hP => by
      rw [modelElements_X, modelElements_X, starFix_vecW (Finset.notMem_empty _),
        starFix_vecW (Finset.notMem_empty _)]
      exact vecW_eq_of_move (Move.decZero (c := ⟨c, hc⟩) 0 _ hP (Finset.mem_insert_self _ _) rfl)
    halt := by
      rw [modelElements_X, vecW, vecElt_eq_one_iff]
      exact basisVec_mem_haltedSpace ⟨0, ∅, rfl⟩ }

theorem iterate_starA_vecW {c : Fin K} {q : ℕ} {g : Fin K → ℕ} {s : Finset (Fin K)}
    (h : c ∉ s) (k : ℕ) :
    ((modelElements (K := K) (P := P)).starA c)^[k] (vecW (q, g, s)) =
      vecW (q, update g c (g c + k), s) := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, Nat.add_zero, update_eq_self]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, starA_vecW h]
    show vecW (q, incAt (update g c (g c + k)) c, s) = _
    rw [incAt, update_idem, update_self, Nat.add_assoc]

theorem starPow_vecW (m : Fin K → ℕ) (q : ℕ) :
    ∀ (L : List (Fin K)), L.Nodup → ∀ m' : Fin K → ℕ,
      compList (fun c => ((modelElements (K := K) (P := P)).starA c)^[m c]) L (vecW (q, m', ∅)) =
        vecW (q, fun d => if d ∈ L then m' d + m d else m' d, ∅)
  | [], _, m' => by
    rw [compList_nil]
    simp
  | c :: L, hL, m' => by
    rw [compList_cons, Function.comp_apply, starPow_vecW m q L (List.nodup_cons.mp hL).2 m',
      iterate_starA_vecW (Finset.notMem_empty c)]
    have hc : c ∉ L := (List.nodup_cons.mp hL).1
    congr 3
    funext d
    by_cases hd : d = c
    · subst hd
      simp [hc]
    · simp [hd]

theorem fixAll_vecW (q : ℕ) (m : Fin K → ℕ) :
    ∀ (L : List (Fin K)), L.Nodup → ∀ s : Finset (Fin K), (∀ c ∈ L, c ∉ s) →
      compList (fun c => (modelElements (K := K) (P := P)).starFix (some c)) L (vecW (q, m, s)) =
        vecW (q, m, s ∪ L.toFinset)
  | [], _, s, _ => by
    rw [compList_nil, List.toFinset_nil, Finset.union_empty]
    rfl
  | c :: L, hL, s, hs => by
    rw [compList_cons, Function.comp_apply,
      fixAll_vecW q m L (List.nodup_cons.mp hL).2 s fun d hd => hs d (List.mem_cons_of_mem c hd)]
    have hc : c ∉ s ∪ L.toFinset := by
      rw [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hs c List.mem_cons_self, (List.nodup_cons.mp hL).1⟩
    rw [starFix_vecW hc]
    show vecW (q, m, insert c (s ∪ L.toFinset)) = _
    rw [List.toFinset_cons, Finset.union_insert]

def inputCounters (n : ℕ) : Fin K → ℕ := fun c => if c.val = 0 then n else 0

theorem modelElements_designated (n : ℕ) :
    (modelElements (K := K) (P := P)).designated n = vecW (1, inputCounters n, Finset.univ) := by
  unfold MachineElements.designated MachineElements.starPow MachineElements.fixAll
  rw [modelElements_X, starPow_vecW _ 1 _ (List.nodup_finRange K),
    fixAll_vecW 1 _ _ (List.nodup_finRange K) ∅ fun c _ => Finset.notMem_empty c]
  congr 3
  · funext d
    simp [inputCounters]
  · ext d
    simp

theorem extend_inputCounters (hK : 0 < K) (n : ℕ) :
    extend (inputCounters (K := K) n) = fun k => if k = 0 then n else 0 := by
  funext k
  unfold extend inputCounters
  split
  · rfl
  · next h =>
    rw [ite_eq_right (by omega)]

theorem modelElements_designated_ne_one (hK : 0 < K) (n : ℕ)
    (h : ¬ Halts P (1, fun k => if k = 0 then n else 0)) :
    (modelElements (K := K) (P := P)).designated n ≠ 1 := by
  intro e
  rw [modelElements_designated, vecW, vecElt_eq_one_iff] at e
  have k := halts_of_isHalted (isHalted_of_basisVec_mem e)
  rw [extend_inputCounters hK] at k
  exact h k

end B0127.Groups
