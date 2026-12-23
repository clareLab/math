module

public import B0059.ZeroSwap.Operators

@[expose] public section

namespace B0059

open Matrix

noncomputable section

theorem sum_indicator_mul {O : Type} [Fintype O] [DecidableEq O] (a b : O) :
    ∑ r : O, star (if a = r then (1 : ℂ) else 0) * (if b = r then 1 else 0) =
      if a = b then 1 else 0 := by
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

theorem unitary_mul {ι : Type} [Fintype ι] [DecidableEq ι] {V W : Matrix ι ι ℂ}
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) : (V * W)ᴴ * (V * W) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, hW]

variable {d : ℕ} [NeZero d]

theorem encodeFlag_unitary : (encodeFlag (d := d)).matᴴ * encodeFlag.mat = 1 := by
  refine ColumnMonomial.unitary_of _ ?_ fun _ => by simp [encodeFlag]
  refine Function.Involutive.injective fun ξ => ?_
  obtain ⟨s, ⟨f, m, p, a1, a2, t⟩⟩ := ξ
  have h := encodeFlagMap_involutive (s, f, m)
  simp only [encodeFlag, Prod.mk.eta, h]

theorem xorCopy_unitary (r : ZMod 2) :
    (xorCopyA (d := d) r).matᴴ * (xorCopyA r).mat = 1 ∧
      (xorCopyB (d := d) r).matᴴ * (xorCopyB r).mat = 1 := by
  constructor <;>
  · refine ColumnMonomial.unitary_of _ ?_ fun _ => by simp [xorCopyA, xorCopyB]
    rintro ⟨s, ⟨f, m, p, a1, a2, t⟩⟩ ⟨s', ⟨f', m', p', a1', a2', t'⟩⟩ h
    simp only [xorCopyA, xorCopyB, Prod.mk.injEq, Anc.mk.injEq, add_left_inj] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl

theorem conditionalSwap_unitary :
    (loadMsgA (d := d)).matᴴ * loadMsgA.mat = 1 ∧ (loadMsgB (d := d)).matᴴ * loadMsgB.mat = 1 ∧
      (retrieveMsgA (d := d)).matᴴ * retrieveMsgA.mat = 1 ∧
      (retrieveMsgB (d := d)).matᴴ * retrieveMsgB.mat = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine ColumnMonomial.unitary_of _ ?_ fun _ => by
      simp [loadMsgA, loadMsgB, retrieveMsgA, retrieveMsgB]
    rintro ⟨s, ⟨f, m, p, a1, a2, t⟩⟩ ⟨s', ⟨f', m', p', a1', a2', t'⟩⟩ h
    simp only [loadMsgA, loadMsgB, retrieveMsgA, retrieveMsgB] at h
    split_ifs at h <;> simp_all

theorem pauliCorrectA_unitary (y : Bell d) :
    (pauliCorrectA y).matᴴ * (pauliCorrectA y).mat = 1 := by
  refine ColumnMonomial.unitary_of _ ?_ fun ξ => ?_
  · rintro ⟨s, ⟨f, m, p, a1, a2, t⟩⟩ ⟨s', ⟨f', m', p', a1', a2', t'⟩⟩ h
    simp only [pauliCorrectA] at h
    split_ifs at h <;> simp_all
  · simp only [pauliCorrectA]
    split_ifs
    · exact norm_stdAddChar _
    · exact norm_one

theorem pauliCorrectB_unitary (x : Bell d) :
    (pauliCorrectB x).matᴴ * (pauliCorrectB x).mat = 1 := by
  refine ColumnMonomial.unitary_of _ ?_ fun ξ => ?_
  · rintro ⟨s, ⟨f, m, p, a1, a2, t⟩⟩ ⟨s', ⟨f', m', p', a1', a2', t'⟩⟩ h
    simp only [pauliCorrectB] at h
    split_ifs at h <;> simp_all
  · simp only [pauliCorrectB]
    split_ifs
    · exact norm_one
    · exact norm_stdAddChar _

theorem phaseFix_unitary (c : ZMod 2) :
    (phaseFixA (d := d) c).matᴴ * (phaseFixA c).mat = 1 ∧
      (phaseFixB (d := d) c).matᴴ * (phaseFixB c).mat = 1 :=
  ⟨ColumnMonomial.unitary_of _ Function.injective_id fun _ => norm_stdAddChar _,
    ColumnMonomial.unitary_of _ Function.injective_id fun _ => norm_stdAddChar _⟩

theorem swapFlag_unitary :
    (swapFlagA (d := d)).matᴴ * swapFlagA.mat = 1 ∧
      (swapFlagB (d := d)).matᴴ * swapFlagB.mat = 1 := by
  constructor <;>
  · refine ColumnMonomial.unitary_of _ ?_ fun _ => by simp [swapFlagA, swapFlagB]
    rintro ⟨s, ⟨f, m, p, a1, a2, t⟩⟩ ⟨s', ⟨f', m', p', a1', a2', t'⟩⟩ h
    simp only [swapFlagA, swapFlagB, Prod.mk.injEq, Anc.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl

theorem parityA_complete : ∑ r : ZMod 2, (parityA (d := d) r).matᴴ * (parityA r).mat = 1 := by
  refine ColumnMonomial.complete_of_tgt _ (parityA (d := d) 0).tgt (fun _ => rfl) ?_
  rintro ⟨s, ⟨f, m, p, a1, a2, t⟩⟩ ⟨s', ⟨f', m', p', a1', a2', t'⟩⟩ h
  have hs : s = s' := congrArg (fun z : Loc d => z.1) h
  have hf : f = f' := congrArg (fun z : Loc d => z.2.f) h
  have hm : m = m' := congrArg (fun z : Loc d => z.2.m) h
  have hp : p = p' := congrArg (fun z : Loc d => z.2.p) h
  have ha : a2 = a2' := congrArg (fun z : Loc d => z.2.a2) h
  have ht : t = t' := congrArg (fun z : Loc d => z.2.t) h
  subst hs hf hm hp ha ht
  simp only [parityA]
  rw [sum_indicator_mul]
  by_cases h1 : a1 = a1'
  · subst h1
    simp
  · rw [ite_eq_right (fun h => h1 (add_right_cancel h)), ite_eq_right]
    exact fun h => h1 (congrArg (fun z : Loc d => z.2.a1) h)

theorem parityB_complete : ∑ r : ZMod 2, (parityB (d := d) r).matᴴ * (parityB r).mat = 1 := by
  refine ColumnMonomial.complete_of_tgt _ (parityB (d := d) 0).tgt (fun _ => rfl) ?_
  rintro ⟨s, ⟨f, m, p, a1, a2, t⟩⟩ ⟨s', ⟨f', m', p', a1', a2', t'⟩⟩ h
  have hs : s = s' := congrArg (fun z : Loc d => z.1) h
  have hf : f = f' := congrArg (fun z : Loc d => z.2.f) h
  have hm : m = m' := congrArg (fun z : Loc d => z.2.m) h
  have hp : p = p' := congrArg (fun z : Loc d => z.2.p) h
  have ha : a1 = a1' := congrArg (fun z : Loc d => z.2.a1) h
  have ht : t = t' := congrArg (fun z : Loc d => z.2.t) h
  subst hs hf hm hp ha ht
  simp only [parityB]
  rw [sum_indicator_mul]
  by_cases h2 : a2 = a2'
  · subst h2
    simp
  · rw [ite_eq_right (fun h => h2 (add_right_cancel h)), ite_eq_right]
    exact fun h => h2 (congrArg (fun z : Loc d => z.2.a2) h)

theorem hadamardErase_complete :
    ∑ c : ZMod 2, (hadamardErase (d := d) c).matᴴ * (hadamardErase c).mat = 1 := by
  refine ColumnMonomial.complete_of_tgt _ (hadamardErase (d := d) 0).tgt (fun _ => rfl) ?_
  rintro ⟨s, ⟨f, m, p, a1, a2, t⟩⟩ ⟨s', ⟨f', m', p', a1', a2', t'⟩⟩ h
  have hs : s = s' := congrArg (fun z : Loc d => z.1) h
  have hm : m = m' := congrArg (fun z : Loc d => z.2.m) h
  have hp : p = p' := congrArg (fun z : Loc d => z.2.p) h
  have ha1 : a1 = a1' := congrArg (fun z : Loc d => z.2.a1) h
  have ha2 : a2 = a2' := congrArg (fun z : Loc d => z.2.a2) h
  have ht : t = t' := congrArg (fun z : Loc d => z.2.t) h
  subst hs hm hp ha1 ha2 ht
  simp only [hadamardErase]
  rw [hadamard_complete]
  by_cases hf : f = f'
  · subst hf
    simp
  · rw [ite_eq_right hf, ite_eq_right]
    exact fun h => hf (congrArg (fun z : Loc d => z.2.f) h)

theorem sum_star_inv_mul_inv : ∑ _x : Bell d, star ((d : ℂ)⁻¹) * (d : ℂ)⁻¹ = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
    star_inv₀, star_natCast]
  push_cast
  field_simp

theorem bellMeasureA_complete : ∑ x : Bell d, (bellMeasureA x).matᴴ * (bellMeasureA x).mat = 1 := by
  refine ColumnMonomial.complete_of_tgt _ (bellMeasureA (d := d) (0, 0)).tgt (fun _ => rfl) ?_
  rintro ⟨s, ⟨f, m, p, a1, a2, t⟩⟩ ⟨s', ⟨f', m', p', a1', a2', t'⟩⟩ h
  simp only [bellMeasureA] at h ⊢
  by_cases h1 : f = 0 ∧ a2 = 1
  · by_cases h2 : f' = 0 ∧ a2' = 1
    · rw [ite_eq_left h1, ite_eq_left h2] at h
      simp only [ite_eq_left h1, ite_eq_left h2]
      rw [h, sum_star_inv_mul_inv, ite_eq_left rfl]
    · rw [ite_eq_left h1, ite_eq_right h2] at h
      have hf : f = f' := congrArg (fun z : Loc d => z.2.f) h
      have ha : a2 = a2' := congrArg (fun z : Loc d => z.2.a2) h
      exact absurd ⟨hf ▸ h1.1, ha ▸ h1.2⟩ h2
  · by_cases h2 : f' = 0 ∧ a2' = 1
    · rw [ite_eq_right h1, ite_eq_left h2] at h
      have hf : f = f' := congrArg (fun z : Loc d => z.2.f) h
      have ha : a2 = a2' := congrArg (fun z : Loc d => z.2.a2) h
      exact absurd ⟨hf ▸ h2.1, ha ▸ h2.2⟩ h1
    · rw [ite_eq_right h1, ite_eq_right h2] at h
      have hs : s = s' := congrArg (fun z : Loc d => z.1) h
      have hf : f = f' := congrArg (fun z : Loc d => z.2.f) h
      have hm : m = m' := congrArg (fun z : Loc d => z.2.m) h
      have ha1 : a1 = a1' := congrArg (fun z : Loc d => z.2.a1) h
      have ha2 : a2 = a2' := congrArg (fun z : Loc d => z.2.a2) h
      subst hs hf hm ha1 ha2
      simp only [ite_eq_right h1]
      rw [bell_complete]
      by_cases hpt : p = p' ∧ t = t'
      · obtain ⟨rfl, rfl⟩ := hpt
        simp
      · rw [ite_eq_right hpt, ite_eq_right]
        exact fun h => hpt ⟨congrArg (fun z : Loc d => z.2.p) h,
          congrArg (fun z : Loc d => z.2.t) h⟩

theorem bellMeasureB_complete : ∑ y : Bell d, (bellMeasureB y).matᴴ * (bellMeasureB y).mat = 1 := by
  refine ColumnMonomial.complete_of_tgt _ (bellMeasureB (d := d) (0, 0)).tgt (fun _ => rfl) ?_
  rintro ⟨s, ⟨f, m, p, a1, a2, t⟩⟩ ⟨s', ⟨f', m', p', a1', a2', t'⟩⟩ h
  simp only [bellMeasureB] at h ⊢
  by_cases h1 : a1 = 0 ∧ f = 1
  · by_cases h2 : a1' = 0 ∧ f' = 1
    · rw [ite_eq_left h1, ite_eq_left h2] at h
      have hs : s = s' := congrArg (fun z : Loc d => z.1) h
      have hf : f = f' := congrArg (fun z : Loc d => z.2.f) h
      have hm : m = m' := congrArg (fun z : Loc d => z.2.m) h
      have ha1 : a1 = a1' := congrArg (fun z : Loc d => z.2.a1) h
      have ha2 : a2 = a2' := congrArg (fun z : Loc d => z.2.a2) h
      subst hs hf hm ha1 ha2
      simp only [ite_eq_left h1]
      rw [bell_complete]
      by_cases hpt : p = p' ∧ t = t'
      · obtain ⟨rfl, rfl⟩ := hpt
        simp
      · rw [ite_eq_right hpt, ite_eq_right]
        exact fun h => hpt ⟨congrArg (fun z : Loc d => z.2.p) h,
          congrArg (fun z : Loc d => z.2.t) h⟩
    · rw [ite_eq_left h1, ite_eq_right h2] at h
      have hf : f = f' := congrArg (fun z : Loc d => z.2.f) h
      have ha : a1 = a1' := congrArg (fun z : Loc d => z.2.a1) h
      exact absurd ⟨ha ▸ h1.1, hf ▸ h1.2⟩ h2
  · by_cases h2 : a1' = 0 ∧ f' = 1
    · rw [ite_eq_right h1, ite_eq_left h2] at h
      have hf : f = f' := congrArg (fun z : Loc d => z.2.f) h
      have ha : a1 = a1' := congrArg (fun z : Loc d => z.2.a1) h
      exact absurd ⟨ha ▸ h2.1, hf ▸ h2.2⟩ h1
    · rw [ite_eq_right h1, ite_eq_right h2] at h
      simp only [ite_eq_right h1, ite_eq_right h2]
      rw [h, sum_star_inv_mul_inv, ite_eq_left rfl]

theorem round1_complete : ∑ r1, (round1 (d := d) r1).matᴴ * (round1 r1).mat = 1 := by
  simp only [round1, ← ColumnMonomial.mat_comp]
  exact complete_mul_right _ _ parityA_complete encodeFlag_unitary

theorem round2_complete (r1 : ZMod 2) :
    ∑ r2, (round2 (d := d) r1 r2).matᴴ * (round2 r1 r2).mat = 1 := by
  simp only [round2, ← ColumnMonomial.mat_comp]
  exact complete_mul_right _ _ parityB_complete
    (unitary_mul (xorCopy_unitary r1).2 encodeFlag_unitary)

theorem round3_complete (r2 : ZMod 2) :
    ∑ x, (round3 (d := d) r2 x).matᴴ * (round3 r2 x).mat = 1 := by
  simp only [round3, ← ColumnMonomial.mat_comp]
  exact complete_mul_right _ _ bellMeasureA_complete
    (unitary_mul conditionalSwap_unitary.1 (xorCopy_unitary r2).1)

theorem round4_complete (x : Bell d) : ∑ yc, (round4 x yc).matᴴ * (round4 x yc).mat = 1 := by
  simp only [round4, ← ColumnMonomial.mat_comp]
  exact complete_prod
    (fun y => retrieveMsgB.mat * ((pauliCorrectB x).mat * ((bellMeasureB y).mat * loadMsgB.mat)))
    (fun c => (hadamardErase c).mat)
    (complete_mul_left _ _ (complete_mul_left _ _ (complete_mul_right _ _ bellMeasureB_complete
      conditionalSwap_unitary.2.1) (pauliCorrectB_unitary x)) conditionalSwap_unitary.2.2.2)
    hadamardErase_complete

theorem round5_complete (yc : Bell d × ZMod 2) :
    ∑ c, (round5 yc c).matᴴ * (round5 yc c).mat = 1 := by
  simp only [round5, ← ColumnMonomial.mat_comp]
  have e : ∀ c, encodeFlag.mat * swapFlagA.mat *
      ((phaseFixA yc.2).mat *
        ((hadamardErase c).mat * (retrieveMsgA.mat * (pauliCorrectA yc.1).mat))) =
        encodeFlag.mat * swapFlagA.mat * (phaseFixA yc.2).mat * (hadamardErase c).mat *
          (retrieveMsgA.mat * (pauliCorrectA yc.1).mat) := by
    intro c
    simp only [Matrix.mul_assoc]
  simp only [e]
  exact complete_sandwich _ _ _ hadamardErase_complete
    (unitary_mul conditionalSwap_unitary.2.2.1 (pauliCorrectA_unitary yc.1))
    (unitary_mul (unitary_mul encodeFlag_unitary swapFlag_unitary.1) (phaseFix_unitary yc.2).1)

theorem round6_unitary (c : ZMod 2) : (round6 (d := d) c).matᴴ * (round6 c).mat = 1 := by
  simp only [round6, ← ColumnMonomial.mat_comp]
  exact unitary_mul (unitary_mul encodeFlag_unitary swapFlag_unitary.2) (phaseFix_unitary c).2

end

end B0059
