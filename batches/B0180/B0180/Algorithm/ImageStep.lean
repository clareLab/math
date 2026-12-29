module

public import B0180.Algorithm.ImageLevel

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ} [NeZero d]

section Step

variable {H : State → Prop} {Λ : AddSubgroup (Fin d → ℤ)} {l B W N : ℕ} {A : Finset (Cut d)}
  {st ln : ℕ → ℕ} {recs : ℕ → ℕ → Fin d × ℤ × ℤ} {a : Fin d} {z res : Fin d → ℤ}

theorem scanned_bounds (hs : RecordSpec Λ l N W A st ln recs)
    {u i : ℕ} (hil : i ≤ l) {lo hi : Fin d → ℤ}
    (hb : ∀ t, |lo t| ≤ ((2 * W + 2 * u : ℕ) : ℤ) ∧ |hi t| ≤ ((2 * W + 2 * u : ℕ) : ℤ))
    (t : Fin d) :
    |cellLower (Piv Λ i)ᶜ (recordCuts (recs i) (ln i)) lo hi z t| ≤ ((2 * W + 2 * u : ℕ) : ℤ) ∧
      |upperCut (Piv Λ i)ᶜ (recordCuts (recs i) (ln i)) lo hi z t| ≤
        ((2 * W + 2 * u : ℕ) : ℤ) + 1 := by
  have hK : ∀ κ ∈ recordCuts (recs i) (ln i), |κ.2| ≤ ((2 * W + 2 * u : ℕ) : ℤ) := by
    intro κ hκ
    refine (recordCuts_bound (W := (W : ℤ)) (fun v hv => hs.bound i hil v hv) κ hκ).trans ?_
    push_cast
    omega
  exact ⟨abs_cellLower_le hK z t (hb t).1, abs_upperCut_le hK z t (hb t).2⟩

theorem triple_levelFinal (hh : ImageHyp H Λ l B st ln recs a Q base)
    (hm : ImageFormula Λ l B W A a z Q) (hs : RecordSpec Λ l N W A st ln recs)
    {u i : ℕ} (hiu : i + u = l) {lo hi : Fin d → ℤ}
    (hb : ∀ t, |lo t| ≤ ((2 * W + 2 * u : ℕ) : ℤ) ∧ |hi t| ≤ ((2 * W + 2 * u : ℕ) : ℤ))
    (hres : repMap Λ i (cellLo Λ i (levelLength Λ i) (cutsAt Λ l A u) lo hi z)
      (cellHi Λ i (levelLength Λ i) (cutsAt Λ l A u) lo hi z) a z = res) :
    Triple Q base finalStep (LevelScanned H Λ B st ln recs z lo hi u i)
      (ImageInv H Λ l W A a z res (u + 1)) (400 + d * 1500) := by
  have hil : i ≤ l := by omega
  let K := recordCuts (recs i) (ln i)
  let lo' := cellLower (Piv Λ i)ᶜ K lo hi z
  let up := upperCut (Piv Λ i)ᶜ K lo hi z
  have hK : K = cutsOf Λ i (levelLength Λ i) (cutsAt Λ l A u) := by
    refine recordCuts_eq ?_
    rw [hs.image i hil, show l - i = u by omega]
  let Gf := fun σ => (Loaded (LevelCore H u) Λ B (st i) (ln i) i σ ∧ Slot d 44 lo' σ) ∧
    Slot d 45 up σ
  have hf : FinalInput Gf i (Piv Λ i) a lo' up (tableOffset d B i) (reductionRadius d B i)
      (redS Λ i) Q base :=
    ⟨fun σ h => hh.dim σ h.1.1.base.1, fun σ h => h.1.1.level,
      fun σ h => (hh.tables σ h.1.1.base.1).flags i hil, fun σ h => h.1.2, fun σ h => h.2,
      fun σ h => hh.coordinate σ h.1.1.base.1, fun σ h => h.1.1.offset, fun σ h => h.1.1.radius,
      fun σ h => (hh.tables σ h.1.1.base.1).tables i hil,
      fun k hk => ((loaded_var (core_var hh (by unfold IsScratchVar; omega))
        (by unfold LoadedVar; omega)).and (varStable_slot _ _ _)).and (varStable_slot _ _ _),
      fun b hb => ((loaded_array (core_array hh (by unfold IsScratchArray; omega))).and
        (arrayStable_slot (by omega) _)).and (arrayStable_slot (by omega) _)⟩
  have bnd := scanned_bounds (hs := hs) (u := u) (z := z) hil hb
  have hv := hm.values
  have hfin := triple_finalStep (z := z) (V := 3 * W + 2 * u + 2) hf hm.dim
    (by have := hm.levels.2; nlinarith) (hm.shift i hil)
    (fun t => by
      have h1 := hm.point t
      have : W + 1 ≤ Q := by nlinarith
      have : ((W : ℕ) : ℤ) + 1 ≤ Q := by exact_mod_cast this
      linarith)
    (hm.table i hil).1 (hm.table i hil).2.1 (hm.table i hil).2.2
    (fun t => ⟨(bnd t).1.trans (by push_cast; omega), (bnd t).2.trans (by push_cast; omega),
      (hm.image i hil t).trans (by push_cast; omega)⟩)
    (by nlinarith)
  refine hfin.mono (fun σ h => ⟨⟨⟨h.1.1.1.mono fun h' => h'.1.1.1, h.1.1.2⟩, h.1.2⟩,
    h.1.1.1.base.1.2⟩) (fun σ h => ⟨h.1.1.1.1.base.1, Or.inr ⟨h.2, ?_⟩⟩) le_rfl
  rw [← hres, cellHi_eq, ← hK]
  rw [repMap_eq_wrapValue]
  have e : cellLo Λ i (levelLength Λ i) (cutsAt Λ l A u) lo hi z = lo' := by
    unfold cellLo
    rw [← hK]
  rw [e]
  exact h.1.2

omit [NeZero d] in
theorem levelLength_succ (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) :
    levelLength Λ (i + 1) = cl Λ i := by
  simp [levelLength]

omit [NeZero d] in
theorem levelLength_zero (Λ : AddSubgroup (Fin d → ℤ)) : levelLength Λ 0 = 0 := by
  simp [levelLength]

theorem triple_levelTile (hh : ImageHyp H Λ l B st ln recs a Q base)
    (hm : ImageFormula Λ l B W A a z Q) (hs : RecordSpec Λ l N W A st ln recs)
    {u i : ℕ} (hiu : i + 1 + u = l) {lo hi : Fin d → ℤ}
    (hb : ∀ t, |lo t| ≤ ((2 * W + 2 * u : ℕ) : ℤ) ∧ |hi t| ≤ ((2 * W + 2 * u : ℕ) : ℤ))
    (heq : tileMap Λ (i + 1) lo hi (cutsAt Λ l A u) a z = res)
    (hstrip : StripBelow
      (cellLower (Piv Λ (i + 1))ᶜ (recordCuts (recs (i + 1)) (ln (i + 1))) lo hi z)
      (upperCut (Piv Λ (i + 1))ᶜ (recordCuts (recs (i + 1)) (ln (i + 1))) lo hi z)
      (recs (i + 1)) (ln (i + 1))) :
    Triple Q base tileStep (LevelScanned H Λ B st ln recs z lo hi u (i + 1))
      (ImageInv H Λ l W A a z res (u + 1)) (200 + d * 900) := by
  have hil : i + 1 ≤ l := by omega
  let K := recordCuts (recs (i + 1)) (ln (i + 1))
  let lo' := cellLower (Piv Λ (i + 1))ᶜ K lo hi z
  let up := upperCut (Piv Λ (i + 1))ᶜ K lo hi z
  have hK : K = cutsOf Λ (i + 1) (cl Λ i) (cutsAt Λ l A u) := by
    rw [← levelLength_succ]
    refine recordCuts_eq ?_
    rw [hs.image (i + 1) hil, show l - (i + 1) = u by omega]
  have elo : cellLo Λ (i + 1) (cl Λ i) (cutsAt Λ l A u) lo hi z = lo' := by
    unfold cellLo
    rw [← hK]
  have ehi : cellHi Λ (i + 1) (cl Λ i) (cutsAt Λ l A u) lo hi z = fun t => up t - 1 := by
    rw [cellHi_eq, ← hK]
  have hsc : StripCell Λ (i + 1) (cl Λ i) (cutsAt Λ l A u)
      (cellLo Λ (i + 1) (cl Λ i) (cutsAt Λ l A u) lo hi z)
      (cellHi Λ (i + 1) (cl Λ i) (cutsAt Λ l A u) lo hi z) := by
    have h := (stripBelow_iff (hs.image (i + 1) hil) lo' up).1 hstrip
    rw [show l - (i + 1) = u by omega, levelLength_succ] at h
    rw [elo, ehi]
    exact h
  let Gp := fun σ => (LevelCore H u σ ∧ σ.arrays 1 130 = 1) ∧ Slot d 9 z σ
  let Gt := fun σ => (Loaded Gp Λ B (st (i + 1)) (ln (i + 1)) (i + 1) σ ∧ Slot d 44 lo' σ) ∧
    Slot d 45 up σ
  have gpv : ∀ k, IsScratchVar k → k ≠ 130 → VarStable Gp k := fun k hk h130 =>
    ((core_var hh hk).and (varStable_var h130 _)).and (varStable_slot _ _ _)
  have gpa : ∀ b, IsScratchArray b → b ≠ 9 → ArrayStable Gp b := fun b hb h9 =>
    ((core_array hh hb).and (arrayStable_var _ _ _)).and (arrayStable_slot h9 _)
  have hg : TileInput Gt (i + 1) (Piv Λ (i + 1)) (cl Λ i) (pv (cv Λ) i)
      ((tau i * cl Λ i : ℕ) : ℤ) lo' up z Q base :=
    ⟨fun σ h => hh.dim σ h.1.1.base.1.1.1, fun σ h => h.1.1.level,
      fun σ h => (hh.tables σ h.1.1.base.1.1.1).flags (i + 1) hil,
      fun σ h => h.1.1.length (Nat.succ_pos i), fun σ h => h.1.1.pivot (Nat.succ_pos i),
      fun σ h => h.1.1.top (Nat.succ_pos i), fun σ h => h.1.2, fun σ h => h.2,
      fun σ h => h.1.1.base.2,
      fun k hk => ((loaded_var (gpv k (by unfold IsScratchVar; omega) (by omega))
        (by unfold LoadedVar; omega)).and (varStable_slot _ _ _)).and (varStable_slot _ _ _),
      fun b hb => ((loaded_array (gpa b (by unfold IsScratchArray; omega) (by omega))).and
        (arrayStable_slot (by omega) _)).and (arrayStable_slot (by omega) _)⟩
  have bnd := scanned_bounds (hs := hs) (u := u) (z := z) hil hb
  have hv := hm.values
  obtain ⟨hc1, hcW⟩ := hm.length i (by omega)
  have htop := hm.top i (by omega)
  have hlv : i + 1 ≤ l := hil
  have tile := triple_tileStep (V := 2 * W + 2 * u + 1) hg hm.dim
    (by have := hm.levels.2; nlinarith) hc1 (by omega)
    (fun t => ⟨(bnd t).1.trans (by push_cast; omega), (bnd t).2.trans (by push_cast; omega),
      (hm.point t).trans (by push_cast; omega)⟩) (by nlinarith) (by omega)
  refine tile.mono (fun σ h => ⟨⟨h.1.1.1.mono fun h' => ⟨h'.1.1, h'.1.2⟩, h.1.1.2⟩, h.1.2⟩)
    (fun σ h => ⟨h.1.1.1.base.1.1.1, Or.inl ⟨h.1.1.1.base.1.2, by omega, _, _,
      ⟨⟨h.2.1, h.2.2⟩, h.1.1.1.base.2⟩, fun t => ?_, ?_⟩⟩) le_rfl
  · have hW : (2 * (W : ℤ)) ≤ ((2 * W + 2 * u : ℕ) : ℤ) := by push_cast; omega
    have tb := tile_bounds (Pv := Piv Λ (i + 1)) (p := pv (cv Λ) i) (cl := cl Λ i)
      (lo := lo') (up := up) (z := z) (tc := ((tau i * cl Λ i : ℕ) : ℤ))
      (V := ((2 * W + 2 * u : ℕ) : ℤ)) (W := (W : ℤ)) hc1 (by exact_mod_cast hcW)
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast htop) hW
      (fun t => ⟨(bnd t).1, (bnd t).2, hm.point t⟩) t
    have e : ((2 * W + 2 * (u + 1) : ℕ) : ℤ) = ((2 * W + 2 * u : ℕ) : ℤ) + 2 := by
      push_cast
      ring
    rw [e]
    exact tb
  · rw [show l - (u + 1) = i by omega]
    show tileMap Λ i _ _ (descA Λ (l - u - 1) (cutsAt Λ l A u)) a z = res
    rw [show l - u - 1 = i by omega, tileLo_eq, tileHi_eq, ← heq, tileMap_succ_of_strip Λ a hsc,
      elo, ehi]

theorem triple_levelBody (hh : ImageHyp H Λ l B st ln recs a Q base)
    (hm : ImageFormula Λ l B W A a z Q) (hs : RecordSpec Λ l N W A st ln recs) (hN : N ≤ Q)
    {u i : ℕ} (hiu : i + u = l) {lo hi : Fin d → ℤ}
    (hb : ∀ t, |lo t| ≤ ((2 * W + 2 * u : ℕ) : ℤ) ∧ |hi t| ≤ ((2 * W + 2 * u : ℕ) : ℤ))
    (heq : tileMap Λ i lo hi (cutsAt Λ l A u) a z = res) :
    Triple Q base levelBody (LevelStart H z lo hi u) (ImageInv H Λ l W A a z res (u + 1))
      (levelCost d N) := by
  have scan := triple_levelScan (hh := hh) (hm := hm) (hs := hs) hN hiu hb (i := i)
  have hil : i ≤ l := by omega
  have lev : ∀ σ, LevelScanned H Λ B st ln recs z lo hi u i σ → σ.arrays 1 132 = (i : ℤ) :=
    fun σ h => h.1.1.1.level
  have branch : Triple Q base (.cond (.var 132) (.cond (.var 143) tileStep finalStep) finalStep)
      (LevelScanned H Λ B st ln recs z lo hi u i) (ImageInv H Λ l W A a z res (u + 1))
      (420 + d * 1500) := by
    cases i with
    | zero =>
      have hres : repMap Λ 0 (cellLo Λ 0 (levelLength Λ 0) (cutsAt Λ l A u) lo hi z)
          (cellHi Λ 0 (levelLength Λ 0) (cutsAt Λ l A u) lo hi z) a z = res := by
        rw [levelLength_zero, ← tileMap_zero_apply, heq]
      have fin := triple_levelFinal (hh := hh) (hm := hm) (hs := hs) hiu hb hres
      refine (Triple.cond (T₁ := 400 + d * 1500) (T₂ := 400 + d * 1500)
        (Triple.of_false fun σ h => h.2 (by rw [Term.val_var, lev σ h.1]; rfl))
        (fin.mono (fun σ h => h.1) (fun _ h => h) le_rfl)).mono (fun _ h => h) (fun _ h => h) ?_
      rw [max_self]
      simp only [Term.toExpression_var, Expression.length]
      omega
    | succ i =>
      have inner : Triple Q base (.cond (.var 143) tileStep finalStep)
          (LevelScanned H Λ B st ln recs z lo hi u (i + 1)) (ImageInv H Λ l W A a z res (u + 1))
          (409 + d * 1500) := by
        refine (Triple.cond_flag (e := .var 143) (T := 400 + d * 1500)
          (P := LevelScanned H Λ B st ln recs z lo hi u (i + 1)) (fun σ h => h.2) (fun hc => ?_)
          (fun hc => ?_)).mono (fun _ h => h) (fun _ h => h) ?_
        · exact (triple_levelTile (hh := hh) (hm := hm) (hs := hs) hiu hb heq hc).mono
            (fun _ h => h) (fun _ h => h) (by omega)
        · have K := recordCuts_eq (Λ := Λ) (hs.image (i + 1) hil)
          rw [show l - (i + 1) = u by omega] at K
          have hns : ¬ StripCell Λ (i + 1) (cl Λ i) (cutsAt Λ l A u)
              (cellLo Λ (i + 1) (cl Λ i) (cutsAt Λ l A u) lo hi z)
              (cellHi Λ (i + 1) (cl Λ i) (cutsAt Λ l A u) lo hi z) := by
            intro hsc
            refine hc ((stripBelow_iff (hs.image (i + 1) hil) _ _).2 ?_)
            rw [show l - (i + 1) = u by omega, levelLength_succ]
            rw [levelLength_succ] at K
            unfold cellLo at hsc
            rw [cellHi_eq, ← K] at hsc
            exact hsc
          have hres : repMap Λ (i + 1)
              (cellLo Λ (i + 1) (levelLength Λ (i + 1)) (cutsAt Λ l A u) lo hi z)
              (cellHi Λ (i + 1) (levelLength Λ (i + 1)) (cutsAt Λ l A u) lo hi z) a z = res := by
            rw [levelLength_succ, ← tileMap_succ_of_not_strip Λ a hns, heq]
          exact triple_levelFinal (hh := hh) (hm := hm) (hs := hs) hiu hb hres
        · simp only [Term.toExpression_var, Expression.length]
          omega
      refine (Triple.cond (T₁ := 409 + d * 1500) (T₂ := 400 + d * 1500)
        (inner.mono (fun σ h => h.1) (fun _ h => h) le_rfl)
        (Triple.of_false fun σ h => ?_)).mono (fun _ h => h) (fun _ h => h) ?_
      · have := h.2
        rw [Term.val_var, lev σ h.1] at this
        omega
      · simp only [Term.toExpression_var, Expression.length]
        omega
  refine (scan.seq branch).mono (fun _ h => h) (fun _ h => h) ?_
  unfold levelCost
  omega

theorem imageInv_var (hh : ImageHyp H Λ l B st ln recs a Q base) {u : ℕ} {σ : State}
    (h : ImageInv H Λ l W A a z res u σ) (v : ℤ) :
    ImageInv H Λ l W A a z res u (σ.write 1 131 v) := by
  refine ⟨hh.vars 131 (Or.inr rfl) σ v h.1, ?_⟩
  rcases h.2 with ⟨h130, hu, lo, hi, ⟨⟨s42, s43⟩, s9⟩, hb, heq⟩ | ⟨h130, s9⟩
  · exact Or.inl ⟨(write_var_ne (by decide) _).trans h130, hu, lo, hi,
      ⟨⟨varStable_slot _ _ _ σ v s42, varStable_slot _ _ _ σ v s43⟩,
        varStable_slot _ _ _ σ v s9⟩, hb, heq⟩
  · exact Or.inr ⟨(write_var_ne (by decide) _).trans h130, varStable_slot _ _ _ σ v s9⟩

theorem triple_levelStep (hh : ImageHyp H Λ l B st ln recs a Q base)
    (hm : ImageFormula Λ l B W A a z Q) (hs : RecordSpec Λ l N W A st ln recs) (hN : N ≤ Q)
    {u : ℕ} (hu : u ≤ l) :
    Triple Q base levelStep (fun σ => ∃ τ, ImageInv H Λ l W A a z res u τ ∧ σ = τ.write 1 131 u)
      (ImageInv H Λ l W A a z res (u + 1)) (levelCost d N + 10) := by
  rintro _ ⟨τ, hτ, rfl⟩
  have h' := imageInv_var (hh := hh) hτ u
  rcases h'.2 with ⟨h130, -, lo, hi, ⟨⟨s42, s43⟩, s9⟩, hb, heq⟩ | ⟨h130, s9⟩
  · have body := triple_levelBody (hh := hh) (hm := hm) (hs := hs) hN (i := l - u) (by omega) hb
      heq (τ.write 1 131 u) ⟨⟨⟨⟨h'.1, write_var_self _ _ _⟩, h130⟩, s9⟩, ⟨s42, s43⟩⟩
    rw [levelStep, Command.exec_cond, Command.cost_cond, Term.val_var, h130,
      ite_eq_left one_ne_zero, ite_eq_left one_ne_zero]
    refine ⟨body.1, ?_⟩
    have := body.2
    simp only [Term.toExpression_var, Expression.length]
    omega
  · rw [levelStep, Command.exec_cond, Command.cost_cond, Term.val_var, h130,
      ite_eq_right (not_not.2 rfl), ite_eq_right (not_not.2 rfl)]
    refine ⟨⟨h'.1, Or.inr ⟨h130, s9⟩⟩, ?_⟩
    simp only [Term.toExpression_var, Expression.length, Command.cost]
    omega

end Step

end B0180.Ram
