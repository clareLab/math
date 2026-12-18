module

public import B0016.Defs.Polar
public import B0016.Circuit.Ops
public import B0016.SD.Product
public import B0016.SD.Mix
public import B0016.Defs.Reduction

@[expose] public section

namespace B0016

open B0016.Statements

def Regular (k : ℕ) (P : Sampler × Sampler) : Prop :=
  CoinPrefixed k P.1 ∧ CoinPrefixed k P.2 ∧ OutBound P.1 ∧ OutBound P.2 ∧
    P.1.out.length = P.2.out.length

noncomputable def distrE (A : Approximator) (σ : Word) (C : Sampler) (f : Word → ℝ) : ℝ :=
  expect A (C.instrs.drop σ.length) σ (fun v => f (C.out.map (bitAt v)))

theorem prob_fixS_eq_distrE (A : Approximator) (σ : Word) (C : Sampler) (y : Word) :
    prob A (fixS σ C) y = distrE A σ C (fun x => if x = y then 1 else 0) :=
  prob_fixS A σ C y

theorem distrE_congr (A : Approximator) (σ : Word) (C : Sampler) (f g : Word → ℝ)
    (h : ∀ x : Word, x.length = C.out.length → f x = g x) : distrE A σ C f = distrE A σ C g := by
  unfold distrE
  congr 1
  funext v
  exact h _ (by simp)

theorem distrE_const (A : Approximator) (σ : Word) (C : Sampler) (c : ℝ) :
    distrE A σ C (fun _ => c) = c :=
  expect_const A _ σ c

theorem distrE_prodS (A : Approximator) (k : ℕ) (σ : Word) (C D : Sampler) (hσ : σ.length = k)
    (hC : CoinPrefixed k C) (hD : CoinPrefixed k D) (ho : OutBound C) (m : ℕ) (hm : C.out.length =
        m)
    (f g : Word → ℝ) :
    distrE A σ (prodS k C D) (fun x => f (x.take m) * g (x.drop m)) =
      distrE A σ C f * distrE A σ D g := by
  subst hσ hm
  have hW := hC.width
  have hw : instrsWidth C.instrs - σ.length = instrsWidth (C.instrs.drop σ.length) := by omega
  have hl := hC.length_le
  have R : distrE A σ C f * distrE A σ D g = expect A (C.instrs.drop σ.length) σ
      (fun v => distrE A σ D g * f (C.out.map (bitAt v))) := by
    rw [expect_smul, mul_comm]
    rfl
  rw [R]
  unfold distrE
  have hg : (prodS σ.length C D).instrs.drop σ.length =
      C.instrs.drop σ.length ++ (D.instrs.drop σ.length).map
        (shiftInstr σ.length (instrsWidth (C.instrs.drop σ.length))) := by
    simp only [prodS, tailInstrs, hw, List.drop_append_of_le_length hl]
  rw [hg, expect_append]
  apply expect_congr
  intro u hu
  have e₁ : σ ++ u = insW σ.length u σ := by
    rw [insW, List.take_length, List.drop_length, List.append_nil]
  rw [e₁, expect_shift A _ _ u hu _ hD.2 σ le_rfl, ← e₁, mul_comm, ← expect_smul]
  apply expect_congr
  intro x _
  have e₂ : insW σ.length u (σ ++ x) = σ ++ u ++ x := by
    rw [insW, List.take_left, List.drop_left]
  have h₁ : C.out.map (bitAt (σ ++ u ++ x)) = C.out.map (bitAt (σ ++ u)) := by
    refine List.map_congr_left fun j hj => ?_
    have := ho j hj
    exact bitAt_append_left _ _ _ (by rw [List.length_append]; omega)
  have h₂ : (D.out.map (shiftIdx σ.length (instrsWidth (C.instrs.drop σ.length)))).map
      (bitAt (σ ++ u ++ x)) = D.out.map (bitAt (σ ++ x)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j _ => ?_
    rw [Function.comp_apply, ← e₂, bitAt_insW _ _ u _ hu (by simp)]
  simp only [e₂, prodS, hw, List.map_append]
  rw [h₁, h₂]
  have hlen : (C.out.map (bitAt (σ ++ u))).length = C.out.length := by simp
  rw [List.take_left' hlen, List.drop_left' hlen]

noncomputable def distrOf (A : Approximator) (C : Sampler) (n : ℕ) : (Fin n → Bool) → ℝ :=
  fun f => prob A C (List.ofFn f)

theorem isDistr_distrOf (A : Approximator) (C : Sampler) (n : ℕ) (h : C.out.length = n) :
    IsDistr (distrOf A C n) := by
  refine ⟨fun f => prob_nonneg A C _, ?_⟩
  subst h
  rw [← sum_prob A C, sum_words]
  rfl

theorem tv_eq_tvd (A : Approximator) (C D : Sampler) (n : ℕ) (hC : C.out.length = n)
    (hD : D.out.length = n) : tv A C D = tvd (distrOf A C n) (distrOf A D n) := by
  rw [tv_eq_of_length A C D (hC.trans hD.symm), hC, sum_words]
  rfl

def appendEquiv (n m : ℕ) : (Fin n → Bool) × (Fin m → Bool) ≃ (Fin (n + m) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun f := (fun i => f (Fin.castAdd m i), fun j => f (Fin.natAdd n j))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv f := Fin.append_castAdd_natAdd

theorem ofFn_appendEquiv (n m : ℕ) (p : (Fin n → Bool) × (Fin m → Bool)) :
    List.ofFn (appendEquiv n m p) = List.ofFn p.1 ++ List.ofFn p.2 :=
  List.ofFn_fin_append p.1 p.2

theorem distrOf_prodS (A : Approximator) (k : ℕ) (σ : Word) (C D : Sampler) (hσ : σ.length = k)
    (hC : CoinPrefixed k C) (hD : CoinPrefixed k D) (ho : OutBound C) (n m : ℕ) (hn : C.out.length =
        n) :
    distrOf A (fixS σ (prodS k C D)) (n + m) ∘ appendEquiv n m =
      prodDistr (distrOf A (fixS σ C) n) (distrOf A (fixS σ D) m) := by
  funext p
  simp only [Function.comp_apply, distrOf, prodDistr, ofFn_appendEquiv]
  exact prob_fixS_prodS A k σ C D hσ hC hD ho _ _ (by rw [List.length_ofFn, hn])

theorem regular_orS {k : ℕ} {P Q : Sampler × Sampler} (hP : Regular k P)
    (hQ : Regular k Q) : Regular k (orS k P Q) := by
  obtain ⟨s₁, s₂, o₁, o₂, hl⟩ := hP
  obtain ⟨t₁, t₂, u₁, u₂, hm⟩ := hQ
  refine ⟨coinPrefixed_prodS s₁ t₁, coinPrefixed_prodS s₂ t₂, outBound_prodS s₁ t₁ o₁ u₁,
    outBound_prodS s₂ t₂ o₂ u₂, ?_⟩
  show (prodS k P.1 Q.1).out.length = (prodS k P.2 Q.2).out.length
  rw [prodS_out_length, prodS_out_length, hl, hm]

theorem tv_orS_le (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k)
    (P Q : Sampler × Sampler) (hP : Regular k P) (hQ : Regular k Q) :
    tv A (fixS σ (orS k P Q).1) (fixS σ (orS k P Q).2) ≤
      tv A (fixS σ P.1) (fixS σ P.2) + tv A (fixS σ Q.1) (fixS σ Q.2) := by
  obtain ⟨s₁, s₂, o₁, o₂, hl⟩ := hP
  obtain ⟨t₁, t₂, u₁, u₂, hm⟩ := hQ
  have e₁ : (fixS σ (orS k P Q).1).out.length = P.1.out.length + Q.1.out.length :=
    prodS_out_length k P.1 Q.1
  have e₂ : (fixS σ (orS k P Q).2).out.length = P.1.out.length + Q.1.out.length := by
    rw [hl, hm]
    exact prodS_out_length k P.2 Q.2
  rw [tv_eq_tvd A _ _ _ e₁ e₂, ← tvd_comp_equiv (appendEquiv _ _)]
  rw [show (orS k P Q).1 = prodS k P.1 Q.1 from rfl, show (orS k P Q).2 = prodS k P.2 Q.2 from rfl,
    distrOf_prodS A k σ P.1 Q.1 hσ s₁ t₁ o₁ _ _ rfl,
    distrOf_prodS A k σ P.2 Q.2 hσ s₂ t₂ o₂ _ _ hl.symm,
    tv_eq_tvd A (fixS σ P.1) (fixS σ P.2) P.1.out.length rfl hl.symm,
    tv_eq_tvd A (fixS σ Q.1) (fixS σ Q.2) Q.1.out.length rfl hm.symm]
  exact tvd_prodDistr_le (isDistr_distrOf A _ _ hl.symm) (isDistr_distrOf A _ _ rfl)

theorem tv_orS_ge (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k)
    (P Q : Sampler × Sampler) (hP : Regular k P) (hQ : Regular k Q) :
    max (tv A (fixS σ P.1) (fixS σ P.2)) (tv A (fixS σ Q.1) (fixS σ Q.2)) ≤
      tv A (fixS σ (orS k P Q).1) (fixS σ (orS k P Q).2) := by
  obtain ⟨s₁, s₂, o₁, o₂, hl⟩ := hP
  obtain ⟨t₁, t₂, u₁, u₂, hm⟩ := hQ
  have e₁ : (fixS σ (orS k P Q).1).out.length = P.1.out.length + Q.1.out.length :=
    prodS_out_length k P.1 Q.1
  have e₂ : (fixS σ (orS k P Q).2).out.length = P.1.out.length + Q.1.out.length := by
    rw [hl, hm]
    exact prodS_out_length k P.2 Q.2
  rw [tv_eq_tvd A _ _ _ e₁ e₂, ← tvd_comp_equiv (appendEquiv _ _)]
  rw [show (orS k P Q).1 = prodS k P.1 Q.1 from rfl, show (orS k P Q).2 = prodS k P.2 Q.2 from rfl,
    distrOf_prodS A k σ P.1 Q.1 hσ s₁ t₁ o₁ _ _ rfl,
    distrOf_prodS A k σ P.2 Q.2 hσ s₂ t₂ o₂ _ _ hl.symm,
    tv_eq_tvd A (fixS σ P.1) (fixS σ P.2) P.1.out.length rfl hl.symm,
    tv_eq_tvd A (fixS σ Q.1) (fixS σ Q.2) Q.1.out.length rfl hm.symm]
  exact tvd_prodDistr_ge_max (isDistr_distrOf A _ _ rfl) (isDistr_distrOf A _ _ hl.symm)
    (isDistr_distrOf A _ _ rfl) (isDistr_distrOf A _ _ hm.symm)

theorem bitAt_append_of_lt {w : Word} {i : ℕ} (h : i < w.length) (u : Word) :
    bitAt (w ++ u) i = bitAt w i :=
  bitAt_append_left w u i h

theorem bitAt_append_length (w u : Word) : bitAt (w ++ u) w.length = bitAt u 0 := by
  simpa using bitAt_append_right w u 0

theorem bitAt_cons_zero (b : Bool) (l : Word) : bitAt (b :: l) 0 = b := by
  simp [bitAt]

theorem bitAt_cons_succ (b : Bool) (l : Word) (i : ℕ) : bitAt (b :: l) (i + 1) = bitAt l i := by
  simp [bitAt]

theorem muxFold_cons (w c : ℕ) (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    muxFold w c (p :: ps) = (muxG w c p.1 p.2 ++ (muxFold (w + 4) c ps).1,
      (w + 3) :: (muxFold (w + 4) c ps).2) := rfl

theorem muxFold_fst_length (w c : ℕ) (ps : List (ℕ × ℕ)) :
    (muxFold w c ps).1.length = 4 * ps.length := by
  induction ps generalizing w with
  | nil => rfl
  | cons p ps ih =>
    rw [muxFold_cons, List.length_append, ih]
    simp only [muxG, List.length_cons, List.length_nil]
    ring

theorem instrsWidth_muxFold (w c : ℕ) (ps : List (ℕ × ℕ)) :
    instrsWidth (muxFold w c ps).1 = 4 * ps.length := by
  induction ps generalizing w with
  | nil => rfl
  | cons p ps ih =>
    rw [muxFold_cons, instrsWidth_append, ih]
    simp only [muxG, instrsWidth, instrWidth, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_cons]
    ring

theorem muxFold_snd_length (w c : ℕ) (ps : List (ℕ × ℕ)) :
    (muxFold w c ps).2.length = ps.length := by
  induction ps generalizing w with
  | nil => rfl
  | cons p ps ih => rw [muxFold_cons, List.length_cons, ih, List.length_cons]

theorem muxFold_snd_lt (w c : ℕ) (ps : List (ℕ × ℕ)) :
    ∀ j ∈ (muxFold w c ps).2, j < w + 4 * ps.length := by
  induction ps generalizing w with
  | nil => intro j hj; simp [muxFold] at hj
  | cons p ps ih =>
    intro j hj
    rw [muxFold_cons, List.mem_cons] at hj
    rw [List.length_cons]
    rcases hj with rfl | hj
    · omega
    · have := ih (w + 4) j hj
      omega

theorem deterministic_muxG (w c i j : ℕ) : Deterministic (muxG w c i j) := by
  intro g hg
  simp only [muxG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> rfl

theorem deterministic_muxFold (w c : ℕ) (ps : List (ℕ × ℕ)) :
    Deterministic (muxFold w c ps).1 := by
  induction ps generalizing w with
  | nil => exact deterministic_nil
  | cons p ps ih =>
    rw [muxFold_cons]
    exact deterministic_append.mpr ⟨deterministic_muxG _ _ _ _, ih _⟩

theorem expect_muxFold (A : Approximator) (c : ℕ) (ps : List (ℕ × ℕ)) :
    ∀ (w : ℕ) (u : Word), u.length = w → c < w → (∀ p ∈ ps, p.1 < w ∧ p.2 < w) →
      ∃ X : Word, X.length = 4 * ps.length ∧
        (∀ F : Word → ℝ, expect A (muxFold w c ps).1 u F = F (u ++ X)) ∧
        ∀ Y : Word, (muxFold w c ps).2.map (bitAt (u ++ X ++ Y)) =
          ps.map fun p => cond (bitAt u c) (bitAt u p.2) (bitAt u p.1) := by
  induction ps with
  | nil =>
    intro w u _ _ _
    exact ⟨[], rfl, fun F => by simp [muxFold, expect], fun Y => rfl⟩
  | cons p ps ih =>
    intro w u hu hc hp
    obtain ⟨h₁, h₂⟩ := hp p List.mem_cons_self
    subst hu
    have hdet := deterministic_muxG u.length c p.1 p.2
    have hDl : (detVals (muxG u.length c p.1 p.2) u).length = 4 :=
      (detVals_length _ _ hdet).trans rfl
    have hD3 : bitAt (u ++ detVals (muxG u.length c p.1 p.2) u) (u.length + 3) =
        cond (bitAt u c) (bitAt u p.2) (bitAt u p.1) := by
      simp only [muxG, detVals, List.append_assoc, List.cons_append, List.nil_append,
        bitAt_append_of_lt hc, bitAt_append_of_lt h₁, bitAt_append_of_lt h₂, bitAt_append_length,
        bitAt_append_right, bitAt_cons_zero, bitAt_cons_succ]
      cases bitAt u c <;> cases bitAt u p.1 <;> cases bitAt u p.2 <;> rfl
    obtain ⟨X, hX, hE, hO⟩ := ih (u.length + 4) (u ++ detVals (muxG u.length c p.1 p.2) u)
      (by rw [List.length_append, hDl]) (by omega)
      (fun q hq => by have := hp q (List.mem_cons_of_mem _ hq); omega)
    refine ⟨detVals (muxG u.length c p.1 p.2) u ++ X, ?_, fun F => ?_, fun Y => ?_⟩
    · rw [List.length_append, hDl, hX, List.length_cons]
      ring
    · rw [muxFold_cons, expect_append, expect_det _ _ _ _ hdet, hE, List.append_assoc]
    · rw [muxFold_cons, List.map_cons, List.map_cons]
      have e : u ++ (detVals (muxG u.length c p.1 p.2) u ++ X) ++ Y =
          u ++ detVals (muxG u.length c p.1 p.2) u ++ X ++ Y := by
        simp only [List.append_assoc]
      rw [e, hO Y]
      congr 1
      · have hlt : u.length + 3 < (u ++ detVals (muxG u.length c p.1 p.2) u).length := by
          rw [List.length_append, hDl]
          omega
        rw [List.append_assoc (u ++ _), bitAt_append_of_lt hlt, hD3]
      · refine List.map_congr_left fun q hq => ?_
        have := hp q (List.mem_cons_of_mem _ hq)
        rw [bitAt_append_of_lt hc, bitAt_append_of_lt this.1, bitAt_append_of_lt this.2]

def muxTail (w L₁ L₂ : ℕ) (o : List ℕ) (flip : Bool) : List Instr × List ℕ :=
  let a := muxFold (w + 2) w ((List.range L₁).map fun r => (o.getD r 0, o.getD (L₁ + r) 0))
  let b := muxFold (w + 2 + a.1.length) (if flip then w + 1 else w)
    ((List.range L₂).map fun r => (o.getD (2 * L₁ + r) 0, o.getD (2 * L₁ + L₂ + r) 0))
  ([.coin, .nand w w] ++ a.1 ++ b.1, a.2 ++ b.2)

def muxS (Z : Sampler) (L₁ L₂ : ℕ) (flip : Bool) : Sampler :=
  ⟨Z.instrs ++ (muxTail (instrsWidth Z.instrs) L₁ L₂ Z.out flip).1,
    (muxTail (instrsWidth Z.instrs) L₁ L₂ Z.out flip).2⟩

def sel (L : ℕ) (b : Bool) (x : Word) : Word :=
  (List.range L).map fun r => x.getD (cond b (L + r) r) false

theorem mixS_eq_muxS (k : ℕ) (flip : Bool) (P Q : Sampler × Sampler) :
    mixS k flip P Q =
      muxS (prodS k (prodS k (padS (max P.1.out.length P.2.out.length) P.1)
          (padS (max P.1.out.length P.2.out.length) P.2))
        (prodS k (padS (max Q.1.out.length Q.2.out.length) Q.1)
          (padS (max Q.1.out.length Q.2.out.length) Q.2)))
        (max P.1.out.length P.2.out.length) (max Q.1.out.length Q.2.out.length) flip := by
  simp only [mixS, muxS, muxTail, List.append_assoc]

theorem muxTail_fst_length (w L₁ L₂ : ℕ) (o : List ℕ) (flip : Bool) :
    instrsWidth (muxTail w L₁ L₂ o flip).1 = 2 + 4 * L₁ + 4 * L₂ := by
  simp only [muxTail, instrsWidth_append, instrsWidth_muxFold, List.length_map,
    List.length_range]
  rfl

theorem muxTail_snd_length (w L₁ L₂ : ℕ) (o : List ℕ) (flip : Bool) :
    (muxTail w L₁ L₂ o flip).2.length = L₁ + L₂ := by
  simp only [muxTail, List.length_append, muxFold_snd_length, List.length_map,
    List.length_range]

theorem muxTail_snd_lt (w L₁ L₂ : ℕ) (o : List ℕ) (flip : Bool) :
    ∀ j ∈ (muxTail w L₁ L₂ o flip).2, j < w + (2 + 4 * L₁ + 4 * L₂) := by
  intro j hj
  simp only [muxTail, List.mem_append] at hj
  rcases hj with hj | hj
  · have := muxFold_snd_lt _ _ _ j hj
    simp only [List.length_map, List.length_range] at this
    omega
  · have := muxFold_snd_lt _ _ _ j hj
    simp only [List.length_map, List.length_range, muxFold_fst_length] at this
    omega

theorem askAt_muxTail (k w L₁ L₂ : ℕ) (o : List ℕ) (flip : Bool) :
    AskAt k (muxTail w L₁ L₂ o flip).1 := by
  simp only [muxTail]
  refine askAt_append.2 ⟨askAt_append.2 ⟨?_, askAt_of_deterministic k
    (deterministic_muxFold _ _ _)⟩, askAt_of_deterministic k (deterministic_muxFold _ _ _)⟩
  intro N body r hm
  simp at hm

theorem coinPrefixed_muxS {k : ℕ} {Z : Sampler} (h : CoinPrefixed k Z) (L₁ L₂ : ℕ) (flip : Bool) :
    CoinPrefixed k (muxS Z L₁ L₂ flip) := by
  refine coinPrefixed_of_instrs (Z.instrs.drop k ++ (muxTail (instrsWidth Z.instrs) L₁ L₂ Z.out
      flip).1)
    ?_ (askAt_append.2 ⟨h.2, askAt_muxTail k _ _ _ _ _⟩)
  show Z.instrs ++ _ = _
  rw [← List.append_assoc, ← h.instrs_eq]

theorem outBound_muxS (Z : Sampler) (L₁ L₂ : ℕ) (flip : Bool) :
    OutBound (muxS Z L₁ L₂ flip) := by
  intro j hj
  simp only [muxS, instrsWidth_append, muxTail_fst_length]
  exact muxTail_snd_lt _ _ _ _ _ j hj

theorem muxS_out_length (Z : Sampler) (L₁ L₂ : ℕ) (flip : Bool) :
    (muxS Z L₁ L₂ flip).out.length = L₁ + L₂ :=
  muxTail_snd_length _ _ _ _ _

theorem getD_lt_succ (o : List ℕ) (W : ℕ) (h : ∀ j ∈ o, j < W) (i : ℕ) :
    o.getD i 0 < W + 1 := by
  by_cases hi : i < o.length
  · rw [List.getD_eq_getElem _ _ hi]
    have := h _ (List.getElem_mem hi)
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

theorem bitAt_getD (v l : Word) (o : List ℕ) (h : ∀ j ∈ o, j < v.length) (i : ℕ)
    (hi : i < o.length) : bitAt (v ++ l) (o.getD i 0) = (o.map (bitAt v)).getD i false := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_map, bitAt_append_left _ _ _ (h _ (List.getElem_mem hi))]

theorem getD_drop_bool (x : Word) (m i : ℕ) :
    (x.drop m).getD i false = x.getD (m + i) false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]


theorem expect_mux_bit (A : Approximator) (o : List ℕ) (L₁ L₂ : ℕ)
    (hL : 2 * L₁ + 2 * L₂ ≤ o.length) (flip : Bool) (y v : Word)
    (oZ : ∀ j ∈ o, j < v.length) (β β' : Bool) (hβ : β' = !β) :
    expect A ((muxTail v.length L₁ L₂ o flip).1.drop 2) (v ++ [β, β'])
        (fun u => if (muxTail v.length L₁ L₂ o flip).2.map (bitAt u) = y then 1 else 0) =
      if sel L₁ β (o.map (bitAt v)) ++
        sel L₂ (xor β flip) ((o.map (bitAt v)).drop (2 * L₁)) = y then 1 else 0 := by
  obtain ⟨psA, hA⟩ : ∃ psA : List (ℕ × ℕ),
      psA = (List.range L₁).map fun r => (o.getD r 0, o.getD (L₁ + r) 0) := ⟨_, rfl⟩
  obtain ⟨psB, hB⟩ : ∃ psB : List (ℕ × ℕ), psB = (List.range L₂).map fun r =>
      (o.getD (2 * L₁ + r) 0, o.getD (2 * L₁ + L₂ + r) 0) := ⟨_, rfl⟩
  have hG : (muxTail v.length L₁ L₂ o flip).1.drop 2 = (muxFold (v.length + 2) v.length psA).1 ++
      (muxFold (v.length + 2 + (muxFold (v.length + 2) v.length psA).1.length)
        (if flip then v.length + 1 else v.length) psB).1 := by
    subst hA hB
    rfl
  have hT : (muxTail v.length L₁ L₂ o flip).2 = (muxFold (v.length + 2) v.length psA).2 ++
      (muxFold (v.length + 2 + (muxFold (v.length + 2) v.length psA).1.length)
        (if flip then v.length + 1 else v.length) psB).2 := by
    subst hA hB
    rfl
  rw [hG, hT]
  subst hβ
  have hg := getD_lt_succ o v.length oZ
  have hu : (v ++ [β, !β]).length = v.length + 2 := by simp
  have hpA : ∀ p ∈ psA, p.1 < v.length + 2 ∧ p.2 < v.length + 2 := by
    intro p hp
    rw [hA, List.mem_map] at hp
    obtain ⟨r, _, rfl⟩ := hp
    exact ⟨by have := hg r; omega, by have := hg (L₁ + r); omega⟩
  obtain ⟨Xa, hXa, hEa, hOa⟩ := expect_muxFold A v.length psA (v.length + 2) _ hu (by omega) hpA
  rw [expect_append, hEa]
  have hlA : (muxFold (v.length + 2) v.length psA).1.length = 4 * L₁ := by
    rw [muxFold_fst_length, hA, List.length_map, List.length_range]
  have hpB : ∀ p ∈ psB, p.1 < v.length + 2 + (muxFold (v.length + 2) v.length psA).1.length ∧
      p.2 < v.length + 2 + (muxFold (v.length + 2) v.length psA).1.length := by
    intro p hp
    rw [hB, List.mem_map] at hp
    obtain ⟨r, _, rfl⟩ := hp
    exact ⟨by have := hg (2 * L₁ + r); omega, by have := hg (2 * L₁ + L₂ + r); omega⟩
  have hcb : (if flip then v.length + 1 else v.length) <
      v.length + 2 + (muxFold (v.length + 2) v.length psA).1.length := by
    split_ifs <;> omega
  obtain ⟨Xb, hXb, hEb, hOb⟩ := expect_muxFold A _ psB _ (v ++ [β, !β] ++ Xa)
    (by rw [List.length_append, hu, hXa, hlA, hA, List.length_map, List.length_range]) hcb hpB
  rw [hEb]
  have hOb' := hOb []
  rw [List.append_nil] at hOb'
  have hw0 : bitAt (v ++ [β, !β]) v.length = β := by
    rw [bitAt_append_length, bitAt_cons_zero]
  have hw1 : bitAt (v ++ [β, !β] ++ Xa) (if flip then v.length + 1 else v.length) =
      xor β flip := by
    rw [bitAt_append_of_lt (by split_ifs <;> simp)]
    cases flip
    · simpa using hw0
    · simp only [↓reduceIte, bitAt_append_right, bitAt_cons_succ, bitAt_cons_zero, Bool.xor_true]
  have hX : ∀ i, i < o.length → ∀ l : Word,
      bitAt (v ++ [β, !β] ++ l) (o.getD i 0) = (o.map (bitAt v)).getD i false := by
    intro i hi l
    rw [List.append_assoc]
    exact bitAt_getD v _ o oZ i hi
  have hout : ((muxFold (v.length + 2) v.length psA).2 ++
      (muxFold (v.length + 2 + (muxFold (v.length + 2) v.length psA).1.length)
        (if flip then v.length + 1 else v.length) psB).2).map (bitAt (v ++ [β, !β] ++ Xa ++ Xb)) =
      sel L₁ β (o.map (bitAt v)) ++ sel L₂ (xor β flip) ((o.map (bitAt v)).drop (2 * L₁)) := by
    rw [List.map_append, hOa Xb, hOb', hw0, hw1]
    congr 1
    · rw [hA, List.map_map]
      refine List.map_congr_left fun r hr => ?_
      rw [List.mem_range] at hr
      have e₁ := hX r (by omega) []
      have e₂ := hX (L₁ + r) (by omega) []
      rw [List.append_nil] at e₁ e₂
      cases β
      · exact e₁
      · exact e₂
    · rw [hB, List.map_map]
      refine List.map_congr_left fun r hr => ?_
      rw [List.mem_range] at hr
      have e₁ := hX (2 * L₁ + r) (by omega) Xa
      have e₂ := hX (2 * L₁ + L₂ + r) (by omega) Xa
      simp only [Function.comp_apply, getD_drop_bool]
      cases xor β flip
      · exact e₁
      · simp only [Bool.cond_true]
        rw [← Nat.add_assoc]
        exact e₂
  rw [hout]

theorem expect_muxTail (A : Approximator) (o : List ℕ) (L₁ L₂ : ℕ)
    (hL : 2 * L₁ + 2 * L₂ ≤ o.length) (flip : Bool) (y v : Word) (oZ : ∀ j ∈ o, j < v.length) :
    expect A (muxTail v.length L₁ L₂ o flip).1 v
        (fun u => if (muxTail v.length L₁ L₂ o flip).2.map (bitAt u) = y then 1 else 0) =
      (∑ b : Bool, if sel L₁ b (o.map (bitAt v)) ++
          sel L₂ (xor b flip) ((o.map (bitAt v)).drop (2 * L₁)) = y then 1 else 0) / 2 := by
  rw [show (muxTail v.length L₁ L₂ o flip).1 = .coin :: .nand v.length v.length ::
    (muxTail v.length L₁ L₂ o flip).1.drop 2 from rfl]
  simp only [expect, List.append_assoc, List.cons_append, List.nil_append]
  simp only [bitAt_append_length, bitAt_cons_zero]
  rw [expect_mux_bit A o L₁ L₂ hL flip y v oZ false (!(false && false)) rfl,
    expect_mux_bit A o L₁ L₂ hL flip y v oZ true (!(true && true)) rfl, Fintype.sum_bool]
  ring

theorem prob_fixS_muxS (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k) (Z : Sampler)
    (hZr : CoinPrefixed k Z) (oZ : OutBound Z) (L₁ L₂ : ℕ) (hL : 2 * L₁ + 2 * L₂ ≤ Z.out.length)
    (flip : Bool) (y : Word) :
    prob A (fixS σ (muxS Z L₁ L₂ flip)) y =
      (∑ b : Bool, distrE A σ Z (fun x =>
        if sel L₁ b x ++ sel L₂ (xor b flip) (x.drop (2 * L₁)) = y then 1 else 0)) / 2 := by
  subst hσ
  have hW := hZr.width
  rw [prob_fixS, show (muxS Z L₁ L₂ flip).instrs =
      Z.instrs ++ (muxTail (instrsWidth Z.instrs) L₁ L₂ Z.out flip).1 from rfl,
    show (muxS Z L₁ L₂ flip).out = (muxTail (instrsWidth Z.instrs) L₁ L₂ Z.out flip).2 from rfl,
    List.drop_append_of_le_length hZr.length_le, expect_append]
  unfold distrE
  rw [← expect_sum, div_eq_mul_inv, mul_comm, ← expect_smul]
  apply expect_congr
  intro v hv
  dsimp only
  have hlen : (σ ++ v).length = instrsWidth Z.instrs := by
    rw [List.length_append, hv]
    omega
  have oZ' : ∀ j ∈ Z.out, j < (σ ++ v).length := fun j hj => hlen ▸ oZ j hj
  have := expect_muxTail A Z.out L₁ L₂ hL flip y (σ ++ v) oZ'
  rw [hlen] at this
  rw [this]
  ring

theorem instrsWidth_map_const (σ : Word) : instrsWidth (σ.map Instr.const) = σ.length := by
  induction σ with
  | nil => rfl
  | cons b σ ih =>
    rw [List.map_cons, instrsWidth_cons, ih, List.length_cons]
    simp only [instrWidth]
    omega

theorem coinPrefixed_padS {k : ℕ} {C : Sampler} (h : CoinPrefixed k C) (L : ℕ) : CoinPrefixed k
    (padS L C) := by
  refine coinPrefixed_of_instrs (C.instrs.drop k ++ [Instr.const false]) ?_ (askAt_append.2 ⟨h.2,
      ?_⟩)
  · show C.instrs ++ _ = _
    rw [← List.append_assoc, ← h.instrs_eq]
  · intro N body r hm
    simp at hm

theorem outBound_padS {C : Sampler} (o : OutBound C) (L : ℕ) : OutBound (padS L C) := by
  intro j hj
  simp only [padS, List.mem_append] at hj
  simp only [padS, instrsWidth_append]
  have h1 : instrsWidth [Instr.const false] = 1 := rfl
  rw [h1]
  rcases hj with hj | hj
  · have := o j hj
    omega
  · rw [List.eq_of_mem_replicate hj]
    omega

theorem fixS_padS {k : ℕ} {σ : Word} (hσ : σ.length = k) {C : Sampler} (h : CoinPrefixed k C)
    (L : ℕ) : fixS σ (padS L C) = padS L (fixS σ C) := by
  subst hσ
  have hW := h.width
  simp only [fixS, padS, List.drop_append_of_le_length h.length_le, List.append_assoc,
    instrsWidth_append, instrsWidth_map_const, ← hW]

theorem prob_fixS_padS (A : Approximator) {k : ℕ} {σ : Word} (hσ : σ.length = k) {C : Sampler}
    (h : CoinPrefixed k C) (n : ℕ) (hn : C.out.length = n) (y : Word) :
    prob A (fixS σ (padS n C)) y = prob A (fixS σ C) y := by
  rw [fixS_padS hσ h]
  by_cases hy : y.length = C.out.length
  · have := prob_padS A n (fixS σ C) y [] hy
    rw [List.append_nil] at this
    rw [this]
    simp [fixS_out, hn]
  · rw [prob_eq_zero A _ y (by rw [padS_out_length, fixS_out]; omega),
      prob_eq_zero A _ y (by rw [fixS_out]; exact hy)]

theorem sel_false (n : ℕ) (x : Word) (h : n ≤ x.length) : sel n false x = x.take n := by
  apply List.ext_getElem (by simp [sel]; omega)
  intro r h₁ h₂
  simp only [sel, Bool.cond_false, List.getElem_map, List.getElem_range, List.getElem_take]
  simp only [sel, List.length_map, List.length_range] at h₁
  exact List.getD_eq_getElem _ _ (by omega)

theorem sel_true (n : ℕ) (x : Word) (h : x.length = n + n) : sel n true x = x.drop n := by
  apply List.ext_getElem (by simp [sel]; omega)
  intro r h₁ h₂
  simp only [sel, Bool.cond_true, List.getElem_map, List.getElem_range, List.getElem_drop]
  simp only [sel, List.length_map, List.length_range] at h₁
  exact List.getD_eq_getElem _ _ (by omega)

theorem sel_take (L : ℕ) (b : Bool) (x : Word) (m : ℕ) (h : 2 * L ≤ m) :
    sel L b (x.take m) = sel L b x := by
  unfold sel
  refine List.map_congr_left fun r hr => ?_
  rw [List.mem_range] at hr
  have : cond b (L + r) r < m := by cases b <;> simp <;> omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, this, ite_true]

theorem sel_length (L : ℕ) (b : Bool) (x : Word) : (sel L b x).length = L := by
  simp [sel]

theorem distrE_pair (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k) (C D : Sampler)
    (hC : CoinPrefixed k C) (hD : CoinPrefixed k D) (oC : OutBound C) (n : ℕ) (hCn : C.out.length =
        n)
    (hDn : D.out.length = n) (b : Bool) (y : Word) :
    distrE A σ (prodS k (padS n C) (padS n D)) (fun x => if sel n b x = y then 1 else 0) =
      prob A (fixS σ (cond b D C)) y := by
  have hpC : (padS n C).out.length = n := by rw [padS_out_length, hCn]; omega
  have hpD : (padS n D).out.length = n := by rw [padS_out_length, hDn]; omega
  have hl : (prodS k (padS n C) (padS n D)).out.length = n + n := by
    rw [prodS_out_length, hpC, hpD]
  cases b
  · calc distrE A σ (prodS k (padS n C) (padS n D)) (fun x => if sel n false x = y then 1 else 0)
        = distrE A σ (prodS k (padS n C) (padS n D)) (fun x =>
            (fun w => if w = y then (1 : ℝ) else 0) (x.take n) * (fun _ => (1 : ℝ)) (x.drop n)) :=
          distrE_congr _ _ _ _ _ fun x hx => by
            rw [hl] at hx
            simp only [mul_one, sel_false n x (by omega)]
      _ = distrE A σ (padS n C) (fun w => if w = y then 1 else 0) *
            distrE A σ (padS n D) (fun _ => 1) :=
          distrE_prodS A k σ _ _ hσ (coinPrefixed_padS hC n) (coinPrefixed_padS hD n) (outBound_padS
              oC n) n hpC
            (fun w => if w = y then 1 else 0) (fun _ => 1)
      _ = prob A (fixS σ C) y := by
          rw [distrE_const, mul_one, ← prob_fixS_eq_distrE, prob_fixS_padS A hσ hC n hCn]
  · calc distrE A σ (prodS k (padS n C) (padS n D)) (fun x => if sel n true x = y then 1 else 0)
        = distrE A σ (prodS k (padS n C) (padS n D)) (fun x =>
            (fun _ => (1 : ℝ)) (x.take n) * (fun w => if w = y then (1 : ℝ) else 0) (x.drop n)) :=
          distrE_congr _ _ _ _ _ fun x hx => by
            rw [hl] at hx
            simp only [one_mul, sel_true n x hx]
      _ = distrE A σ (padS n C) (fun _ => 1) *
            distrE A σ (padS n D) (fun w => if w = y then 1 else 0) :=
          distrE_prodS A k σ _ _ hσ (coinPrefixed_padS hC n) (coinPrefixed_padS hD n) (outBound_padS
              oC n) n hpC
            (fun _ => 1) (fun w => if w = y then 1 else 0)
      _ = prob A (fixS σ D) y := by
          rw [distrE_const, one_mul, ← prob_fixS_eq_distrE, prob_fixS_padS A hσ hD n hDn]

theorem mixS_out_length (k : ℕ) (flip : Bool) (P Q : Sampler × Sampler) :
    (mixS k flip P Q).out.length =
      max P.1.out.length P.2.out.length + max Q.1.out.length Q.2.out.length := by
  rw [mixS_eq_muxS, muxS_out_length]

theorem coinPrefixed_mixS {k : ℕ} {P Q : Sampler × Sampler} (hP : Regular k P) (hQ : Regular k Q)
    (flip : Bool) : CoinPrefixed k (mixS k flip P Q) := by
  rw [mixS_eq_muxS]
  exact coinPrefixed_muxS (coinPrefixed_prodS (coinPrefixed_prodS (coinPrefixed_padS hP.1 _)
      (coinPrefixed_padS hP.2.1 _))
    (coinPrefixed_prodS (coinPrefixed_padS hQ.1 _) (coinPrefixed_padS hQ.2.1 _))) _ _ _

theorem outBound_mixS (k : ℕ) (flip : Bool) (P Q : Sampler × Sampler) :
    OutBound (mixS k flip P Q) := by
  rw [mixS_eq_muxS]
  exact outBound_muxS _ _ _ _

theorem regular_andS {k : ℕ} {P Q : Sampler × Sampler} (hP : Regular k P)
    (hQ : Regular k Q) : Regular k (andS k P Q) :=
  ⟨coinPrefixed_mixS hP hQ false, coinPrefixed_mixS hP hQ true, outBound_mixS k false P Q,
    outBound_mixS k true P Q, by
      show (mixS k false P Q).out.length = (mixS k true P Q).out.length
      rw [mixS_out_length, mixS_out_length]⟩

theorem prob_fixS_mixS (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k) (flip : Bool)
    (P Q : Sampler × Sampler) (hP : Regular k P) (hQ : Regular k Q) (y z : Word)
    (hy : y.length = P.1.out.length) :
    prob A (fixS σ (mixS k flip P Q)) (y ++ z) =
      (prob A (fixS σ P.1) y * prob A (fixS σ (cond flip Q.2 Q.1)) z +
        prob A (fixS σ P.2) y * prob A (fixS σ (cond (!flip) Q.2 Q.1)) z) / 2 := by
  obtain ⟨s₁, s₂, o₁, o₂, hl⟩ := hP
  obtain ⟨t₁, t₂, u₁, u₂, hm⟩ := hQ
  have e₁ : max P.1.out.length P.2.out.length = P.1.out.length := by rw [hl, max_self]
  have e₂ : max Q.1.out.length Q.2.out.length = Q.1.out.length := by rw [hm, max_self]
  rw [mixS_eq_muxS, e₁, e₂]
  have sZP := coinPrefixed_prodS (coinPrefixed_padS s₁ P.1.out.length) (coinPrefixed_padS s₂
      P.1.out.length)
  have sZQ := coinPrefixed_prodS (coinPrefixed_padS t₁ Q.1.out.length) (coinPrefixed_padS t₂
      Q.1.out.length)
  have oZP := outBound_prodS (coinPrefixed_padS s₁ P.1.out.length) (coinPrefixed_padS s₂
      P.1.out.length)
    (outBound_padS o₁ _) (outBound_padS o₂ _)
  have oZQ := outBound_prodS (coinPrefixed_padS t₁ Q.1.out.length) (coinPrefixed_padS t₂
      Q.1.out.length)
    (outBound_padS u₁ _) (outBound_padS u₂ _)
  have lZP : (prodS k (padS P.1.out.length P.1) (padS P.1.out.length P.2)).out.length =
      2 * P.1.out.length := by
    rw [prodS_out_length, padS_out_length, padS_out_length, ← hl]
    omega
  have lZQ : (prodS k (padS Q.1.out.length Q.1) (padS Q.1.out.length Q.2)).out.length =
      2 * Q.1.out.length := by
    rw [prodS_out_length, padS_out_length, padS_out_length, ← hm]
    omega
  rw [prob_fixS_muxS A k σ hσ _ (coinPrefixed_prodS sZP sZQ) (outBound_prodS sZP sZQ oZP oZQ) _ _
    (by rw [prodS_out_length, lZP, lZQ]) flip (y ++ z)]
  have key : ∀ b c : Bool, distrE A σ (prodS k (prodS k (padS P.1.out.length P.1)
      (padS P.1.out.length P.2)) (prodS k (padS Q.1.out.length Q.1) (padS Q.1.out.length Q.2)))
      (fun x => if sel P.1.out.length b x ++ sel Q.1.out.length c (x.drop (2 * P.1.out.length)) =
        y ++ z then 1 else 0) =
      prob A (fixS σ (cond b P.2 P.1)) y * prob A (fixS σ (cond c Q.2 Q.1)) z := by
    intro b c
    calc _ = distrE A σ (prodS k (prodS k (padS P.1.out.length P.1)
      (padS P.1.out.length P.2)) (prodS k (padS Q.1.out.length Q.1) (padS Q.1.out.length Q.2)))
          (fun x => (if sel P.1.out.length b (x.take (2 * P.1.out.length)) = y then 1 else 0) *
            (if sel Q.1.out.length c (x.drop (2 * P.1.out.length)) = z then 1 else 0)) :=
          distrE_congr _ _ _ _ _ fun x _ => by
            have hlen : (sel P.1.out.length b x).length = y.length := by rw [sel_length, hy]
            rw [sel_take _ _ _ _ le_rfl]
            by_cases H : sel P.1.out.length b x ++
                sel Q.1.out.length c (x.drop (2 * P.1.out.length)) = y ++ z
            · obtain ⟨h₁, h₂⟩ := (append_eq_iff hlen).1 H
              simp [h₁, h₂]
            · by_cases h₁ : sel P.1.out.length b x = y
              · have h₂ : ¬ sel Q.1.out.length c (x.drop (2 * P.1.out.length)) = z :=
                  fun h₂ => H ((append_eq_iff hlen).2 ⟨h₁, h₂⟩)
                simp [H, h₂]
              · simp [H, h₁]
      _ = distrE A σ (prodS k (padS P.1.out.length P.1) (padS P.1.out.length P.2))
            (fun w => if sel P.1.out.length b w = y then 1 else 0) *
          distrE A σ (prodS k (padS Q.1.out.length Q.1) (padS Q.1.out.length Q.2))
            (fun w => if sel Q.1.out.length c w = z then 1 else 0) :=
          distrE_prodS A k σ _ _ hσ sZP sZQ oZP _ lZP
            (fun w => if sel P.1.out.length b w = y then 1 else 0)
            (fun w => if sel Q.1.out.length c w = z then 1 else 0)
      _ = _ := by
          rw [distrE_pair A k σ hσ _ _ s₁ s₂ o₁ _ rfl hl.symm,
            distrE_pair A k σ hσ _ _ t₁ t₂ u₁ _ rfl hm.symm]
  rw [Fintype.sum_bool, key, key]
  cases flip <;> simp only [Bool.cond_true, Bool.cond_false, Bool.true_xor, Bool.false_xor,
    Bool.not_true, Bool.not_false] <;> ring

theorem distrOf_mixS (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k) (flip : Bool)
    (P Q : Sampler × Sampler) (hP : Regular k P) (hQ : Regular k Q) :
    distrOf A (fixS σ (mixS k flip P Q)) (P.1.out.length + Q.1.out.length) ∘
        appendEquiv P.1.out.length Q.1.out.length =
      sideMix (pick (distrOf A (fixS σ P.1) P.1.out.length) (distrOf A (fixS σ P.2) P.1.out.length))
        (pick (distrOf A (fixS σ Q.1) Q.1.out.length) (distrOf A (fixS σ Q.2) Q.1.out.length))
        flip := by
  funext p
  simp only [Function.comp_apply, distrOf, ofFn_appendEquiv]
  rw [prob_fixS_mixS A k σ hσ flip P Q hP hQ _ _ (by simp)]
  cases flip <;> rfl

theorem tv_andS (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k)
    (P Q : Sampler × Sampler) (hP : Regular k P) (hQ : Regular k Q) :
    tv A (fixS σ (andS k P Q).1) (fixS σ (andS k P Q).2) =
      tv A (fixS σ P.1) (fixS σ P.2) * tv A (fixS σ Q.1) (fixS σ Q.2) := by
  have hl := hP.2.2.2.2
  have hm := hQ.2.2.2.2
  have e : ∀ flip, (fixS σ (mixS k flip P Q)).out.length = P.1.out.length + Q.1.out.length :=
    fun flip => by rw [fixS_out, mixS_out_length, hl, hm, max_self, max_self]
  rw [show (andS k P Q).1 = mixS k false P Q from rfl,
    show (andS k P Q).2 = mixS k true P Q from rfl,
    tv_eq_tvd A _ _ _ (e false) (e true), ← tvd_comp_equiv (appendEquiv _ _),
    distrOf_mixS A k σ hσ false P Q hP hQ, distrOf_mixS A k σ hσ true P Q hP hQ, tvd_mix,
    tv_eq_tvd A (fixS σ P.1) (fixS σ P.2) P.1.out.length rfl hl.symm,
    tv_eq_tvd A (fixS σ Q.1) (fixS σ Q.2) Q.1.out.length rfl hm.symm]

theorem andPow_zero (k : ℕ) (P : Sampler × Sampler) : andPow k 0 P = P := rfl

theorem andPow_succ (k j : ℕ) (P : Sampler × Sampler) :
    andPow k (j + 1) P = andS k P (andPow k j P) := rfl

theorem regular_andPow {k : ℕ} {P : Sampler × Sampler} (hP : Regular k P) (j : ℕ) :
    Regular k (andPow k j P) := by
  induction j with
  | zero => exact hP
  | succ j ih => exact regular_andS hP ih

theorem tv_andPow (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k)
    (P : Sampler × Sampler) (hP : Regular k P) (j : ℕ) :
    tv A (fixS σ (andPow k j P).1) (fixS σ (andPow k j P).2) =
      tv A (fixS σ P.1) (fixS σ P.2) ^ (j + 1) := by
  induction j with
  | zero => rw [andPow_zero, zero_add, pow_one]
  | succ j ih =>
    rw [andPow_succ, tv_andS A k σ hσ P _ hP (regular_andPow hP j), ih, pow_succ' _ (j + 1)]

theorem prob_fixS_randS (A : Approximator) (k : ℕ) (σ : Word) :
    prob A (fixS σ (randS k)) [] = 1 := by
  have := sum_prob A (fixS σ (randS k))
  rwa [show (fixS σ (randS k)).out.length = 0 from rfl, words_zero,
    Finset.sum_singleton] at this

theorem fid_copiesS (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k) (C D : Sampler)
    (hC : CoinPrefixed k C) (hD : CoinPrefixed k D) (oC : OutBound C) (oD : OutBound D) (n : ℕ)
    (hCn : C.out.length = n) (hDn : D.out.length = n) (r : ℕ) :
    fid (distrOf A (fixS σ (copiesS k r C)) (r * n)) (distrOf A (fixS σ (copiesS k r D)) (r * n)) =
      fid (distrOf A (fixS σ C) n) (distrOf A (fixS σ D) n) ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, copiesS_zero, copiesS_zero, Nat.zero_mul]
    unfold fid
    rw [Fintype.sum_unique]
    simp only [distrOf, List.ofFn_zero, prob_fixS_randS, mul_one, Real.sqrt_one]
  | succ r ih =>
    have lC : (copiesS k r C).out.length = r * n := by rw [copiesS_out_length, hCn]
    have lD : (copiesS k r D).out.length = r * n := by rw [copiesS_out_length, hDn]
    rw [add_one_mul, ← fid_comp_equiv (appendEquiv (r * n) n), copiesS_succ, copiesS_succ,
      distrOf_prodS A k σ _ C hσ (coinPrefixed_copiesS k r hC) hC (outBound_copiesS hC oC r) _ _ lC,
      distrOf_prodS A k σ _ D hσ (coinPrefixed_copiesS k r hD) hD (outBound_copiesS hD oD r) _ _ lD,
      fid_prodDistr (isDistr_distrOf A (fixS σ (copiesS k r C)) _ lC)
        (isDistr_distrOf A (fixS σ (copiesS k r D)) _ lD), ih, pow_succ]

theorem tvd_copiesS_le (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k)
    (C D : Sampler) (hC : CoinPrefixed k C) (hD : CoinPrefixed k D) (oC : OutBound C) (oD : OutBound
        D)
    (n : ℕ) (hCn : C.out.length = n) (hDn : D.out.length = n) (r : ℕ) :
    tvd (distrOf A (fixS σ (copiesS k r C)) (r * n)) (distrOf A (fixS σ (copiesS k r D)) (r * n)) ≤
      r * tvd (distrOf A (fixS σ C) n) (distrOf A (fixS σ D) n) := by
  induction r with
  | zero =>
    rw [copiesS_zero, copiesS_zero, tvd_self]
    simp
  | succ r ih =>
    have lC : (copiesS k r C).out.length = r * n := by rw [copiesS_out_length, hCn]
    have lD : (copiesS k r D).out.length = r * n := by rw [copiesS_out_length, hDn]
    rw [add_one_mul, ← tvd_comp_equiv (appendEquiv (r * n) n), copiesS_succ, copiesS_succ,
      distrOf_prodS A k σ _ C hσ (coinPrefixed_copiesS k r hC) hC (outBound_copiesS hC oC r) _ _ lC,
      distrOf_prodS A k σ _ D hσ (coinPrefixed_copiesS k r hD) hD (outBound_copiesS hD oD r) _ _ lD]
    have := tvd_prodDistr_le (isDistr_distrOf A (fixS σ (copiesS k r D)) _ lD)
      (isDistr_distrOf A (fixS σ C) _ hCn)
      (p := distrOf A (fixS σ (copiesS k r C)) (r * n)) (q' := distrOf A (fixS σ D) n)
    push_cast
    linarith

theorem regular_polar {k : ℕ} {P : Sampler × Sampler} (hP : Regular k P) (j : ℕ) :
    Regular k (polar k j P) := by
  obtain ⟨s₁, s₂, o₁, o₂, hl⟩ := regular_andPow hP j
  refine ⟨coinPrefixed_copiesS _ _ s₁, coinPrefixed_copiesS _ _ s₂, outBound_copiesS s₁ o₁ _,
    outBound_copiesS s₂ o₂ _, ?_⟩
  show (copiesS k (4 ^ j) (andPow k j P).1).out.length =
    (copiesS k (4 ^ j) (andPow k j P).2).out.length
  rw [copiesS_out_length, copiesS_out_length, hl]

theorem tv_nonneg (A : Approximator) (C D : Sampler) : 0 ≤ tv A C D := by
  unfold tv
  positivity

theorem pow_le_one_div_one_add (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ 1 / (1 + m * x) := by
  have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) m
  have hp : ((1 - x) * (1 + x)) ^ m ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [mul_pow] at hp
  have h₀ : 0 ≤ (1 - x) ^ m := pow_nonneg (by linarith) m
  rw [le_div_iff₀ (by positivity)]
  calc (1 - x) ^ m * (1 + m * x) ≤ (1 - x) ^ m * (1 + x) ^ m :=
        mul_le_mul_of_nonneg_left hb h₀
    _ ≤ 1 := hp

theorem four_pow_mul_le (j : ℕ) : (4 : ℝ) ^ j * (1 / 10) ^ (j + 1) ≤ 4 / 2 ^ j := by
  have h8 : (4 : ℝ) ^ j * 2 ^ j = 8 ^ j := by
    rw [← mul_pow]
    norm_num
  have h10 : (8 : ℝ) ^ j ≤ 10 ^ (j + 1) :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num) j).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
  rw [le_div_iff₀ (by positivity), one_div_pow, mul_right_comm, h8]
  have h0 : (0 : ℝ) < 10 ^ (j + 1) := by positivity
  rw [mul_one_div, div_le_iff₀ h0]
  nlinarith

theorem two_pow_le_bound (j : ℕ) (T : ℝ) (hT : (9 / 10 : ℝ) ^ (j + 1) ≤ T) :
    (2 : ℝ) ^ j ≤ 4 * (1 + (4 : ℝ) ^ j * (T ^ 2 / 2)) := by
  have h₀ : (0 : ℝ) ≤ (9 / 10) ^ (j + 1) := by positivity
  have h₁ : (2 : ℝ) ^ j ≤ (81 / 25) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have h₂ : (81 / 25 : ℝ) ^ j = 4 ^ j * (81 / 100) ^ j := by
    rw [← mul_pow]
    norm_num
  have h₃ : (81 / 100 : ℝ) ^ (j + 1) ≤ T ^ 2 := by
    have := pow_le_pow_left₀ h₀ hT 2
    rwa [← pow_mul, mul_comm, pow_mul, show ((9 : ℝ) / 10) ^ 2 = 81 / 100 by norm_num] at this
  have h₄ : (4 : ℝ) ^ j * (81 / 100) ^ (j + 1) ≤ 4 ^ j * T ^ 2 :=
    mul_le_mul_of_nonneg_left h₃ (by positivity)
  have h₅ : (4 : ℝ) ^ j * (81 / 100) ^ (j + 1) = (81 / 25) ^ j * (81 / 100) := by
    rw [pow_succ, h₂]
    ring
  have h₆ : (0 : ℝ) ≤ (81 / 25) ^ j := by positivity
  nlinarith

theorem polar_lo (A : Approximator) (k j : ℕ) (σ : Word) (hσ : σ.length = k)
    (P : Sampler × Sampler) (hP : Regular k P) (h : tv A (fixS σ P.1) (fixS σ P.2) ≤ 1 / 10) :
    tv A (fixS σ (polar k j P).1) (fixS σ (polar k j P).2) ≤ 4 / 2 ^ j := by
  obtain ⟨s₁, s₂, o₁, o₂, hl⟩ := regular_andPow hP j
  have hT := tv_andPow A k σ hσ P hP j
  have ht₀ := tv_nonneg A (fixS σ P.1) (fixS σ P.2)
  have e₁ : (fixS σ (polar k j P).1).out.length = 4 ^ j * (andPow k j P).1.out.length :=
    copiesS_out_length _ _ _
  have e₂ : (fixS σ (polar k j P).2).out.length = 4 ^ j * (andPow k j P).1.out.length := by
    rw [hl]
    exact copiesS_out_length _ _ _
  rw [tv_eq_tvd A _ _ _ e₁ e₂]
  have hc := tvd_copiesS_le A k σ hσ _ _ s₁ s₂ o₁ o₂ (andPow k j P).1.out.length rfl hl.symm
    (4 ^ j)
  rw [← tv_eq_tvd A (fixS σ (andPow k j P).1) (fixS σ (andPow k j P).2)
    (andPow k j P).1.out.length rfl hl.symm, hT] at hc
  calc _ ≤ ((4 ^ j : ℕ) : ℝ) * tv A (fixS σ P.1) (fixS σ P.2) ^ (j + 1) := hc
    _ ≤ (4 : ℝ) ^ j * (1 / 10) ^ (j + 1) := by
        push_cast
        gcongr
    _ ≤ 4 / 2 ^ j := four_pow_mul_le j

theorem polar_hi (A : Approximator) (k j : ℕ) (σ : Word) (hσ : σ.length = k)
    (P : Sampler × Sampler) (hP : Regular k P) (h : 9 / 10 ≤ tv A (fixS σ P.1) (fixS σ P.2)) :
    1 - 4 / 2 ^ j ≤ tv A (fixS σ (polar k j P).1) (fixS σ (polar k j P).2) := by
  obtain ⟨s₁, s₂, o₁, o₂, hl⟩ := regular_andPow hP j
  have hT := tv_andPow A k σ hσ P hP j
  have e₁ : (fixS σ (polar k j P).1).out.length = 4 ^ j * (andPow k j P).1.out.length :=
    copiesS_out_length _ _ _
  have e₂ : (fixS σ (polar k j P).2).out.length = 4 ^ j * (andPow k j P).1.out.length := by
    rw [hl]
    exact copiesS_out_length _ _ _
  rw [tv_eq_tvd A _ _ _ e₁ e₂]
  have hp := isDistr_distrOf A (fixS σ (andPow k j P).1) (andPow k j P).1.out.length rfl
  have hq := isDistr_distrOf A (fixS σ (andPow k j P).2) (andPow k j P).1.out.length hl.symm
  have hf := fid_copiesS A k σ hσ _ _ s₁ s₂ o₁ o₂ (andPow k j P).1.out.length rfl hl.symm
    (4 ^ j)
  have hpc := isDistr_distrOf A (fixS σ (polar k j P).1) _ e₁
  have hqc := isDistr_distrOf A (fixS σ (polar k j P).2) _ e₂
  have hbase := one_sub_fid_le_tvd hpc hqc
  rw [show (polar k j P).1 = copiesS k (4 ^ j) (andPow k j P).1 from rfl,
    show (polar k j P).2 = copiesS k (4 ^ j) (andPow k j P).2 from rfl] at hbase ⊢
  rw [hf] at hbase
  rw [tv_eq_tvd A (fixS σ (andPow k j P).1) (fixS σ (andPow k j P).2)
    (andPow k j P).1.out.length rfl hl.symm] at hT
  set f := fid (distrOf A (fixS σ (andPow k j P).1) (andPow k j P).1.out.length)
    (distrOf A (fixS σ (andPow k j P).2) (andPow k j P).1.out.length)
  set T := tvd (distrOf A (fixS σ (andPow k j P).1) (andPow k j P).1.out.length)
    (distrOf A (fixS σ (andPow k j P).2) (andPow k j P).1.out.length)
  have hT₀ : 0 ≤ T := tvd_nonneg _ _
  have hT₁ : T ≤ 1 := tvd_le_one hp hq
  have hf₀ : 0 ≤ f := fid_nonneg _ _
  have hf₁ : f ≤ 1 := fid_le_one hp hq
  have hs := tvd_le_sqrt_one_sub_fid_sq hp hq
  have hsq : T ^ 2 ≤ 1 - f ^ 2 := by
    have h0 : 0 ≤ 1 - f ^ 2 := by nlinarith
    have := Real.sq_sqrt h0
    nlinarith [Real.sqrt_nonneg (1 - f ^ 2)]
  have hfx : f ≤ 1 - T ^ 2 / 2 := by nlinarith
  have hT9 : (9 / 10 : ℝ) ^ (j + 1) ≤ T := by
    rw [hT]
    exact pow_le_pow_left₀ (by norm_num) h (j + 1)
  have hpow : f ^ (4 ^ j) ≤ (1 - T ^ 2 / 2) ^ (4 ^ j) := pow_le_pow_left₀ hf₀ hfx _
  have hbern := pow_le_one_div_one_add (T ^ 2 / 2) (by positivity) (by nlinarith) (4 ^ j)
  have hnum : 1 / (1 + ((4 ^ j : ℕ) : ℝ) * (T ^ 2 / 2)) ≤ 4 / 2 ^ j := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith [two_pow_le_bound j T hT9]
  linarith

theorem polar_lo_le (A : Approximator) (k j : ℕ) (σ : Word) (hσ : σ.length = k)
    (P : Sampler × Sampler) (hP : Regular k P) (ε : ℝ) (hε : 4 / 2 ^ j ≤ ε)
    (h : tv A (fixS σ P.1) (fixS σ P.2) ≤ 1 / 10) :
    tv A (fixS σ (polar k j P).1) (fixS σ (polar k j P).2) ≤ ε :=
  (polar_lo A k j σ hσ P hP h).trans hε

theorem polar_hi_ge (A : Approximator) (k j : ℕ) (σ : Word) (hσ : σ.length = k)
    (P : Sampler × Sampler) (hP : Regular k P) (ε : ℝ) (hε : 4 / 2 ^ j ≤ ε)
    (h : 9 / 10 ≤ tv A (fixS σ P.1) (fixS σ P.2)) :
    1 - ε ≤ tv A (fixS σ (polar k j P).1) (fixS σ (polar k j P).2) := by
  have := polar_hi A k j σ hσ P hP h
  linarith

theorem four_div_two_pow_polarExp (occ : ℕ) :
    4 / 2 ^ polarExp occ ≤ 1 / (400 * ((occ : ℝ) + 1)) := by
  have h₁ : 100 * (occ + 1) ≤ 2 ^ Nat.clog 2 (100 * (occ + 1)) := Nat.le_pow_clog (by norm_num) _
  have h₂ : (100 : ℝ) * ((occ : ℝ) + 1) ≤ 2 ^ Nat.clog 2 (100 * (occ + 1)) := by
    exact_mod_cast h₁
  unfold polarExp
  rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end B0016
