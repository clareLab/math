module

public import B0010.Flows

@[expose] public section

namespace B0010

open B0010.Flows

variable {t N : ℕ}

def setFlow (a : FlowAssignment t N) (i : Fin t) (j : Fin N)
    (f : Fin (2 * N) → ZMod (modulus i.val)) : FlowAssignment t N :=
  fun x => match x with
    | .flag l v => a (.flag l v)
    | .edge i' j' e => if h : i' = i ∧ j' = j then h.1 ▸ f e else a (.edge i' j' e)

section SetFlow

variable {a : FlowAssignment t N} {i : Fin t} {j : Fin N}
  {f : Fin (2 * N) → ZMod (modulus i.val)}

theorem flagValue_setFlow (l : Fin (t + 1)) (v : Fin N) :
    flagValue (setFlow a i j f) l v = flagValue a l v :=
  rfl

theorem setFlow_edge_self (e : Fin (2 * N)) : setFlow a i j f (.edge i j e) = f e := by
  show (if h : i = i ∧ j = j then h.1 ▸ f e else a (.edge i j e)) = f e
  rw [dite_eq_left ⟨rfl, rfl⟩]

theorem setFlow_edge_of_ne {i' : Fin t} {j' : Fin N} (h : ¬ (i' = i ∧ j' = j))
    (e : Fin (2 * N)) : setFlow a i j f (.edge i' j' e) = a (.edge i' j' e) := by
  simp [setFlow, h]

theorem flow_setFlow_self : flow (setFlow a i j f) i j = f := by
  funext e
  exact setFlow_edge_self e

theorem flow_setFlow_of_ne {i' : Fin t} {j' : Fin N} (h : ¬ (i' = i ∧ j' = j)) :
    flow (setFlow a i j f) i' j' = flow a i' j' := by
  funext e
  exact setFlow_edge_of_ne h e

theorem setFlow_flow : setFlow a i j (flow a i j) = a := by
  funext x
  cases x with
  | flag l v => rfl
  | edge i' j' e =>
    by_cases h : i' = i ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := h
      exact setFlow_edge_self e
    · exact setFlow_edge_of_ne h e

theorem setFlow_agree {D : Finset (FlowVar t N)} {f' : Fin (2 * N) → ZMod (modulus i.val)}
    (hf : ∀ e ∈ readEdges D i j, f e = f' e) :
    ∀ x ∈ D, setFlow a i j f x = setFlow a i j f' x := by
  intro x hx
  cases x with
  | flag l v => rfl
  | edge i' j' e =>
    by_cases h : i' = i ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := h
      rw [setFlow_edge_self, setFlow_edge_self]
      exact hf e (by simpa [readEdges] using hx)
    · rw [setFlow_edge_of_ne h, setFlow_edge_of_ne h]

theorem setFlow_add_agree {D : Finset (FlowVar t N)} {π : Fin (2 * N) → ZMod (modulus i.val)}
    (hπ : ∀ e ∈ readEdges D i j, π e = 0) :
    ∀ x ∈ D, setFlow a i j (flow a i j + π) x = a x := by
  intro x hx
  conv_rhs => rw [← setFlow_flow (a := a) (i := i) (j := j)]
  refine setFlow_agree (fun e he => ?_) x hx
  simp [hπ e he]

end SetFlow

theorem flow_update_flag (a : FlowAssignment t N) (l : Fin (t + 1)) (v : Fin N) (b : Bool)
    (i : Fin t) (j : Fin N) :
    flow (Function.update a (.flag l v) b) i j = flow a i j := by
  funext e
  exact Function.update_of_ne (by simp) _ _

theorem flagValue_update_flag (a : FlowAssignment t N) (l : Fin (t + 1)) (v : Fin N)
    (b : Bool) (l' : Fin (t + 1)) (v' : Fin N) :
    flagValue (Function.update a (.flag l v) b) l' v' =
      if l' = l ∧ v' = v then b else flagValue a l' v' := by
  by_cases h : l' = l ∧ v' = v
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact Function.update_self (β := Value) (FlowVar.flag l' v') b a
  · rw [ite_eq_right h]
    refine Function.update_of_ne (β := Value) (a := FlowVar.flag l' v')
      (a' := FlowVar.flag l v) ?_ b a
    intro h'
    cases h'
    exact h ⟨rfl, rfl⟩

theorem tableHolds_of_inputs (G : CycleUnion N) (τ : Table t N) {a b : FlowAssignment t N}
    (ha : TableHolds G τ a) (hf : flow b τ.1 τ.2.1 = flow a τ.1 τ.2.1)
    (ho : flagValue b τ.1.succ τ.2.1 = flagValue a τ.1.succ τ.2.1)
    (hi : flagValue b τ.1.castSucc τ.2.2 = true → flagValue a τ.1.castSucc τ.2.2 = true) :
    TableHolds G τ b := by
  intro hb
  rw [hf, ho]
  exact ha (hi hb)

def AdmissibleAt (G : CycleUnion N) (i : Fin t) (D : Finset (FlowVar t N))
    (a : FlowAssignment t N) (j h : Fin N) : Prop :=
  (∀ ℓ : Fin (t + 1), ℓ.val ≤ i.val → ∀ v, flagValue a ℓ v = true) ∧
    flagValue a i.succ j = false ∧
    (∀ v, divergence G (flow a i j) v =
      (if v = root G then 1 else 0) - (if v = h then 1 else 0)) ∧
    h ∈ giantAfter G (readEdges D i j) ∧
    (i.val + 1 = t → j = root G) ∧
    (∀ τ : Table t N, τ ≠ (i, j, h) → TableHolds G τ a) ∧
    flagValue a (Fin.last t) (root G) = false

theorem admissibleAt_move {G : CycleUnion N} {i : Fin t} {D D' : Finset (FlowVar t N)}
    {a : FlowAssignment t N} {j h h' : Fin N} (ha : AdmissibleAt G i D a j h)
    (π : Fin (2 * N) → ZMod (modulus i.val))
    (hπ : ∀ v, divergence G π v = (if v = h then 1 else 0) - (if v = h' then 1 else 0))
    (hh' : h' ∈ giantAfter G (readEdges D' i j)) :
    AdmissibleAt G i D' (setFlow a i j (flow a i j + π)) j h' := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7⟩ := ha
  refine ⟨h1, h2, fun v => ?_, hh', h5, ?_, h7⟩
  · rw [flow_setFlow_self, divergence_add, h3, hπ]
    abel
  · rintro ⟨i', j', w⟩ hτ
    by_cases hc : i' = i ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := hc
      have hw : w ≠ h' := fun e => hτ (by rw [e])
      intro _
      simp only [flagValue_setFlow, h2, Bool.false_eq_true, ite_false]
      rw [flow_setFlow_self, divergence_add, h3, hπ, ite_eq_right hw]
      abel
    · refine tableHolds_of_inputs G _ (h6 _ ?_) (flow_setFlow_of_ne hc) rfl id
      intro e
      simp only [Prod.mk.injEq] at e
      exact hc ⟨e.1, e.2.1⟩

theorem admissibleAt_mono {G : CycleUnion N} {i : Fin t} {D D' : Finset (FlowVar t N)}
    {a : FlowAssignment t N} {j h : Fin N} (hD : D' ⊆ D) (ha : AdmissibleAt G i D a j h) :
    AdmissibleAt G i D' a j h := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ha
  exact ⟨h1, h2, h3, giantAfter_anti (readEdges_mono hD i j) h4, h5, h6, h7⟩

theorem admissible_mono {G : CycleUnion N} {i : Fin t} {D D' : Finset (FlowVar t N)}
    {a : FlowAssignment t N} (hD : D' ⊆ D) (ha : Admissible G i D a) : Admissible G i D' a := by
  obtain ⟨j, h, ha⟩ := ha
  exact ⟨j, h, admissibleAt_mono hD ha⟩

theorem admissible_extend {G : CycleUnion N} {B : ℕ} (hG : Robust G B) {i : Fin t}
    {D D' : Finset (FlowVar t N)} (hD : D ⊆ D') (hB : D'.card ≤ B)
    {a : FlowAssignment t N} (ha : Admissible G i D a) :
    ∃ a', Admissible G i D' a' ∧ ∀ x ∈ D, a' x = a x := by
  obtain ⟨j, h, ha⟩ := ha
  have hE' : (readEdges D' i j).card ≤ B := (card_readEdges_le D' i j).trans hB
  have hE : (readEdges D i j).card ≤ B :=
    (card_readEdges_le D i j).trans ((Finset.card_le_card hD).trans hB)
  obtain ⟨h', hh'⟩ := giant_nonempty hG hE'
  have hJ : Joined G (readEdges D i j) h h' :=
    joined_of_mem hG hE ha.2.2.2.1 (giantAfter_anti (readEdges_mono hD i j) hh')
  obtain ⟨π, hπ0, hπ⟩ := exists_pathFlow (R := ZMod (modulus i.val)) hJ
  exact ⟨_, ⟨j, h', admissibleAt_move ha π hπ hh'⟩, setFlow_add_agree hπ0⟩

def blocked (i : Fin t) : FlowVar t N → Finset (Fin N)
  | .flag l v => if l = i.succ then {v} else ∅
  | .edge i' v _ => if i' = i then {v} else ∅

theorem card_blocked_le (i : Fin t) (x : FlowVar t N) : (blocked i x).card ≤ 1 := by
  cases x <;> simp only [blocked] <;> split_ifs <;> simp

theorem admissible_nested {G : CycleUnion N} {B : ℕ} (hG : Robust G B) {D : Finset (FlowVar t N)}
    (hB : D.card ≤ B) (hN : 2 * D.card ≤ N) {i i' : Fin t} (hi : i'.val = i.val + 1)
    {a : FlowAssignment t N} (ha : Admissible G i' D a) :
    ∃ a', Admissible G i D a' ∧ ∀ x ∈ D, a' x = a x := by
  obtain ⟨j, h, h1, h2, h3, h4, h5, h6, h7⟩ := ha
  have hE : (readEdges D i' j).card ≤ B := (card_readEdges_le D i' j).trans hB
  have hX : (D.biUnion (blocked i)).card ≤ D.card := by
    simpa using Finset.card_biUnion_le_card_mul D (blocked i) 1
      (fun x _ => card_blocked_le i x)
  have hlt : (D.biUnion (blocked i)).card < (giantAfter G (readEdges D i' j)).card := by
    have := (hG _ hE).1
    omega
  obtain ⟨v, hv, hvX⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hgD : FlowVar.flag i.succ v ∉ D := by
    intro hm
    exact hvX (Finset.mem_biUnion.mpr ⟨_, hm, by simp [blocked]⟩)
  have heD : ∀ e, FlowVar.edge i v e ∉ D := by
    intro e hm
    exact hvX (Finset.mem_biUnion.mpr ⟨_, hm, by simp [blocked]⟩)
  have hR : readEdges D i v = ∅ := by
    ext e
    simp [readEdges, heD e]
  have hcast : i'.castSucc = i.succ := Fin.ext (by simp [hi])
  have hii : i' ≠ i := fun e => by rw [e] at hi; omega
  obtain ⟨π, hπ0, hπ⟩ := exists_pathFlow (R := ZMod (modulus i'.val))
    (joined_of_mem hG hE h4 hv)
  set a₁ := setFlow a i' j (flow a i' j + π) with ha₁
  set a₂ := Function.update a₁ (.flag i.succ v) false with ha₂
  set a₃ := setFlow a₂ i v 0 with ha₃
  have hg₃ : ∀ l w, flagValue a₃ l w = if l = i.succ ∧ w = v then false else flagValue a l w := by
    intro l w
    rw [ha₃, flagValue_setFlow, ha₂, flagValue_update_flag, ha₁, flagValue_setFlow]
  have hf₃ : ∀ i₀ j₀, ¬ (i₀ = i ∧ j₀ = v) → flow a₃ i₀ j₀ = flow a₁ i₀ j₀ := by
    intro i₀ j₀ hne
    rw [ha₃, flow_setFlow_of_ne hne, ha₂, flow_update_flag]
  have hsucc : ∀ i₀ : Fin t, i₀.succ = i.succ → i₀ = i := fun i₀ e => Fin.succ_injective _ e
  refine ⟨a₃, ⟨v, root G, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ℓ hℓ w
    rw [hg₃, ite_eq_right]
    · exact h1 ℓ (by omega) w
    · rintro ⟨rfl, -⟩
      simp at hℓ
  · rw [hg₃, ite_eq_left ⟨rfl, rfl⟩]
  · intro w
    rw [ha₃, flow_setFlow_self, divergence_zero, sub_self]
  · rw [hR]
    exact mem_giantAfter_empty G _
  · intro ht
    have := i'.isLt
    exact absurd ht (by omega)
  · rintro ⟨i₀, j₀, w⟩ hτ
    by_cases hc : i₀ = i ∧ j₀ = v
    · obtain ⟨rfl, rfl⟩ := hc
      have hw : w ≠ root G := fun e => hτ (by rw [e])
      intro _
      dsimp only
      rw [ha₃, flow_setFlow_self, divergence_zero, ite_eq_right hw]
    · by_cases hc' : i₀ = i' ∧ j₀ = j
      · obtain ⟨rfl, rfl⟩ := hc'
        intro hin
        dsimp only at hin ⊢
        have hwv : w ≠ v := by
          rintro rfl
          rw [hg₃, ite_eq_left ⟨hcast, rfl⟩] at hin
          exact Bool.false_ne_true hin
        have hout : flagValue a₃ i₀.succ j₀ = false := by
          rw [hg₃, ite_eq_right (show ¬ (i₀.succ = i.succ ∧ j₀ = v) from
            fun e => hii (hsucc _ e.1))]
          exact h2
        rw [hout, hf₃ _ _ hc, ha₁, flow_setFlow_self, divergence_add, h3, hπ, ite_eq_right hwv]
        simp only [Bool.false_eq_true, ite_false]
        abel
      · refine tableHolds_of_inputs G _ (h6 _ ?_) ?_ ?_ ?_
        · intro e
          simp only [Prod.mk.injEq] at e
          exact hc' ⟨e.1, e.2.1⟩
        · show flow a₃ i₀ j₀ = flow a i₀ j₀
          rw [hf₃ _ _ hc, ha₁, flow_setFlow_of_ne hc']
        · show flagValue a₃ i₀.succ j₀ = flagValue a i₀.succ j₀
          rw [hg₃, ite_eq_right]
          rintro ⟨e, e'⟩
          exact hc ⟨hsucc _ e, e'⟩
        · intro hin
          show flagValue a i₀.castSucc w = true
          dsimp only at hin
          rw [hg₃] at hin
          by_cases hcw : i₀.castSucc = i.succ ∧ w = v
          · rw [ite_eq_left hcw] at hin
            exact absurd hin Bool.false_ne_true
          · rwa [ite_eq_right hcw] at hin
  · rw [hg₃, ite_eq_right]
    · exact h7
    · rintro ⟨e, -⟩
      have := congrArg Fin.val e
      simp at this
      omega
  · intro x hx
    have h₃₂ : a₃ x = a₂ x := by
      rw [ha₃]
      conv_rhs => rw [← setFlow_flow (a := a₂) (i := i) (j := v)]
      exact setFlow_agree (fun e he => by simp [hR] at he) x hx
    have h₂₁ : a₂ x = a₁ x := by
      rw [ha₂]
      refine Function.update_of_ne ?_ _ _
      rintro rfl
      exact hgD hx
    rw [h₃₂, h₂₁, ha₁]
    exact setFlow_add_agree hπ0 x hx

theorem admissible_top (G : CycleUnion N) {i : Fin t} (hi : i.val + 1 = t) :
    ∃ a : FlowAssignment t N, Admissible G i ∅ a := by
  let a : FlowAssignment t N := fun x => match x with
    | .flag l v => !(decide (l = Fin.last t ∧ v = root G))
    | .edge i₀ _ _ => (0 : ZMod (modulus i₀.val))
  have hg : ∀ l v, flagValue a l v = !(decide (l = Fin.last t ∧ v = root G)) :=
    fun _ _ => rfl
  have hf : ∀ i₀ j₀, flow a i₀ j₀ = 0 := fun _ _ => rfl
  refine ⟨a, root G, root G, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ v
    have hne : ¬ (ℓ = Fin.last t ∧ v = root G) := by
      rintro ⟨e, -⟩
      have := congrArg Fin.val e
      simp only [Fin.val_last] at this
      omega
    rw [hg, decide_eq_false hne]
    rfl
  · have hl : i.succ = Fin.last t := Fin.ext (by simp [hi])
    rw [hg, decide_eq_true ⟨hl, rfl⟩]
    rfl
  · intro v
    rw [hf, divergence_zero, sub_self]
  · rw [readEdges_empty]
    exact mem_giantAfter_empty G _
  · intro _
    rfl
  · rintro ⟨i₀, j₀, w⟩ hτ _
    dsimp only
    rw [hf, divergence_zero]
    split_ifs with hw ho
    · rfl
    · exfalso
      have hP : i₀.succ = Fin.last t ∧ j₀ = root G := by
        by_contra hc
        apply ho
        rw [hg, decide_eq_false hc]
        rfl
      have hi₀ : i₀ = i := Fin.ext (by
        have := congrArg Fin.val hP.1
        simp only [Fin.val_succ, Fin.val_last] at this
        omega)
      exact hτ (by rw [hi₀, hP.2, hw])
    · rfl
  · rw [hg, decide_eq_true ⟨rfl, rfl⟩]
    rfl

def LocallyAdmissible (G : CycleUnion N) (i : Fin t) (D : Finset (FlowVar t N))
    (a : FlowAssignment t N) : Prop :=
  ∃ a', Admissible G i D a' ∧ ∀ x ∈ D, a' x = a x

theorem locallyAdmissible_of_admissible {G : CycleUnion N} {i : Fin t} {D : Finset (FlowVar t N)}
    {a : FlowAssignment t N} (ha : Admissible G i D a) : LocallyAdmissible G i D a :=
  ⟨a, ha, fun _ _ => rfl⟩

theorem locallyAdmissible_mono {G : CycleUnion N} {i : Fin t} {D D' : Finset (FlowVar t N)}
    {a : FlowAssignment t N} (hD : D' ⊆ D) (ha : LocallyAdmissible G i D a) :
    LocallyAdmissible G i D' a := by
  obtain ⟨a', ha', he⟩ := ha
  exact ⟨a', admissible_mono hD ha', fun x hx => he x (hD hx)⟩

theorem locallyAdmissible_extend {G : CycleUnion N} {B : ℕ} (hG : Robust G B) {i : Fin t}
    {D D' : Finset (FlowVar t N)} (hD : D ⊆ D') (hB : D'.card ≤ B)
    {a : FlowAssignment t N} (ha : LocallyAdmissible G i D a) :
    ∃ b, LocallyAdmissible G i D' b ∧ ∀ x ∈ D, b x = a x := by
  obtain ⟨a', ha', he⟩ := ha
  obtain ⟨b, hb, hbe⟩ := admissible_extend hG hD hB ha'
  exact ⟨b, locallyAdmissible_of_admissible hb, fun x hx => (hbe x hx).trans (he x hx)⟩

theorem locallyAdmissible_nested {G : CycleUnion N} {B : ℕ} (hG : Robust G B)
    {D : Finset (FlowVar t N)} (hB : D.card ≤ B) (hN : 2 * D.card ≤ N) {i i' : Fin t}
    (hi : i'.val = i.val + 1) {a : FlowAssignment t N} (ha : LocallyAdmissible G i' D a) :
    LocallyAdmissible G i D a := by
  obtain ⟨a', ha', he⟩ := ha
  obtain ⟨b, hb, hbe⟩ := admissible_nested hG hB hN hi ha'
  exact ⟨b, hb, fun x hx => (hbe x hx).trans (he x hx)⟩

theorem locallyAdmissible_top (G : CycleUnion N) {i : Fin t} (hi : i.val + 1 = t) :
    ∃ a : FlowAssignment t N, LocallyAdmissible G i ∅ a := by
  obtain ⟨a, ha⟩ := admissible_top G hi
  exact ⟨a, locallyAdmissible_of_admissible ha⟩

end B0010
