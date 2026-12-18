module

public import B0010.UpperBound
public import B0010.Collapse

@[expose] public section

namespace B0010

namespace Upper

open B0010.Statements B0010.Encoding

variable {t N : ℕ} {G : TwoCycle N}

theorem firstSlot_role {p : Padded t N} {x : Fin (numVars t G)}
    (h : firstSlot t G p = some x) : role t G x = p := by
  classical
  unfold firstSlot at h
  have e := List.find?_some h
  simpa using e

theorem firstSlot_isSome {p : Padded t N} {w : Fin (numVars t G)} (hw : role t G w = p) :
    ∃ x, firstSlot t G p = some x := by
  classical
  unfold firstSlot
  exact Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨w, List.mem_finRange w, by simpa using hw⟩)

noncomputable def pick (y0 : Core t N → Fin (numVars t G)) (c : Core t N) :
    Fin (numVars t G) :=
  (firstSlot t G (.inl c)).getD (y0 c)

theorem pick_eq {y0 : Core t N → Fin (numVars t G)} {c : Core t N} {x : Fin (numVars t G)}
    (h : firstSlot t G (.inl c) = some x) : pick y0 c = x := by
  unfold pick
  rw [h]
  rfl

theorem pick_repMap {y0 : Core t N → Fin (numVars t G)} (hy : RepMap t G y0) :
    RepMap t G (pick y0) := by
  intro cl hcl l hl
  cases h : firstSlot t G (.inl l.1) with
  | none =>
    unfold pick
    rw [h]
    exact hy cl hcl l hl
  | some x =>
    rw [pick_eq h]
    exact firstSlot_role h

theorem chain_occurs (τ : Table t N) (tree : Option (NativeVar t N × ℕ)) (p : Core t N × Bool)
    (L : List (NativeVar t N → ℕ)) :
    ∃ C ∈ chain τ tree p L, ∃ cl ∈ Constraint.clauses C, ∃ l ∈ cl, l.1 = p.1 := by
  match L with
  | [] =>
    exact ⟨.clause [neg p], by simp [chain], [neg p],
      List.mem_cons.2 (Or.inl rfl), neg p, List.mem_cons.2 (Or.inl rfl), rfl⟩
  | [ρ] =>
    exact ⟨.equal p (.select τ ρ, true), by simp [chain],
      [neg (.select τ ρ, true), p], List.mem_cons.2 (Or.inl rfl), p,
      List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))), rfl⟩
  | [ρ, σ] =>
    exact ⟨.sum p (.select τ ρ, true) (.select τ σ, true), by simp [chain],
      [neg (.select τ ρ, true), p], List.mem_cons.2 (Or.inl rfl), p,
      List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))), rfl⟩
  | ρ :: σ :: σ' :: l =>
    exact ⟨.sum p (.select τ ρ, true) (.node τ tree (σ :: σ' :: l), true),
      by simp only [chain, List.mem_cons, true_or], [neg (.select τ ρ, true), p],
      List.mem_cons.2 (Or.inl rfl), p,
      List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))), rfl⟩

theorem exists_role_of_chain {τ : Table t N} {tree : Option (NativeVar t N × ℕ)}
    {p : Core t N × Bool} {L : List (NativeVar t N → ℕ)}
    (hL : ∀ C ∈ chain τ tree p L, C ∈ coreConstraints t G) :
    ∃ w : Fin (numVars t G), role t G w = .inl p.1 := by
  obtain ⟨C, hC, cl, hcl, l, hl, e⟩ := chain_occurs τ tree p L
  obtain ⟨w, hw⟩ := exists_rep (clause_mem (hL C hC) cl hcl) hl
  exact ⟨w, by rw [hw, e]⟩

theorem flag_rep (i : Fin t) (v : Fin N) : ∃ x, representative t G i.castSucc v = some x := by
  have hx : NativeVar.flag i.castSucc v ∈ tableScope G (i, v, v) := Finset.mem_insert_self _ _
  have hd : 0 < domainSize (NativeVar.flag i.castSucc v : NativeVar t N) := by
    simp [domainSize]
  obtain ⟨w, hw⟩ := exists_role_of_chain (value_chain_mem (G := G) hx hd)
  obtain ⟨x, hx⟩ := firstSlot_isSome hw
  exact ⟨x, hx⟩

theorem forces_of_forced {T : Family (numVars t G)} {y : Core t N → Fin (numVars t G)}
    {c : Core t N} {b : Bool} (h : Forced T y c b) : Forces T (y c) b := by
  intro U s hs hx
  have e := h U (valueAt s) (holds_of_mem hs) hx
  rwa [valueAt_mem s hx] at e

theorem moment_of_forces {S : Family (numVars t G)} {r : System (numVars t G)}
    (hs : Supported S r) {x : Fin (numVars t G)} (hx : Forces S x false) : moment r x = 0 := by
  unfold moment
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases h0 : r {x} s = 0
  · rw [h0, zero_mul]
  · have e := hx {x} s (hs _ _ h0) (Finset.mem_singleton_self x)
    rw [valueAt_mem s (Finset.mem_singleton_self x), e]
    simp [bitValue]

theorem exists_pick : ∃ y : Core t N → Fin (numVars t G), RepMap t G y ∧
    ∀ c x, firstSlot t G (.inl c) = some x → y c = x := by
  obtain ⟨w0, -⟩ := exists_rep (last_unit_mem (t := t) (G := G)) (List.mem_singleton_self _)
  obtain ⟨y0, hy0⟩ := exists_repMap w0
  exact ⟨pick y0, pick_repMap hy0, fun _ _ h => pick_eq h⟩

theorem momentStep {k : ℕ} (hk : 4 ≤ k) : MomentStep t G k := by
  intro i j S r hS hsub hprev hlast hsupp hcomp hnorm
  obtain ⟨x, hx, hxf⟩ := hlast
  obtain ⟨y, hy, hpick⟩ := exists_pick (t := t) (G := G)
  have hF : Frame k (rounds (formula t G) k 0) S y := ⟨setting_rounds hk hy 0, hsub, hS⟩
  have hw : Witness 3 S r := ⟨hsupp, hcomp, hnorm⟩
  have hg : ∀ v, Forced S y (.flag i.castSucc v) true := by
    intro v U f hf hU
    obtain ⟨x', hx'⟩ := flag_rep (G := G) i v
    have e : y (.flag i.castSucc v) = x' := hpick _ _ hx'
    rw [e] at hU ⊢
    exact hprev v x' hx' U _ hf hU
  have hM : moment r (y (.flag i.succ j)) = 0 := by
    rw [hpick (.flag i.succ j) x hx]
    exact moment_of_forces hsupp hxf
  exact balance_false hF hw i hg j hM

theorem unitsForced {k : ℕ} (hk : 4 ≤ k) : UnitsForced t G k := by
  obtain ⟨y, hy, hpick⟩ := exists_pick (t := t) (G := G)
  have hset := setting_rounds hk hy 0
  refine ⟨fun v x hx => ?_, ?_⟩
  · rw [← hpick (.flag 0 v) x hx]
    exact forces_of_forced (forced_unit hset (first_unit_mem v))
  · obtain ⟨w, hw⟩ := exists_rep (last_unit_mem (t := t) (G := G)) (List.mem_singleton_self _)
    obtain ⟨x, hx⟩ := firstSlot_isSome hw
    refine ⟨x, hx, ?_⟩
    rw [← hpick (.flag (Fin.last t) (root G)) x hx]
    exact forces_of_forced (forced_unit hset last_unit_mem)

end Upper

end B0010
