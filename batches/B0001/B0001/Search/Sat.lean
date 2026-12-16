import Mathlib
import B0001.Statements.Search
import B0001.Search.Spec
import B0001.CookLevin.Prog

noncomputable section

namespace B0001.Search

open Turing Computability B0001.Statements.PNP B0001.Statements.Logic B0001.CL Classical

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

theorem ssat_holds_append {a : ℕ → Bool} {φ ψ : CNF} :
    cnfHolds a (φ ++ ψ) ↔ cnfHolds a φ ∧ cnfHolds a ψ := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),
      fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨h1, h2⟩ c hc
    aesop

theorem ssat_holds_unit {a : ℕ → Bool} {v : ℕ} {b : Bool} : cnfHolds a [[(v, b)]] ↔ a v = b := by
  constructor
  · intro h
    obtain ⟨l, hl, hlh⟩ := h _ (List.mem_singleton_self _)
    aesop
  · intro h c hc
    rw [List.mem_singleton] at hc
    subst hc
    exact ⟨_, List.mem_singleton_self _, h⟩

theorem ssat_other {φ : CNF} {v : ℕ} (b : Bool) (h : Sat φ) (hn : ¬ Sat (φ ++ [[(v, b)]])) :
    Sat (φ ++ [[(v, !b)]]) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ssat_holds_append.2 ⟨ha, ssat_holds_unit.2 ?_⟩⟩
  cases hb : a v
  · cases b
    · exact absurd ⟨a, ssat_holds_append.2 ⟨ha, ssat_holds_unit.2 hb⟩⟩ hn
    · rfl
  · cases b
    · rfl
    · exact absurd ⟨a, ssat_holds_append.2 ⟨ha, ssat_holds_unit.2 hb⟩⟩ hn

theorem ssat_encCNF_append (φ ψ : CNF) : encCNF (φ ++ ψ) = encCNF φ ++ encCNF ψ := by
  simp [encCNF]

theorem ssat_unitCode_eq (v : ℕ) (b : Bool) : unitCode v b = encCNF [[(v, b)]] := by
  simp [unitCode, encCNF, encClause_bits]

theorem ssat_qry1 (Φ : CNF) (v : ℕ) (b : Bool) :
    encCNF Φ ++ unitCode v b = encCNF (Φ ++ [[(v, b)]]) := by
  rw [ssat_encCNF_append, ssat_unitCode_eq]

theorem ssat_qry2 (Φ G : CNF) (v : ℕ) (b : Bool) :
    encCNF Φ ++ encCNF G ++ unitCode v b = encCNF (Φ ++ G ++ [[(v, b)]]) := by
  rw [ssat_encCNF_append, ssat_encCNF_append, ssat_unitCode_eq]

theorem ssat_ans {d : List Bool → Bool} (hdS : ∀ ψ, d (encCNF ψ) = true ↔ Sat ψ) {φ : CNF}
    {v : ℕ} (h : Sat φ) : Sat (φ ++ [[(v, d (encCNF (φ ++ [[(v, true)]])))]]) := by
  cases ha : d (encCNF (φ ++ [[(v, true)]]))
  · refine ssat_other true h fun hs => ?_
    grind
  · exact (hdS _).1 ha

section Steps

variable {d : List Bool → Bool} {e : List Bool} {c₀ o₀ o₁ w cc N : ℕ} {us an : List Bool}

theorem ssat_steps_some {s s' : SSt} (h : sStep d e c₀ o₀ o₁ w s = some s') :
    sSteps d e c₀ o₀ o₁ w (N + 1) s = sSteps d e c₀ o₀ o₁ w N s' := by
  simp only [sSteps, h]

theorem ssat_steps_none {s : SSt} (h : sStep d e c₀ o₀ o₁ w s = none) :
    sSteps d e c₀ o₀ o₁ w (N + 1) s = s := by
  simp only [sSteps, h]

theorem ssat_len_no (h : d (e ++ unitCode (cc + o₀) true) = false) :
    sStep d e c₀ o₀ o₁ w ⟨us, cc, .len, an⟩ = some ⟨us, cc + w, .len, an⟩ := by
  show (if d (e ++ unitCode (cc + o₀) true) then _ else _) = _
  rw [h, if_neg Bool.false_ne_true]

theorem ssat_len_yes (h : d (e ++ unitCode (cc + o₀) true) = true) :
    sStep d e c₀ o₀ o₁ w ⟨us, cc, .len, an⟩ = some ⟨unitCode (cc + o₀) true, c₀, .emp, []⟩ := by
  show (if d (e ++ unitCode (cc + o₀) true) then _ else _) = _
  rw [h, if_pos rfl]

theorem ssat_emp_no (h : d (e ++ us ++ unitCode (cc + o₀) true) = false) :
    sStep d e c₀ o₀ o₁ w ⟨us, cc, .emp, an⟩ =
      some ⟨us ++ unitCode (cc + o₀) false, cc, .bit, an⟩ := by
  show (if d (e ++ us ++ unitCode (cc + o₀) true) then _ else _) = _
  rw [h, if_neg Bool.false_ne_true]

theorem ssat_emp_yes (h : d (e ++ us ++ unitCode (cc + o₀) true) = true) :
    sStep d e c₀ o₀ o₁ w ⟨us, cc, .emp, an⟩ = none := by
  show (if d (e ++ us ++ unitCode (cc + o₀) true) then _ else _) = _
  rw [h, if_pos rfl]

theorem ssat_bit : sStep d e c₀ o₀ o₁ w ⟨us, cc, .bit, an⟩ =
    some ⟨us ++ unitCode (cc + o₁) (d (e ++ us ++ unitCode (cc + o₁) true)), cc + w, .emp,
      an ++ [d (e ++ us ++ unitCode (cc + o₁) true)]⟩ := rfl

end Steps

section Phases

variable (d : List Bool → Bool) (Φ : CNF) (n w o₀ o₁ : ℕ)

theorem ssat_len_run (hdS : ∀ ψ, d (encCNF ψ) = true ↔ Sat ψ) (js : ℕ)
    (hmin : ∀ j < js, ¬ Sat (Φ ++ [[((n + j) * w + o₀, true)]])) :
    ∀ j ≤ js, ∀ N, sSteps d (encCNF Φ) (n * w) o₀ o₁ w (N + j) ⟨[], n * w, .len, []⟩ =
      sSteps d (encCNF Φ) (n * w) o₀ o₁ w N ⟨[], (n + j) * w, .len, []⟩ := by
  intro j
  induction j with
  | zero => intro _ N; simp
  | succ j ih =>
      intro hj N
      have hno : d (encCNF Φ ++ unitCode ((n + j) * w + o₀) true) = false := by
        rw [ssat_qry1]
        grind
      rw [show N + (j + 1) = N + 1 + j by omega, ih (by omega) (N + 1),
        ssat_steps_some (ssat_len_no hno), show (n + j) * w + w = (n + (j + 1)) * w by ring]

theorem ssat_eb_run (hdS : ∀ ψ, d (encCNF ψ) = true ↔ Sat ψ) (js : ℕ)
    (hP : Sat (Φ ++ [[((n + js) * w + o₀, true)]]))
    (hmin : ∀ j < js, ¬ Sat (Φ ++ [[((n + j) * w + o₀, true)]])) :
    ∀ k ≤ js, ∃ (G : CNF) (an : List Bool), an.length = k ∧ Sat (Φ ++ G) ∧
      (∀ a : ℕ → Bool, cnfHolds a G → a ((n + js) * w + o₀) = true ∧
        ∀ i < k, a ((n + i) * w + o₀) = false ∧ a ((n + i) * w + o₁) = an.getD i false) ∧
      ∀ N, sSteps d (encCNF Φ) (n * w) o₀ o₁ w (N + 2 * k)
          ⟨unitCode ((n + js) * w + o₀) true, n * w, .emp, []⟩ =
        sSteps d (encCNF Φ) (n * w) o₀ o₁ w N ⟨encCNF G, (n + k) * w, .emp, an⟩ := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨[[((n + js) * w + o₀, true)]], [], rfl, hP,
        fun a ha => ⟨ssat_holds_unit.1 ha, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, fun N => ?_⟩
      simp only [ssat_unitCode_eq, Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
      intro hk
      obtain ⟨G, an, hlen, hsat, hsem, hrun⟩ := ih (by omega)
      have hno : ¬ Sat (Φ ++ G ++ [[((n + k) * w + o₀, true)]]) := by
        rintro ⟨β, hβ⟩
        rw [ssat_holds_append, ssat_holds_append] at hβ
        exact hmin k (by omega) ⟨β, ssat_holds_append.2 ⟨hβ.1.1, hβ.2⟩⟩
      have hd0 : d (encCNF Φ ++ encCNF G ++ unitCode ((n + k) * w + o₀) true) = false := by
        rw [ssat_qry2]
        grind
      have hsat₁ : Sat (Φ ++ (G ++ [[((n + k) * w + o₀, false)]])) := by
        rw [← List.append_assoc]
        exact ssat_other true hsat hno
      obtain ⟨a, ha⟩ : ∃ a, d (encCNF (Φ ++ (G ++ [[((n + k) * w + o₀, false)]]) ++
          [[((n + k) * w + o₁, true)]])) = a := ⟨_, rfl⟩
      have hsat₂ : Sat (Φ ++ (G ++ [[((n + k) * w + o₀, false)]] ++
          [[((n + k) * w + o₁, a)]])) := by
        rw [← List.append_assoc, ← ha]
        exact ssat_ans hdS hsat₁
      refine ⟨G ++ [[((n + k) * w + o₀, false)]] ++ [[((n + k) * w + o₁, a)]], an ++ [a],
        by simp [hlen], hsat₂, fun β hβ => ?_, fun N => ?_⟩
      · rw [ssat_holds_append, ssat_holds_append, ssat_holds_unit, ssat_holds_unit] at hβ
        obtain ⟨⟨hβG, hβ0⟩, hβ1⟩ := hβ
        obtain ⟨hjs, hcells⟩ := hsem β hβG
        grind
      · have hq : d (encCNF Φ ++ (encCNF G ++ unitCode ((n + k) * w + o₀) false) ++
            unitCode ((n + k) * w + o₁) true) = a := by
          rw [← ha, ← ssat_qry2, ssat_encCNF_append, ← ssat_unitCode_eq]
        rw [show N + 2 * (k + 1) = N + 1 + 1 + 2 * k by ring, hrun (N + 1 + 1),
          ssat_steps_some (ssat_emp_no hd0), ssat_steps_some ssat_bit, hq,
          show (n + k) * w + w = (n + (k + 1)) * w by ring, ssat_encCNF_append, ssat_encCNF_append,
          ← ssat_unitCode_eq, ← ssat_unitCode_eq]

theorem ssat_run (hdS : ∀ ψ, d (encCNF ψ) = true ↔ Sat ψ) (js : ℕ)
    (hP : Sat (Φ ++ [[((n + js) * w + o₀, true)]]))
    (hmin : ∀ j < js, ¬ Sat (Φ ++ [[((n + j) * w + o₀, true)]])) (N : ℕ) :
    ∃ (G : CNF) (an : List Bool), an.length = js ∧ Sat (Φ ++ G) ∧
      (∀ a : ℕ → Bool, cnfHolds a G → a ((n + js) * w + o₀) = true ∧
        ∀ i < js, a ((n + i) * w + o₀) = false ∧ a ((n + i) * w + o₁) = an.getD i false) ∧
      (sSteps d (encCNF Φ) (n * w) o₀ o₁ w (N + 3 * js + 2) ⟨[], n * w, .len, []⟩).an = an := by
  obtain ⟨G, an, hlen, hsat, hsem, hrun⟩ := ssat_eb_run d Φ n w o₀ o₁ hdS js hP hmin js le_rfl
  refine ⟨G, an, hlen, hsat, hsem, ?_⟩
  have hyes : d (encCNF Φ ++ unitCode ((n + js) * w + o₀) true) = true := by
    rw [ssat_qry1]
    exact (hdS _).2 hP
  have hstop : d (encCNF Φ ++ encCNF G ++ unitCode ((n + js) * w + o₀) true) = true := by
    rw [ssat_qry2]
    obtain ⟨β, hβ⟩ := hsat
    rw [ssat_holds_append] at hβ
    exact (hdS _).2 ⟨β, ssat_holds_append.2 ⟨ssat_holds_append.2 hβ,
      ssat_holds_unit.2 (hsem β hβ.2).1⟩⟩
  rw [show N + 3 * js + 2 = N + 1 + 2 * js + 1 + js by ring,
    ssat_len_run d Φ n w o₀ o₁ hdS js hmin js le_rfl, ssat_steps_some (ssat_len_yes hyes),
    hrun (N + 1), ssat_steps_none (ssat_emp_yes hstop)]

end Phases

theorem ssat_onesR (m : ℕ) (r : List Bool) :
    onesR (List.replicate m true ++ false :: r) = (m, r) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.cons_append, onesR, ih]

theorem ssat_gholds {Y : Type} (f : Y → ℕ) (φ : GCNF Y) (a : ℕ → Bool)
    (ha : cnfHolds a (rename f φ)) : GHolds (fun y => a (f y)) φ := by
  intro c hc
  obtain ⟨l, hl, hlh⟩ := ha _ (List.mem_map.2 ⟨c, hc, rfl⟩)
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
  exact ⟨l0, hl0, hlh⟩

section Tab

variable {V : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
    encodingBoolBool.encode V) (p : Polynomial ℕ)

def ssat_tab (x : List Bool) : CNF := rename (ν M.tm (HH M p x)) (theTab M p x)

theorem ssat_parse (x : List Bool) :
    parse (preF M p x) = (encCNF (ssat_tab M p x), x.length, p.eval x.length) := by
  have h : (preF M p x).reverse = List.replicate (p.eval x.length) true ++ false ::
      (List.replicate x.length true ++ false :: (encCNF (ssat_tab M p x)).reverse) := by
    simp [preF, ssat_tab]
  simp only [parse, h, ssat_onesR, List.reverse_reverse]

theorem ssat_tab_sound (x : List Bool) (α : D M.tm → Bool) (hα : GHolds α (theTab M p x)) :
    V (x, wdec M p α x) = true := by
  set w := wdec M p α x with hwdef
  have hw : w.length ≤ QQ p x := by simpa [hwdef, wdec] using wlen_le M p α x
  have hall : ∀ r, r ≤ TT M p x → Enc M α r (HH M p x) (run M x w r) := by
    intro r
    induction r with
    | zero => intro _; exact enc_zero M p x α hα
    | succ r ih => intro hr; exact enc_step M p x w hw α hα r (by omega) (ih (by omega))
  have hT := enc_final M p x w hw α hα (hall _ le_rfl)
  rw [run_T M p x w hw] at hT
  have h1 := congrArg (fun c => c.stk M.tm.k₁) hT
  simp only [hcfg, TMComp.haltCfg, haltList, dite_true] at h1
  have h2 : outA M (V (x, w)) = outA M true := by simpa using h1
  exact M.outputAlphabet.symm.injective h2

theorem ssat_empty_cell (x w : List Bool) (hw : w.length ≤ p.eval x.length)
    (hV : V (x, w) = true) :
    Sat (ssat_tab M p x ++
      [[((x.length + w.length) * cK M.tm + cOff M.tm M.tm.k₀ none, true)]]) := by
  have hok : ∀ c ∈ theTab M p x ++ [[(D.cell 0 M.tm.k₀ (x.length + w.length) none, true)]],
      ∀ l ∈ c, okD M.tm (HH M p x) l.1 := by
    intro c hc l hl
    rcases List.mem_append.1 hc with hc | hc
    · exact theTab_ok M p x c hc l hl
    · rw [List.mem_singleton] at hc
      subst hc
      rw [List.mem_singleton] at hl
      subst hl
      exact ⟨by simp only [HH, QQ]; omega, none_mem M _⟩
  have e1 : ssat_tab M p x ++ [[((x.length + w.length) * cK M.tm + cOff M.tm M.tm.k₀ none, true)]] =
      rename (ν M.tm (HH M p x))
        (theTab M p x ++ [[(D.cell 0 M.tm.k₀ (x.length + w.length) none, true)]]) := by
    simp [ssat_tab, rename, ν]
  rw [e1, sat_rename _ _ fun c hc l hl c' hc' l' hl' h =>
    ν_inj M.tm _ (hok c hc l hl) (hok c' hc' l' hl') h]
  refine ⟨asgOf M.tm (run M x w), fun c hc => ?_⟩
  rcases List.mem_append.1 hc with hc | hc
  · exact tab_complete M p x w hw hV c hc
  · rw [List.mem_singleton] at hc
    subst hc
    refine ⟨_, List.mem_singleton_self _, (asg_cell M).2 ?_⟩
    rw [run_zero, initCfg_k0]
    exact encIn_ge M x w le_rfl

theorem ssat_decode (x an : List Bool) (β : ℕ → Bool) (hβ : cnfHolds β (ssat_tab M p x))
    (hlen : an.length ≤ p.eval x.length)
    (hstop : β ((x.length + an.length) * cK M.tm + cOff M.tm M.tm.k₀ none) = true)
    (hcells : ∀ i < an.length, β ((x.length + i) * cK M.tm + cOff M.tm M.tm.k₀ none) = false ∧
      β ((x.length + i) * cK M.tm + cOff M.tm M.tm.k₀ (some (inA M (.inr true)))) =
        an.getD i false) :
    V (x, an) = true := by
  obtain ⟨α, hαd⟩ : ∃ α : D M.tm → Bool, α = fun y => β (ν M.tm (HH M p x) y) := ⟨_, rfl⟩
  have hα : GHolds α (theTab M p x) := by
    rw [hαd]
    exact ssat_gholds (ν M.tm (HH M p x)) (theTab M p x) β hβ
  have hαc : ∀ (i : ℕ) (a : Option (M.tm.Γ M.tm.k₀)), α (D.cell 0 M.tm.k₀ (x.length + i) a) =
      β ((x.length + i) * cK M.tm + cOff M.tm M.tm.k₀ a) := by
    intro i a
    rw [hαd]
    simp [ν]
  have hwl : wlen M p α x = an.length := by
    rcases lt_trichotomy (wlen M p α x) an.length with h | h | h
    · have h1 := wlen_at M p α x (by simp only [QQ]; omega)
      simp_all
    · exact h
    · have h1 := wlen_before M p α x h
      simp_all
  have hdec : wdec M p α x = an := by
    apply List.ext_getElem
    · simp [wdec, hwl]
    · intro i h1 h2
      simp only [wdec, List.getElem_map, List.getElem_range]
      simp_all
  rw [← hdec]
  exact ssat_tab_sound M p x α hα

theorem ssat_core {d : List Bool → Bool} (hd : ∀ y, d y = true ↔ SATLang y) (x : List Bool)
    (hx : ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true) :
    V (x, srchF d (cOff M.tm M.tm.k₀ none) (cOff M.tm M.tm.k₀ (some (inA M (.inr true))))
        (cK M.tm) (preF M p x)) = true ∧
      ∀ w : List Bool, w.length ≤ p.eval x.length → V (x, w) = true →
        (srchF d (cOff M.tm M.tm.k₀ none) (cOff M.tm M.tm.k₀ (some (inA M (.inr true))))
          (cK M.tm) (preF M p x)).length ≤ w.length := by
  have hdS : ∀ ψ, d (encCNF ψ) = true ↔ Sat ψ := fun ψ => (hd _).trans (satLang_enc ψ)
  obtain ⟨w0, hw0, hV0⟩ := hx
  have hex : ∃ j, Sat (ssat_tab M p x ++
      [[((x.length + j) * cK M.tm + cOff M.tm M.tm.k₀ none, true)]]) :=
    ⟨w0.length, ssat_empty_cell M p x w0 hw0 hV0⟩
  have hle : ∀ w : List Bool, w.length ≤ p.eval x.length → V (x, w) = true →
      Nat.find hex ≤ w.length :=
    fun w hw hV => Nat.find_min' hex (ssat_empty_cell M p x w hw hV)
  have hjQ : Nat.find hex ≤ p.eval x.length := le_trans (hle w0 hw0 hV0) hw0
  obtain ⟨G, an, hlen, hsat, hsem, hout⟩ := ssat_run d (ssat_tab M p x) x.length (cK M.tm)
    (cOff M.tm M.tm.k₀ none) (cOff M.tm M.tm.k₀ (some (inA M (.inr true)))) hdS (Nat.find hex)
    (Nat.find_spec hex) (fun j hj => Nat.find_min hex hj) (3 * (p.eval x.length - Nat.find hex))
  have hF : srchF d (cOff M.tm M.tm.k₀ none) (cOff M.tm M.tm.k₀ (some (inA M (.inr true))))
      (cK M.tm) (preF M p x) = an := by
    unfold srchF
    rw [ssat_parse M p x]
    grind
  rw [hF]
  obtain ⟨β, hβ⟩ := hsat
  rw [ssat_holds_append] at hβ
  obtain ⟨h1, h2⟩ := hsem β hβ.2
  refine ⟨ssat_decode M p x an β hβ.1 (by omega) (by rw [hlen]; exact h1)
    (fun i hi => h2 i (by omega)), fun w hw hV => ?_⟩
  rw [hlen]
  exact hle w hw hV

end Tab

theorem search_correct {V : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
      encodingBoolBool.encode V)
    (p : Polynomial ℕ) {d : List Bool → Bool} (hd : ∀ y, d y = true ↔ SATLang y) :
    FindsShortest V p (fun x => srchF d (cOff M.tm M.tm.k₀ none)
      (cOff M.tm M.tm.k₀ (some (inA M (.inr true)))) (cK M.tm) (preF M p x)) := by
  unfold FindsShortest FindsWitness
  refine ⟨fun x hx => ?_, fun x w hw hV => (ssat_core M p hd x ⟨w, hw, hV⟩).2 w hw hV⟩
  obtain ⟨w0, hw0, hV0⟩ := hx
  obtain ⟨h1, h2⟩ := ssat_core M p hd x ⟨w0, hw0, hV0⟩
  exact ⟨le_trans (h2 w0 hw0 hV0) hw0, h1⟩

end B0001.Search
