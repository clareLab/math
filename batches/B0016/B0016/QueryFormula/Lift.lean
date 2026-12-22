module

public import B0016.QueryFormula.Table

@[expose] public section

namespace B0016

open B0016.Statements

def InputsOk (D : Node → Prop) : List Cell → Prop
  | [] => True
  | c :: cs => (∀ a ∈ c.2, ∀ v ∈ defNodes a.2, D v) ∧ InputsOk (fun v => D v ∨ v = c.1) cs

theorem inputsOk_cons {D : Node → Prop} {c : Cell} {cs : List Cell} :
    InputsOk D (c :: cs) ↔
      (∀ a ∈ c.2, ∀ v ∈ defNodes a.2, D v) ∧ InputsOk (fun v => D v ∨ v = c.1) cs :=
  Iff.rfl

theorem inputsOk_mono {cs : List Cell} {D D' : Node → Prop} (h : ∀ v, D v → D' v)
    (hc : InputsOk D cs) : InputsOk D' cs := by
  induction cs generalizing D D' with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := inputsOk_cons.1 hc
    exact inputsOk_cons.2 ⟨fun a ha v hv => h v (h1 a ha v hv),
      ih (fun v hv => hv.imp_left (h v)) h2⟩

theorem inputsOk_append {cs cs' : List Cell} {D : Node → Prop} (h : InputsOk D cs)
    (h' : InputsOk (fun v => D v ∨ v ∈ cs.map Prod.fst) cs') : InputsOk D (cs ++ cs') := by
  induction cs generalizing D with
  | nil => exact inputsOk_mono (fun v hv => hv.elim id (fun h => by simp at h)) h'
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := inputsOk_cons.1 h
    rw [List.cons_append]
    refine inputsOk_cons.2 ⟨h1, ih h2 (inputsOk_mono ?_ h')⟩
    intro v hv
    rw [List.map_cons, List.mem_cons] at hv
    rcases hv with hv | hv | hv
    · exact Or.inl (Or.inl hv)
    · exact Or.inl (Or.inr hv)
    · exact Or.inr hv

theorem inputsOk_flatMap {α : Type} {l : List α} {f : α → List Cell} {D : Node → Prop}
    (h : ∀ a ∈ l, InputsOk D (f a)) : InputsOk D (l.flatMap f) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.flatMap_cons]
    exact inputsOk_append (h a List.mem_cons_self) (inputsOk_mono (fun v hv => Or.inl hv)
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem inputsOk_indep {cs : List Cell} {D : Node → Prop}
    (h : ∀ c ∈ cs, ∀ a ∈ c.2, ∀ v ∈ defNodes a.2, D v) : InputsOk D cs := by
  induction cs generalizing D with
  | nil => trivial
  | cons c cs ih =>
    exact inputsOk_cons.2 ⟨h c List.mem_cons_self,
      ih fun c' hc' a ha v hv => Or.inl (h c' (List.mem_cons_of_mem _ hc') a ha v hv)⟩

theorem inputsOk_range_flatMap (K : ℕ) (F : ℕ → List Cell) (D : Node → Prop)
    (h : ∀ r < K, InputsOk (fun v => D v ∨ ∃ r' < r, v ∈ (F r').map Prod.fst) (F r)) :
    InputsOk D ((List.range K).flatMap F) := by
  induction K with
  | zero => trivial
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    refine inputsOk_append (ih fun r hr => h r (by omega)) (inputsOk_mono ?_ (h K (by omega)))
    rintro v (hv | ⟨r', hr', hv⟩)
    · exact Or.inl hv
    · right
      rw [outs_flatMap]
      exact List.mem_flatMap.2 ⟨r', List.mem_range.2 hr', hv⟩

theorem inputsOk_range_map (K : ℕ) (F : ℕ → Cell) (D : Node → Prop)
    (h : ∀ r < K, ∀ a ∈ (F r).2, ∀ v ∈ defNodes a.2, D v ∨ ∃ r' < r, v = (F r').1) :
    InputsOk D ((List.range K).map F) := by
  induction K with
  | zero => trivial
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    refine inputsOk_append (ih fun r hr => h r (by omega)) (inputsOk_cons.2 ⟨?_, trivial⟩)
    intro a ha v hv
    rcases h K (by omega) a ha v hv with h1 | ⟨r', hr', rfl⟩
    · exact Or.inl h1
    · exact Or.inr (List.mem_map.2 ⟨F r', List.mem_map.2 ⟨r', List.mem_range.2 hr', rfl⟩, rfl⟩)

theorem inputsOk_three {D : Node → Prop} {c₁ c₂ c₃ : Cell}
    (h₁ : ∀ a ∈ c₁.2, ∀ v ∈ defNodes a.2, D v)
    (h₂ : ∀ a ∈ c₂.2, ∀ v ∈ defNodes a.2, D v ∨ v = c₁.1)
    (h₃ : ∀ a ∈ c₃.2, ∀ v ∈ defNodes a.2, D v ∨ v = c₁.1 ∨ v = c₂.1) :
    InputsOk D [c₁, c₂, c₃] := by
  refine inputsOk_cons.2 ⟨h₁, inputsOk_cons.2 ⟨h₂, inputsOk_cons.2 ⟨?_, trivial⟩⟩⟩
  intro a ha v hv
  rcases h₃ a ha v hv with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem instr1_inputs {P : Node → Prop} {o : Node} {df : Def} (h : ∀ v ∈ defNodes df, P v) :
    ∀ a ∈ (instr1 o df).2, ∀ v ∈ defNodes a.2, P v := by
  intro a ha
  simp only [instr1, List.mem_singleton] at ha
  subst ha
  exact h

theorem andD_inputs {P : Node → Prop} {u v : NLit} (hu : P u.1) (hv : P v.1)
    (hm : P Node.sign) : ∀ x ∈ defNodes (andD u v), P x := by
  intro x hx
  rcases defNodes_andD u v x hx with rfl | rfl | rfl <;> assumption

theorem orD_inputs {P : Node → Prop} {u v : NLit} (hu : P u.1) (hv : P v.1)
    (hm : P Node.sign) : ∀ x ∈ defNodes (orD u v), P x := by
  intro x hx
  rcases defNodes_orD u v x hx with rfl | rfl | rfl <;> assumption

theorem getD_fst_of {D : Node → Prop} {l : List NLit} (hm : D Node.sign)
    (hl : ∀ a ∈ l, D a.1) (i : ℕ) : D (l.getD i zeroL).1 := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hl _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact hm

theorem chainOut_fst_of {D : Node → Prop} {name : ℕ → Node} {unit : NLit} {l : List NLit}
    (hu : D unit.1) (hl : ∀ a ∈ l, D a.1) (hn : ∀ r < l.length - 1, D (name r)) :
    D (chainOut name unit l).1 := by
  match l, hl, hn with
  | [], _, _ => exact hu
  | [a], hl, _ => exact hl a List.mem_cons_self
  | a :: b :: t, _, hn =>
    show D (name ((a :: b :: t).length - 2))
    exact hn _ (by simp)

theorem inputsOk_chain {D : Node → Prop} (name : ℕ → Node) (op : NLit → NLit → Def)
    (l : List NLit) (hop : ∀ u v, ∀ x ∈ defNodes (op u v), x = u.1 ∨ x = v.1 ∨ x = Node.sign)
    (hm : D Node.sign) (hl : ∀ a ∈ l, D a.1) : InputsOk D (chainCells name op l) := by
  unfold chainCells
  refine inputsOk_range_map _ _ _ fun r hr a ha x hx => ?_
  simp only [instr1, List.mem_singleton] at ha
  subst ha
  rcases hop _ _ x hx with rfl | rfl | rfl
  · split_ifs with h0
    · exact Or.inl (getD_fst_of hm hl 0)
    · exact Or.inr ⟨r - 1, by omega, rfl⟩
  · exact Or.inl (getD_fst_of hm hl _)
  · exact Or.inl hm

theorem inputs_in {L : List Node} {cs : List Cell} {D : Node → Prop} (h : InputsOk D cs)
    (hD : ∀ v, D v → v ∈ L) (ho : ∀ c ∈ cs, c.1 ∈ L) : CellsIn L cs := by
  induction cs generalizing D with
  | nil => exact cellsIn_nil
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := inputsOk_cons.1 h
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact ⟨ho _ List.mem_cons_self, fun a ha v hv => hD v (h1 a ha v hv)⟩
    · refine ih h2 (fun v hv => ?_) (fun c'' hc'' => ho c'' (List.mem_cons_of_mem _ hc'')) c' hc'
      rcases hv with hv | rfl
      · exact hD v hv
      · exact ho _ List.mem_cons_self

theorem defVal_congr {E F : Node → Bool} {d : Def} (h : ∀ v ∈ defNodes d, E v = F v) :
    defVal E d = defVal F d := by
  cases d with
  | maj u v w =>
    simp only [defVal, nval, h u.1 (by simp [defNodes]), h v.1 (by simp [defNodes]),
      h w.1 (by simp [defNodes])]
  | copy u sp => simp only [defVal, nval, h u.1 (by simp [defNodes])]

theorem cellVal_congr {n d : ℕ} (z : Fin n → Bits d) {E F : Node → Bool}
    {alts : List (Guard × Def)} (h : ∀ a ∈ alts, ∀ v ∈ defNodes a.2, E v = F v) :
    cellVal z E alts = cellVal z F alts := by
  unfold cellVal
  cases hf : alts.find? (fun a => evalGuard z (fun _ => false) (fun _ => false) a.1) with
  | none => rfl
  | some a => exact defVal_congr (h a (List.mem_of_find?_eq_some hf))

theorem envOf_cons (env : Node → Bool) (p : Node × Bool) (acc : List (Node × Bool))
    (v : Node) : envOf env (p :: acc) v = if p.1 = v then p.2 else envOf env acc v := by
  unfold envOf
  rw [List.find?_cons]
  by_cases h : p.1 = v
  · simp [h]
  · have hb : (p.1 == v) = false := by simp [h]
    simp only [hb, h, ↓reduceIte]

theorem run_spec {n d : ℕ} (z : Fin n → Bits d) (env : Node → Bool) (cs : List Cell)
    (acc : List (Node × Bool)) (D : Node → Prop) (hin : InputsOk D cs)
    (hnd : (cs.map Prod.fst).Nodup) (hD : ∀ v, D v → v ∉ cs.map Prod.fst) :
    (∀ v, v ∉ cs.map Prod.fst → envOf env (cs.foldl
        (fun acc c => (c.1, cellVal z (envOf env acc) c.2) :: acc) acc) v = envOf env acc v) ∧
      ∀ c ∈ cs, envOf env (cs.foldl
        (fun acc c => (c.1, cellVal z (envOf env acc) c.2) :: acc) acc) c.1 =
        cellVal z (envOf env (cs.foldl
          (fun acc c => (c.1, cellVal z (envOf env acc) c.2) :: acc) acc)) c.2 := by
  induction cs generalizing acc D with
  | nil => exact ⟨fun v _ => rfl, fun c hc => absurd hc List.not_mem_nil⟩
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := inputsOk_cons.1 hin
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hc, hnd⟩ := hnd
    have hD' : ∀ v, (D v ∨ v = c.1) → v ∉ cs.map Prod.fst := by
      rintro v (hv | rfl) hm
      · exact hD v hv (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hm)
      · exact hc hm
    obtain ⟨ih1, ih2⟩ := ih ((c.1, cellVal z (envOf env acc) c.2) :: acc) _ h2 hnd hD'
    rw [List.foldl_cons]
    have hE : ∀ v, v ≠ c.1 → v ∉ cs.map Prod.fst →
        envOf env (cs.foldl (fun acc c => (c.1, cellVal z (envOf env acc) c.2) :: acc)
          ((c.1, cellVal z (envOf env acc) c.2) :: acc)) v = envOf env acc v := by
      intro v hv hv'
      rw [ih1 v hv', envOf_cons]
      simp only [Ne.symm hv, ↓reduceIte]
    have hin' : ∀ a ∈ c.2, ∀ v ∈ defNodes a.2,
        envOf env (cs.foldl (fun acc c => (c.1, cellVal z (envOf env acc) c.2) :: acc)
          ((c.1, cellVal z (envOf env acc) c.2) :: acc)) v = envOf env acc v := by
      intro a ha v hv
      have hDv := h1 a ha v hv
      refine hE v (fun h => hD v hDv ?_) (fun hm => hD v hDv ?_)
      · rw [h, List.map_cons]
        exact List.mem_cons_self
      · rw [List.map_cons]
        exact List.mem_cons_of_mem _ hm
    refine ⟨fun v hv => ?_, fun c' hc' => ?_⟩
    · rw [List.map_cons, List.mem_cons, not_or] at hv
      exact hE v hv.1 hv.2
    · rcases List.mem_cons.1 hc' with rfl | hc'
      · rw [ih1 c'.1 hc, envOf_cons]
        simp only [↓reduceIte]
        exact (cellVal_congr z hin').symm
      · exact ih2 c' hc'

def AltsOk (alts : List (Guard × Def)) : Prop :=
  (∃ d, alts = [(always, d)]) ∨
    ∃ i k d₁ d₂, alts = [((Src.coef i k, true), d₁), ((Src.coef i k, false), d₂)]

theorem altsOk_instr1 (o : Node) (df : Def) : AltsOk (instr1 o df).2 := Or.inl ⟨df, rfl⟩

theorem cell_holds {n d : ℕ} {z : Fin n → Bits d} {π : ℕ → Bool} {P : Bits d → Bool}
    {E : Node → Bool} {c : Cell} (hA : AltsOk c.2) (h : E c.1 = cellVal z E c.2) :
    gholds E (evalGuard z π P) (cellBody c) = true := by
  obtain ⟨o, alts⟩ := c
  simp only at hA h
  rcases hA with ⟨df, rfl⟩ | ⟨i, k, d₁, d₂, rfl⟩
  · show gholds E _ (cellBody (instr1 o df)) = true
    rw [gholds_instr1 _ _ (evalGuard_always z π P)]
    have hv : cellVal z E [(always, df)] = defVal E df := by
      simp [cellVal, evalGuard_always]
    rw [h, hv]
    exact beq_self_eq_true _
  · rw [gholds_coef]
    have hv : cellVal z E [((Src.coef i k, true), d₁), ((Src.coef i k, false), d₂)] =
        if coefBit z i k = true then defVal E d₁ else defVal E d₂ := by
      cases hb : coefBit z i k <;> simp [cellVal, evalGuard_coef, hb]
    rw [h, hv]
    exact beq_self_eq_true _

theorem exists_guard_true_of {n d : ℕ} {z : Fin n → Bits d} {π : ℕ → Bool} {P : Bits d → Bool}
    {alts : List (Guard × Def)} (hA : AltsOk alts) : ∃ a ∈ alts, evalGuard z π P a.1 = true := by
  rcases hA with ⟨df, rfl⟩ | ⟨i, k, d₁, d₂, rfl⟩
  · exact ⟨_, List.mem_cons_self, evalGuard_always z π P⟩
  · cases hb : coefBit z i k
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [evalGuard_coef, hb]; rfl⟩
    · exact ⟨_, List.mem_cons_self, by rw [evalGuard_coef, hb]; rfl⟩

theorem nval_xor (E : Node → Bool) (μ : Bool) (l : NLit) :
    nval (fun v => E v ^^ μ) l = (nval E l ^^ μ) := by
  simp only [nval]
  cases E l.1 <;> cases l.2 <;> cases μ <;> rfl

theorem maj3_xor_all (a b c μ : Bool) : maj3 (a ^^ μ) (b ^^ μ) (c ^^ μ) = (maj3 a b c ^^ μ) := by
  cases a <;> cases b <;> cases c <;> cases μ <;> rfl

theorem defVal_xor (E : Node → Bool) (μ : Bool) (d : Def) :
    defVal (fun v => E v ^^ μ) d = (defVal E d ^^ μ) := by
  cases d with
  | maj u v w => simp only [defVal, nval_xor, maj3_xor_all]
  | copy u sp => exact nval_xor E μ u

theorem gholds_xor (E : Node → Bool) (μ : Bool) (ev : Guard → Bool) (c : Cell) :
    gholds (fun v => E v ^^ μ) ev (cellBody c) = gholds E ev (cellBody c) := by
  rw [gholds_cellBody, gholds_cellBody]
  congr 1
  funext a
  simp only [defVal_xor]
  cases E c.1 <;> cases defVal E a.2 <;> cases μ <;> rfl

theorem eq_of_holds {E : Node → Bool} {ev : Guard → Bool} {c : Cell} {a : Guard × Def}
    (h : gholds E ev (cellBody c) = true) (ha : a ∈ c.2) (he : ev a.1 = true) :
    E c.1 = defVal E a.2 := by
  rw [gholds_cellBody, List.all_eq_true] at h
  have h' := h a ha
  rw [he] at h'
  simpa using h'

theorem agree_outs (ev : Guard → Bool) (E₁ E₂ : Node → Bool) (cs : List Cell)
    (D : Node → Prop) (hin : InputsOk D cs) (hD : ∀ v, D v → E₁ v = E₂ v)
    (hall : ∀ c ∈ cs, (∃ a ∈ c.2, ev a.1 = true) ∧ gholds E₁ ev (cellBody c) = true ∧
      gholds E₂ ev (cellBody c) = true) :
    ∀ c ∈ cs, E₁ c.1 = E₂ c.1 := by
  induction cs generalizing D with
  | nil => intro c hc; simp at hc
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := inputsOk_cons.1 hin
    obtain ⟨⟨a, ha, he⟩, k₁, k₂⟩ := hall c List.mem_cons_self
    have hcc : E₁ c.1 = E₂ c.1 := by
      rw [eq_of_holds k₁ ha he, eq_of_holds k₂ ha he]
      exact defVal_congr fun v hv => hD v (h1 a ha v hv)
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact hcc
    · refine ih _ h2 (fun v hv => ?_) (fun c'' hc'' => hall c'' (List.mem_cons_of_mem _ hc''))
        c' hc'
      rcases hv with hv | rfl
      · exact hD v hv
      · exact hcc

theorem any_nval_congr {E E' : Node → Bool} {c : List NLit} (h : ∀ l ∈ c, E l.1 = E' l.1) :
    c.any (nval E) = c.any (nval E') := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    rw [List.any_cons, List.any_cons, ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')]
    simp only [nval, h l List.mem_cons_self]

theorem gholds_congr {E E' : Node → Bool} {ev : Guard → Bool} {body : List (List NLit × Guard)}
    (h : ∀ e ∈ body, ∀ l ∈ e.1, E l.1 = E' l.1) : gholds E ev body = gholds E' ev body := by
  induction body with
  | nil => rfl
  | cons e b ih =>
    have hb := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    have he : e.1.any (nval E) = e.1.any (nval E') := any_nval_congr (h e List.mem_cons_self)
    simp only [gholds, List.all_cons] at hb ⊢
    rw [hb, he]

def baseNode (n : ℕ) (v : Node) : Prop := v = Node.sign ∨ ∃ i < n, v = Node.var i

def labelNode (s n : ℕ) (v : Node) : Prop := v = Node.sign ∨ ∃ k < deg s, v = Node.acc k (n - 1)

theorem acc_mem_chainBlock {s n k i : ℕ} (hk : k < deg s) (hi : i < n) :
    Node.acc k i ∈ (chainBlock s n).map Prod.fst := by
  refine fst_mem_flatMap (List.mem_range.2 hk) ?_
  rcases i with _ | i
  · exact fst_mem_map (c := (Node.acc k 0, _)) List.mem_cons_self
  · exact List.mem_cons_of_mem _ (fst_mem_flatMap (List.mem_range.2 (by omega))
      (fst_mem_map (c := (Node.acc k (i + 1), _))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

theorem ind_mem_indBlock {s n g r : ℕ} (hg : g < 2 ^ (2 * s - 1))
    (hr : r < (indLits s n g).length - 1) : Node.ind g r ∈ (indBlock s n).map Prod.fst :=
  fst_mem_flatMap (List.mem_range.2 hg) (name_mem_chain hr)

theorem fst_mem_groupBlock {s n G r : ℕ} (hG : G < side s + 1)
    (hr : r < (fstLits s n G).length - 1) : Node.fst G r ∈ (groupBlock s n).map Prod.fst :=
  fst_mem_flatMap (List.mem_range.2 hG) (by
    rw [List.map_append]
    exact List.mem_append_left _ (name_mem_chain hr))

theorem snd_mem_groupBlock {s n G r : ℕ} (hG : G < side s + 1)
    (hr : r < (sndLits s n G).length - 1) : Node.snd G r ∈ (groupBlock s n).map Prod.fst :=
  fst_mem_flatMap (List.mem_range.2 hG) (by
    rw [List.map_append]
    exact List.mem_append_right _ (name_mem_chain hr))

theorem hot_mem_hotBlock {s n e l r : ℕ} (he : e < 4) (hl : l < side s)
    (hr : r < (hotLits s n e l).length - 1) : Node.hot e l r ∈ (hotBlock s n).map Prod.fst :=
  fst_mem_flatMap (List.mem_range.2 he) (fst_mem_flatMap (List.mem_range.2 hl)
    (name_mem_chain hr))

theorem sel_mem_selBlock {s n e G l t : ℕ} (he : e < 2) (hG : G < side s + 1)
    (hl : l < side s) (ht : t < 3) : Node.sel e G l t ∈ (selBlock s n).map Prod.fst := by
  refine fst_mem_flatMap (List.mem_range.2 he) (fst_mem_flatMap (List.mem_range.2 hG)
    (fst_mem_flatMap (List.mem_range.2 hl) ?_))
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> simp

theorem label_lt {s k : ℕ} (hk : k < 2 * s - 1) : k < deg s := by
  unfold deg
  omega

theorem hot_label_lt {s e r : ℕ} (he : e < 4) (hr : r < s) : 2 * s - 1 + e * s + r < deg s := by
  have : e * s ≤ 3 * s := Nat.mul_le_mul_right _ (by omega)
  unfold deg
  omega

theorem inputsOk_clauseCells {n : ℕ} {G : CNF} (hG : Exact3 n G) :
    InputsOk (baseNode n) (clauseCells G.length (clauseOf G)) := by
  refine inputsOk_indep fun c hc => ?_
  simp only [clauseCells, List.mem_map, List.mem_range] at hc
  obtain ⟨c, hc, rfl⟩ := hc
  exact instr1_inputs (orD_inputs (Or.inr ⟨_, clauseOf_var_lt hG hc (by omega), rfl⟩)
    (Or.inr ⟨_, clauseOf_var_lt hG hc (by omega), rfl⟩) (Or.inl rfl))

theorem inputsOk_accCells {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : InputsOk (baseNode n) (accCells n k) := by
  unfold accCells
  refine inputsOk_cons.2 ⟨fun a ha v hv => ?_, inputsOk_range_flatMap _ _ _ fun r hr => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
      simp only [defNodes, zeroL_fst, List.mem_cons, List.not_mem_nil, or_false] at hv <;>
      rcases hv with rfl | rfl
    all_goals first | exact Or.inl rfl | exact Or.inr ⟨0, by omega, rfl⟩
  · have hvar : baseNode n (Node.var (r + 1)) := Or.inr ⟨r + 1, by omega, rfl⟩
    have hm : baseNode n Node.sign := Or.inl rfl
    refine inputsOk_three (instr1_inputs (orD_inputs ?_ (Or.inl (Or.inl hvar))
      (Or.inl (Or.inl hm)))) (instr1_inputs (andD_inputs (Or.inl ?_) (Or.inl (Or.inl (Or.inl hvar)))
      (Or.inl (Or.inl (Or.inl hm))))) fun a ha v hv => ?_
    · rcases r with _ | r
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨r, by omega, by simp⟩
    · rcases r with _ | r
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨r, by omega, by simp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;>
        simp only [defNodes, zeroL_fst, List.mem_cons, List.not_mem_nil, or_false] at hv
      · rcases hv with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (Or.inl (Or.inl hm))
      · rcases hv with rfl | rfl
        · rcases r with _ | r
          · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inl (Or.inr ⟨r, by omega, by simp⟩)
        · exact Or.inl (Or.inl (Or.inl hm))

theorem inputsOk_chainBlock {s n : ℕ} (hn : 1 ≤ n) : InputsOk (baseNode n) (chainBlock s n) :=
  inputsOk_flatMap fun k _ => inputsOk_accCells hn k

theorem labelNode_indLits {s n g : ℕ} : ∀ a ∈ indLits s n g, labelNode s n a.1 := by
  intro a ha
  simp only [indLits, List.mem_map, List.mem_range] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  exact Or.inr ⟨k, label_lt hk, rfl⟩

theorem labelNode_hotLits {s n e l : ℕ} (he : e < 4) :
    ∀ a ∈ hotLits s n e l, labelNode s n a.1 := by
  intro a ha
  simp only [hotLits, List.mem_map, List.mem_range] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  exact Or.inr ⟨_, hot_label_lt he hr, rfl⟩

theorem inputsOk_indBlock (s n : ℕ) : InputsOk (labelNode s n) (indBlock s n) :=
  inputsOk_flatMap fun _ _ => inputsOk_chain _ _ _ defNodes_andD (Or.inl rfl) labelNode_indLits

def groupNode (s n : ℕ) (v : Node) : Prop := labelNode s n v ∨ v ∈ (indBlock s n).map Prod.fst

theorem groupNode_indOut {s n g : ℕ} (hg : g < 2 ^ (2 * s - 1)) :
    groupNode s n (indOut s n g).1 :=
  chainOut_fst_of (Or.inl (Or.inl rfl)) (fun a ha => Or.inl (labelNode_indLits a ha))
    (fun _ hr => Or.inr (ind_mem_indBlock hg hr))

theorem groupNode_fstLits {s n G : ℕ} : ∀ a ∈ fstLits s n G, groupNode s n a.1 := by
  intro a ha
  simp only [fstLits, List.mem_map, List.mem_filter, List.mem_range] at ha
  obtain ⟨g, ⟨hg, -⟩, rfl⟩ := ha
  exact groupNode_indOut hg

theorem groupNode_sndLits {s n G : ℕ} : ∀ a ∈ sndLits s n G, groupNode s n a.1 := by
  intro a ha
  simp only [sndLits, List.mem_map, List.mem_filter, List.mem_range] at ha
  obtain ⟨g, ⟨hg, -⟩, rfl⟩ := ha
  exact groupNode_indOut hg

theorem inputsOk_groupBlock (s n : ℕ) : InputsOk (groupNode s n) (groupBlock s n) :=
  inputsOk_flatMap fun _ _ => inputsOk_append
    (inputsOk_chain _ _ _ defNodes_orD (Or.inl (Or.inl rfl)) groupNode_fstLits)
    (inputsOk_mono (fun _ hv => Or.inl hv)
      (inputsOk_chain _ _ _ defNodes_orD (Or.inl (Or.inl rfl)) groupNode_sndLits))

theorem inputsOk_hotBlock (s n : ℕ) : InputsOk (labelNode s n) (hotBlock s n) :=
  inputsOk_flatMap fun _ he => inputsOk_flatMap fun _ _ => inputsOk_chain _ _ _ defNodes_andD
    (Or.inl rfl) (labelNode_hotLits (List.mem_range.1 he))

def selNode (s n : ℕ) (v : Node) : Prop :=
  groupNode s n v ∨ v ∈ (groupBlock s n).map Prod.fst ∨ v ∈ (hotBlock s n).map Prod.fst

theorem selNode_fstOut {s n G : ℕ} (hG : G < side s + 1) : selNode s n (fstOut s n G).1 :=
  chainOut_fst_of (Or.inl (Or.inl (Or.inl rfl))) (fun a ha => Or.inl (groupNode_fstLits a ha))
    (fun _ hr => Or.inr (Or.inl (fst_mem_groupBlock hG hr)))

theorem selNode_sndOut {s n G : ℕ} (hG : G < side s + 1) : selNode s n (sndOut s n G).1 :=
  chainOut_fst_of (Or.inl (Or.inl (Or.inl rfl))) (fun a ha => Or.inl (groupNode_sndLits a ha))
    (fun _ hr => Or.inr (Or.inl (snd_mem_groupBlock hG hr)))

theorem selNode_hotOut {s n e l : ℕ} (he : e < 4) (hl : l < side s) :
    selNode s n (hotOut s n e l).1 :=
  chainOut_fst_of (Or.inl (Or.inl (Or.inl rfl)))
    (fun a ha => Or.inl (Or.inl (labelNode_hotLits he a ha)))
    (fun _ hr => Or.inr (Or.inr (hot_mem_hotBlock he hl hr)))

theorem inputsOk_selBlock (s n : ℕ) : InputsOk (selNode s n) (selBlock s n) := by
  refine inputsOk_flatMap fun e he => inputsOk_flatMap fun G hG => inputsOk_flatMap fun l hl =>
    ?_
  rw [List.mem_range] at he hG hl
  have hm : selNode s n Node.sign := Or.inl (Or.inl (Or.inl rfl))
  exact inputsOk_three
    (instr1_inputs (andD_inputs (selNode_fstOut hG) (selNode_hotOut (by omega) hl) hm))
    (instr1_inputs (andD_inputs (Or.inl (selNode_sndOut hG)) (Or.inl (selNode_hotOut (by omega) hl))
      (Or.inl hm)))
    (instr1_inputs (orD_inputs (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl hm)))

def vtxNode (s n : ℕ) (v : Node) : Prop := v = Node.sign ∨ v ∈ (selBlock s n).map Prod.fst

theorem inputsOk_vtxBlock (s n : ℕ) : InputsOk (vtxNode s n) (vtxBlock s) := by
  refine inputsOk_indep fun c hc => ?_
  simp only [vtxBlock, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨G, hG, l, hl, m, hm, rfl⟩ := hc
  exact instr1_inputs (andD_inputs (Or.inr (sel_mem_selBlock (by omega) hG hl (by omega)))
    (Or.inr (sel_mem_selBlock (by omega) hG hm (by omega))) (Or.inl rfl))

theorem inputsOk_padCells {s n m : ℕ} (hn : 1 ≤ n) : InputsOk (baseNode n) (padCells s n m) := by
  unfold padCells
  split_ifs
  · refine inputsOk_indep fun c hc => ?_
    rw [List.mem_singleton] at hc
    subst hc
    refine instr1_inputs fun v hv => ?_
    simp only [defNodes, zeroL_fst, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨0, by omega, rfl⟩
  · trivial

theorem inputsOk_allCells {s n : ℕ} {G : CNF} (hn : 1 ≤ n) (hG : Exact3 n G) :
    InputsOk (baseNode n) (allCells s n G.length (clauseOf G)) := by
  have hb : ∀ v, labelNode s n v → baseNode n v ∨
      v ∈ (clauseCells G.length (clauseOf G) ++ chainBlock s n).map Prod.fst := by
    rintro v (rfl | ⟨k, hk, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · rw [List.map_append]
      exact Or.inr (List.mem_append_right _ (acc_mem_chainBlock hk (by omega)))
  unfold allCells coreCells
  refine inputsOk_append (inputsOk_append (inputsOk_append (inputsOk_append (inputsOk_append
    (inputsOk_append (inputsOk_append (inputsOk_clauseCells hG)
      (inputsOk_mono (fun v hv => Or.inl hv) (inputsOk_chainBlock hn)))
      (inputsOk_mono hb (inputsOk_indBlock s n)))
      (inputsOk_mono ?_ (inputsOk_groupBlock s n)))
      (inputsOk_mono ?_ (inputsOk_hotBlock s n)))
      (inputsOk_mono ?_ (inputsOk_selBlock s n)))
      (inputsOk_mono ?_ (inputsOk_vtxBlock s n)))
      (inputsOk_mono (fun v hv => Or.inl hv) (inputsOk_padCells hn))
  · rintro v (hv | hv)
    · rcases hb v hv with h | h
      · exact Or.inl h
      · rw [List.map_append]
        exact Or.inr (List.mem_append_left _ h)
    · rw [List.map_append]
      exact Or.inr (List.mem_append_right _ hv)
  · intro v hv
    rcases hb v hv with h | h
    · exact Or.inl h
    · simp only [List.map_append, List.mem_append] at h ⊢
      exact Or.inr (Or.inl (Or.inl h))
  · rintro v ((hv | hv) | hv | hv)
    · rcases hb v hv with h | h
      · exact Or.inl h
      · simp only [List.map_append, List.mem_append] at h ⊢
        exact Or.inr (Or.inl (Or.inl (Or.inl h)))
    · simp only [List.map_append, List.mem_append]
      exact Or.inr (Or.inl (Or.inl (Or.inr hv)))
    · simp only [List.map_append, List.mem_append]
      exact Or.inr (Or.inl (Or.inr hv))
    · simp only [List.map_append, List.mem_append]
      exact Or.inr (Or.inr hv)
  · rintro v (rfl | hv)
    · exact Or.inl (Or.inl rfl)
    · simp only [List.map_append, List.mem_append]
      exact Or.inr (Or.inr hv)

theorem allAlts_chain {name : ℕ → Node} {op : NLit → NLit → Def} {l : List NLit} :
    ∀ c ∈ chainCells name op l, AltsOk c.2 := by
  intro c hc
  simp only [chainCells, List.mem_map] at hc
  obtain ⟨r, -, rfl⟩ := hc
  exact altsOk_instr1 _ _

theorem allAlts_allCells (s n m : ℕ) (cl : ℕ → Clause) : ∀ c ∈ allCells s n m cl, AltsOk c.2 := by
  intro c hc
  simp only [allCells, coreCells, List.mem_append] at hc
  rcases hc with ((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc
  · simp only [clauseCells, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    exact altsOk_instr1 _ _
  · simp only [chainBlock, accCells, List.mem_flatMap, List.mem_cons, List.mem_range,
      List.not_mem_nil, or_false] at hc
    obtain ⟨k, -, rfl | ⟨i, -, rfl | rfl | rfl⟩⟩ := hc
    · exact Or.inr ⟨0, k, _, _, rfl⟩
    · exact altsOk_instr1 _ _
    · exact altsOk_instr1 _ _
    · exact Or.inr ⟨i + 1, k, _, _, rfl⟩
  · obtain ⟨_, -, hc⟩ := List.mem_flatMap.1 hc
    exact allAlts_chain c hc
  · obtain ⟨_, -, hc⟩ := List.mem_flatMap.1 hc
    rcases List.mem_append.1 hc with hc | hc <;> exact allAlts_chain c hc
  · obtain ⟨_, -, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨_, -, hc⟩ := List.mem_flatMap.1 hc
    exact allAlts_chain c hc
  · obtain ⟨_, -, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨_, -, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨_, -, hc⟩ := List.mem_flatMap.1 hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact altsOk_instr1 _ _
  · obtain ⟨_, -, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨_, -, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc
    exact altsOk_instr1 _ _
  · unfold padCells at hc
    split_ifs at hc
    · rw [List.mem_singleton] at hc
      subst hc
      exact altsOk_instr1 _ _
    · simp at hc

theorem base_not_out {s n m : ℕ} {cl : ℕ → Clause} {v : Node} (hv : baseNode n v) :
    v ∉ (allCells s n m cl).map Prod.fst := by
  intro h
  have := kind_outs_ge h
  rcases hv with rfl | ⟨i, -, rfl⟩ <;> simp [kind] at this

theorem qfEnv_spec {s n : ℕ} {G : CNF} (hn : 1 ≤ n) (hG : Exact3 n G)
    (z : Fin n → Bits (deg s)) (x : Fin n → Bool) :
    (∀ v, v ∉ (allCells s n G.length (clauseOf G)).map Prod.fst →
        qfEnv s n G z x v = startEnv x v) ∧
      ∀ c ∈ allCells s n G.length (clauseOf G),
        qfEnv s n G z x c.1 = cellVal z (qfEnv s n G z x) c.2 := by
  have h := run_spec z (startEnv x) _ [] (baseNode n) (inputsOk_allCells hn hG)
    (nodup_kind_allCells s n G.length (clauseOf G)).1 (fun _ hv => base_not_out hv)
  exact ⟨fun v hv => h.1 v hv, h.2⟩

theorem qfEnv_sign {s n : ℕ} {G : CNF} (hn : 1 ≤ n) (hG : Exact3 n G)
    (z : Fin n → Bits (deg s)) (x : Fin n → Bool) : qfEnv s n G z x Node.sign = false :=
  (qfEnv_spec hn hG z x).1 _ (base_not_out (Or.inl rfl))

theorem qfEnv_var {s n : ℕ} {G : CNF} (hn : 1 ≤ n) (hG : Exact3 n G)
    (z : Fin n → Bits (deg s)) (x : Fin n → Bool) {i : ℕ} (hi : i < n) :
    qfEnv s n G z x (Node.var i) = ext x i :=
  (qfEnv_spec hn hG z x).1 _ (base_not_out (Or.inr ⟨i, hi, rfl⟩))

theorem cellsHold_sign {s n : ℕ} {G : CNF} (hn : 1 ≤ n) (hG : Exact3 n G)
    (z : Fin n → Bits (deg s)) (x : Fin n → Bool) (π : ℕ → Bool) (P : Bits (deg s) → Bool)
    (μ : Bool) :
    CellsHold (fun v => qfEnv s n G z x v ^^ μ) (evalGuard z π P)
      (allCells s n G.length (clauseOf G)) := fun c hc => by
  rw [gholds_xor]
  exact cell_holds (allAlts_allCells _ _ _ _ c hc) ((qfEnv_spec hn hG z x).2 c hc)

theorem varsSigned_sign {s n : ℕ} {G : CNF} (hn : 1 ≤ n) (hG : Exact3 n G)
    (z : Fin n → Bits (deg s)) (x : Fin n → Bool) (μ : Bool) :
    VarsSigned (fun v => qfEnv s n G z x v ^^ μ) x := by
  intro i hi
  simp only [qfEnv_var hn hG z x hi, qfEnv_sign hn hG z x, Bool.false_xor]

theorem clause_sub {s n m : ℕ} {cl : ℕ → Clause} :
    ∀ c ∈ clauseCells m cl, c ∈ allCells s n m cl := by
  intro c hc
  simp [allCells, coreCells, hc]

theorem chain_sub {s n m : ℕ} {cl : ℕ → Clause} :
    ∀ c ∈ chainBlock s n, c ∈ allCells s n m cl := by
  intro c hc
  simp [allCells, coreCells, hc]

theorem holds_block {E : Node → Bool} {ev : Guard → Bool} {cs cs' : List Cell}
    (h : CellsHold E ev cs) (hsub : ∀ c ∈ cs', c ∈ cs) :
    cs'.all (fun c => gholds E ev (cellBody c)) = true :=
  List.all_eq_true.2 fun c hc => h c (hsub c hc)

theorem symBody_sign {s n : ℕ} {G : CNF} {pins : List ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    (hG : Exact3 n G) (hp : ∀ p ∈ pins, p < n) (z : Fin n → Bits (deg s)) (π : ℕ → Bool)
    (P : Bits (deg s) → Bool) {x : Fin n → Bool} (hsol : Solution n G x)
    (hpin : Pinned n pins π x) :
    gholds (fun v => qfEnv s n G z x v ^^ P (tag z x)) (evalGuard z π P)
      (symBody s n G pins) = true := by
  have hC := cellsHold_sign hn hG z x π P (P (tag z x))
  have hV := varsSigned_sign hn hG z x (P (tag z x))
  have hchk := (clauseCells_iff _ (evalGuard_always z π P) hV G hG).1 (holds_block hC clause_sub)
  have hsrc := (source_spec z π P hV hG hp).2 ⟨⟨hsol, hpin⟩, hchk⟩
  have htab := tableBody_qf (t := tag z x) z π P hs hC
    (fun k => linear_out s π P hV (by omega) (holds_block hC chain_sub) k.isLt)
  simp only [qfEnv_sign hn hG z x, Bool.false_xor, beq_self_eq_true] at htab
  simp only [Bool.and_eq_true] at hsrc
  rw [gholds_symBody]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨List.all_eq_true.2 hC, hsrc.1.2⟩, hsrc.2⟩, htab⟩

theorem cellsIn_allCells {s n : ℕ} {G : CNF} (hn : 1 ≤ n) (hG : Exact3 n G) :
    CellsIn (nodeList s n G) (allCells s n G.length (clauseOf G)) := by
  refine inputs_in (inputsOk_allCells hn hG) ?_ fun c hc => ?_
  · rintro v (rfl | ⟨i, hi, rfl⟩)
    · exact mem_nodeList_sign
    · exact mem_nodeList_var hi
  · unfold nodeList
    exact List.mem_append_right _ (fst_mem_map hc)

theorem bodyIn_symBody_of {s n : ℕ} {G : CNF} {pins : List ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    (hG : Exact3 n G) (hp : ∀ p ∈ pins, p < n) :
    BodyIn (nodeList s n G) (symBody s n G pins) :=
  bodyIn_append (bodyIn_append (bodyIn_append (bodyIn_cells (cellsIn_allCells hn hG))
    (bodyIn_checkBody hG)) (bodyIn_pinBody hs hn hp)) bodyIn_tableBody

theorem word_at {s n : ℕ} {G : CNF} (pins : List ℕ) (z : Fin n → Bits (deg s))
    (x : Fin n → Bool) (μ : Bool) {v : Node} (hv : v ∈ nodeList s n G) :
    ext (fun k : Fin (qfVars s n G.length) => qfWord s n G pins z x k ^^ μ)
      (nodeIdx (nodeList s n G) v) = (qfEnv s n G z x v ^^ μ) := by
  have hl := List.idxOf_lt_length_of_mem hv
  have hi : nodeIdx (nodeList s n G) v < qfVars s n G.length := by
    rw [← length_nodeList]
    exact hl
  simp only [ext, hi, ↓reduceDIte, qfWord]
  unfold nodeIdx
  rw [List.getD_eq_getElem _ _ hl, List.getElem_idxOf hl]

theorem liftSpec {s n : ℕ} {G : CNF} {pins : List ℕ} (hs : 1 ≤ s) (hG : Exact3 n G)
    (hn : 3 ≤ n) (hp : ∀ p ∈ pins, p < n) : LiftSpec s n G pins := by
  intro z π P w
  have hn1 : 1 ≤ n := by omega
  constructor
  · intro hw
    rw [solution_qf_iff, gholds_symBody] at hw
    simp only [Bool.and_eq_true] at hw
    obtain ⟨⟨⟨hcells, hchk⟩, hpin⟩, htab⟩ := hw
    have hCE : CellsHold (fun v => ext w (nodeIdx (nodeList s n G) v)) (evalGuard z π P)
        (allCells s n G.length (clauseOf G)) := fun c hc => List.all_eq_true.1 hcells c hc
    let x : Fin n → Bool := fun i =>
      ext w (nodeIdx (nodeList s n G) (Node.var i)) ^^ ext w (nodeIdx (nodeList s n G) Node.sign)
    have hVE : VarsSigned (fun v => ext w (nodeIdx (nodeList s n G) v)) x := by
      intro i hi
      rw [(by simp [ext, hi] : ext x i = x ⟨i, hi⟩)]
      show ext w (nodeIdx (nodeList s n G) (Node.var i)) =
        ((ext w (nodeIdx (nodeList s n G) (Node.var i)) ^^
          ext w (nodeIdx (nodeList s n G) Node.sign)) ^^ ext w (nodeIdx (nodeList s n G) Node.sign))
      cases ext w (nodeIdx (nodeList s n G) (Node.var i)) <;>
        cases ext w (nodeIdx (nodeList s n G) Node.sign) <;> rfl
    have hsrc := (source_spec z π P hVE hG hp).1 (by
      rw [holds_block hCE clause_sub, hchk, hpin]
      rfl)
    have htab' := tableBody_qf (t := tag z x) z π P hs hCE
      (fun k => linear_out s π P hVE (by omega) (holds_block hCE chain_sub) k.isLt)
    rw [htab] at htab'
    have hEμ : ext w (nodeIdx (nodeList s n G) Node.sign) = P (tag z x) :=
      beq_iff_eq.1 htab'.symm
    refine ⟨x, hsrc.1.1, hsrc.1.2, ?_⟩
    have hM := cellsHold_sign hn1 hG z x π P (P (tag z x))
    have hVM := varsSigned_sign hn1 hG z x (P (tag z x))
    have hbase : ∀ v, baseNode n v → ext w (nodeIdx (nodeList s n G) v) =
        (qfEnv s n G z x v ^^ P (tag z x)) := by
      rintro v (rfl | ⟨i, hi, rfl⟩)
      · rw [qfEnv_sign hn1 hG z x, Bool.false_xor]
        exact hEμ
      · have h1 := hVE i hi
        have h2 := hVM i hi
        simp only at h1 h2
        rw [h1, h2, hEμ, qfEnv_sign hn1 hG z x, Bool.false_xor]
    have hagree := agree_outs (evalGuard z π P) _ _ _ _ (inputsOk_allCells hn1 hG) hbase
      fun c hc => ⟨exists_guard_true_of (allAlts_allCells _ _ _ _ c hc), hCE c hc, hM c hc⟩
    have hall : ∀ v ∈ nodeList s n G, ext w (nodeIdx (nodeList s n G) v) =
        (qfEnv s n G z x v ^^ P (tag z x)) := by
      intro v hv
      simp only [nodeList, List.mem_append, List.mem_map, List.mem_range,
        List.mem_singleton] at hv
      rcases hv with (⟨i, hi, rfl⟩ | rfl) | ⟨c, hc, rfl⟩
      · exact hbase _ (Or.inr ⟨i, hi, rfl⟩)
      · exact hbase _ (Or.inl rfl)
      · exact hagree c hc
    funext k
    have hk : k.val < (nodeList s n G).length := by
      rw [length_nodeList]
      exact k.isLt
    have h1 := hall _ (List.getElem_mem hk)
    have h2 : ext w (nodeIdx (nodeList s n G) (nodeList s n G)[k.val]) = w k := by
      rw [nodeIdx, (nodup_nodeList s n G).idxOf_getElem k.val hk]
      simp [ext, k.isLt]
    rw [← h2, h1]
    simp only [qfWord, List.getD_eq_getElem _ _ hk]
  · rintro ⟨x, hsol, hpin, rfl⟩
    rw [solution_qf_iff]
    have hbody := bodyIn_symBody_of hs hn1 hG hp (pins := pins)
    rw [gholds_congr (E' := fun v => qfEnv s n G z x v ^^ P (tag z x))
      fun e he l hl => word_at pins z x _ (hbody e he l hl)]
    exact symBody_sign hs hn1 hG hp z π P hsol hpin

theorem qf_exact3 {s n : ℕ} {G : CNF} {pins : List ℕ} (hs : 2 ≤ s) (hG : Exact3 n G)
    (hn : 3 ≤ n) (hp : ∀ p ∈ pins, p < n) (z : Fin n → Bits (deg s)) (π : ℕ → Bool)
    (P : Bits (deg s) → Bool) : Exact3 (qfVars s n G.length) (qf s n G pins z π P) :=
  exact3_qf_of hs (by omega) hG hp z π P

end B0016
