module

public import B0016.QueryFormula.Holds

@[expose] public section

namespace B0016

open B0016.Statements

@[simp] theorem zeroL_fst : zeroL.1 = Node.sign := rfl

@[simp] theorem oneL_fst : oneL.1 = Node.sign := rfl

@[simp] theorem instr1_fst (o : Node) (df : Def) : (instr1 o df).1 = o := rfl

@[simp] theorem instr1_snd (o : Node) (df : Def) : (instr1 o df).2 = [(always, df)] := rfl

theorem exact3_nil (N : ℕ) : Exact3 N [] := fun c hc => by simp at hc

theorem exact3_append {N : ℕ} {G G' : CNF} (h : Exact3 N G) (h' : Exact3 N G') :
    Exact3 N (G ++ G') := fun c hc => (List.mem_append.1 hc).elim (h c) (h' c)

theorem exact3_flatMap {α : Type} {N : ℕ} {l : List α} {f : α → CNF}
    (h : ∀ a ∈ l, Exact3 N (f a)) : Exact3 N (l.flatMap f) := fun c hc => by
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
  exact h a ha c hc

theorem exact3_mono {N N' : ℕ} {G : CNF} (hN : N ≤ N') (h : Exact3 N G) : Exact3 N' G :=
  fun c hc => ⟨(h c hc).1, (h c hc).2.1, fun l hl => lt_of_lt_of_le ((h c hc).2.2 l hl) hN⟩

theorem exact3_eqCl {N u v w : ℕ} (h : u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ u < N ∧ v < N ∧ w < N) :
    Exact3 N (eqCl u v w) := by
  simp [Exact3, eqCl, or_imp, forall_and]
  omega

theorem exact3_andCl {N p a b y : ℕ}
    (h : p ≠ a ∧ p ≠ b ∧ p ≠ y ∧ a ≠ b ∧ a ≠ y ∧ b ≠ y ∧ p < N ∧ a < N ∧ b < N ∧ y < N) :
    Exact3 N (andCl p a b y) := by
  simp [Exact3, andCl, or_imp, forall_and]
  omega

theorem exact3_xorCl {N t a b : ℕ} (h : t ≠ a ∧ t ≠ b ∧ a ≠ b ∧ t < N ∧ a < N ∧ b < N) :
    Exact3 N (xorCl t a b) := by
  simp [Exact3, xorCl, or_imp, forall_and]
  omega

def Dist3 (c : List NLit) : Prop := c.length = 3 ∧ (c.map Prod.fst).Nodup

def BodyDist3 (b : List (List NLit × Guard)) : Prop := ∀ e ∈ b, Dist3 e.1

def CellsOk (cs : List Cell) : Prop :=
  ∀ c ∈ cs, ∀ a ∈ c.2, ∀ cl ∈ defClauses c.1 a.2, Dist3 cl

theorem dist3_iff (a b c : NLit) : Dist3 [a, b, c] ↔ a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 := by
  simp [Dist3]
  tauto

theorem dist3_maj {o : Node} {u v w : NLit} (huv : u.1 ≠ v.1) (huw : u.1 ≠ w.1)
    (hvw : v.1 ≠ w.1) (hu : u.1 ≠ o) (hv : v.1 ≠ o) (hw : w.1 ≠ o) :
    ∀ cl ∈ defClauses o (Def.maj u v w), Dist3 cl := by
  intro cl hcl
  simp only [defClauses, majPair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_assoc] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (dist3_iff _ _ _).2 ⟨huv, hu, hv⟩
  · exact (dist3_iff _ _ _).2 ⟨huv, hu, hv⟩
  · exact (dist3_iff _ _ _).2 ⟨huw, hu, hw⟩
  · exact (dist3_iff _ _ _).2 ⟨huw, hu, hw⟩
  · exact (dist3_iff _ _ _).2 ⟨hvw, hv, hw⟩
  · exact (dist3_iff _ _ _).2 ⟨hvw, hv, hw⟩

theorem dist3_copy {o sp : Node} {u : NLit} (hou : o ≠ u.1) (hos : o ≠ sp) (hus : u.1 ≠ sp) :
    ∀ cl ∈ defClauses o (Def.copy u sp), Dist3 cl := by
  intro cl hcl
  simp only [defClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl <;> exact (dist3_iff _ _ _).2 ⟨hou, hos, hus⟩

theorem dist3_andD {o : Node} {u v : NLit} (huv : u.1 ≠ v.1) (hu : u.1 ≠ o) (hv : v.1 ≠ o)
    (hum : u.1 ≠ Node.sign) (hvm : v.1 ≠ Node.sign) (hom : o ≠ Node.sign) :
    ∀ cl ∈ defClauses o (andD u v), Dist3 cl :=
  dist3_maj huv hum hvm hu hv (Ne.symm hom)

theorem dist3_orD {o : Node} {u v : NLit} (huv : u.1 ≠ v.1) (hu : u.1 ≠ o) (hv : v.1 ≠ o)
    (hum : u.1 ≠ Node.sign) (hvm : v.1 ≠ Node.sign) (hom : o ≠ Node.sign) :
    ∀ cl ∈ defClauses o (orD u v), Dist3 cl :=
  dist3_maj huv hum hvm hu hv (Ne.symm hom)

theorem bodyDist3_append {b b' : List (List NLit × Guard)} (h : BodyDist3 b)
    (h' : BodyDist3 b') : BodyDist3 (b ++ b') := fun e he =>
  (List.mem_append.1 he).elim (h e) (h' e)

theorem bodyDist3_flatMap {α : Type} {l : List α} {f : α → List (List NLit × Guard)}
    (h : ∀ a ∈ l, BodyDist3 (f a)) : BodyDist3 (l.flatMap f) := fun e he => by
  obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
  exact h a ha e he

theorem bodyDist3_cellBody {c : Cell} (h : ∀ a ∈ c.2, ∀ cl ∈ defClauses c.1 a.2, Dist3 cl) :
    BodyDist3 (cellBody c) := by
  intro e he
  simp only [cellBody, List.mem_flatMap, List.mem_map] at he
  obtain ⟨a, ha, cl, hcl, rfl⟩ := he
  exact h a ha cl hcl

theorem bodyDist3_cells {cs : List Cell} (h : CellsOk cs) : BodyDist3 (cs.flatMap cellBody) :=
  bodyDist3_flatMap fun c hc => bodyDist3_cellBody (h c hc)

theorem cellsOk_nil : CellsOk [] := fun c hc => by simp at hc

theorem cellsOk_append {cs cs' : List Cell} (h : CellsOk cs) (h' : CellsOk cs') :
    CellsOk (cs ++ cs') := fun c hc => (List.mem_append.1 hc).elim (h c) (h' c)

theorem cellsOk_cons {c : Cell} {cs : List Cell} (h : CellsOk [c]) (h' : CellsOk cs) :
    CellsOk (c :: cs) := cellsOk_append (cs := [c]) h h'

theorem cellsOk_flatMap {α : Type} {l : List α} {f : α → List Cell}
    (h : ∀ a ∈ l, CellsOk (f a)) : CellsOk (l.flatMap f) := fun c hc => by
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
  exact h a ha c hc

theorem cellsOk_instr1 {o : Node} {df : Def} (h : ∀ cl ∈ defClauses o df, Dist3 cl) :
    CellsOk [instr1 o df] := by
  intro c hc a ha
  simp only [List.mem_singleton] at hc
  subst hc
  simp only [instr1, List.mem_singleton] at ha
  subst ha
  exact h

theorem cellsOk_chain (name : ℕ → Node) (op : NLit → NLit → Def) (l : List NLit)
    (hop : ∀ (o : Node) (u v : NLit), u.1 ≠ v.1 → u.1 ≠ o → v.1 ≠ o → u.1 ≠ Node.sign →
      v.1 ≠ Node.sign → o ≠ Node.sign → ∀ cl ∈ defClauses o (op u v), Dist3 cl)
    (hinj : ∀ r r', name r = name r' → r = r') (hl : (l.map Prod.fst).Nodup)
    (hm : ∀ a ∈ l, a.1 ≠ Node.sign) (hn : ∀ a ∈ l, ∀ r, a.1 ≠ name r)
    (hnm : ∀ r, name r ≠ Node.sign) : CellsOk (chainCells name op l) := by
  intro c hc
  simp only [chainCells, List.mem_map, List.mem_range] at hc
  obtain ⟨r, hr, rfl⟩ := hc
  have hv : l.getD (r + 1) zeroL ∈ l := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have key : (if r = 0 then l.getD 0 zeroL else (name (r - 1), true)).1 ≠
        (l.getD (r + 1) zeroL).1 ∧
      (if r = 0 then l.getD 0 zeroL else (name (r - 1), true)).1 ≠ name r ∧
      (if r = 0 then l.getD 0 zeroL else (name (r - 1), true)).1 ≠ Node.sign := by
    split_ifs with h0
    · subst h0
      obtain ⟨x, y, t, rfl⟩ : ∃ x y t, l = x :: y :: t := by
        match l, hr with
        | x :: y :: t, _ => exact ⟨x, y, t, rfl⟩
        | [], h => simp at h
        | [_], h => simp at h
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hl
      refine ⟨fun h => hl.1 (Or.inl h), hn x (by simp) 0, hm x (by simp)⟩
    · exact ⟨(hn _ hv (r - 1)).symm, fun h => by have := hinj _ _ h; omega, hnm _⟩
  intro a ha
  simp only [instr1, List.mem_singleton] at ha
  subst ha
  exact hop _ _ _ key.1 key.2.1 (hn _ hv r) key.2.2 (hm _ hv) (hnm r)

theorem cellsOk_chainBlock (s n : ℕ) : CellsOk (chainBlock s n) := by
  intro c hc a ha
  simp only [chainBlock, accCells, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨k, -, hc⟩ := hc
  rcases hc with rfl | ⟨i, -, rfl | rfl | rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact dist3_copy (by simp) (by simp) (by simp)
    · exact dist3_copy (by simp) (by simp) (by simp)
  · simp only [instr1, List.mem_singleton] at ha
    subst ha
    exact dist3_orD (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · simp only [instr1, List.mem_singleton] at ha
    subst ha
    exact dist3_andD (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact dist3_maj (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    · exact dist3_copy (by simp) (by simp) (by simp)

theorem length_indLits (s n g : ℕ) : (indLits s n g).length = 2 * s - 1 := by
  simp [indLits]

theorem cellsOk_indBlock (s n : ℕ) : CellsOk (indBlock s n) := by
  refine cellsOk_flatMap fun g _ => cellsOk_chain _ _ _ (fun _ _ _ => dist3_andD)
    (fun r r' h => (Node.ind.inj h).2) ?_ ?_ ?_ (fun r => by simp)
  · simp only [indLits, List.map_map]
    exact List.Nodup.map (fun a b h => by simpa [labelL] using h) List.nodup_range
  · intro a ha
    simp only [indLits, List.mem_map] at ha
    obtain ⟨k, -, rfl⟩ := ha
    simp [labelL]
  · intro a ha r
    simp only [indLits, List.mem_map] at ha
    obtain ⟨k, -, rfl⟩ := ha
    simp [labelL]

theorem cellsOk_hotBlock (s n : ℕ) : CellsOk (hotBlock s n) := by
  refine cellsOk_flatMap fun e _ => cellsOk_flatMap fun l _ => cellsOk_chain _ _ _
    (fun _ _ _ => dist3_andD) (fun r r' h => (Node.hot.inj h).2.2) ?_ ?_ ?_ (fun r => by simp)
  · simp only [hotLits, List.map_map]
    exact List.Nodup.map (fun a b h => by simpa [labelL] using h) List.nodup_range
  · intro a ha
    simp only [hotLits, List.mem_map] at ha
    obtain ⟨k, -, rfl⟩ := ha
    simp [labelL]
  · intro a ha r
    simp only [hotLits, List.mem_map] at ha
    obtain ⟨k, -, rfl⟩ := ha
    simp [labelL]

theorem chainOut_long {name : ℕ → Node} {unit : NLit} {l : List NLit} (h : 2 ≤ l.length) :
    chainOut name unit l = (name (l.length - 2), true) := by
  match l, h with
  | _ :: _ :: _, _ => rfl
  | [], h => simp at h
  | [_], h => simp at h

theorem chainOut_cases (name : ℕ → Node) (unit : NLit) (l : List NLit) (h : l ≠ []) :
    chainOut name unit l ∈ l ∨ ∃ r, r < l.length - 1 ∧ chainOut name unit l = (name r, true) := by
  match l, h with
  | [a], _ => exact Or.inl (List.mem_singleton_self a)
  | _ :: _ :: _, _ => exact Or.inr ⟨_, by simp only [List.length_cons]; omega, rfl⟩
  | [], h => exact absurd rfl h

theorem indOut_eq {s : ℕ} (n : ℕ) (hs : 2 ≤ s) (g : ℕ) :
    indOut s n g = (Node.ind g (2 * s - 3), true) := by
  rw [indOut, chainOut_long (by rw [length_indLits]; omega), length_indLits]
  have : 2 * s - 1 - 2 = 2 * s - 3 := by omega
  rw [this]

theorem hotOut_eq {s : ℕ} (n e l : ℕ) (hs : 2 ≤ s) :
    hotOut s n e l = (Node.hot e l (s - 2), true) := by
  rw [hotOut, chainOut_long (by simp [hotLits, hs])]
  simp [hotLits]

theorem nodup_fstLits {s : ℕ} (n : ℕ) (hs : 2 ≤ s) (G : ℕ) :
    ((fstLits s n G).map Prod.fst).Nodup := by
  simp only [fstLits, List.map_map]
  exact List.Nodup.map (fun a b h => by simpa [indOut_eq n hs] using h)
    (List.Nodup.filter _ List.nodup_range)

theorem nodup_sndLits {s : ℕ} (n : ℕ) (hs : 2 ≤ s) (G : ℕ) :
    ((sndLits s n G).map Prod.fst).Nodup := by
  simp only [sndLits, List.map_map]
  exact List.Nodup.map (fun a b h => by simpa [indOut_eq n hs] using h)
    (List.Nodup.filter _ List.nodup_range)

theorem cellsOk_groupBlock {s : ℕ} (n : ℕ) (hs : 2 ≤ s) : CellsOk (groupBlock s n) := by
  refine cellsOk_flatMap fun G _ => cellsOk_append ?_ ?_
  · refine cellsOk_chain _ _ _ (fun _ _ _ => dist3_orD) (fun r r' h => (Node.fst.inj h).2)
      (nodup_fstLits n hs G) ?_ ?_ (fun r => by simp)
    · intro a ha
      simp only [fstLits, List.mem_map] at ha
      obtain ⟨g, -, rfl⟩ := ha
      simp [indOut_eq n hs]
    · intro a ha r
      simp only [fstLits, List.mem_map] at ha
      obtain ⟨g, -, rfl⟩ := ha
      simp [indOut_eq n hs]
  · refine cellsOk_chain _ _ _ (fun _ _ _ => dist3_orD) (fun r r' h => (Node.snd.inj h).2)
      (nodup_sndLits n hs G) ?_ ?_ (fun r => by simp)
    · intro a ha
      simp only [sndLits, List.mem_map] at ha
      obtain ⟨g, -, rfl⟩ := ha
      simp [indOut_eq n hs]
    · intro a ha r
      simp only [sndLits, List.mem_map] at ha
      obtain ⟨g, -, rfl⟩ := ha
      simp [indOut_eq n hs]

theorem side_lt {s : ℕ} (hs : 2 ≤ s) : side s < 2 ^ (2 * s - 1) := by
  unfold side
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem fstLits_ne_nil {s : ℕ} (n : ℕ) (hs : 2 ≤ s) {G : ℕ} (hG : G < side s + 1) :
    fstLits s n G ≠ [] := by
  have hg : G < 2 ^ (2 * s - 1) := lt_of_le_of_lt (Nat.lt_succ_iff.1 hG) (side_lt hs)
  intro h
  have hmem : indOut s n G ∈ fstLits s n G :=
    List.mem_map.2 ⟨G, List.mem_filter.2 ⟨List.mem_range.2 hg,
      by simp [pairA, Nat.mod_eq_of_lt hG]⟩, rfl⟩
  rw [h] at hmem
  simp at hmem

theorem sndLits_ne_nil {s : ℕ} (n : ℕ) (hs : 2 ≤ s) {G : ℕ} (hG : G < side s + 1) :
    sndLits s n G ≠ [] := by
  have hlt := side_lt hs
  obtain ⟨g, hg, hp⟩ : ∃ g, g < 2 ^ (2 * s - 1) ∧ pairB (side s) g = G := by
    rcases Nat.eq_zero_or_pos G with rfl | hG0
    · refine ⟨side s, hlt, ?_⟩
      simp only [pairB, Nat.mod_eq_of_lt (Nat.lt_succ_self _),
        Nat.div_eq_of_lt (Nat.lt_succ_self _), Nat.add_zero, Nat.mod_self]
    · have h1 : G - 1 < side s + 1 := by omega
      refine ⟨G - 1, by omega, ?_⟩
      simp only [pairB, Nat.mod_eq_of_lt h1, Nat.div_eq_of_lt h1, Nat.add_zero,
        Nat.sub_add_cancel hG0, Nat.mod_eq_of_lt hG]
  intro h
  have hmem : indOut s n g ∈ sndLits s n G :=
    List.mem_map.2 ⟨g, List.mem_filter.2 ⟨List.mem_range.2 hg, by simp [hp]⟩, rfl⟩
  rw [h] at hmem
  simp at hmem

theorem fstOut_node {s : ℕ} (n : ℕ) (hs : 2 ≤ s) {G : ℕ} (hG : G < side s + 1) :
    (∃ g, g < 2 ^ (2 * s - 1) ∧ (fstOut s n G).1 = Node.ind g (2 * s - 3)) ∨
      ∃ r, r < (fstLits s n G).length - 1 ∧ (fstOut s n G).1 = Node.fst G r := by
  rw [fstOut]
  rcases chainOut_cases (Node.fst G) zeroL _ (fstLits_ne_nil n hs hG) with h | ⟨r, hr, h⟩
  · obtain ⟨g, hgm, hg⟩ := List.mem_map.1 h
    exact Or.inl ⟨g, List.mem_range.1 (List.mem_filter.1 hgm).1, by rw [← hg, indOut_eq n hs]⟩
  · exact Or.inr ⟨r, hr, by rw [h]⟩

theorem sndOut_node {s : ℕ} (n : ℕ) (hs : 2 ≤ s) {G : ℕ} (hG : G < side s + 1) :
    (∃ g, g < 2 ^ (2 * s - 1) ∧ (sndOut s n G).1 = Node.ind g (2 * s - 3)) ∨
      ∃ r, r < (sndLits s n G).length - 1 ∧ (sndOut s n G).1 = Node.snd G r := by
  rw [sndOut]
  rcases chainOut_cases (Node.snd G) zeroL _ (sndLits_ne_nil n hs hG) with h | ⟨r, hr, h⟩
  · obtain ⟨g, hgm, hg⟩ := List.mem_map.1 h
    exact Or.inl ⟨g, List.mem_range.1 (List.mem_filter.1 hgm).1, by rw [← hg, indOut_eq n hs]⟩
  · exact Or.inr ⟨r, hr, by rw [h]⟩

theorem cellsOk_selBlock {s : ℕ} (n : ℕ) (hs : 2 ≤ s) : CellsOk (selBlock s n) := by
  refine cellsOk_flatMap fun e _ => cellsOk_flatMap fun G hG => cellsOk_flatMap fun l _ => ?_
  rw [List.mem_range] at hG
  have ha := hotOut_eq n e l hs
  have hb := hotOut_eq n (e + 2) l hs
  refine cellsOk_cons (cellsOk_instr1 ?_) (cellsOk_cons (cellsOk_instr1 ?_) (cellsOk_instr1 ?_))
  · rcases fstOut_node n hs hG with ⟨g, -, h⟩ | ⟨r, -, h⟩ <;>
      exact dist3_andD (by rw [h, ha]; simp) (by rw [h]; simp) (by rw [ha]; simp)
        (by rw [h]; simp) (by rw [ha]; simp) (by simp)
  · rcases sndOut_node n hs hG with ⟨g, -, h⟩ | ⟨r, -, h⟩ <;>
      exact dist3_andD (by rw [h, hb]; simp) (by rw [h]; simp) (by rw [hb]; simp)
        (by rw [h]; simp) (by rw [hb]; simp) (by simp)
  · exact dist3_orD (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

theorem cellsOk_vtxBlock (s : ℕ) : CellsOk (vtxBlock s) := by
  refine cellsOk_flatMap fun G _ => cellsOk_flatMap fun l _ => ?_
  intro c hc
  simp only [List.mem_map] at hc
  obtain ⟨m, -, rfl⟩ := hc
  exact cellsOk_instr1 (dist3_andD (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    _ (List.mem_singleton_self _)

theorem cellsOk_clauseCells (m : ℕ) (cl : ℕ → Clause)
    (h : ∀ c < m, ((cl c).getD 0 (0, true)).1 ≠ ((cl c).getD 1 (0, true)).1) :
    CellsOk (clauseCells m cl) := by
  intro c hc
  simp only [clauseCells, List.mem_map, List.mem_range] at hc
  obtain ⟨c, hc, rfl⟩ := hc
  exact cellsOk_instr1 (dist3_orD (by simpa using h c hc) (by simp) (by simp) (by simp)
    (by simp) (by simp)) _ (List.mem_singleton_self _)

theorem cellsOk_padCells (s n m : ℕ) : CellsOk (padCells s n m) := by
  unfold padCells
  split_ifs
  · exact cellsOk_instr1 (dist3_copy (by simp) (by simp) (by simp))
  · exact cellsOk_nil

theorem cellsOk_coreCells {s : ℕ} (n m : ℕ) (cl : ℕ → Clause) (hs : 2 ≤ s)
    (hcl : ∀ c < m, ((cl c).getD 0 (0, true)).1 ≠ ((cl c).getD 1 (0, true)).1) :
    CellsOk (coreCells s n m cl) :=
  cellsOk_append (cellsOk_append (cellsOk_append (cellsOk_append (cellsOk_append
    (cellsOk_append (cellsOk_clauseCells m cl hcl) (cellsOk_chainBlock s n))
    (cellsOk_indBlock s n)) (cellsOk_groupBlock n hs)) (cellsOk_hotBlock s n))
    (cellsOk_selBlock n hs)) (cellsOk_vtxBlock s)

theorem clauseOf_getD_ne {G : CNF} (hG : ∀ c ∈ G, c.length = 3 ∧ (c.map Prod.fst).Nodup)
    {c : ℕ} (hc : c < G.length) :
    ((clauseOf G c).getD 0 (0, true)).1 ≠ ((clauseOf G c).getD 1 (0, true)).1 := by
  have hmem : clauseOf G c ∈ G := by
    rw [clauseOf, List.getD_eq_getElem _ _ hc]
    exact List.getElem_mem _
  obtain ⟨hl, hd⟩ := hG _ hmem
  generalize clauseOf G c = d at hl hd ⊢
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 hl
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false] at hd
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  exact fun h => hd.1 (Or.inl h)

theorem bodyDist3_checkBody (m : ℕ) (cl : ℕ → Clause) : BodyDist3 (checkBody m cl) := by
  intro e he
  simp only [checkBody, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at he
  obtain ⟨c, -, rfl | rfl⟩ := he <;>
    exact (dist3_iff _ _ _).2 ⟨by simp, by simp, by simp⟩

theorem bodyDist3_pinBody (pins : List ℕ) : BodyDist3 (pinBody pins) := by
  intro e he
  simp only [pinBody, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map] at he
  obtain ⟨k, -, ⟨cl, hcl, rfl⟩ | ⟨cl, hcl, rfl⟩⟩ := he
  · exact dist3_copy (by simp) (by simp) (by simp) cl hcl
  · exact dist3_copy (by simp) (by simp) (by simp) cl hcl

theorem pairA_ne_pairB {h g : ℕ} (hg : g < h * (h + 1)) : pairA h g ≠ pairB h g := by
  unfold pairA pairB
  have hq : g / (h + 1) < h := (Nat.div_lt_iff_lt_mul (by omega)).2 hg
  have ha : g % (h + 1) < h + 1 := Nat.mod_lt _ (by omega)
  generalize g % (h + 1) = a at *
  generalize g / (h + 1) = q at *
  intro he
  by_cases hlt : a + 1 + q < h + 1
  · rw [Nat.mod_eq_of_lt hlt] at he
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he
    omega

theorem endA_ne_endB (s j : ℕ) : endA s j ≠ endB s j := by
  intro h
  have h1 : j % 2 ^ (2 * s - 1) < 2 ^ (2 * s - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : 2 ^ (2 * s - 1) ≤ side s * side s := by
    unfold side
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : side s * side s ≤ side s * (side s + 1) := Nat.mul_le_mul_left _ (by omega)
  simp only [endA, endB, Node.vtx.injEq] at h
  exact pairA_ne_pairB (lt_of_lt_of_le h1 (h2.trans h3)) h.1

theorem bodyDist3_tableBody (s : ℕ) : BodyDist3 (tableBody s) := by
  intro e he
  simp only [tableBody, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at he
  obtain ⟨j, -, rfl | rfl⟩ := he <;>
    exact (dist3_iff _ _ _).2 ⟨by simp [endA], by simp [endB], endA_ne_endB s j⟩

theorem bodyDist3_symBody {s n : ℕ} {G : CNF} (pins : List ℕ) (hs : 2 ≤ s)
    (hG : ∀ c ∈ G, c.length = 3 ∧ (c.map Prod.fst).Nodup) :
    BodyDist3 (symBody s n G pins) :=
  bodyDist3_append (bodyDist3_append (bodyDist3_append
    (bodyDist3_cells (cellsOk_append
      (cellsOk_coreCells n _ _ hs fun _ hc => clauseOf_getD_ne hG hc)
      (cellsOk_padCells s n _)))
    (bodyDist3_checkBody _ _)) (bodyDist3_pinBody pins)) (bodyDist3_tableBody s)

theorem length_nodeList (s n : ℕ) (G : CNF) :
    (nodeList s n G).length = qfVars s n G.length := by
  simp only [nodeList, qfVars, allCells, coreCells, clauseCells, List.length_append,
    List.length_map, List.length_range, List.length_cons, List.length_nil]
  omega

theorem exact3_of_body {N : ℕ} {L : List Node} {body : List (List NLit × Guard)}
    (p : Guard → Bool) (hD : BodyDist3 body) (hM : ∀ e ∈ body, ∀ l ∈ e.1, l.1 ∈ L)
    (hN : L.length ≤ N) :
    Exact3 N (((body.map fun e => (e.1.map (toLit L), e.2)).filter fun e => p e.2).map
      Prod.fst) := by
  intro c hc
  simp only [List.mem_map, List.mem_filter] at hc
  obtain ⟨_, ⟨⟨e, he, rfl⟩, -⟩, rfl⟩ := hc
  obtain ⟨h3, hd⟩ := hD e he
  refine ⟨by simp [h3], ?_, ?_⟩
  · have hf : (e.1.map (toLit L)).map Prod.fst = (e.1.map Prod.fst).map (nodeIdx L) := by
      simp only [List.map_map]
      rfl
    rw [hf]
    refine List.Nodup.map_on ?_ hd
    intro x hx y _ hxy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact (List.idxOf_inj (hM e he a ha)).1 hxy
  · intro l hl
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
    exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem (hM e he a ha)) hN

theorem exact3_qf {s n : ℕ} {G : CNF} {pins : List ℕ} (z : Fin n → Bits (deg s))
    (π : ℕ → Bool) (P : Bits (deg s) → Bool) (hD : BodyDist3 (symBody s n G pins))
    (hM : ∀ e ∈ symBody s n G pins, ∀ l ∈ e.1, l.1 ∈ nodeList s n G) :
    Exact3 (qfVars s n G.length) (qf s n G pins z π P) :=
  exact3_of_body (evalGuard z π P) hD hM (length_nodeList s n G).le

def defNodes : Def → List Node
  | .maj u v w => [u.1, v.1, w.1]
  | .copy u sp => [u.1, sp]

def CellsIn (L : List Node) (cs : List Cell) : Prop :=
  ∀ c ∈ cs, c.1 ∈ L ∧ ∀ a ∈ c.2, ∀ v ∈ defNodes a.2, v ∈ L

def BodyIn (L : List Node) (b : List (List NLit × Guard)) : Prop :=
  ∀ e ∈ b, ∀ l ∈ e.1, l.1 ∈ L

theorem node_of_defClauses {o : Node} {d : Def} {cl : List NLit} {x : NLit}
    (hcl : cl ∈ defClauses o d) (hx : x ∈ cl) : x.1 = o ∨ x.1 ∈ defNodes d := by
  cases d with
  | maj u v w =>
    simp only [defClauses, majPair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      or_assoc] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl | rfl <;> simp [defNodes, nneg]
  | copy u sp =>
    simp only [defClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl | rfl <;> simp [defNodes, nneg]

theorem bodyIn_append {L : List Node} {b b' : List (List NLit × Guard)} (h : BodyIn L b)
    (h' : BodyIn L b') : BodyIn L (b ++ b') := fun e he =>
  (List.mem_append.1 he).elim (h e) (h' e)

theorem bodyIn_cells {L : List Node} {cs : List Cell} (h : CellsIn L cs) :
    BodyIn L (cs.flatMap cellBody) := by
  intro e he l hl
  simp only [List.mem_flatMap, cellBody, List.mem_map] at he
  obtain ⟨c, hc, a, ha, cl, hcl, rfl⟩ := he
  rcases node_of_defClauses hcl hl with h' | h'
  · rw [h']
    exact (h c hc).1
  · exact (h c hc).2 a ha _ h'

theorem cellsIn_nil {L : List Node} : CellsIn L [] := fun c hc => by simp at hc

theorem cellsIn_append {L : List Node} {cs cs' : List Cell} (h : CellsIn L cs)
    (h' : CellsIn L cs') : CellsIn L (cs ++ cs') := fun c hc =>
  (List.mem_append.1 hc).elim (h c) (h' c)

theorem cellsIn_cons {L : List Node} {c : Cell} {cs : List Cell} (h : CellsIn L [c])
    (h' : CellsIn L cs) : CellsIn L (c :: cs) := cellsIn_append (cs := [c]) h h'

theorem cellsIn_flatMap {α : Type} {L : List Node} {l : List α} {f : α → List Cell}
    (h : ∀ a ∈ l, CellsIn L (f a)) : CellsIn L (l.flatMap f) := fun c hc => by
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
  exact h a ha c hc

theorem cellsIn_instr1 {L : List Node} {o : Node} {df : Def} (ho : o ∈ L)
    (h : ∀ v ∈ defNodes df, v ∈ L) : CellsIn L [instr1 o df] := by
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  refine ⟨ho, fun a ha => ?_⟩
  simp only [instr1, List.mem_singleton] at ha
  subst ha
  exact h

theorem in_two {L : List Node} {a b : Node} (ha : a ∈ L) (hb : b ∈ L) :
    ∀ v ∈ [a, b], v ∈ L := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> assumption

theorem in_three {L : List Node} {a b c : Node} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) :
    ∀ v ∈ [a, b, c], v ∈ L := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

theorem defNodes_andD (u v : NLit) :
    ∀ x ∈ defNodes (andD u v), x = u.1 ∨ x = v.1 ∨ x = Node.sign := by
  intro x hx
  simp only [defNodes, andD, List.mem_cons, List.not_mem_nil, or_false] at hx
  exact hx

theorem defNodes_orD (u v : NLit) :
    ∀ x ∈ defNodes (orD u v), x = u.1 ∨ x = v.1 ∨ x = Node.sign := by
  intro x hx
  simp only [defNodes, orD, List.mem_cons, List.not_mem_nil, or_false] at hx
  exact hx

theorem cellsIn_chain {L : List Node} (name : ℕ → Node) (op : NLit → NLit → Def)
    (l : List NLit) (hop : ∀ u v, ∀ x ∈ defNodes (op u v), x = u.1 ∨ x = v.1 ∨ x = Node.sign)
    (hsign : Node.sign ∈ L) (hl : ∀ a ∈ l, a.1 ∈ L) (hname : ∀ r < l.length - 1, name r ∈ L) :
    CellsIn L (chainCells name op l) := by
  intro c hc
  simp only [chainCells, List.mem_map, List.mem_range] at hc
  obtain ⟨r, hr, rfl⟩ := hc
  refine ⟨hname r hr, fun a ha x hx => ?_⟩
  simp only [instr1, List.mem_singleton] at ha
  subst ha
  rcases hop _ _ x hx with rfl | rfl | rfl
  · split_ifs with h0
    · exact hl _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    · exact hname _ (by omega)
  · exact hl _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  · exact hsign

theorem fst_mem_map {cs : List Cell} {c : Cell} (h : c ∈ cs) : c.1 ∈ cs.map Prod.fst :=
  List.mem_map.2 ⟨c, h, rfl⟩

theorem fst_mem_flatMap {α : Type} {l : List α} {f : α → List Cell} {a : α} {v : Node}
    (ha : a ∈ l) (h : v ∈ (f a).map Prod.fst) : v ∈ (l.flatMap f).map Prod.fst := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨c, List.mem_flatMap.2 ⟨a, ha, hc⟩, rfl⟩

theorem name_mem_chain {name : ℕ → Node} {op : NLit → NLit → Def} {l : List NLit} {r : ℕ}
    (hr : r < l.length - 1) : name r ∈ (chainCells name op l).map Prod.fst :=
  List.mem_map.2 ⟨_, List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩, rfl⟩

theorem mem_core_iff {s n m : ℕ} {cl : ℕ → Clause} {v : Node} :
    v ∈ (coreCells s n m cl).map Prod.fst ↔
      v ∈ (clauseCells m cl).map Prod.fst ∨ v ∈ (chainBlock s n).map Prod.fst ∨
      v ∈ (indBlock s n).map Prod.fst ∨ v ∈ (groupBlock s n).map Prod.fst ∨
      v ∈ (hotBlock s n).map Prod.fst ∨ v ∈ (selBlock s n).map Prod.fst ∨
      v ∈ (vtxBlock s).map Prod.fst := by
  simp only [coreCells, List.map_append, List.mem_append, or_assoc]

theorem mem_nodeList_var {s n : ℕ} {G : CNF} {i : ℕ} (hi : i < n) :
    Node.var i ∈ nodeList s n G := by
  unfold nodeList
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))

theorem mem_nodeList_sign {s n : ℕ} {G : CNF} : Node.sign ∈ nodeList s n G := by
  unfold nodeList
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

theorem mem_nodeList_core {s n : ℕ} {G : CNF} {v : Node}
    (h : v ∈ (coreCells s n G.length (clauseOf G)).map Prod.fst) : v ∈ nodeList s n G := by
  unfold nodeList allCells
  rw [List.map_append]
  exact List.mem_append_right _ (List.mem_append_left _ h)

theorem mem_nodeList_pad {s n : ℕ} {G : CNF} {c : Cell}
    (h : c ∈ padCells s n G.length) : c.1 ∈ nodeList s n G := by
  unfold nodeList allCells
  rw [List.map_append]
  exact List.mem_append_right _ (List.mem_append_right _ (fst_mem_map h))

theorem mem_nodeList_chk {s n : ℕ} {G : CNF} {c : ℕ} (hc : c < G.length) :
    Node.chk c ∈ nodeList s n G :=
  mem_nodeList_core (mem_core_iff.2 (Or.inl
    (List.mem_map.2 ⟨_, List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩, rfl⟩)))

theorem mem_nodeList_acc {s n : ℕ} {G : CNF} {k i : ℕ} (hk : k < deg s) (hi : i < n) :
    Node.acc k i ∈ nodeList s n G := by
  refine mem_nodeList_core (mem_core_iff.2 (Or.inr (Or.inl
    (fst_mem_flatMap (List.mem_range.2 hk) ?_))))
  rcases i with _ | i
  · exact fst_mem_map (c := (Node.acc k 0, _)) List.mem_cons_self
  · exact List.mem_cons_of_mem _ (fst_mem_flatMap (List.mem_range.2 (by omega))
      (fst_mem_map (c := (Node.acc k (i + 1), _))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

theorem mem_nodeList_lor {s n : ℕ} {G : CNF} {k i : ℕ} (hk : k < deg s) (hi : i < n - 1) :
    Node.lor k (i + 1) ∈ nodeList s n G :=
  mem_nodeList_core (mem_core_iff.2 (Or.inr (Or.inl
    (fst_mem_flatMap (List.mem_range.2 hk) (List.mem_cons_of_mem _
      (fst_mem_flatMap (List.mem_range.2 hi)
        (fst_mem_map (c := instr1 (Node.lor k (i + 1)) _) List.mem_cons_self)))))))

theorem mem_nodeList_land {s n : ℕ} {G : CNF} {k i : ℕ} (hk : k < deg s) (hi : i < n - 1) :
    Node.land k (i + 1) ∈ nodeList s n G :=
  mem_nodeList_core (mem_core_iff.2 (Or.inr (Or.inl
    (fst_mem_flatMap (List.mem_range.2 hk) (List.mem_cons_of_mem _
      (fst_mem_flatMap (List.mem_range.2 hi)
        (fst_mem_map (c := instr1 (Node.land k (i + 1)) _)
          (List.mem_cons_of_mem _ List.mem_cons_self))))))))

theorem mem_nodeList_ind {s n : ℕ} {G : CNF} {g r : ℕ} (hg : g < 2 ^ (2 * s - 1))
    (hr : r < 2 * s - 1 - 1) : Node.ind g r ∈ nodeList s n G :=
  mem_nodeList_core (mem_core_iff.2 (Or.inr (Or.inr (Or.inl
    (fst_mem_flatMap (List.mem_range.2 hg) (name_mem_chain (by rw [length_indLits]; exact hr)))))))

theorem mem_nodeList_fst {s n : ℕ} {G : CNF} {H r : ℕ} (hH : H < side s + 1)
    (hr : r < (fstLits s n H).length - 1) : Node.fst H r ∈ nodeList s n G :=
  mem_nodeList_core (mem_core_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl
    (fst_mem_flatMap (List.mem_range.2 hH) (by
      rw [List.map_append]
      exact List.mem_append_left _ (name_mem_chain hr))))))))

theorem mem_nodeList_snd {s n : ℕ} {G : CNF} {H r : ℕ} (hH : H < side s + 1)
    (hr : r < (sndLits s n H).length - 1) : Node.snd H r ∈ nodeList s n G :=
  mem_nodeList_core (mem_core_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl
    (fst_mem_flatMap (List.mem_range.2 hH) (by
      rw [List.map_append]
      exact List.mem_append_right _ (name_mem_chain hr))))))))

theorem mem_nodeList_hot {s n : ℕ} {G : CNF} {e l r : ℕ} (he : e < 4) (hl : l < side s)
    (hr : r < s - 1) : Node.hot e l r ∈ nodeList s n G :=
  mem_nodeList_core (mem_core_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    (fst_mem_flatMap (List.mem_range.2 he) (fst_mem_flatMap (List.mem_range.2 hl)
      (name_mem_chain (by simpa [hotLits] using hr))))))))))

theorem mem_nodeList_sel {s n : ℕ} {G : CNF} {e H l t : ℕ} (he : e < 2) (hH : H < side s + 1)
    (hl : l < side s) (ht : t < 3) : Node.sel e H l t ∈ nodeList s n G := by
  refine mem_nodeList_core (mem_core_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    (fst_mem_flatMap (List.mem_range.2 he) (fst_mem_flatMap (List.mem_range.2 hH)
      (fst_mem_flatMap (List.mem_range.2 hl) ?_))))))))))
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> simp

theorem mem_nodeList_vtx {s n : ℕ} {G : CNF} {H l m : ℕ} (hH : H < side s + 1)
    (hl : l < side s) (hm : m < side s) : Node.vtx H l m ∈ nodeList s n G :=
  mem_nodeList_core (mem_core_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (fst_mem_flatMap (List.mem_range.2 hH) (fst_mem_flatMap (List.mem_range.2 hl)
      (List.mem_map.2 ⟨_, List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩, rfl⟩))))))))))

theorem clauseOf_var_lt {n : ℕ} {G : CNF} (hG : Exact3 n G) {c : ℕ} (hc : c < G.length)
    {i : ℕ} (hi : i < 3) : ((clauseOf G c).getD i (0, true)).1 < n := by
  have hmem : clauseOf G c ∈ G := by
    rw [clauseOf, List.getD_eq_getElem _ _ hc]
    exact List.getElem_mem _
  obtain ⟨hl, -, hv⟩ := hG _ hmem
  exact hv _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)

theorem side_pos (s : ℕ) : 0 < side s := Nat.two_pow_pos _

theorem cellsIn_clauseCells {s n : ℕ} {G : CNF} (hG : Exact3 n G) :
    CellsIn (nodeList s n G) (clauseCells G.length (clauseOf G)) := by
  intro c hc
  simp only [clauseCells, List.mem_map, List.mem_range] at hc
  obtain ⟨c, hc, rfl⟩ := hc
  refine ⟨mem_nodeList_chk hc, fun a ha => ?_⟩
  simp only [instr1, List.mem_singleton] at ha
  subst ha
  exact in_three (mem_nodeList_var (clauseOf_var_lt hG hc (by omega)))
    (mem_nodeList_var (clauseOf_var_lt hG hc (by omega))) mem_nodeList_sign

theorem cellsIn_chainBlock {s n : ℕ} {G : CNF} (hn : 1 ≤ n) :
    CellsIn (nodeList s n G) (chainBlock s n) := by
  intro c hc
  refine ⟨mem_nodeList_core (mem_core_iff.2 (Or.inr (Or.inl (fst_mem_map hc)))), ?_⟩
  simp only [chainBlock, accCells, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨k, hk, hc⟩ := hc
  intro a ha
  rcases hc with rfl | ⟨i, hi, rfl | rfl | rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact in_two (mem_nodeList_var (by omega)) mem_nodeList_sign
    · exact in_two mem_nodeList_sign (mem_nodeList_var (by omega))
  · simp only [instr1, List.mem_singleton] at ha
    subst ha
    exact in_three (mem_nodeList_acc hk (by omega)) (mem_nodeList_var (by omega))
      mem_nodeList_sign
  · simp only [instr1, List.mem_singleton] at ha
    subst ha
    exact in_three (mem_nodeList_acc hk (by omega)) (mem_nodeList_var (by omega))
      mem_nodeList_sign
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact in_three (mem_nodeList_lor hk hi) (mem_nodeList_land hk hi) mem_nodeList_sign
    · exact in_two (mem_nodeList_acc hk (by omega)) mem_nodeList_sign

theorem cellsIn_indBlock {s n : ℕ} {G : CNF} (hn : 1 ≤ n) :
    CellsIn (nodeList s n G) (indBlock s n) := by
  refine cellsIn_flatMap fun g hg => cellsIn_chain _ _ _ defNodes_andD mem_nodeList_sign
    ?_ ?_
  · intro a ha
    simp only [indLits, List.mem_map, List.mem_range] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    exact mem_nodeList_acc (by unfold deg; omega) (by omega)
  · intro r hr
    rw [length_indLits] at hr
    exact mem_nodeList_ind (List.mem_range.1 hg) hr

theorem cellsIn_groupBlock {s n : ℕ} {G : CNF} (hs : 2 ≤ s) :
    CellsIn (nodeList s n G) (groupBlock s n) := by
  refine cellsIn_flatMap fun H hH => cellsIn_append ?_ ?_
  · refine cellsIn_chain _ _ _ defNodes_orD mem_nodeList_sign ?_
      (fun r hr => mem_nodeList_fst (List.mem_range.1 hH) hr)
    intro a ha
    simp only [fstLits, List.mem_map, List.mem_filter, List.mem_range] at ha
    obtain ⟨g, ⟨hg, -⟩, rfl⟩ := ha
    rw [indOut_eq n hs]
    exact mem_nodeList_ind hg (by omega)
  · refine cellsIn_chain _ _ _ defNodes_orD mem_nodeList_sign ?_
      (fun r hr => mem_nodeList_snd (List.mem_range.1 hH) hr)
    intro a ha
    simp only [sndLits, List.mem_map, List.mem_filter, List.mem_range] at ha
    obtain ⟨g, ⟨hg, -⟩, rfl⟩ := ha
    rw [indOut_eq n hs]
    exact mem_nodeList_ind hg (by omega)

theorem cellsIn_hotBlock {s n : ℕ} {G : CNF} (hn : 1 ≤ n) :
    CellsIn (nodeList s n G) (hotBlock s n) := by
  refine cellsIn_flatMap fun e he => cellsIn_flatMap fun l hl => cellsIn_chain _ _ _
    defNodes_andD mem_nodeList_sign ?_ ?_
  · intro a ha
    simp only [hotLits, List.mem_map, List.mem_range] at ha
    obtain ⟨r, hr, rfl⟩ := ha
    rw [List.mem_range] at he
    have hes : e * s ≤ 3 * s := Nat.mul_le_mul_right s (by omega)
    generalize e * s = es at hes
    exact mem_nodeList_acc (by unfold deg; omega) (by omega)
  · intro r hr
    exact mem_nodeList_hot (List.mem_range.1 he) (List.mem_range.1 hl)
      (by simpa [hotLits] using hr)

theorem cellsIn_selBlock {s n : ℕ} {G : CNF} (hs : 2 ≤ s) :
    CellsIn (nodeList s n G) (selBlock s n) := by
  refine cellsIn_flatMap fun e he => cellsIn_flatMap fun H hH => cellsIn_flatMap fun l hl => ?_
  rw [List.mem_range] at he hH hl
  have hf : (fstOut s n H).1 ∈ nodeList s n G := by
    rcases fstOut_node n hs hH with ⟨g, hg, h⟩ | ⟨r, hr, h⟩ <;> rw [h]
    · exact mem_nodeList_ind hg (by omega)
    · exact mem_nodeList_fst hH hr
  have hg : (sndOut s n H).1 ∈ nodeList s n G := by
    rcases sndOut_node n hs hH with ⟨g, hg, h⟩ | ⟨r, hr, h⟩ <;> rw [h]
    · exact mem_nodeList_ind hg (by omega)
    · exact mem_nodeList_snd hH hr
  have ha : (hotOut s n e l).1 ∈ nodeList s n G := by
    rw [hotOut_eq n e l hs]
    exact mem_nodeList_hot (by omega) hl (by omega)
  have hb : (hotOut s n (e + 2) l).1 ∈ nodeList s n G := by
    rw [hotOut_eq n (e + 2) l hs]
    exact mem_nodeList_hot (by omega) hl (by omega)
  refine cellsIn_cons (cellsIn_instr1 (mem_nodeList_sel he hH hl (by omega))
    (in_three hf ha mem_nodeList_sign)) (cellsIn_cons (cellsIn_instr1
      (mem_nodeList_sel he hH hl (by omega)) (in_three hg hb mem_nodeList_sign))
    (cellsIn_instr1 (mem_nodeList_sel he hH hl (by omega))
      (in_three (mem_nodeList_sel he hH hl (by omega)) (mem_nodeList_sel he hH hl (by omega))
        mem_nodeList_sign)))

theorem cellsIn_vtxBlock {s n : ℕ} {G : CNF} : CellsIn (nodeList s n G) (vtxBlock s) := by
  refine cellsIn_flatMap fun H hH => cellsIn_flatMap fun l hl => ?_
  rw [List.mem_range] at hH hl
  intro c hc
  simp only [List.mem_map, List.mem_range] at hc
  obtain ⟨m, hm, rfl⟩ := hc
  exact cellsIn_instr1 (df := andD (Node.sel 0 H l 2, true) (Node.sel 1 H m 2, true))
    (mem_nodeList_vtx hH hl hm)
    (in_three (mem_nodeList_sel (e := 0) (t := 2) (by omega) hH hl (by omega))
      (mem_nodeList_sel (e := 1) (t := 2) (by omega) hH hm (by omega)) mem_nodeList_sign)
    _ (List.mem_singleton_self _)

theorem cellsIn_padCells {s n : ℕ} {G : CNF} (hn : 1 ≤ n) :
    CellsIn (nodeList s n G) (padCells s n G.length) := by
  intro c hc
  refine ⟨mem_nodeList_pad hc, ?_⟩
  unfold padCells at hc
  split_ifs at hc
  · simp only [List.mem_singleton] at hc
    subst hc
    intro a ha
    simp only [instr1, List.mem_singleton] at ha
    subst ha
    exact in_two mem_nodeList_sign (mem_nodeList_var (by omega))
  · simp at hc

theorem bodyIn_checkBody {s n : ℕ} {G : CNF} (hG : Exact3 n G) :
    BodyIn (nodeList s n G) (checkBody G.length (clauseOf G)) := by
  intro e he l hl
  simp only [checkBody, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at he
  obtain ⟨c, hc, rfl | rfl⟩ := he <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl
  all_goals first
    | exact mem_nodeList_chk hc
    | exact mem_nodeList_sign
    | exact mem_nodeList_var (clauseOf_var_lt hG hc (by omega))

theorem bodyIn_pinBody {s n : ℕ} {G : CNF} {pins : List ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    (hp : ∀ p ∈ pins, p < n) : BodyIn (nodeList s n G) (pinBody pins) := by
  intro e he l hl
  simp only [pinBody, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map] at he
  have hv : ∀ k < pins.length, Node.var (pins.getD k 0) ∈ nodeList s n G := fun k hk =>
    mem_nodeList_var (hp _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _))
  have hacc : Node.acc 0 0 ∈ nodeList s n G := mem_nodeList_acc (by unfold deg; omega) hn
  obtain ⟨k, hk, ⟨cl, hcl, rfl⟩ | ⟨cl, hcl, rfl⟩⟩ := he <;>
    rcases node_of_defClauses hcl hl with h | h <;>
    first
    | (rw [h]; exact hv k hk)
    | (simp only [defNodes, List.mem_cons, List.not_mem_nil, or_false] at h
       rcases h with h | h <;> rw [h]
       · exact mem_nodeList_sign
       · exact hacc)

theorem bodyIn_tableBody {s n : ℕ} {G : CNF} : BodyIn (nodeList s n G) (tableBody s) := by
  intro e he l hl
  simp only [tableBody, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at he
  have hp := side_pos s
  have hA : ∀ j, endA s j ∈ nodeList s n G := fun j =>
    mem_nodeList_vtx (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
  have hB : ∀ j, endB s j ∈ nodeList s n G := fun j =>
    mem_nodeList_vtx (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
  obtain ⟨j, -, rfl | rfl⟩ := he <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl
  all_goals first
    | exact mem_nodeList_sign
    | exact hA j
    | exact hB j

theorem bodyIn_symBody {s n : ℕ} {G : CNF} {pins : List ℕ} (hs : 2 ≤ s) (hn : 1 ≤ n)
    (hG : Exact3 n G) (hp : ∀ p ∈ pins, p < n) :
    BodyIn (nodeList s n G) (symBody s n G pins) :=
  bodyIn_append (bodyIn_append (bodyIn_append
    (bodyIn_cells (cellsIn_append (cellsIn_append (cellsIn_append (cellsIn_append
      (cellsIn_append (cellsIn_append (cellsIn_append (cellsIn_clauseCells hG)
        (cellsIn_chainBlock hn)) (cellsIn_indBlock hn)) (cellsIn_groupBlock hs))
        (cellsIn_hotBlock hn)) (cellsIn_selBlock hs)) cellsIn_vtxBlock)
      (cellsIn_padCells hn)))
    (bodyIn_checkBody hG)) (bodyIn_pinBody (by omega) hn hp)) bodyIn_tableBody

theorem exact3_qf_of {s n : ℕ} {G : CNF} {pins : List ℕ} (hs : 2 ≤ s) (hn : 1 ≤ n)
    (hG : Exact3 n G) (hp : ∀ p ∈ pins, p < n) (z : Fin n → Bits (deg s)) (π : ℕ → Bool)
    (P : Bits (deg s) → Bool) : Exact3 (qfVars s n G.length) (qf s n G pins z π P) :=
  exact3_qf z π P (bodyDist3_symBody pins hs fun c hc => ⟨(hG c hc).1, (hG c hc).2.1⟩)
    (bodyIn_symBody hs hn hG hp)

theorem bitsNat_succ {d : ℕ} (a : Bits (d + 1)) :
    bitsNat a = (if a 0 then 1 else 0) + 2 * bitsNat (fun k : Fin d => a k.succ) := by
  have gen : ∀ l : List (Fin d),
      l.foldr (fun (k : Fin d) acc => (if a k.succ then 2 ^ k.succ.val else 0) + acc) 0 =
        2 * l.foldr (fun (k : Fin d) acc => (if a k.succ then 2 ^ k.val else 0) + acc) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.foldr_cons, List.foldr_cons, ih]
      simp only [Fin.val_succ, pow_succ]
      cases a k.succ
      · simp only [Bool.false_eq_true, ↓reduceIte]
        ring
      · simp only [↓reduceIte]
        ring
  unfold bitsNat
  simp only [List.finRange_succ, List.foldr_cons, List.foldr_map]
  rw [gen]
  simp

theorem testBit_bitsNat : ∀ {d : ℕ} (a : Bits d) (k : ℕ), (bitsNat a).testBit k = ext a k
  | 0, a, k => by simp [bitsNat, ext]
  | d + 1, a, k => by
    rw [bitsNat_succ]
    have hm : ∀ m : ℕ, ((if a 0 then 1 else 0) + 2 * m) / 2 = m := by
      intro m
      cases a 0 <;> simp
      omega
    cases k with
    | zero =>
      have e0 : ext a 0 = a 0 := by simp [ext]
      rw [Nat.testBit_zero, e0]
      cases a 0 <;> simp
    | succ k =>
      rw [Nat.testBit_add_one, hm, testBit_bitsNat]
      unfold ext
      by_cases hk : k < d
      · rw [dite_eq_left hk, dite_eq_left (by omega)]
        rfl
      · rw [dite_eq_right hk, dite_eq_right (by omega)]

theorem bitsNat_lt {d : ℕ} (a : Bits d) : bitsNat a < 2 ^ d :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [testBit_bitsNat]
    unfold ext
    rw [dite_eq_right (by omega)]

theorem natBits_bitsNat {d : ℕ} (a : Bits d) : natBits d (bitsNat a) = a := by
  funext k
  show (bitsNat a).testBit k.val = a k
  rw [testBit_bitsNat]
  unfold ext
  rw [dite_eq_left k.isLt]

end B0016
