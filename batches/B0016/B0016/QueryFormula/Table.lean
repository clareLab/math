module

public import B0016.QueryFormula.Address
public import B0016.QueryFormula.Linear
public import B0016.QueryFormula.Count

@[expose] public section

namespace B0016

open B0016.Statements

def kind : Node → ℕ
  | .var _ => 0
  | .mask => 1
  | .chk _ => 2
  | .acc _ _ => 3
  | .lor _ _ => 3
  | .land _ _ => 3
  | .ind _ _ => 4
  | .fst _ _ => 5
  | .snd _ _ => 5
  | .hot _ _ _ => 6
  | .sel _ _ _ _ => 7
  | .vtx _ _ _ => 8
  | .pad => 9

def idx1 : Node → ℕ
  | .var i => i
  | .chk c => c
  | .acc k _ => k
  | .lor k _ => k
  | .land k _ => k
  | .ind g _ => g
  | .fst G _ => G
  | .snd G _ => G
  | .hot e _ _ => e
  | .sel e _ _ _ => e
  | .vtx G _ _ => G
  | _ => 0

def idx2 : Node → ℕ
  | .acc _ i => i
  | .lor _ i => i
  | .land _ i => i
  | .ind _ r => r
  | .fst _ r => r
  | .snd _ r => r
  | .hot _ l _ => l
  | .sel _ G _ _ => G
  | .vtx _ l _ => l
  | _ => 0

def idx3 : Node → ℕ
  | .hot _ _ r => r
  | .sel _ _ l _ => l
  | .vtx _ _ m => m
  | _ => 0

def KindIn (l : List Node) (a b : ℕ) : Prop := ∀ v ∈ l, a ≤ kind v ∧ kind v < b

theorem nodup_kind {l₁ l₂ : List Node} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (k₁ : KindIn l₁ a b) (k₂ : KindIn l₂ b c) :
    (l₁ ++ l₂).Nodup ∧ KindIn (l₁ ++ l₂) a c := by
  refine ⟨h₁.append h₂ fun v hv hv' => ?_, fun v hv => ?_⟩
  · have := k₁ v hv
    have := k₂ v hv'
    omega
  · rcases List.mem_append.1 hv with hv | hv
    · have := k₁ v hv
      omega
    · have := k₂ v hv
      omega

theorem nodup_tag {α : Type} (N : ℕ) (f : ℕ → List α) (g : α → ℕ)
    (h₁ : ∀ a < N, (f a).Nodup) (h₂ : ∀ a < N, ∀ x ∈ f a, g x = a) :
    ((List.range N).flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun a ha => h₁ a (List.mem_range.1 ha), List.nodup_range.pairwise_of_forall_ne ?_⟩
  intro a ha b hb hab x hx hx'
  exact hab ((h₂ a (List.mem_range.1 ha) x hx).symm.trans (h₂ b (List.mem_range.1 hb) x hx'))

theorem outs_flatMap {α : Type} (l : List α) (f : α → List Cell) :
    (l.flatMap f).map Prod.fst = l.flatMap fun a => (f a).map Prod.fst :=
  List.map_flatMap

theorem mem_outs_chain {name : ℕ → Node} {op : NLit → NLit → Def} {l : List NLit} {v : Node} :
    v ∈ (chainCells name op l).map Prod.fst ↔ ∃ r < l.length - 1, v = name r := by
  simp only [chainCells, List.map_map, List.mem_map, List.mem_range, Function.comp_def,
    instr1_fst]
  exact ⟨fun ⟨r, hr, h⟩ => ⟨r, hr, h.symm⟩, fun ⟨r, hr, h⟩ => ⟨r, hr, h.symm⟩⟩

theorem nodup_outs_chain {name : ℕ → Node} (op : NLit → NLit → Def) (l : List NLit)
    (hname : ∀ r r', name r = name r' → r = r') :
    ((chainCells name op l).map Prod.fst).Nodup := by
  simp only [chainCells, List.map_map, Function.comp_def, instr1_fst]
  exact List.nodup_range.map hname

theorem fst_of_mem_chain {name : ℕ → Node} {op : NLit → NLit → Def} {l : List NLit} {c : Cell}
    (hc : c ∈ chainCells name op l) : ∃ r < l.length - 1, c.1 = name r :=
  mem_outs_chain.1 (fst_mem_map hc)

theorem nodup_outs_tag (N : ℕ) (f : ℕ → List Cell) (g : Node → ℕ)
    (h₁ : ∀ a < N, ((f a).map Prod.fst).Nodup) (h₂ : ∀ a < N, ∀ c ∈ f a, g c.1 = a) :
    (((List.range N).flatMap f).map Prod.fst).Nodup := by
  rw [outs_flatMap]
  refine nodup_tag N _ g h₁ fun a ha x hx => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  exact h₂ a ha c hc

theorem kindIn_outs {cs : List Cell} {k : ℕ} (h : ∀ c ∈ cs, kind c.1 = k) :
    KindIn (cs.map Prod.fst) k (k + 1) := by
  intro v hv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
  have := h c hc
  omega

theorem kind_chain {name : ℕ → Node} {op : NLit → NLit → Def} {l : List NLit} {k : ℕ}
    (hk : ∀ r, kind (name r) = k) : ∀ c ∈ chainCells name op l, kind c.1 = k := by
  intro c hc
  obtain ⟨r, -, h⟩ := fst_of_mem_chain hc
  rw [h, hk]

theorem kind_flatMap {α : Type} {l : List α} {f : α → List Cell} {k : ℕ}
    (h : ∀ a ∈ l, ∀ c ∈ f a, kind c.1 = k) : ∀ c ∈ l.flatMap f, kind c.1 = k := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
  exact h a ha c hc

theorem kind_clauseCells (m : ℕ) (cl : ℕ → Clause) :
    ∀ c ∈ clauseCells m cl, kind c.1 = 2 := by
  intro c hc
  simp only [clauseCells, List.mem_map] at hc
  obtain ⟨i, -, rfl⟩ := hc
  rfl

theorem mem_accCells {n k : ℕ} {c : Cell} (hc : c ∈ accCells n k) :
    c.1 = Node.acc k 0 ∨ ∃ i < n - 1, c.1 = Node.lor k (i + 1) ∨
      c.1 = Node.land k (i + 1) ∨ c.1 = Node.acc k (i + 1) := by
  simp only [accCells, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | ⟨i, hi, rfl | rfl | rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, hi, Or.inl rfl⟩
  · exact Or.inr ⟨i, hi, Or.inr (Or.inl rfl)⟩
  · exact Or.inr ⟨i, hi, Or.inr (Or.inr rfl)⟩

theorem kind_chainBlock (s n : ℕ) : ∀ c ∈ chainBlock s n, kind c.1 = 3 := by
  refine kind_flatMap fun k _ c hc => ?_
  rcases mem_accCells hc with h | ⟨i, -, h | h | h⟩ <;> rw [h] <;> rfl

theorem kind_indBlock (s n : ℕ) : ∀ c ∈ indBlock s n, kind c.1 = 4 :=
  kind_flatMap fun _ _ => kind_chain fun _ => rfl

theorem kind_groupBlock (s n : ℕ) : ∀ c ∈ groupBlock s n, kind c.1 = 5 := by
  refine kind_flatMap fun G _ c hc => ?_
  rcases List.mem_append.1 hc with hc | hc
  · exact kind_chain (name := Node.fst G) (fun _ => rfl) c hc
  · exact kind_chain (name := Node.snd G) (fun _ => rfl) c hc

theorem kind_hotBlock (s n : ℕ) : ∀ c ∈ hotBlock s n, kind c.1 = 6 :=
  kind_flatMap fun _ _ => kind_flatMap fun _ _ => kind_chain fun _ => rfl

theorem kind_selBlock (s n : ℕ) : ∀ c ∈ selBlock s n, kind c.1 = 7 := by
  refine kind_flatMap fun e _ => kind_flatMap fun G _ => kind_flatMap fun l _ c hc => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> rfl

theorem kind_vtxBlock (s : ℕ) : ∀ c ∈ vtxBlock s, kind c.1 = 8 := by
  refine kind_flatMap fun G _ => kind_flatMap fun l _ c hc => ?_
  simp only [List.mem_map] at hc
  obtain ⟨m, -, rfl⟩ := hc
  rfl

theorem kind_padCells (s n m : ℕ) : ∀ c ∈ padCells s n m, kind c.1 = 9 := by
  intro c hc
  unfold padCells at hc
  split_ifs at hc
  · simp only [List.mem_singleton] at hc
    subst hc
    rfl
  · simp at hc

theorem nodup_clauseCells (m : ℕ) (cl : ℕ → Clause) :
    ((clauseCells m cl).map Prod.fst).Nodup := by
  simp only [clauseCells, List.map_map, Function.comp_def, instr1_fst]
  exact List.nodup_range.map fun a b h => Node.chk.inj h

theorem nodup_accCells (n k : ℕ) : ((accCells n k).map Prod.fst).Nodup := by
  have hrest : (((List.range (n - 1)).flatMap fun i' =>
      [instr1 (Node.lor k (i' + 1)) (orD (Node.acc k i', true) (Node.var (i' + 1), true)),
        instr1 (Node.land k (i' + 1)) (andD (Node.acc k i', true) (Node.var (i' + 1), true)),
        (Node.acc k (i' + 1),
          [((Src.coef (i' + 1) k, true),
              Def.maj (Node.lor k (i' + 1), true) (Node.land k (i' + 1), false) zeroL),
            ((Src.coef (i' + 1) k, false), Def.copy (Node.acc k i', true) Node.mask)])]).map
        Prod.fst).Nodup := by
    refine nodup_outs_tag _ _ (fun v => idx2 v - 1) (fun i _ => by simp) fun i _ c hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [idx2]
  unfold accCells
  rw [List.map_cons, List.nodup_cons]
  refine ⟨fun h => ?_, hrest⟩
  rw [outs_flatMap] at h
  simp only [List.mem_flatMap, List.mem_range, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at h
  obtain ⟨i, -, h⟩ := h
  simp at h

theorem nodup_chainBlock (s n : ℕ) : ((chainBlock s n).map Prod.fst).Nodup := by
  refine nodup_outs_tag _ _ idx1 (fun k _ => nodup_accCells n k) fun k _ c hc => ?_
  rcases mem_accCells hc with h | ⟨i, -, h | h | h⟩ <;> rw [h] <;> rfl

theorem nodup_indBlock (s n : ℕ) : ((indBlock s n).map Prod.fst).Nodup := by
  refine nodup_outs_tag _ _ idx1
    (fun g _ => nodup_outs_chain _ _ fun r r' h => (Node.ind.inj h).2) fun g _ c hc => ?_
  obtain ⟨r, -, h⟩ := fst_of_mem_chain hc
  rw [h]
  rfl

theorem nodup_groupBlock (s n : ℕ) : ((groupBlock s n).map Prod.fst).Nodup := by
  refine nodup_outs_tag _ _ idx1 (fun G _ => ?_) fun G _ c hc => ?_
  · rw [List.map_append]
    refine (nodup_outs_chain _ _ fun r r' h => (Node.fst.inj h).2).append
      (nodup_outs_chain _ _ fun r r' h => (Node.snd.inj h).2) fun v hv hv' => ?_
    obtain ⟨r, -, rfl⟩ := mem_outs_chain.1 hv
    obtain ⟨r', -, h⟩ := mem_outs_chain.1 hv'
    exact Node.noConfusion h
  · rcases List.mem_append.1 hc with hc | hc <;>
    · obtain ⟨r, -, h⟩ := fst_of_mem_chain hc
      rw [h]
      rfl

theorem nodup_hotBlock (s n : ℕ) : ((hotBlock s n).map Prod.fst).Nodup := by
  refine nodup_outs_tag _ _ idx1 (fun e _ => ?_) fun e _ c hc => ?_
  · refine nodup_outs_tag _ _ idx2
      (fun l _ => nodup_outs_chain _ _ fun r r' h => (Node.hot.inj h).2.2) fun l _ c hc => ?_
    obtain ⟨r, -, h⟩ := fst_of_mem_chain hc
    rw [h]
    rfl
  · obtain ⟨l, -, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨r, -, h⟩ := fst_of_mem_chain hc
    rw [h]
    rfl

theorem nodup_selBlock (s n : ℕ) : ((selBlock s n).map Prod.fst).Nodup := by
  refine nodup_outs_tag _ _ idx1 (fun e _ => ?_) fun e _ c hc => ?_
  · refine nodup_outs_tag _ _ idx2 (fun G _ => ?_) fun G _ c hc => ?_
    · refine nodup_outs_tag _ _ idx3 (fun l _ => by simp) fun l _ c hc => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> rfl
    · obtain ⟨l, -, hc⟩ := List.mem_flatMap.1 hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> rfl
  · obtain ⟨G, -, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨l, -, hc⟩ := List.mem_flatMap.1 hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> rfl

theorem nodup_vtxBlock (s : ℕ) : ((vtxBlock s).map Prod.fst).Nodup := by
  refine nodup_outs_tag _ _ idx1 (fun G _ => ?_) fun G _ c hc => ?_
  · refine nodup_outs_tag _ _ idx2 (fun l _ => ?_) fun l _ c hc => ?_
    · simp only [List.map_map, Function.comp_def, instr1_fst]
      exact List.nodup_range.map fun a b h => (Node.vtx.inj h).2.2
    · simp only [List.mem_map] at hc
      obtain ⟨m, -, rfl⟩ := hc
      rfl
  · obtain ⟨l, -, hc⟩ := List.mem_flatMap.1 hc
    simp only [List.mem_map] at hc
    obtain ⟨m, -, rfl⟩ := hc
    rfl

theorem nodup_padCells (s n m : ℕ) : ((padCells s n m).map Prod.fst).Nodup := by
  unfold padCells
  split_ifs <;> simp

theorem nodup_kind_allCells (s n m : ℕ) (cl : ℕ → Clause) :
    ((allCells s n m cl).map Prod.fst).Nodup ∧ KindIn ((allCells s n m cl).map Prod.fst) 2 10 := by
  simp only [allCells, coreCells, List.map_append]
  have h1 := nodup_kind (by omega) (by omega) (nodup_clauseCells m cl) (nodup_chainBlock s n)
    (kindIn_outs (kind_clauseCells m cl)) (kindIn_outs (kind_chainBlock s n))
  have h2 := nodup_kind (by omega) (by omega) h1.1 (nodup_indBlock s n) h1.2
    (kindIn_outs (kind_indBlock s n))
  have h3 := nodup_kind (by omega) (by omega) h2.1 (nodup_groupBlock s n) h2.2
    (kindIn_outs (kind_groupBlock s n))
  have h4 := nodup_kind (by omega) (by omega) h3.1 (nodup_hotBlock s n) h3.2
    (kindIn_outs (kind_hotBlock s n))
  have h5 := nodup_kind (by omega) (by omega) h4.1 (nodup_selBlock s n) h4.2
    (kindIn_outs (kind_selBlock s n))
  have h6 := nodup_kind (by omega) (by omega) h5.1 (nodup_vtxBlock s) h5.2
    (kindIn_outs (kind_vtxBlock s))
  exact nodup_kind (by omega) (by omega) h6.1 (nodup_padCells s n m) h6.2
    (kindIn_outs (kind_padCells s n m))

theorem nodup_nodeList (s n : ℕ) (G : CNF) : (nodeList s n G).Nodup := by
  have hv : ((List.range n).map Node.var).Nodup :=
    List.nodup_range.map fun a b h => Node.var.inj h
  have kv : KindIn ((List.range n).map Node.var) 0 1 := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
    exact ⟨le_refl _, by simp [kind]⟩
  have km : KindIn [Node.mask] 1 2 := by
    intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    exact ⟨le_refl _, by simp [kind]⟩
  have h1 := nodup_kind (by omega) (by omega) hv (List.nodup_singleton _) kv km
  have h2 := nodup_kind_allCells s n G.length (clauseOf G)
  exact (nodup_kind (by omega) (by omega) h1.1 h2.1 h1.2 h2.2).1

theorem kind_outs_ge {s n m : ℕ} {cl : ℕ → Clause} {v : Node}
    (hv : v ∈ (allCells s n m cl).map Prod.fst) : 2 ≤ kind v :=
  ((nodup_kind_allCells s n m cl).2 v hv).1

end B0016
