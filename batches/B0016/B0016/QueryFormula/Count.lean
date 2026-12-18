module

public import B0016.QueryFormula.Shape

@[expose] public section

namespace B0016

open B0016.Statements

theorem sum_range_const (k c : ℕ) : ((List.range k).map fun _ => c).sum = k * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

theorem sum_range_ite (K c : ℕ) :
    ((List.range K).map fun G => if c = G then 1 else 0).sum = if c < K then 1 else 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split_ifs <;> omega

theorem sum_map_add_nat (l : List ℕ) (f g : ℕ → ℕ) :
    (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem sum_map_le_nat {l : List ℕ} {f g : ℕ → ℕ} (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem sum_filter_length (K : ℕ) (f : ℕ → ℕ) (l : List ℕ) (h : ∀ g ∈ l, f g < K) :
    ((List.range K).map fun G => (l.filter fun g => f g = G).length).sum = l.length := by
  induction l with
  | nil =>
    simp only [List.filter_nil, List.length_nil]
    rw [sum_range_const, Nat.mul_zero]
  | cons a l ih =>
    have e : ∀ G, ((a :: l).filter fun g => f g = G).length =
        (l.filter fun g => f g = G).length + if f a = G then 1 else 0 := by
      intro G
      by_cases hG : f a = G <;> simp [hG]
    simp only [e]
    rw [sum_map_add_nat, ih (fun g hg => h g (List.mem_cons_of_mem _ hg)), sum_range_ite,
      List.length_cons]
    simp [h a List.mem_cons_self]

theorem length_flatMap_range {α : Type} (k c : ℕ) (f : ℕ → List α)
    (h : ∀ i < k, (f i).length = c) : ((List.range k).flatMap f).length = k * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append,
      ih fun i hi => h i (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h k (by omega)]
    ring

theorem length_chainCells (name : ℕ → Node) (op : NLit → NLit → Def) (l : List NLit) :
    (chainCells name op l).length = l.length - 1 := by
  simp [chainCells]

theorem length_accCells (n k : ℕ) : (accCells n k).length = 1 + (n - 1) * 3 := by
  rw [accCells, List.length_cons, length_flatMap_range (n - 1) 3 _ fun _ _ => rfl]
  omega

theorem length_clauseCells (m : ℕ) (cl : ℕ → Clause) : (clauseCells m cl).length = m := by
  simp [clauseCells]

theorem length_chainBlock (s n : ℕ) :
    (chainBlock s n).length = deg s * (1 + (n - 1) * 3) := by
  rw [chainBlock]
  exact length_flatMap_range _ _ _ fun k _ => length_accCells n k

theorem length_indBlock (s n : ℕ) :
    (indBlock s n).length = 2 ^ (2 * s - 1) * (2 * s - 1 - 1) := by
  rw [indBlock]
  exact length_flatMap_range _ _ _ fun g _ => by rw [length_chainCells, length_indLits]

theorem length_hotBlock (s n : ℕ) : (hotBlock s n).length = 4 * (side s * (s - 1)) := by
  rw [hotBlock]
  exact length_flatMap_range _ _ _ fun e _ => length_flatMap_range _ _ _ fun l _ => by
    rw [length_chainCells]
    simp [hotLits]

theorem length_selBlock (s n : ℕ) :
    (selBlock s n).length = 2 * ((side s + 1) * (side s * 3)) := by
  rw [selBlock]
  exact length_flatMap_range _ _ _ fun e _ => length_flatMap_range _ _ _ fun G _ =>
    length_flatMap_range _ _ _ fun l _ => rfl

theorem length_vtxBlock (s : ℕ) :
    (vtxBlock s).length = (side s + 1) * (side s * side s) := by
  rw [vtxBlock]
  exact length_flatMap_range _ _ _ fun G _ => length_flatMap_range _ _ _ fun l _ => by simp

theorem length_groupBlock_le (s n : ℕ) : (groupBlock s n).length ≤ 2 * 2 ^ (2 * s - 1) := by
  rw [groupBlock, List.length_flatMap]
  calc _ ≤ ((List.range (side s + 1)).map fun G =>
        ((List.range (2 ^ (2 * s - 1))).filter fun g => pairA (side s) g = G).length +
        ((List.range (2 ^ (2 * s - 1))).filter fun g => pairB (side s) g = G).length).sum := by
        refine sum_map_le_nat fun G _ => ?_
        rw [List.length_append, length_chainCells, length_chainCells]
        simp only [fstLits, sndLits, List.length_map]
        omega
    _ = 2 * 2 ^ (2 * s - 1) := by
        rw [sum_map_add_nat,
          sum_filter_length _ (pairA (side s)) _ fun g _ => Nat.mod_lt _ (Nat.succ_pos _),
          sum_filter_length _ (pairB (side s)) _ fun g _ => Nat.mod_lt _ (Nat.succ_pos _),
          List.length_range]
        ring

theorem length_padCells_le (s n m : ℕ) : (padCells s n m).length ≤ 1 := by
  unfold padCells
  split_ifs <;> simp

theorem length_coreCells (s n m : ℕ) (cl : ℕ → Clause) :
    (coreCells s n m cl).length =
      m + deg s * (1 + (n - 1) * 3) + 2 ^ (2 * s - 1) * (2 * s - 1 - 1) +
        (groupBlock s n).length + 4 * (side s * (s - 1)) +
        2 * ((side s + 1) * (side s * 3)) + (side s + 1) * (side s * side s) := by
  simp only [coreCells, List.length_append, length_clauseCells, length_chainBlock,
    length_indBlock, length_hotBlock, length_selBlock, length_vtxBlock]

theorem qfVars_odd (s n m : ℕ) : qfVars s n m % 2 = 1 := by
  unfold qfVars padCells
  split_ifs with h
  · simp only [List.length_singleton]
    omega
  · simp only [List.length_nil]
    omega

theorem two_pow_three_mul (s : ℕ) : 2 ^ (3 * s) = side s * side s * side s := by
  rw [show 3 * s = s + s + s by omega, pow_add, pow_add]
  rfl

theorem two_pow_two_mul (s : ℕ) : 2 ^ (2 * s) = side s * side s := by
  rw [two_mul, pow_add]
  rfl

theorem qfVars_ge (s n m : ℕ) : 2 ^ (3 * s) ≤ qfVars s n m := by
  rw [qfVars, length_coreCells, two_pow_three_mul]
  have hv : side s * side s * side s ≤ (side s + 1) * (side s * side s) := by
    calc side s * side s * side s = side s * (side s * side s) := by ring
      _ ≤ (side s + 1) * (side s * side s) := Nat.mul_le_mul (Nat.le_succ _) le_rfl
  omega

theorem qfVars_le (s n m : ℕ) :
    qfVars s n m ≤ 2 ^ (3 * s) + 32 * 2 ^ (2 * s) * s ^ 2 + 32 * (n * s + m + n + 1) := by
  rw [qfVars, length_coreCells, two_pow_three_mul, two_pow_two_mul]
  have h1 : 1 ≤ side s := side_pos s
  have hM : 2 ^ (2 * s - 1) ≤ side s * side s := by
    rw [← two_pow_two_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hss : s ≤ s ^ 2 := by
    rw [sq]
    exact Nat.le_mul_self s
  have a1 : deg s * (1 + (n - 1) * 3) ≤ 6 * s + 18 * (n * s) := by
    calc deg s * (1 + (n - 1) * 3) ≤ (6 * s) * (1 + 3 * n) :=
          Nat.mul_le_mul (by unfold deg; omega) (by omega)
      _ = 6 * s + 18 * (n * s) := by ring
  have a2 : 2 ^ (2 * s - 1) * (2 * s - 1 - 1) ≤ 2 * s * (side s * side s) := by
    calc 2 ^ (2 * s - 1) * (2 * s - 1 - 1) ≤ (side s * side s) * (2 * s) :=
          Nat.mul_le_mul hM (by omega)
      _ = 2 * s * (side s * side s) := by ring
  have hg : (groupBlock s n).length ≤ 2 * (side s * side s) :=
    (length_groupBlock_le s n).trans (by omega)
  have a3 : 4 * (side s * (s - 1)) ≤ 4 * s * (side s * side s) := by
    calc 4 * (side s * (s - 1)) ≤ 4 * ((side s * side s) * s) :=
          Nat.mul_le_mul le_rfl (Nat.mul_le_mul (Nat.le_mul_self _) (Nat.sub_le s 1))
      _ = 4 * s * (side s * side s) := by ring
  have hp := length_padCells_le s n m
  have hYY : side s ≤ side s * side s := Nat.le_mul_self _
  have a4 : side s * side s * s ≤ side s * side s * s ^ 2 := Nat.mul_le_mul le_rfl hss
  have a5 : side s * side s ≤ side s * side s * s ^ 2 + 1 := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [side]
    · have : side s * side s * 1 ≤ side s * side s * s ^ 2 :=
        Nat.mul_le_mul le_rfl (Nat.one_le_pow _ _ hs)
      omega
  have a6 : s ≤ side s * side s * s ^ 2 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul h1 h1) hss
    omega
  have z1 := Nat.zero_le (n * s)
  have z2 := Nat.zero_le (side s * side s * s ^ 2)
  linarith

def AllInstr (cs : List Cell) : Prop := ∀ c ∈ cs, ∀ a ∈ c.2, a.1 = always

theorem allInstr_of {cs : List Cell} (h : ∀ c ∈ cs, ∃ o df, c = instr1 o df) : AllInstr cs := by
  intro c hc a ha
  obtain ⟨o, df, rfl⟩ := h c hc
  simp only [instr1_snd, List.mem_singleton] at ha
  subst ha
  rfl

theorem allInstr_append {cs cs' : List Cell} (h : AllInstr cs) (h' : AllInstr cs') :
    AllInstr (cs ++ cs') := fun c hc => (List.mem_append.1 hc).elim (h c) (h' c)

theorem allInstr_flatMap {α : Type} {l : List α} {f : α → List Cell}
    (h : ∀ a ∈ l, AllInstr (f a)) : AllInstr (l.flatMap f) := fun c hc => by
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
  exact h a ha c hc

theorem allInstr_chain (name : ℕ → Node) (op : NLit → NLit → Def) (l : List NLit) :
    AllInstr (chainCells name op l) := allInstr_of fun c hc => by
  simp only [chainCells, List.mem_map] at hc
  obtain ⟨r, -, rfl⟩ := hc
  exact ⟨_, _, rfl⟩

theorem allInstr_clauseCells (m : ℕ) (cl : ℕ → Clause) : AllInstr (clauseCells m cl) :=
  allInstr_of fun c hc => by
    simp only [clauseCells, List.mem_map] at hc
    obtain ⟨r, -, rfl⟩ := hc
    exact ⟨_, _, rfl⟩

theorem allInstr_indBlock (s n : ℕ) : AllInstr (indBlock s n) :=
  allInstr_flatMap fun _ _ => allInstr_chain _ _ _

theorem allInstr_groupBlock (s n : ℕ) : AllInstr (groupBlock s n) :=
  allInstr_flatMap fun _ _ => allInstr_append (allInstr_chain _ _ _) (allInstr_chain _ _ _)

theorem allInstr_hotBlock (s n : ℕ) : AllInstr (hotBlock s n) :=
  allInstr_flatMap fun _ _ => allInstr_flatMap fun _ _ => allInstr_chain _ _ _

theorem allInstr_selBlock (s n : ℕ) : AllInstr (selBlock s n) :=
  allInstr_flatMap fun _ _ => allInstr_flatMap fun _ _ => allInstr_flatMap fun _ _ =>
    allInstr_of fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

theorem allInstr_vtxBlock (s : ℕ) : AllInstr (vtxBlock s) :=
  allInstr_flatMap fun _ _ => allInstr_flatMap fun _ _ => allInstr_of fun c hc => by
    simp only [List.mem_map] at hc
    obtain ⟨m, -, rfl⟩ := hc
    exact ⟨_, _, rfl⟩

theorem allInstr_padCells (s n m : ℕ) : AllInstr (padCells s n m) := by
  unfold padCells
  split_ifs
  · exact allInstr_of fun c hc => ⟨_, _, List.mem_singleton.1 hc⟩
  · exact allInstr_of fun c hc => by simp at hc

theorem chainBlock_guard {s n : ℕ} : ∀ c ∈ chainBlock s n, ∀ a ∈ c.2,
    a.1 = always ∨ ∃ i k b, a.1 = (Src.coef i k, b) ∧ (i = 0 ∨ i < n) ∧ k < deg s := by
  intro c hc a ha
  simp only [chainBlock, accCells, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨k, hk, hc⟩ := hc
  rcases hc with rfl | ⟨i, hi, rfl | rfl | rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inr ⟨0, k, true, rfl, Or.inl rfl, hk⟩
    · exact Or.inr ⟨0, k, false, rfl, Or.inl rfl, hk⟩
  · simp only [instr1_snd, List.mem_singleton] at ha
    subst ha
    exact Or.inl rfl
  · simp only [instr1_snd, List.mem_singleton] at ha
    subst ha
    exact Or.inl rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inr ⟨i + 1, k, true, rfl, Or.inr (by omega), hk⟩
    · exact Or.inr ⟨i + 1, k, false, rfl, Or.inr (by omega), hk⟩

theorem cell_guard {s n m : ℕ} {cl : ℕ → Clause} : ∀ c ∈ allCells s n m cl, ∀ a ∈ c.2,
    a.1 = always ∨ ∃ i k b, a.1 = (Src.coef i k, b) ∧ (i = 0 ∨ i < n) ∧ k < deg s := by
  intro c hc a ha
  simp only [allCells, coreCells, List.mem_append, or_assoc] at hc
  rcases hc with h | h | h | h | h | h | h | h
  · exact Or.inl (allInstr_clauseCells m cl c h a ha)
  · exact chainBlock_guard c h a ha
  · exact Or.inl (allInstr_indBlock s n c h a ha)
  · exact Or.inl (allInstr_groupBlock s n c h a ha)
  · exact Or.inl (allInstr_hotBlock s n c h a ha)
  · exact Or.inl (allInstr_selBlock s n c h a ha)
  · exact Or.inl (allInstr_vtxBlock s c h a ha)
  · exact Or.inl (allInstr_padCells s n m c h a ha)

def GuardOk (s n p : ℕ) : Guard → Prop
  | (Src.one, b) => b = true
  | (Src.coef i k, _) => i < n ∧ k < deg s
  | (Src.pin i, _) => i < p
  | (Src.tab j, _) => j < 2 ^ deg s

theorem qfBody_guardOk {s n : ℕ} (G : CNF) (pins : List ℕ) (hn : 1 ≤ n) :
    ∀ e ∈ qfBody s n G pins, GuardOk s n pins.length e.2 := by
  intro e he
  simp only [qfBody, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  simp only [symBody, List.mem_append] at he'
  rcases he' with ((h | h) | h) | h
  · obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 h
    simp only [cellBody, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a, ha, cl, -, rfl⟩ := h
    rcases cell_guard c hc a ha with h | ⟨i, k, b, h, hi, hk⟩
    · rw [h]
      exact (show true = true from rfl)
    · rw [h]
      exact (show i < n ∧ k < deg s from ⟨by omega, hk⟩)
  · simp only [checkBody, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at h
    obtain ⟨c, -, rfl | rfl⟩ := h <;> exact (show true = true from rfl)
  · simp only [pinBody, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map] at h
    obtain ⟨k, hk, ⟨cl, -, rfl⟩ | ⟨cl, -, rfl⟩⟩ := h <;> exact (show k < pins.length from hk)
  · simp only [tableBody, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at h
    obtain ⟨j, hj, rfl | rfl⟩ := h <;> exact (show j < 2 ^ deg s from hj)

end B0016
