module

public import B0016.QueryFormula.Shape

@[expose] public section

namespace B0016

open B0016.Statements

def CellsHold (env : Node → Bool) (ev : Guard → Bool) (cs : List Cell) : Prop :=
  ∀ c ∈ cs, gholds env ev (cellBody c) = true

def Labels (s n : ℕ) (env : Node → Bool) (J : ℕ) : Prop :=
  ∀ k < deg s, env (Node.acc k (n - 1)) = (J.testBit k ^^ env Node.mask)

def off (s e J : ℕ) : ℕ := J / 2 ^ (2 * s - 1 + e * s) % side s

def onEdge (s J : ℕ) (v : Node) : Bool := v == endA s J || v == endB s J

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

theorem labels_bitsNat {s n : ℕ} {env : Node → Bool} {t : Bits (deg s)}
    (h : ∀ k : Fin (deg s), env (Node.acc k.val (n - 1)) = (t k ^^ env Node.mask)) :
    Labels s n env (bitsNat t) := by
  intro k hk
  rw [testBit_bitsNat]
  unfold ext
  rw [dite_eq_left hk]
  exact h ⟨k, hk⟩

theorem foldl_and (l : List Bool) (b : Bool) : l.foldl (· && ·) b = (b && l.all id) := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih => simp [ih, Bool.and_assoc]

theorem foldl_or (l : List Bool) (b : Bool) : l.foldl (· || ·) b = (b || l.any id) := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih => simp [ih, Bool.or_assoc]

theorem chain_node {env : Node → Bool} {ev : Guard → Bool} (hev : ev always = true)
    (name : ℕ → Node) (op : NLit → NLit → Def) (f : Bool → Bool → Bool) (b : Bool)
    (hop : ∀ (x y : NLit) (A B : Bool), nval env x = (A ^^ env Node.mask) →
      nval env y = (B ^^ env Node.mask) → defVal env (op x y) = (f A B ^^ env Node.mask))
    (hf : ∀ A, f b A = A) (L : List NLit) (vals : List Bool) (hlen : vals.length = L.length)
    (hL : ∀ i < L.length, nval env (L.getD i zeroL) = (vals.getD i false ^^ env Node.mask))
    (hc : CellsHold env ev (chainCells name op L)) :
    ∀ r, r + 1 < L.length →
      env (name r) = ((vals.take (r + 2)).foldl f b ^^ env Node.mask) := by
  have cell : ∀ r, r + 1 < L.length → env (name r) =
      defVal env (op (if r = 0 then L.getD 0 zeroL else (name (r - 1), true))
        (L.getD (r + 1) zeroL)) := by
    intro r hr
    have h := hc (instr1 (name r)
      (op (if r = 0 then L.getD 0 zeroL else (name (r - 1), true)) (L.getD (r + 1) zeroL)))
      (List.mem_map.2 ⟨r, List.mem_range.2 (by omega), rfl⟩)
    rwa [gholds_instr1 env ev hev, beq_iff_eq] at h
  intro r
  induction r with
  | zero =>
    intro hr
    rw [cell 0 hr, ite_eq_left rfl, hop _ _ _ _ (hL 0 (by omega)) (hL 1 hr)]
    rcases vals with _ | ⟨v₀, _ | ⟨v₁, rest⟩⟩
    · simp only [List.length_nil] at hlen
      omega
    · simp only [List.length_cons, List.length_nil] at hlen
      omega
    · simp [hf]
  | succ r ih =>
    intro hr
    have hv : r + 2 < vals.length := by omega
    have e := cell (r + 1) hr
    rw [ite_eq_right (Nat.add_one_ne_zero r), Nat.add_sub_cancel,
      show r + 1 + 1 = r + 2 from rfl] at e
    rw [e, hop (name r, true) (L.getD (r + 2) zeroL) ((vals.take (r + 2)).foldl f b)
        (vals.getD (r + 2) false) ((nval_true env _).trans (ih (by omega)))
        (hL (r + 2) (by omega)),
      show r + 1 + 2 = r + 2 + 1 by omega, List.take_add_one (i := r + 2),
      List.getElem?_eq_getElem hv,
      List.getD_eq_getElem _ _ hv]
    simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem chain_fold {env : Node → Bool} {ev : Guard → Bool} (hev : ev always = true)
    (name : ℕ → Node) (op : NLit → NLit → Def) (f : Bool → Bool → Bool) (u : NLit) (b : Bool)
    (hop : ∀ (x y : NLit) (A B : Bool), nval env x = (A ^^ env Node.mask) →
      nval env y = (B ^^ env Node.mask) → defVal env (op x y) = (f A B ^^ env Node.mask))
    (hf : ∀ A, f b A = A) (hu : nval env u = (b ^^ env Node.mask)) (L : List NLit)
    (vals : List Bool) (hlen : vals.length = L.length)
    (hL : ∀ i < L.length, nval env (L.getD i zeroL) = (vals.getD i false ^^ env Node.mask))
    (hc : CellsHold env ev (chainCells name op L)) :
    nval env (chainOut name u L) = (vals.foldl f b ^^ env Node.mask) := by
  have step := chain_node hev name op f b hop hf L vals hlen hL hc
  rcases L with _ | ⟨a, _ | ⟨a', t⟩⟩
  · simp only [List.length_nil] at hlen
    rw [List.eq_nil_of_length_eq_zero hlen]
    exact hu
  · rcases vals with _ | ⟨v, _ | ⟨v', w⟩⟩
    · simp only [List.length_cons, List.length_nil] at hlen
      omega
    · have h0 := hL 0 (by simp)
      simp only [List.getD_cons_zero] at h0
      show nval env a = (f b v ^^ env Node.mask)
      rw [hf]
      exact h0
    · simp only [List.length_cons, List.length_nil] at hlen
      omega
  · rw [chainOut_long (by simp), nval_true, step _ (by simp only [List.length_cons]; omega),
      show (a :: a' :: t).length - 2 + 2 = (a :: a' :: t).length by
        simp only [List.length_cons]; omega,
      List.take_of_length_le hlen.le]

theorem chain_and {env : Node → Bool} {ev : Guard → Bool} (hev : ev always = true)
    (name : ℕ → Node) (L : List NLit) (vals : List Bool) (hlen : vals.length = L.length)
    (hL : ∀ i < L.length, nval env (L.getD i zeroL) = (vals.getD i false ^^ env Node.mask))
    (hc : CellsHold env ev (chainCells name andD L)) :
    nval env (chainOut name oneL L) = (vals.all id ^^ env Node.mask) := by
  rw [chain_fold hev name andD (· && ·) oneL true
    (fun _ _ _ _ hx hy => defVal_andD_mask hx hy) (fun A => Bool.true_and A)
    (nval_oneL_mask env) L vals hlen hL hc, foldl_and, Bool.true_and]

theorem chain_or {env : Node → Bool} {ev : Guard → Bool} (hev : ev always = true)
    (name : ℕ → Node) (L : List NLit) (vals : List Bool) (hlen : vals.length = L.length)
    (hL : ∀ i < L.length, nval env (L.getD i zeroL) = (vals.getD i false ^^ env Node.mask))
    (hc : CellsHold env ev (chainCells name orD L)) :
    nval env (chainOut name zeroL L) = (vals.any id ^^ env Node.mask) := by
  rw [chain_fold hev name orD (· || ·) zeroL false
    (fun _ _ _ _ hx hy => defVal_orD_mask hx hy) (fun A => Bool.false_or A)
    (nval_zeroL_mask env) L vals hlen hL hc, foldl_or, Bool.false_or]

theorem getD_map_of_lt {α β : Type} (l : List α) (F : α → β) (d : β) {i : ℕ}
    (hi : i < l.length) : (l.map F).getD i d = F l[i] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

theorem all_testBit (x y w : ℕ) (hy : y < 2 ^ w) :
    ((List.range w).all fun k => x.testBit k == y.testBit k) = (x % 2 ^ w == y) := by
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < w
    · rw [decide_eq_true hi, Bool.true_and, h i hi]
    · rw [decide_eq_false hi, Bool.false_and,
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num)
          (by omega)))]
  · intro h i hi
    rw [← h, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]

theorem testBit_off (s e J r : ℕ) :
    (off s e J).testBit r = (decide (r < s) && J.testBit (r + (2 * s - 1 + e * s))) := by
  unfold off side
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]

theorem nval_labelL {s n : ℕ} {env : Node → Bool} {J : ℕ} (hL : Labels s n env J) {k : ℕ}
    (hk : k < deg s) (b : Bool) :
    nval env (labelL n k b) = ((J.testBit k == b) ^^ env Node.mask) :=
  nval_mask env _ b _ _ (hL k hk)

theorem mem_allCells {s n m : ℕ} {cl : ℕ → Clause} {c : Cell}
    (h : c ∈ indBlock s n ∨ c ∈ groupBlock s n ∨ c ∈ hotBlock s n ∨ c ∈ selBlock s n ∨
      c ∈ vtxBlock s) : c ∈ allCells s n m cl := by
  simp only [allCells, coreCells, List.mem_append]
  rcases h with h | h | h | h | h <;> simp [h]

theorem ind_val {s n m : ℕ} {cl : ℕ → Clause} {env : Node → Bool} {ev : Guard → Bool}
    {J : ℕ} (hev : ev always = true) (hc : CellsHold env ev (allCells s n m cl))
    (hL : Labels s n env J) {g : ℕ} (hg : g < 2 ^ (2 * s - 1)) :
    nval env (indOut s n g) = ((J % 2 ^ (2 * s - 1) == g) ^^ env Node.mask) := by
  rw [indOut, chain_and hev (Node.ind g) (indLits s n g)
    ((List.range (2 * s - 1)).map fun k => J.testBit k == g.testBit k)
    (by simp [length_indLits]) ?_ ?_, List.all_map, Function.id_comp, all_testBit J g _ hg]
  · intro i hi
    rw [length_indLits] at hi
    simp only [indLits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    exact nval_labelL hL (by unfold deg; omega) _
  · exact fun c h => hc c (mem_allCells (Or.inl (List.mem_flatMap.2
      ⟨g, List.mem_range.2 hg, h⟩)))

theorem fst_val {s n m : ℕ} {cl : ℕ → Clause} {env : Node → Bool} {ev : Guard → Bool}
    {J : ℕ} (hev : ev always = true) (hc : CellsHold env ev (allCells s n m cl))
    (hL : Labels s n env J) {G : ℕ} (hG : G < side s + 1) :
    nval env (fstOut s n G) =
      ((pairA (side s) (J % 2 ^ (2 * s - 1)) == G) ^^ env Node.mask) := by
  have hgs : ∀ g ∈ (List.range (2 ^ (2 * s - 1))).filter (fun g => pairA (side s) g = G),
      g < 2 ^ (2 * s - 1) := fun g hg => List.mem_range.1 (List.mem_filter.1 hg).1
  rw [fstOut, chain_or hev (Node.fst G) (fstLits s n G)
    (((List.range (2 ^ (2 * s - 1))).filter fun g => pairA (side s) g = G).map
      fun g => J % 2 ^ (2 * s - 1) == g) (by simp [fstLits]) ?_ ?_]
  · congr 1
    apply Bool.eq_iff_iff.2
    rw [List.any_map, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨x, hx, he⟩
      have hp := (List.mem_filter.1 hx).2
      simp only [Function.comp_apply, id_eq, beq_iff_eq] at he
      simp only [decide_eq_true_eq] at hp
      rw [he]
      exact hp
    · intro h
      refine ⟨J % 2 ^ (2 * s - 1), List.mem_filter.2 ⟨List.mem_range.2
        (Nat.mod_lt _ (Nat.two_pow_pos _)), by simpa using h⟩, by simp⟩
  · intro i hi
    have hi' : i < ((List.range (2 ^ (2 * s - 1))).filter
        fun g => pairA (side s) g = G).length := by simpa [fstLits] using hi
    rw [fstLits, getD_map_of_lt _ _ _ hi', getD_map_of_lt _ _ _ hi']
    exact ind_val hev hc hL (hgs _ (List.getElem_mem hi'))
  · exact fun c h => hc c (mem_allCells (Or.inr (Or.inl (List.mem_flatMap.2
      ⟨G, List.mem_range.2 hG, List.mem_append.2 (Or.inl h)⟩))))

theorem snd_val {s n m : ℕ} {cl : ℕ → Clause} {env : Node → Bool} {ev : Guard → Bool}
    {J : ℕ} (hev : ev always = true) (hc : CellsHold env ev (allCells s n m cl))
    (hL : Labels s n env J) {G : ℕ} (hG : G < side s + 1) :
    nval env (sndOut s n G) =
      ((pairB (side s) (J % 2 ^ (2 * s - 1)) == G) ^^ env Node.mask) := by
  have hgs : ∀ g ∈ (List.range (2 ^ (2 * s - 1))).filter (fun g => pairB (side s) g = G),
      g < 2 ^ (2 * s - 1) := fun g hg => List.mem_range.1 (List.mem_filter.1 hg).1
  rw [sndOut, chain_or hev (Node.snd G) (sndLits s n G)
    (((List.range (2 ^ (2 * s - 1))).filter fun g => pairB (side s) g = G).map
      fun g => J % 2 ^ (2 * s - 1) == g) (by simp [sndLits]) ?_ ?_]
  · congr 1
    apply Bool.eq_iff_iff.2
    rw [List.any_map, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨x, hx, he⟩
      have hp := (List.mem_filter.1 hx).2
      simp only [Function.comp_apply, id_eq, beq_iff_eq] at he
      simp only [decide_eq_true_eq] at hp
      rw [he]
      exact hp
    · intro h
      refine ⟨J % 2 ^ (2 * s - 1), List.mem_filter.2 ⟨List.mem_range.2
        (Nat.mod_lt _ (Nat.two_pow_pos _)), by simpa using h⟩, by simp⟩
  · intro i hi
    have hi' : i < ((List.range (2 ^ (2 * s - 1))).filter
        fun g => pairB (side s) g = G).length := by simpa [sndLits] using hi
    rw [sndLits, getD_map_of_lt _ _ _ hi', getD_map_of_lt _ _ _ hi']
    exact ind_val hev hc hL (hgs _ (List.getElem_mem hi'))
  · exact fun c h => hc c (mem_allCells (Or.inr (Or.inl (List.mem_flatMap.2
      ⟨G, List.mem_range.2 hG, List.mem_append.2 (Or.inr h)⟩))))

theorem hot_val {s n m : ℕ} {cl : ℕ → Clause} {env : Node → Bool} {ev : Guard → Bool}
    {J : ℕ} (hev : ev always = true) (hc : CellsHold env ev (allCells s n m cl))
    (hL : Labels s n env J) {e l : ℕ} (he : e < 4) (hl : l < side s) :
    nval env (hotOut s n e l) = ((off s e J == l) ^^ env Node.mask) := by
  rw [hotOut, chain_and hev (Node.hot e l) (hotLits s n e l)
    ((List.range s).map fun r => J.testBit (2 * s - 1 + e * s + r) == l.testBit r)
    (by simp [hotLits]) ?_ ?_]
  · congr 1
    rw [List.all_map, Function.id_comp]
    unfold off side
    rw [← all_testBit _ _ _ hl]
    congr 1
    funext r
    rw [Nat.testBit_div_two_pow, Nat.add_comm r]
  · intro i hi
    have hi' : i < s := by simpa [hotLits] using hi
    simp only [hotLits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
      Option.map_some, Option.getD_some]
    have h3 : e * s ≤ 3 * s := Nat.mul_le_mul_right s (by omega)
    exact nval_labelL hL (by unfold deg; omega) _
  · exact fun c h => hc c (mem_allCells (Or.inr (Or.inr (Or.inl (List.mem_flatMap.2
      ⟨e, List.mem_range.2 he, List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, h⟩⟩)))))

theorem sel_val {s n m : ℕ} {cl : ℕ → Clause} {env : Node → Bool} {ev : Guard → Bool}
    {J : ℕ} (hev : ev always = true) (hc : CellsHold env ev (allCells s n m cl))
    (hL : Labels s n env J) {e G l : ℕ} (he : e < 2) (hG : G < side s + 1) (hl : l < side s) :
    env (Node.sel e G l 2) =
      ((((pairA (side s) (J % 2 ^ (2 * s - 1)) == G) && (off s e J == l)) ||
        ((pairB (side s) (J % 2 ^ (2 * s - 1)) == G) && (off s (e + 2) J == l))) ^^
          env Node.mask) := by
  have cell : ∀ c ∈ [instr1 (Node.sel e G l 0) (andD (fstOut s n G) (hotOut s n e l)),
      instr1 (Node.sel e G l 1) (andD (sndOut s n G) (hotOut s n (e + 2) l)),
      instr1 (Node.sel e G l 2) (orD (Node.sel e G l 0, true) (Node.sel e G l 1, true))],
      gholds env ev (cellBody c) = true := fun c h =>
    hc c (mem_allCells (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_flatMap.2
      ⟨e, List.mem_range.2 he, List.mem_flatMap.2 ⟨G, List.mem_range.2 hG,
        List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, h⟩⟩⟩))))))
  have h0 := cell (instr1 (Node.sel e G l 0) (andD (fstOut s n G) (hotOut s n e l))) (by simp)
  have h1 := cell (instr1 (Node.sel e G l 1) (andD (sndOut s n G) (hotOut s n (e + 2) l)))
    (by simp)
  have h2 := cell (instr1 (Node.sel e G l 2)
    (orD (Node.sel e G l 0, true) (Node.sel e G l 1, true))) (by simp)
  rw [gholds_instr1 env ev hev, beq_iff_eq] at h0 h1 h2
  rw [defVal_andD_mask (fst_val hev hc hL hG) (hot_val hev hc hL (by omega) hl)] at h0
  rw [defVal_andD_mask (snd_val hev hc hL hG) (hot_val hev hc hL (by omega) hl)] at h1
  rw [h2, defVal_orD_mask ((nval_true env _).trans h0) ((nval_true env _).trans h1)]

theorem low_lt (s J : ℕ) : J % 2 ^ (2 * s - 1) < side s * (side s + 1) := by
  have h1 : J % 2 ^ (2 * s - 1) < 2 ^ (2 * s - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : 2 ^ (2 * s - 1) ≤ side s * side s := by
    unfold side
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : side s * side s ≤ side s * (side s + 1) := Nat.mul_le_mul_left _ (by omega)
  exact lt_of_lt_of_le h1 (h2.trans h3)

theorem endA_eq {s : ℕ} (hs : 1 ≤ s) (J : ℕ) :
    endA s J = Node.vtx (pairA (side s) (J % 2 ^ (2 * s - 1))) (off s 0 J) (off s 1 J) := by
  unfold endA off
  rw [show 2 * s - 1 + 0 * s = 2 * s - 1 by omega, show 2 * s - 1 + 1 * s = 3 * s - 1 by omega]

theorem endB_eq {s : ℕ} (hs : 1 ≤ s) (J : ℕ) :
    endB s J = Node.vtx (pairB (side s) (J % 2 ^ (2 * s - 1))) (off s 2 J) (off s 3 J) := by
  unfold endB off
  rw [show 2 * s - 1 + 2 * s = 4 * s - 1 by omega, show 2 * s - 1 + 3 * s = 5 * s - 1 by omega]

theorem onEdge_vtx {s : ℕ} (hs : 1 ≤ s) (J G a b : ℕ) :
    onEdge s J (Node.vtx G a b) =
      ((((pairA (side s) (J % 2 ^ (2 * s - 1)) == G) && (off s 0 J == a)) ||
          ((pairB (side s) (J % 2 ^ (2 * s - 1)) == G) && (off s 2 J == a))) &&
        (((pairA (side s) (J % 2 ^ (2 * s - 1)) == G) && (off s 1 J == b)) ||
          ((pairB (side s) (J % 2 ^ (2 * s - 1)) == G) && (off s 3 J == b)))) := by
  have hne := pairA_ne_pairB (low_lt s J)
  rw [onEdge, endA_eq hs, endB_eq hs]
  apply Bool.eq_iff_iff.2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Node.vtx.injEq]
  constructor <;> intro h <;> omega

theorem vtx_val {s n m : ℕ} {cl : ℕ → Clause} {env : Node → Bool} {ev : Guard → Bool}
    {J : ℕ} (hs : 1 ≤ s) (hev : ev always = true) (hc : CellsHold env ev (allCells s n m cl))
    (hL : Labels s n env J) {G a b : ℕ} (hG : G < side s + 1) (ha : a < side s)
    (hb : b < side s) :
    env (Node.vtx G a b) = (onEdge s J (Node.vtx G a b) ^^ env Node.mask) := by
  have h := hc (instr1 (Node.vtx G a b) (andD (Node.sel 0 G a 2, true) (Node.sel 1 G b 2, true)))
    (mem_allCells (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_flatMap.2 ⟨G,
      List.mem_range.2 hG, List.mem_flatMap.2 ⟨a, List.mem_range.2 ha,
        List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩⟩⟩))))))
  rw [gholds_instr1 env ev hev, beq_iff_eq] at h
  have s0 := sel_val hev hc hL (e := 0) (by norm_num) hG ha
  have s1 := sel_val hev hc hL (e := 1) (by norm_num) hG hb
  rw [h, defVal_andD_mask ((nval_true env _).trans s0) ((nval_true env _).trans s1),
    onEdge_vtx hs]

theorem endA_val {s n m : ℕ} {cl : ℕ → Clause} {env : Node → Bool} {ev : Guard → Bool}
    {J : ℕ} (hs : 1 ≤ s) (hev : ev always = true) (hc : CellsHold env ev (allCells s n m cl))
    (hL : Labels s n env J) (j : ℕ) :
    env (endA s j) = (onEdge s J (endA s j) ^^ env Node.mask) := by
  unfold endA
  exact vtx_val hs hev hc hL (Nat.mod_lt _ (Nat.succ_pos _)) (Nat.mod_lt _ (side_pos s))
    (Nat.mod_lt _ (side_pos s))

theorem endB_val {s n m : ℕ} {cl : ℕ → Clause} {env : Node → Bool} {ev : Guard → Bool}
    {J : ℕ} (hs : 1 ≤ s) (hev : ev always = true) (hc : CellsHold env ev (allCells s n m cl))
    (hL : Labels s n env J) (j : ℕ) :
    env (endB s j) = (onEdge s J (endB s j) ^^ env Node.mask) := by
  unfold endB
  exact vtx_val hs hev hc hL (Nat.mod_lt _ (Nat.succ_pos _)) (Nat.mod_lt _ (side_pos s))
    (Nat.mod_lt _ (side_pos s))

theorem mod_two_cases {x m : ℕ} (hx : x < 2 * m) :
    (x < m ∧ x % m = x) ∨ (m ≤ x ∧ x % m = x - m) := by
  by_cases h : x < m
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem quot_bound {s g : ℕ} (hs : 1 ≤ s) (hg : g < 2 ^ (2 * s - 1)) :
    2 * (g / (side s + 1)) + 2 ≤ side s := by
  have h1 : side s = 2 * 2 ^ (s - 1) := by
    unfold side
    rw [← pow_succ']
    congr 1
    omega
  have h2 : 2 ^ (2 * s - 1) = 2 ^ (s - 1) * side s := by
    unfold side
    rw [← pow_add]
    congr 1
    omega
  have h3 : g / (side s + 1) < 2 ^ (s - 1) := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    calc g < 2 ^ (s - 1) * side s := by rw [← h2]; exact hg
      _ ≤ 2 ^ (s - 1) * (side s + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  generalize g / (side s + 1) = q at h3 ⊢
  omega

theorem pair_cross {h g g' : ℕ} (hq : 2 * (g / (h + 1)) + 2 ≤ h)
    (hq' : 2 * (g' / (h + 1)) + 2 ≤ h) (h1 : pairA h g = pairB h g')
    (h2 : pairB h g = pairA h g') : False := by
  simp only [pairA, pairB] at h1 h2
  have ha : g % (h + 1) < h + 1 := Nat.mod_lt _ (by omega)
  have ha' : g' % (h + 1) < h + 1 := Nat.mod_lt _ (by omega)
  generalize g % (h + 1) = a at *
  generalize g' % (h + 1) = a' at *
  generalize g / (h + 1) = q at *
  generalize g' / (h + 1) = q' at *
  rcases mod_two_cases (x := a + 1 + q) (m := h + 1) (by omega) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
    rcases mod_two_cases (x := a' + 1 + q') (m := h + 1) (by omega) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
    rw [e1] at h2 <;> rw [e2] at h1 <;> omega

theorem pair_inj {h g g' : ℕ} (hq : 2 * (g / (h + 1)) + 2 ≤ h)
    (hq' : 2 * (g' / (h + 1)) + 2 ≤ h) (h1 : pairA h g = pairA h g')
    (h2 : pairB h g = pairB h g') : g = g' := by
  simp only [pairA, pairB] at h1 h2
  rw [← Nat.mod_add_div g (h + 1), ← Nat.mod_add_div g' (h + 1)]
  have ha : g % (h + 1) < h + 1 := Nat.mod_lt _ (by omega)
  have ha' : g' % (h + 1) < h + 1 := Nat.mod_lt _ (by omega)
  generalize g % (h + 1) = a at *
  generalize g' % (h + 1) = a' at *
  generalize g / (h + 1) = q at *
  generalize g' / (h + 1) = q' at *
  have hqq : q = q' := by
    rcases mod_two_cases (x := a + 1 + q) (m := h + 1) (by omega) with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
      rcases mod_two_cases (x := a' + 1 + q') (m := h + 1) (by omega) with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
      rw [e1, e2] at h2 <;> omega
  rw [h1, hqq]

theorem cross_ends {s j J : ℕ} (hs : 1 ≤ s) (h1 : endA s j = endB s J)
    (h2 : endB s j = endA s J) : False := by
  rw [endA_eq hs, endB_eq hs, Node.vtx.injEq] at h1 h2
  exact pair_cross (quot_bound hs (Nat.mod_lt _ (Nat.two_pow_pos _)))
    (quot_bound hs (Nat.mod_lt _ (Nat.two_pow_pos _))) h1.1 h2.1

theorem eq_of_ends {s j J : ℕ} (hs : 1 ≤ s) (hj : j < 2 ^ deg s) (hJ : J < 2 ^ deg s)
    (h1 : endA s j = endA s J) (h2 : endB s j = endB s J) : j = J := by
  rw [endA_eq hs, endA_eq hs, Node.vtx.injEq] at h1
  rw [endB_eq hs, endB_eq hs, Node.vtx.injEq] at h2
  obtain ⟨hA, o0, o1⟩ := h1
  obtain ⟨hB, o2, o3⟩ := h2
  have hlow : j % 2 ^ (2 * s - 1) = J % 2 ^ (2 * s - 1) :=
    pair_inj (quot_bound hs (Nat.mod_lt _ (Nat.two_pow_pos _)))
      (quot_bound hs (Nat.mod_lt _ (Nat.two_pow_pos _))) hA hB
  have hoff : ∀ e < 4, off s e j = off s e J := by
    intro e he
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;> assumption
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 2 * s - 1
  · have := congrArg (fun x => x.testBit i) hlow
    simpa [Nat.testBit_mod_two_pow, hi] using this
  by_cases hi' : i < deg s
  · obtain ⟨e, r, hr, rfl⟩ : ∃ e r, r < s ∧ i = 2 * s - 1 + e * s + r := by
      refine ⟨(i - (2 * s - 1)) / s, (i - (2 * s - 1)) % s, Nat.mod_lt _ (by omega), ?_⟩
      have := Nat.div_add_mod (i - (2 * s - 1)) s
      rw [Nat.mul_comm] at this
      omega
    have he : e < 4 := by
      by_contra hc
      have := Nat.mul_le_mul_right s (show 4 ≤ e by omega)
      unfold deg at hi'
      omega
    have := congrArg (fun x => x.testBit r) (hoff e he)
    simpa [testBit_off, hr, Nat.add_comm] using this
  · have hd : deg s ≤ i := by omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) hd)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hJ (Nat.pow_le_pow_right (by norm_num) hd))]

theorem active_iff {s j J : ℕ} (hs : 1 ≤ s) (hj : j < 2 ^ deg s) (hJ : J < 2 ^ deg s) :
    (onEdge s J (endA s j) && onEdge s J (endB s j)) = (j == J) := by
  apply Bool.eq_iff_iff.2
  simp only [onEdge, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact absurd (h1.trans h2.symm) (endA_ne_endB s j)
    · exact eq_of_ends hs hj hJ h1 h2
    · exact (cross_ends hs h1 h2).elim
    · exact absurd (h1.trans h2.symm) (endA_ne_endB s j)
  · rintro rfl
    exact ⟨Or.inl rfl, Or.inr rfl⟩

theorem tableBody_iff {s n m : ℕ} {cl : ℕ → Clause} {env : Node → Bool} {ev : Guard → Bool}
    {J : ℕ} (hs : 1 ≤ s) (hev : ev always = true) (hc : CellsHold env ev (allCells s n m cl))
    (hL : Labels s n env J) (hJ : J < 2 ^ deg s) (Q : ℕ → Bool)
    (hQ : ∀ j b, ev (Src.tab j, b) = (Q j == b)) :
    gholds env ev (tableBody s) = (env Node.mask == Q J) := by
  have key : ∀ j < 2 ^ deg s,
      ((!ev (Src.tab j, true) || (env Node.mask || !env (endA s j) || !env (endB s j))) &&
        (!ev (Src.tab j, false) || (!env Node.mask || env (endA s j) || env (endB s j)))) =
      (!(j == J) || (env Node.mask == Q j)) := by
    intro j hj
    rw [hQ, hQ, endA_val hs hev hc hL j, endB_val hs hev hc hL j, ← active_iff hs hj hJ]
    cases onEdge s J (endA s j) <;> cases onEdge s J (endB s j) <;> cases env Node.mask <;>
      cases Q j <;> rfl
  rw [gholds_tableBody]
  apply Bool.eq_iff_iff.2
  rw [List.all_eq_true]
  constructor
  · intro h
    have := h J (List.mem_range.2 hJ)
    rw [key J hJ, beq_self_eq_true] at this
    simpa using this
  · intro h j hj
    rw [key j (List.mem_range.1 hj)]
    by_cases hjJ : j = J
    · subst hjJ
      rw [beq_self_eq_true]
      simpa using h
    · rw [beq_false_of_ne hjJ]
      rfl

theorem tableBody_qf {s n m : ℕ} {cl : ℕ → Clause} {env : Node → Bool} {t : Bits (deg s)}
    (z : Fin n → Bits (deg s)) (π : ℕ → Bool) (P : Bits (deg s) → Bool) (hs : 1 ≤ s)
    (hc : CellsHold env (evalGuard z π P) (allCells s n m cl))
    (hL : ∀ k : Fin (deg s), env (Node.acc k.val (n - 1)) = (t k ^^ env Node.mask)) :
    gholds env (evalGuard z π P) (tableBody s) = (env Node.mask == P t) := by
  rw [tableBody_iff hs (evalGuard_always z π P) hc (labels_bitsNat hL) (bitsNat_lt t)
    (fun j => P (natBits (deg s) j)) (fun j b => rfl), natBits_bitsNat]

end B0016
