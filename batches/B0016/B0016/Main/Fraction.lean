module

public import B0016.Main.Unique
public import B0016.Isolation.VV
public import B0016.Isolation.Compile
public import B0016.Normal
public import B0016.Leaf.Shift
public import B0016.Defs.Vec

@[expose] public section

namespace B0016

open B0016.Statements Finset Classical

theorem fracOf_eq_sum {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    fracOf p = (∑ a, if p a then (1 : ℝ) else 0) / Fintype.card α := by
  unfold fracOf
  rw [natCast_card_filter]

noncomputable def cfrac {α : Type} [Fintype α] (p : α → Prop) : ℝ :=
  (∑ a, if p a then (1 : ℝ) else 0) / Fintype.card α

theorem cfrac_eq {α : Type} [Fintype α] (p : α → Prop) (inst : DecidablePred p) :
    cfrac p = @fracOf α _ p inst := by
  rw [@fracOf_eq_sum α _ p inst]
  unfold cfrac
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : p a <;> simp [h]

theorem cfrac_inst {α : Type} (i₁ i₂ : Fintype α) (p : α → Prop) :
    @cfrac α i₁ p = @cfrac α i₂ p := by
  rw [Subsingleton.elim i₁ i₂]

theorem cfrac_congr {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a ↔ q a) :
    cfrac p = cfrac q := by
  have e : p = q := funext fun a => propext (h a)
  rw [e]

theorem cfrac_nonneg {α : Type} [Fintype α] (p : α → Prop) : 0 ≤ cfrac p := by
  unfold cfrac
  refine div_nonneg (Finset.sum_nonneg fun a _ => ?_) (Nat.cast_nonneg _)
  by_cases h : p a <;> simp [h]

theorem cfrac_le_one {α : Type} [Fintype α] (p : α → Prop) : cfrac p ≤ 1 := by
  unfold cfrac
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  calc ∑ a, (if p a then (1 : ℝ) else 0) ≤ ∑ _a : α, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => by by_cases h : p a <;> simp [h]
    _ = Fintype.card α := by simp

theorem cfrac_mono {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) :
    cfrac p ≤ cfrac q := by
  unfold cfrac
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
  by_cases hp : p a
  · simp [hp, h a hp]
  · by_cases hq : q a <;> simp [hp, hq]

theorem cfrac_or_le {α : Type} [Fintype α] (p q : α → Prop) :
    cfrac (fun a => p a ∨ q a) ≤ cfrac p + cfrac q := by
  unfold cfrac
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
  by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq]

theorem cfrac_add_not {α : Type} [Fintype α] [Nonempty α] (p : α → Prop) :
    cfrac p + cfrac (fun a => ¬ p a) = 1 := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold cfrac
  rw [← add_div, ← Finset.sum_add_distrib, div_eq_one_iff_eq hc]
  rw [show (Fintype.card α : ℝ) = ∑ _a : α, (1 : ℝ) by simp]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : p a <;> simp [ha]

theorem cfrac_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop) :
    cfrac (fun a => P (e a)) = cfrac P := by
  unfold cfrac
  rw [Fintype.card_congr e]
  congr 1
  exact e.sum_comp (fun b => if P b then (1 : ℝ) else 0)

theorem avgOf_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) :
    avgOf (fun _ : α => c) = c := by
  have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold avgOf
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, mul_div_assoc, div_self hα,
    mul_one]

theorem cfrac_prod_right {α β : Type} [Fintype α] [Fintype β] (P : α × β → Prop) :
    cfrac P = avgOf (fun b => cfrac (fun a => P (a, b))) := by
  unfold cfrac avgOf
  rw [Fintype.sum_prod_type_right, Fintype.card_prod, ← Finset.sum_div, div_div, Nat.cast_mul]

theorem cfrac_prod_left {α β : Type} [Fintype α] [Fintype β] (P : α × β → Prop) :
    cfrac P = avgOf (fun a => cfrac (fun b => P (a, b))) := by
  unfold cfrac avgOf
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div, div_div, Nat.cast_mul,
    mul_comm (Fintype.card α : ℝ)]

theorem cfrac_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (P : α → Prop) :
    cfrac (fun x : α × β => P x.1) = cfrac P := by
  rw [cfrac_prod_right]
  exact avgOf_const (cfrac P)

theorem cfrac_comp_inj {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ι : β → α)
    (hι : Function.Injective ι) (Q : (β → Bool) → Prop) :
    cfrac (fun ω : α → Bool => Q (fun b => ω (ι b))) = cfrac Q := by
  let e₁ := Equiv.piEquivPiSubtypeProd (fun a => a ∈ Set.range ι) (fun _ => Bool)
  let e₂ := (Equiv.ofInjective ι hι).symm.arrowCongr (Equiv.refl Bool)
  have h1 : cfrac (fun ω : α → Bool => Q (fun b => ω (ι b))) =
      cfrac (fun ω => (fun x => Q (e₂ x.1)) (e₁ ω)) := rfl
  rw [h1]
  exact (cfrac_equiv e₁ _).trans ((cfrac_inst _ _ _).trans
    ((cfrac_fst (fun g => Q (e₂ g))).trans (cfrac_equiv e₂ Q)))

theorem cfrac_pi {m : ℕ} {γ : Fin m → Type} [∀ j, Fintype (γ j)] [∀ j, DecidableEq (γ j)]
    (Q : ∀ j, (γ j → Bool) → Prop) :
    cfrac (fun F : (∀ j, γ j → Bool) => ∀ j, Q j (F j)) = ∏ j, cfrac (Q j) := by
  unfold cfrac
  rw [Finset.prod_div_distrib, Fintype.prod_sum, Fintype.card_pi]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases h : ∀ j, Q j (F j)
  · simp [h]
  · simp only [not_forall] at h
    obtain ⟨j, hj⟩ := h
    have h0 : ∏ i, (if Q i (F i) then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    rw [h0]
    have h1 : ¬ ∀ i, Q i (F i) := fun h => hj (h j)
    simp [h1]

theorem cfrac_sigma {m : ℕ} {γ : Fin m → Type} [∀ j, Fintype (γ j)] [∀ j, DecidableEq (γ j)]
    (Q : ∀ j, (γ j → Bool) → Prop) :
    cfrac (fun f : (Σ j, γ j) → Bool => ∀ j, Q j (fun b => f ⟨j, b⟩)) =
      ∏ j, cfrac (Q j) := by
  rw [← cfrac_pi Q]
  exact cfrac_equiv (Equiv.piCurry fun _ _ => Bool) (fun F => ∀ j, Q j (F j))

theorem cfrac_append {a b : ℕ} (P : (Fin a → Bool) → (Fin b → Bool) → Prop) :
    cfrac (fun ω : Fin (a + b) → Bool =>
      P (fun i => ω (Fin.castAdd b i)) (fun j => ω (Fin.natAdd a j))) =
      cfrac (fun x : (Fin a → Bool) × (Fin b → Bool) => P x.1 x.2) := by
  let e : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) :=
    (finSumFinEquiv.arrowCongr (Equiv.refl Bool)).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  exact cfrac_equiv e (fun x => P x.1 x.2)

theorem avgOf_ite_le {β : Type} [Fintype β] [Nonempty β] (f : β → ℝ) (U : β → Prop)
    {ε θ : ℝ} (hε : ε ≤ 1) (hU : θ ≤ cfrac U)
    (hf : ∀ b, f b ≤ if U b then ε else 1) : avgOf f ≤ 1 - θ * (1 - ε) := by
  have h1 : ∀ b, f b ≤ 1 - (1 - ε) * (if U b then 1 else 0) := by
    intro b
    have := hf b
    by_cases hb : U b
    · simp only [hb, ↓reduceIte] at this ⊢
      linarith
    · simp only [hb, ↓reduceIte] at this ⊢
      linarith
  have hα : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have h2 : avgOf f ≤ 1 - (1 - ε) * cfrac U := by
    unfold avgOf cfrac
    rw [div_le_iff₀ hα]
    calc ∑ b, f b ≤ ∑ b, (1 - (1 - ε) * (if U b then 1 else 0)) :=
          Finset.sum_le_sum fun b _ => h1 b
      _ = (1 - (1 - ε) * ((∑ b, if U b then (1 : ℝ) else 0) / Fintype.card β)) *
            Fintype.card β := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        field_simp
  have h3 : θ * (1 - ε) ≤ cfrac U * (1 - ε) := mul_le_mul_of_nonneg_right hU (by linarith)
  linarith

theorem bitAt_ofFn_lt {L : ℕ} (ω : Fin L → Bool) {q : ℕ} (hq : q < L) :
    bitAt (List.ofFn ω) q = ω ⟨q, hq⟩ := by
  rw [bitAt_ofFn]
  unfold Statements.ext
  simp only [hq, ↓reduceDIte]

theorem bitAt_append_lt {u v : Word} {q : ℕ} (hq : q < u.length) :
    bitAt (u ++ v) q = bitAt u q := by
  unfold bitAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hq]

theorem bitAt_append_add (u v : Word) (k : ℕ) : bitAt (u ++ v) (u.length + k) = bitAt v k := by
  unfold bitAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem readBits_range (w : Word) (b m : ℕ) :
    readBits w ((List.range m).map (b + ·)) = ∑ j ∈ range m, (bitAt w (b + j)).toNat * 2 ^ j := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    have hl : (List.range (m + 1)).map (b + ·) = b :: (List.range m).map ((b + 1) + ·) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      omega
    rw [hl, readBits, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.add_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show b + (j + 1) = b + 1 + j by omega, pow_succ]
    ring

theorem bitsNat_sum_fin {d : ℕ} (a : Bits d) :
    bitsNat a = ∑ k : Fin d, if a k then 2 ^ k.val else 0 := by
  rw [Fin.sum_univ_def]
  unfold bitsNat
  generalize List.finRange d = l
  induction l with
  | nil => rfl
  | cons k l ih => simp [ih]

theorem readBits_ofFn_add {a b : ℕ} (ω : Fin (a + b) → Bool) :
    readBits (List.ofFn ω) ((List.range b).map (a + ·)) =
      bitsNat (fun j : Fin b => ω (Fin.natAdd a j)) := by
  rw [readBits_range, bitsNat_sum_fin,
    ← Fin.sum_univ_eq_sum_range (fun j => (bitAt (List.ofFn ω) (a + j)).toNat * 2 ^ j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bitAt_ofFn_lt ω (show a + (j : ℕ) < a + b by omega)]
  show (ω (Fin.natAdd a j)).toNat * 2 ^ (j : ℕ) = if ω (Fin.natAdd a j) then 2 ^ (j : ℕ) else 0
  cases ω (Fin.natAdd a j) <;> simp

theorem vec_index_bound {n d : ℕ} (l : Fin n) (k : Fin d) : l.val * d + k.val < n * d := by
  have h1 : (l.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d (show l.val + 1 ≤ n from l.isLt)
  have h2 : k.val < d := k.isLt
  rw [Nat.add_mul, one_mul] at h1
  omega

theorem vecOf_append {u v : Word} {c d n : ℕ} (h : c + n * d ≤ u.length) :
    vecOf (u ++ v) c d n = vecOf u c d n := by
  funext l k
  unfold vecOf
  apply bitAt_append_lt
  have := vec_index_bound l k
  omega

def vecPair (n d : ℕ) (w : Word) : (Fin n → Bits d) × (Fin n → Bits d) :=
  (vecOf w 0 d n, vecOf w (n * d) d n)

theorem vecPair_append_ofFn {n d b : ℕ} (u : Fin (2 * n * d) → Bool) (v : Fin b → Bool) :
    vecPair n d (List.ofFn u ++ List.ofFn v) = vecPair n d (List.ofFn u) := by
  have hl : (List.ofFn u).length = 2 * n * d := List.length_ofFn
  have h2 : 2 * n * d = n * d + n * d := by ring
  have e0 : vecOf (List.ofFn u ++ List.ofFn v) 0 d n = vecOf (List.ofFn u) 0 d n :=
    vecOf_append (by omega)
  have e1 : vecOf (List.ofFn u ++ List.ofFn v) (n * d) d n =
      vecOf (List.ofFn u) (n * d) d n :=
    vecOf_append (by omega)
  unfold vecPair
  rw [e0, e1]

theorem bitAt_ofFn_append_add {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) (q : ℕ) :
    bitAt (List.ofFn u ++ List.ofFn v) (a + q) = bitAt (List.ofFn v) q := by
  have := bitAt_append_add (List.ofFn u) (List.ofFn v) q
  rwa [List.length_ofFn] at this

theorem vecPair_bijective (n d : ℕ) :
    Function.Bijective fun u : Fin (2 * n * d) → Bool => vecPair n d (List.ofFn u) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun u u' h => ?_, ?_⟩
  · have h2 : 2 * n * d = n * d + n * d := by ring
    have hw : ∀ q : ℕ, q < 2 * n * d → bitAt (List.ofFn u) q = bitAt (List.ofFn u') q := by
      intro q hq
      have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hq
      by_cases h1 : q < n * d
      · have hl : q / d < n := (Nat.div_lt_iff_lt_mul hd).2 h1
        have hk : q % d < d := Nat.mod_lt q hd
        have e := congrFun (congrFun (congrArg Prod.fst h) ⟨q / d, hl⟩) ⟨q % d, hk⟩
        simp only [vecPair, vecOf] at e
        rwa [Nat.zero_add, Nat.div_add_mod'] at e
      · have h3 : q - n * d < n * d := by omega
        have hl : (q - n * d) / d < n := (Nat.div_lt_iff_lt_mul hd).2 h3
        have hk : (q - n * d) % d < d := Nat.mod_lt _ hd
        have e := congrFun (congrFun (congrArg Prod.snd h) ⟨(q - n * d) / d, hl⟩)
          ⟨(q - n * d) % d, hk⟩
        simp only [vecPair, vecOf] at e
        have e3 : n * d + (q - n * d) = q := by omega
        rwa [Nat.add_assoc, Nat.div_add_mod', e3] at e
    funext q
    have := hw q q.isLt
    rwa [bitAt_ofFn_lt u q.isLt, bitAt_ofFn_lt u' q.isLt] at this
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul, ← pow_add]
    congr 1
    ring

def checkWord {n k L : ℕ} (ω : LinSystem n k) : Fin L → Bool := fun q => isoPins ω.1 ω.2 q.val

theorem checkWord_bijective {n k L : ℕ} (hL : L = k * n + k) :
    Function.Bijective (checkWord (n := n) (k := k) (L := L)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun ω ω' h => ?_, ?_⟩
  · obtain ⟨c, b⟩ := ω
    obtain ⟨c', b'⟩ := ω'
    have hc : c = c' := by
      funext j i
      have hq : (j : ℕ) * n + i < L := by
        have := iso_mul_add_lt j.isLt i.isLt
        omega
      have e := congrFun h ⟨(j : ℕ) * n + i, hq⟩
      simp only [checkWord] at e
      rwa [isoPins_coef, isoPins_coef] at e
    have hb : b = b' := by
      funext j
      have hj := j.isLt
      have e := congrFun h ⟨k * n + j, by omega⟩
      simp only [checkWord] at e
      rwa [isoPins_rhs, isoPins_rhs] at e
    rw [hc, hb]
  · rw [card_linSystem, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hL, mul_pow,
      ← pow_mul, ← pow_add]
    congr 1
    ring

theorem pinned_congr {n : ℕ} {pins : List ℕ} {π π' : ℕ → Bool}
    (h : ∀ k < pins.length, π k = π' k) (x : Fin n → Bool) :
    Pinned n pins π x ↔ Pinned n pins π' x := by
  unfold Pinned
  exact forall_congr' fun k => imp_congr_right fun hk => by rw [h k hk]

theorem uniquePinned_congr {n : ℕ} {G : CNF} {pins : List ℕ} {π π' : ℕ → Bool}
    (h : ∀ k < pins.length, π k = π' k) (x : Fin n → Bool) :
    UniquePinned n G pins π x ↔ UniquePinned n G pins π' x := by
  simp only [UniquePinned, pinned_congr h]

def NoPin (L : List Cell) : Prop := ∀ c ∈ L, ∀ a ∈ c.2, ∀ i, a.1.1 ≠ Src.pin i

theorem instr1_guard {o : Node} {df : Def} {a : Guard × Def} (h : a ∈ (instr1 o df).2) :
    a.1 = always := by
  simp only [instr1, List.mem_singleton] at h
  rw [h]

theorem noPin_nil : NoPin [] := fun _ hc => absurd hc List.not_mem_nil

theorem noPin_append {L₁ L₂ : List Cell} (h₁ : NoPin L₁) (h₂ : NoPin L₂) :
    NoPin (L₁ ++ L₂) := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact h₁ c hc
  · exact h₂ c hc

theorem noPin_flatMap {β : Type} {l : List β} {f : β → List Cell} (h : ∀ x ∈ l, NoPin (f x)) :
    NoPin (l.flatMap f) := by
  intro c hc
  obtain ⟨x, hx, hc⟩ := List.mem_flatMap.1 hc
  exact h x hx c hc

theorem noPin_cons {c : Cell} {L : List Cell} (hc : ∀ a ∈ c.2, ∀ i, a.1.1 ≠ Src.pin i)
    (hL : NoPin L) : NoPin (c :: L) := by
  intro c' hc'
  rcases List.mem_cons.1 hc' with rfl | hc'
  · exact hc
  · exact hL c' hc'

theorem instr1_noPin (o : Node) (df : Def) : ∀ a ∈ (instr1 o df).2, ∀ i, a.1.1 ≠ Src.pin i := by
  intro a ha i hi
  rw [instr1_guard ha] at hi
  simp [always] at hi

theorem noPin_map_instr1 {β : Type} (l : List β) (o : β → Node) (df : β → Def) :
    NoPin (l.map fun x => instr1 (o x) (df x)) := by
  intro c hc
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hc
  exact instr1_noPin _ _

theorem noPin_chain (name : ℕ → Node) (op : NLit → NLit → Def) (l : List NLit) :
    NoPin (chainCells name op l) := by
  unfold chainCells
  exact noPin_map_instr1 _ _ _

theorem noPin_acc (n k : ℕ) : NoPin (accCells n k) := by
  unfold accCells
  refine noPin_cons ?_ (noPin_flatMap fun i' _ => ?_)
  · intro a ha i
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl <;> simp
  · refine noPin_cons (instr1_noPin _ _) (noPin_cons (instr1_noPin _ _) (noPin_cons ?_ noPin_nil))
    intro a ha i
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl <;> simp

theorem allCells_noPin (s n m : ℕ) (cl : ℕ → Clause) : NoPin (allCells s n m cl) := by
  unfold allCells coreCells
  refine noPin_append (noPin_append (noPin_append (noPin_append (noPin_append (noPin_append
    (noPin_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · unfold clauseCells
    exact noPin_map_instr1 _ _ _
  · unfold chainBlock
    exact noPin_flatMap fun k _ => noPin_acc n k
  · unfold indBlock
    exact noPin_flatMap fun g _ => noPin_chain _ _ _
  · unfold groupBlock
    exact noPin_flatMap fun G _ => noPin_append (noPin_chain _ _ _) (noPin_chain _ _ _)
  · unfold hotBlock
    exact noPin_flatMap fun e _ => noPin_flatMap fun l _ => noPin_chain _ _ _
  · unfold selBlock
    exact noPin_flatMap fun e _ => noPin_flatMap fun G _ => noPin_flatMap fun l _ =>
      noPin_cons (instr1_noPin _ _) (noPin_cons (instr1_noPin _ _)
        (noPin_cons (instr1_noPin _ _) noPin_nil))
  · unfold vtxBlock
    exact noPin_flatMap fun G _ => noPin_flatMap fun l _ => noPin_map_instr1 _ _ _
  · unfold padCells
    split_ifs
    · exact noPin_cons (instr1_noPin _ _) noPin_nil
    · exact noPin_nil

theorem symBody_pin {s n : ℕ} {G : CNF} {pins : List ℕ} {e : List NLit × Guard}
    (he : e ∈ symBody s n G pins) {i : ℕ} (hi : e.2.1 = Src.pin i) : i < pins.length := by
  unfold symBody at he
  rcases List.mem_append.1 he with he | he
  rcases List.mem_append.1 he with he | he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 he
    unfold cellBody at he
    obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
    obtain ⟨cl, _, rfl⟩ := List.mem_map.1 he
    exact absurd hi (allCells_noPin s n G.length (clauseOf G) c hc a ha i)
  · unfold checkBody at he
    obtain ⟨c, _, he⟩ := List.mem_flatMap.1 he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [always] at hi
  · unfold pinBody at he
    obtain ⟨k, hk, he⟩ := List.mem_flatMap.1 he
    have hk' := List.mem_range.1 hk
    rcases List.mem_append.1 he with he | he
    · obtain ⟨cl, _, rfl⟩ := List.mem_map.1 he
      simp at hi
      omega
    · obtain ⟨cl, _, rfl⟩ := List.mem_map.1 he
      simp at hi
      omega
  · unfold tableBody at he
    obtain ⟨j, _, he⟩ := List.mem_flatMap.1 he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp at hi

theorem srcVal_pin_congr {n d : ℕ} (z : Fin n → Bits d) {π π' : ℕ → Bool} (P : Bits d → Bool)
    {g : Src} (h : ∀ i, g = Src.pin i → π i = π' i) : srcVal z π P g = srcVal z π' P g := by
  cases g with
  | pin i => exact h i rfl
  | _ => rfl

theorem qf_pin_congr {s n : ℕ} {G : CNF} {pins : List ℕ} {π π' : ℕ → Bool}
    (h : ∀ k < pins.length, π k = π' k) (z : Fin n → Bits (deg s)) (P : Bits (deg s) → Bool) :
    qf s n G pins z π P = qf s n G pins z π' P := by
  unfold qf qfBody
  congr 1
  refine List.filter_congr fun e he => ?_
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  dsimp only [evalGuard]
  rw [srcVal_pin_congr z P fun i hi => h i (symBody_pin he' hi)]

theorem score_pin_congr {A : Approximator} {s n : ℕ} {G : CNF} {pins : List ℕ}
    {π π' : ℕ → Bool} (h : ∀ k < pins.length, π k = π' k) (A₀ A₁ : Fin n → Bits (deg s))
    (i : Fin n) (u v : Bits (deg s)) (b : Bool) :
    score A s n G pins A₀ A₁ π i u v b = score A s n G pins A₀ A₁ π' i u v b := by
  unfold score info answerJoint
  simp only [qf_pin_congr h]

def Resolved (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (A₀ A₁ : Fin n → Bits (deg s)) (π : ℕ → Bool) : Prop :=
  ∃ x : Fin n → Bool, UniquePinned n G pins π x ∧
    ∀ i, 2 < score A s n G pins A₀ A₁ π i (tag A₀ x) (tag A₁ x) (x i) -
      score A s n G pins A₀ A₁ π i (tag A₀ x) (tag A₁ x) (!x i)

theorem resolved_congr {A : Approximator} {s n : ℕ} {G : CNF} {pins : List ℕ}
    {A₀ A₁ : Fin n → Bits (deg s)} {π π' : ℕ → Bool} (h : ∀ k < pins.length, π k = π' k) :
    Resolved A s n G pins A₀ A₁ π ↔ Resolved A s n G pins A₀ A₁ π' := by
  simp only [Resolved, uniquePinned_congr h, score_pin_congr h]

def segResolved (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (f : Fin (2 * n * deg s + pins.length) → Bool) : Prop :=
  Resolved A s n G pins (vecPair n (deg s) (List.ofFn f)).1
    (vecPair n (deg s) (List.ofFn f)).2 (fun q => bitAt (List.ofFn f) (2 * n * deg s + q))

theorem frac_iso {n k : ℕ} {F : CNF} (hn : 1 ≤ n) (hF : Exact3 n F)
    (hs : 1 ≤ #(univ.filter fun x : Fin n → Bool => Solution n F x))
    (hlo : 2 * #(univ.filter fun x : Fin n → Bool => Solution n F x) ≤ 2 ^ k)
    (hhi : 2 ^ k < 4 * #(univ.filter fun x : Fin n → Bool => Solution n F x)) :
    (1 : ℝ) / 8 ≤ cfrac (fun g : Fin (isoForm n k F).2.2.length → Bool =>
      ∃ x, UniquePinned (isoForm n k F).1 (isoForm n k F).2.1 (isoForm n k F).2.2
        (fun q => bitAt (List.ofFn g) q) x) := by
  have hL : (isoForm n k F).2.2.length = k * n + k := by simp [isoForm, isoPinList]
  have hbij := checkWord_bijective (n := n) (k := k) hL
  have h8 : (1 : ℝ) / 8 ≤ cfrac (fun ω : LinSystem n k =>
      #((univ.filter fun x : Fin n → Bool => Solution n F x).filter
        (SatisfiesLin ω.1 ω.2)) = 1) := by
    exact le_of_le_of_eq (prob_isolating _ hs hlo hhi) (cfrac_eq _ _).symm
  refine h8.trans (le_of_le_of_eq (cfrac_mono fun ω hω => ?_)
    (cfrac_equiv (Equiv.ofBijective _ hbij) _))
  obtain ⟨c, b⟩ := ω
  obtain ⟨x, hxS, hxs, hu⟩ := (card_filter_eq_one_iff _ _).1 hω
  have hx : Solution n F x := (mem_filter.1 hxS).2
  refine ⟨isoExt n k (isoPins c b) x, (uniquePinned_congr (fun q hq => ?_) _).2
    (iso_unique hn hF c b x hx hxs fun y hy hys => hu y (mem_filter.2 ⟨mem_univ _, hy⟩) hys)⟩
  rw [bitAt_ofFn_lt _ hq]
  rfl

theorem frac_seg (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ) {ε θ : ℝ}
    (hε : ε ≤ 1)
    (hU : θ ≤ cfrac (fun g : Fin pins.length → Bool =>
      ∃ x, UniquePinned n G pins (fun q => bitAt (List.ofFn g) q) x))
    (hgap : ∀ π x, UniquePinned n G pins π x →
      cfrac (fun w : (Fin n → Bits (deg s)) × (Fin n → Bits (deg s)) =>
        ∃ i, score A s n G pins w.1 w.2 π i (tag w.1 x) (tag w.2 x) (x i) -
          score A s n G pins w.1 w.2 π i (tag w.1 x) (tag w.2 x) (!x i) ≤ 2) ≤ ε) :
    cfrac (fun f : Fin (2 * n * deg s + pins.length) → Bool => ¬ segResolved A s n G pins f) ≤
      1 - θ * (1 - ε) := by
  let Bad2 : (Fin (2 * n * deg s) → Bool) → (Fin pins.length → Bool) → Prop := fun u g =>
    ¬ Resolved A s n G pins (vecPair n (deg s) (List.ofFn u)).1
      (vecPair n (deg s) (List.ofFn u)).2 (fun q => bitAt (List.ofFn g) q)
  have hP : ∀ f : Fin (2 * n * deg s + pins.length) → Bool, ¬ segResolved A s n G pins f ↔
      Bad2 (fun i => f (Fin.castAdd _ i)) (fun j => f (Fin.natAdd _ j)) := by
    intro f
    unfold segResolved
    rw [List.ofFn_add, vecPair_append_ofFn]
    simp only [bitAt_ofFn_append_add]
    exact Iff.rfl
  calc cfrac (fun f : Fin (2 * n * deg s + pins.length) → Bool => ¬ segResolved A s n G pins f)
      = cfrac (fun f : Fin (2 * n * deg s + pins.length) → Bool =>
          Bad2 (fun i => f (Fin.castAdd _ i)) (fun j => f (Fin.natAdd _ j))) := cfrac_congr hP
    _ = cfrac (fun x : (Fin (2 * n * deg s) → Bool) × (Fin pins.length → Bool) =>
          Bad2 x.1 x.2) := cfrac_append Bad2
    _ = avgOf (fun g => cfrac (fun u => Bad2 u g)) := cfrac_prod_right _
    _ ≤ 1 - θ * (1 - ε) := by
      refine avgOf_ite_le _ (fun g : Fin pins.length → Bool =>
        ∃ x, UniquePinned n G pins (fun q => bitAt (List.ofFn g) q) x) hε hU fun g => ?_
      by_cases hg : ∃ x, UniquePinned n G pins (fun q => bitAt (List.ofFn g) q) x
      · simp only [hg, ↓reduceIte]
        obtain ⟨x, hx⟩ := hg
        have hB := hgap (fun q => bitAt (List.ofFn g) q) x hx
        refine le_trans ?_ (le_of_eq_of_le
          (cfrac_equiv (Equiv.ofBijective _ (vecPair_bijective n (deg s))) _) hB)
        refine cfrac_mono fun u hu => ?_
        by_contra hne
        exact hu ⟨x, hx, fun i => lt_of_not_ge fun hi => hne ⟨i, hi⟩⟩
      · simp only [hg, ↓reduceIte]
        exact cfrac_le_one _

theorem randOff_add_one (d n : ℕ) (F : CNF) (τ : ℕ) :
    randOff d n F (τ + 1) = randOff d n F τ + roundRand d n F τ := by
  unfold randOff
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem randOff_mono (d n : ℕ) (F : CNF) {a b : ℕ} (h : a ≤ b) :
    randOff d n F a ≤ randOff d n F b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [randOff_add_one]
    omega

def Params.pinOf (p : Params) (τ : ℕ) (w : Word) : ℕ → Bool :=
  fun k => bitAt w ((p.layout τ).pin + k)

def Params.RoundResolved (p : Params) (A : Approximator) (τ : ℕ) (w : Word) : Prop :=
  Resolved A p.s (roundOf p.n p.F τ).1 (roundOf p.n p.F τ).2.1 (roundOf p.n p.F τ).2.2
    (vecOf w (p.layout τ).vec0 (deg p.s) (roundOf p.n p.F τ).1)
    (vecOf w (p.layout τ).vec1 (deg p.s) (roundOf p.n p.F τ).1) (p.pinOf τ w)

def Params.leafCount (p : Params) : ℕ := p.rounds * 2 ^ deg p.s * 2 ^ deg p.s * p.n₀

def Params.NearThreshold (p : Params) (D : ℕ → Word → ℝ) (w : Word) : Prop :=
  ∃ idx < p.leafCount, |4 * (p.R : ℝ) * D idx w - 4 * (readBits w p.jw : ℝ)| ≤ 1

def Params.segLen (p : Params) (τ : ℕ) : ℕ :=
  2 * (roundOf p.n p.F τ).1 * deg p.s + (roundOf p.n p.F τ).2.2.length

theorem gap_of_not_nearThreshold (p : Params) (D : ℕ → Word → ℝ) (w : Word)
    (h : ¬ p.NearThreshold D w) (idx : ℕ)
    (hidx : idx < p.leafCount) :
    ¬ |4 * (p.R : ℝ) * D idx w - 4 * (readBits w p.jw : ℝ)| ≤ 1 :=
  fun hle => h ⟨idx, hidx, hle⟩

theorem seg_bound (p : Params) (τ : ℕ) (hτ : randOff (deg p.s) p.n p.F (τ + 1) ≤ p.len) :
    randOff (deg p.s) p.n p.F τ + p.segLen τ ≤ p.len := by
  rw [randOff_add_one] at hτ
  exact hτ

theorem roundResolved_iff_seg (p : Params) (A : Approximator) (τ : ℕ)
    (hτ : randOff (deg p.s) p.n p.F (τ + 1) ≤ p.len) (ω : Fin p.len → Bool) :
    p.RoundResolved A τ (List.ofFn ω) ↔
      segResolved A p.s (roundOf p.n p.F τ).1 (roundOf p.n p.F τ).2.1 (roundOf p.n p.F τ).2.2
        (fun b : Fin (p.segLen τ) => ω ⟨randOff (deg p.s) p.n p.F τ + b, by
          have := seg_bound p τ hτ
          have := b.isLt
          omega⟩) := by
  have hlen := seg_bound p τ hτ
  have hw : ∀ q c, c = randOff (deg p.s) p.n p.F τ + q → (hq : q < p.segLen τ) →
      bitAt (List.ofFn ω) c = bitAt (List.ofFn (fun b : Fin (p.segLen τ) =>
        ω ⟨randOff (deg p.s) p.n p.F τ + b, by
          have := b.isLt
          omega⟩)) q := by
    intro q c hc hq
    subst hc
    rw [bitAt_ofFn_lt ω (show randOff (deg p.s) p.n p.F τ + q < p.len by omega),
      bitAt_ofFn_lt _ hq]
  have h2 : 2 * (roundOf p.n p.F τ).1 * deg p.s =
      (roundOf p.n p.F τ).1 * deg p.s + (roundOf p.n p.F τ).1 * deg p.s := by ring
  have hseg : p.segLen τ = 2 * (roundOf p.n p.F τ).1 * deg p.s +
      (roundOf p.n p.F τ).2.2.length := rfl
  have ha0 : vecOf (List.ofFn ω) (p.layout τ).vec0 (deg p.s) (roundOf p.n p.F τ).1 =
      (vecPair (roundOf p.n p.F τ).1 (deg p.s) (List.ofFn (fun b : Fin (p.segLen τ) =>
        ω ⟨randOff (deg p.s) p.n p.F τ + b, by
          have := b.isLt
          omega⟩))).1 := by
    funext l k
    have := vec_index_bound l k
    simp only [vecPair, vecOf, Params.layout]
    exact hw _ _ (by ring) (by omega)
  have ha1 : vecOf (List.ofFn ω) (p.layout τ).vec1 (deg p.s) (roundOf p.n p.F τ).1 =
      (vecPair (roundOf p.n p.F τ).1 (deg p.s) (List.ofFn (fun b : Fin (p.segLen τ) =>
        ω ⟨randOff (deg p.s) p.n p.F τ + b, by
          have := b.isLt
          omega⟩))).2 := by
    funext l k
    have := vec_index_bound l k
    simp only [vecPair, vecOf, Params.layout]
    exact hw _ _ (by ring) (by omega)
  unfold Params.RoundResolved segResolved
  rw [ha0, ha1]
  refine resolved_congr fun q hq => ?_
  simp only [Params.pinOf, Params.layout]
  exact hw _ _ (by ring) (by omega)

theorem frac_nearThreshold (p : Params) (D : ℕ → Word → ℝ)
    (hD : ∀ idx w w', (∀ q < p.base, bitAt w q = bitAt w' q) → D idx w = D idx w')
    (hR : p.R = 2 ^ p.jb) :
    cfrac (fun ω : Fin p.len → Bool => p.NearThreshold D (List.ofFn ω)) ≤ p.leafCount / p.R := by
  let Q : (Fin p.base → Bool) → (Fin p.jb → Bool) → Prop := fun u g =>
    ∃ idx < p.leafCount, |4 * (p.R : ℝ) * D idx (List.ofFn u) - 4 * (bitsNat g : ℝ)| ≤ 1
  have key : ∀ ω : Fin (p.base + p.jb) → Bool, p.NearThreshold D (List.ofFn ω) ↔
      Q (fun i => ω (Fin.castAdd p.jb i)) (fun j => ω (Fin.natAdd p.base j)) := by
    intro ω
    unfold Params.NearThreshold Params.jw
    rw [readBits_ofFn_add]
    refine exists_congr fun idx => and_congr_right fun _ => ?_
    rw [hD idx (List.ofFn ω) (List.ofFn fun i => ω (Fin.castAdd p.jb i)) fun q hq => by
      rw [bitAt_ofFn_lt _ (show q < p.base + p.jb by omega), bitAt_ofFn_lt _ hq]
      rfl]
  have hR0 : (0 : ℝ) < p.R := by
    rw [hR]
    positivity
  have hfib : ∀ u, cfrac (fun g => Q u g) ≤ p.leafCount / p.R := by
    intro u
    let xs : List ℝ :=
      (List.range p.leafCount).map fun idx => 4 * (p.R : ℝ) * D idx (List.ofFn u)
    rw [cfrac_eq (fun g => Q u g) inferInstance]
    have hsub : #(univ.filter fun g : Fin p.jb → Bool => Q u g) ≤
        #((range p.R).filter fun r : ℕ => ∃ x ∈ xs, |x - 4 * (r : ℝ)| ≤ 1) := by
      refine card_le_card_of_injOn bitsNat ?_ ?_
      · intro g hg
        rw [mem_coe, mem_filter] at hg ⊢
        obtain ⟨-, idx, hidx, hle⟩ := hg
        have hb : bitsNat g < p.R := by
          rw [hR]
          exact bitsNat_lt g
        exact ⟨mem_range.2 hb, _, List.mem_map.2 ⟨idx, List.mem_range.2 hidx, rfl⟩, hle⟩
      · intro g₁ _ g₂ _ h
        rw [← natBits_bitsNat g₁, h, natBits_bitsNat]
    have hcard := card_near_le xs p.R
    have hxs : xs.length = p.leafCount := by simp [xs]
    have hc : (Fintype.card (Fin p.jb → Bool) : ℝ) = p.R := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hR]
    unfold fracOf
    rw [hc]
    refine div_le_div_of_nonneg_right ?_ hR0.le
    exact_mod_cast (hsub.trans hcard).trans hxs.le
  calc cfrac (fun ω : Fin p.len → Bool => p.NearThreshold D (List.ofFn ω))
      = cfrac (fun ω : Fin (p.base + p.jb) → Bool =>
          Q (fun i => ω (Fin.castAdd p.jb i)) (fun j => ω (Fin.natAdd p.base j))) :=
        cfrac_congr key
    _ = cfrac (fun x : (Fin p.base → Bool) × (Fin p.jb → Bool) => Q x.1 x.2) :=
        cfrac_append Q
    _ = avgOf (fun u => cfrac (fun g => Q u g)) := cfrac_prod_left _
    _ ≤ p.leafCount / p.R := avgOf_le _ _ hfib

theorem leaf_ratio (p : Params) (hR : p.R = 2 ^ p.jb) (hJ : 1000 * (p.leafCount + 1) ≤ p.R) :
    (p.leafCount : ℝ) / p.R ≤ 1 / 1000 := by
  have hR0 : (0 : ℝ) < p.R := by
    rw [hR]
    positivity
  rw [div_le_div_iff₀ hR0 (by norm_num)]
  have : ((1000 * (p.leafCount + 1) : ℕ) : ℝ) ≤ p.R := by exact_mod_cast hJ
  push_cast at this
  linarith

def roundIdx (n k : ℕ) (j : Fin 80) : ℕ := j.val * (n + 1) + (k - 1)

theorem roundIdx_lt {n k : ℕ} {j₁ j₂ : Fin 80} (h : j₁.val < j₂.val) :
    roundIdx n k j₁ + 1 ≤ roundIdx n k j₂ := by
  have := Nat.mul_le_mul_right (n + 1) (show j₁.val + 1 ≤ j₂.val from h)
  rw [Nat.add_mul, one_mul] at this
  unfold roundIdx
  omega

theorem roundIdx_inj (p : Params) (k : ℕ) :
    Function.Injective fun x : (Σ j : Fin 80, Fin (p.segLen (roundIdx p.n k j))) =>
      randOff (deg p.s) p.n p.F (roundIdx p.n k x.1) + x.2.val := by
  rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
  have h' : randOff (deg p.s) p.n p.F (roundIdx p.n k j₁) + b₁.val =
      randOff (deg p.s) p.n p.F (roundIdx p.n k j₂) + b₂.val := h
  have hb₁ := b₁.isLt
  have hb₂ := b₂.isLt
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h2 := randOff_mono (deg p.s) p.n p.F (roundIdx_lt (n := p.n) (k := k) hlt)
      rw [randOff_add_one] at h2
      have h3 : roundRand (deg p.s) p.n p.F (roundIdx p.n k j₁) =
          p.segLen (roundIdx p.n k j₁) := rfl
      omega
    · have h2 := randOff_mono (deg p.s) p.n p.F (roundIdx_lt (n := p.n) (k := k) hlt)
      rw [randOff_add_one] at h2
      have h3 : roundRand (deg p.s) p.n p.F (roundIdx p.n k j₂) =
          p.segLen (roundIdx p.n k j₂) := rfl
      omega
  subst hj
  have hb : b₁ = b₂ := Fin.ext (by omega)
  subst hb
  rfl

theorem frac_not_roundResolved (p : Params) (A : Approximator) (hT : p.rounds = 80 * (p.n + 1))
    (hB : randOff (deg p.s) p.n p.F p.rounds ≤ p.len) (hn : 1 ≤ p.n) (hF : Exact3 p.n p.F)
    (hsol : ∃ x, Solution p.n p.F x)
    (hgap : ∀ τ < p.rounds, ∀ (π : ℕ → Bool) (x : Fin (roundOf p.n p.F τ).1 → Bool),
      UniquePinned (roundOf p.n p.F τ).1 (roundOf p.n p.F τ).2.1 (roundOf p.n p.F τ).2.2 π x →
      cfrac (fun w : (Fin (roundOf p.n p.F τ).1 → Bits (deg p.s)) ×
          (Fin (roundOf p.n p.F τ).1 → Bits (deg p.s)) =>
        ∃ i, score A p.s (roundOf p.n p.F τ).1 (roundOf p.n p.F τ).2.1 (roundOf p.n p.F τ).2.2
            w.1 w.2 π i (tag w.1 x) (tag w.2 x) (x i) -
          score A p.s (roundOf p.n p.F τ).1 (roundOf p.n p.F τ).2.1 (roundOf p.n p.F τ).2.2
            w.1 w.2 π i (tag w.1 x) (tag w.2 x) (!x i) ≤ 2) ≤ 1 / 1000) :
    cfrac (fun ω : Fin p.len → Bool => ∀ τ < p.rounds, ¬ p.RoundResolved A τ (List.ofFn ω)) ≤
      (7001 / 8000 : ℝ) ^ 80 := by
  have hs : 1 ≤ #(univ.filter fun x : Fin p.n → Bool => Solution p.n p.F x) := by
    obtain ⟨x, hx⟩ := hsol
    exact card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
  have hsn : #(univ.filter fun x : Fin p.n → Bool => Solution p.n p.F x) ≤ 2 ^ p.n := by
    calc #(univ.filter fun x : Fin p.n → Bool => Solution p.n p.F x)
        ≤ Fintype.card (Fin p.n → Bool) := card_le_univ _
      _ = 2 ^ p.n := by simp
  obtain ⟨k, hk1, hkn, hlo, hhi⟩ := exists_level hs hsn
  have hτT : ∀ j, roundIdx p.n k j + 1 ≤ p.rounds := by
    intro j
    have h1 : (j.val + 1) * (p.n + 1) ≤ 80 * (p.n + 1) :=
      Nat.mul_le_mul_right _ (show j.val + 1 ≤ 80 from j.isLt)
    rw [Nat.add_mul, one_mul] at h1
    unfold roundIdx
    omega
  have hmod : ∀ j, roundIdx p.n k j % (p.n + 1) + 1 = k := by
    intro j
    unfold roundIdx
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (show k - 1 < p.n + 1 by omega)]
    omega
  have hlt : ∀ j, randOff (deg p.s) p.n p.F (roundIdx p.n k j + 1) ≤ p.len :=
    fun j => (randOff_mono _ _ _ (hτT j)).trans hB
  let ι : (Σ j : Fin 80, Fin (p.segLen (roundIdx p.n k j))) → Fin p.len := fun x =>
    ⟨randOff (deg p.s) p.n p.F (roundIdx p.n k x.1) + x.2.val, by
      have := seg_bound p _ (hlt x.1)
      have := x.2.isLt
      omega⟩
  have hι : Function.Injective ι := fun x y h => roundIdx_inj p k (congrArg Fin.val h)
  let Q : ∀ j : Fin 80, (Fin (p.segLen (roundIdx p.n k j)) → Bool) → Prop := fun j f =>
    ¬ segResolved A p.s (roundOf p.n p.F (roundIdx p.n k j)).1
      (roundOf p.n p.F (roundIdx p.n k j)).2.1 (roundOf p.n p.F (roundIdx p.n k j)).2.2 f
  have hseg : ∀ j, cfrac (Q j) ≤ 7001 / 8000 := by
    intro j
    have hU := frac_iso (k := roundIdx p.n k j % (p.n + 1) + 1) hn hF hs
      (by rw [hmod j]; exact hlo) (by rw [hmod j]; exact hhi)
    have h1 := frac_seg A p.s (roundOf p.n p.F (roundIdx p.n k j)).1
      (roundOf p.n p.F (roundIdx p.n k j)).2.1 (roundOf p.n p.F (roundIdx p.n k j)).2.2
      (ε := 1 / 1000) (by norm_num) hU (hgap (roundIdx p.n k j) (hτT j))
    refine h1.trans (le_of_eq ?_)
    norm_num
  calc cfrac (fun ω : Fin p.len → Bool => ∀ τ < p.rounds, ¬ p.RoundResolved A τ (List.ofFn ω))
      ≤ cfrac (fun ω : Fin p.len → Bool =>
          (fun f : (Σ j : Fin 80, Fin (p.segLen (roundIdx p.n k j))) → Bool =>
            ∀ j, Q j (fun b => f ⟨j, b⟩)) (fun x => ω (ι x))) := by
        refine cfrac_mono fun ω h j => ?_
        exact (roundResolved_iff_seg p A (roundIdx p.n k j) (hlt j) ω).not.1 (h _ (hτT j))
    _ = cfrac (fun f : (Σ j : Fin 80, Fin (p.segLen (roundIdx p.n k j))) → Bool =>
          ∀ j, Q j (fun b => f ⟨j, b⟩)) :=
        cfrac_comp_inj ι hι (fun f => ∀ j, Q j (fun b => f ⟨j, b⟩))
    _ = ∏ j, cfrac (Q j) := cfrac_sigma Q
    _ ≤ ∏ _j : Fin 80, (7001 / 8000 : ℝ) :=
        Finset.prod_le_prod₀ (fun j _ => cfrac_nonneg _) fun j _ => hseg j
    _ = (7001 / 8000 : ℝ) ^ 80 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem frac_sat (p : Params) (A : Approximator) (D : ℕ → Word → ℝ)
    (hT : p.rounds = 80 * (p.n + 1)) (hB : randOff (deg p.s) p.n p.F p.rounds ≤ p.len)
    (hn : 1 ≤ p.n) (hF : Exact3 p.n p.F) (hsol : ∃ x, Solution p.n p.F x)
    (hgap : ∀ τ < p.rounds, ∀ (π : ℕ → Bool) (x : Fin (roundOf p.n p.F τ).1 → Bool),
      UniquePinned (roundOf p.n p.F τ).1 (roundOf p.n p.F τ).2.1 (roundOf p.n p.F τ).2.2 π x →
      cfrac (fun w : (Fin (roundOf p.n p.F τ).1 → Bits (deg p.s)) ×
          (Fin (roundOf p.n p.F τ).1 → Bits (deg p.s)) =>
        ∃ i, score A p.s (roundOf p.n p.F τ).1 (roundOf p.n p.F τ).2.1 (roundOf p.n p.F τ).2.2
            w.1 w.2 π i (tag w.1 x) (tag w.2 x) (x i) -
          score A p.s (roundOf p.n p.F τ).1 (roundOf p.n p.F τ).2.1 (roundOf p.n p.F τ).2.2
            w.1 w.2 π i (tag w.1 x) (tag w.2 x) (!x i) ≤ 2) ≤ 1 / 1000)
    (hD : ∀ idx w w', (∀ q < p.base, bitAt w q = bitAt w' q) → D idx w = D idx w')
    (hR : p.R = 2 ^ p.jb) (hJ : 1000 * (p.leafCount + 1) ≤ p.R) :
    98 / 100 ≤ cfrac (fun ω : Fin p.len → Bool =>
      (∃ τ < p.rounds, p.RoundResolved A τ (List.ofFn ω)) ∧ ¬ p.NearThreshold D (List.ofFn ω)) := by
  have h1 := frac_not_roundResolved p A hT hB hn hF hsol hgap
  have h2 := (frac_nearThreshold p D hD hR).trans (leaf_ratio p hR hJ)
  have h4 := cfrac_or_le
    (fun ω : Fin p.len → Bool => ∀ τ < p.rounds, ¬ p.RoundResolved A τ (List.ofFn ω))
    (fun ω => p.NearThreshold D (List.ofFn ω))
  have h5 := cfrac_add_not (fun ω : Fin p.len → Bool =>
    (∃ τ < p.rounds, p.RoundResolved A τ (List.ofFn ω)) ∧ ¬ p.NearThreshold D (List.ofFn ω))
  have h6 : cfrac (fun ω : Fin p.len → Bool =>
      ¬ ((∃ τ < p.rounds, p.RoundResolved A τ (List.ofFn ω)) ∧ ¬ p.NearThreshold D (List.ofFn ω))) =
      cfrac (fun ω : Fin p.len → Bool =>
        (∀ τ < p.rounds, ¬ p.RoundResolved A τ (List.ofFn ω)) ∨
          p.NearThreshold D (List.ofFn ω)) := by
    refine cfrac_congr fun ω => ⟨fun h => ?_, ?_⟩
    · by_cases hg : p.NearThreshold D (List.ofFn ω)
      · exact Or.inr hg
      · exact Or.inl fun τ hτ hh => h ⟨⟨τ, hτ, hh⟩, hg⟩
    · rintro (h | h) ⟨⟨τ, hτ, hh⟩, hg⟩
      · exact h τ hτ hh
      · exact hg h
  have h7 : (7001 / 8000 : ℝ) ^ 80 ≤ 19 / 1000 := by norm_num
  linarith

theorem frac_unsat (p : Params) (D : ℕ → Word → ℝ) (hF : ¬ Sat p.F)
    (hD : ∀ idx w w', (∀ q < p.base, bitAt w q = bitAt w' q) → D idx w = D idx w')
    (hR : p.R = 2 ^ p.jb) (hJ : 1000 * (p.leafCount + 1) ≤ p.R) :
    999 / 1000 ≤ cfrac (fun ω : Fin p.len → Bool => ¬ p.NearThreshold D (List.ofFn ω) ∧
      ∀ (τ : ℕ) (π : ℕ → Bool) (w : Fin (roundOf p.n p.F τ).1 → Bool),
        ¬ (Solution (roundOf p.n p.F τ).1 (roundOf p.n p.F τ).2.1 w ∧
          Pinned (roundOf p.n p.F τ).1 (roundOf p.n p.F τ).2.2 π w)) := by
  have h2 := (frac_nearThreshold p D hD hR).trans (leaf_ratio p hR hJ)
  have h5 := cfrac_add_not (fun ω : Fin p.len → Bool => p.NearThreshold D (List.ofFn ω))
  have h6 : cfrac (fun ω : Fin p.len → Bool => ¬ p.NearThreshold D (List.ofFn ω) ∧
      ∀ (τ : ℕ) (π : ℕ → Bool) (w : Fin (roundOf p.n p.F τ).1 → Bool),
        ¬ (Solution (roundOf p.n p.F τ).1 (roundOf p.n p.F τ).2.1 w ∧
          Pinned (roundOf p.n p.F τ).1 (roundOf p.n p.F τ).2.2 π w)) =
      cfrac (fun ω : Fin p.len → Bool => ¬ p.NearThreshold D (List.ofFn ω)) :=
    cfrac_congr fun ω => and_iff_left fun τ π w => iso_unsat hF π w
  linarith

theorem paramsOf_R_pow (s₀ N₀ : ℕ) (G : CNF) :
    (paramsOf s₀ N₀ G).R = 2 ^ (paramsOf s₀ N₀ G).jb := by
  simp only [paramsOf]
  rw [Nat.log_pow (by norm_num)]

theorem paramsOf_leafCount (s₀ N₀ : ℕ) (G : CNF) :
    1000 * ((paramsOf s₀ N₀ G).leafCount + 1) ≤ (paramsOf s₀ N₀ G).R := by
  simp only [paramsOf, Params.leafCount]
  exact Nat.le_pow_clog one_lt_two _

theorem paramsOf_base (s₀ N₀ : ℕ) (G : CNF) :
    randOff (deg (paramsOf s₀ N₀ G).s) (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F
      (paramsOf s₀ N₀ G).rounds ≤ (paramsOf s₀ N₀ G).len :=
  Nat.le_add_right _ _

theorem checkCl_length (n k j : ℕ) : (checkCl n k j).length = 5 * n + 4 * (n - 1) + 4 := by
  simp [checkCl, andCl, xorCl, eqCl, List.length_flatMap]
  omega

theorem isoForm_length (n k : ℕ) (F : CNF) :
    (isoForm n k F).2.1.length = F.length + k * (5 * n + 4 * (n - 1) + 4) := by
  simp [isoForm, List.length_flatMap, checkCl_length]

theorem iso_pins_lt (n k : ℕ) (F : CNF) :
    ∀ q ∈ (isoForm n k F).2.2, q < (isoForm n k F).1 := by
  intro q hq
  simp only [isoForm, isoPinList, List.mem_map, List.mem_range] at hq ⊢
  obtain ⟨j, hj, rfl⟩ := hq
  omega

theorem sOf_round_le (X n : ℕ) (F : CNF) (τ : ℕ) :
    sOf (sOf X (roundOf n F n).1 (roundOf n F n).2.1.length) (roundOf n F τ).1
      (roundOf n F τ).2.1.length = sOf X (roundOf n F n).1 (roundOf n F n).2.1.length := by
  have hk : τ % (n + 1) + 1 ≤ n % (n + 1) + 1 := by
    rw [Nat.mod_eq_of_lt (Nat.lt_add_one n)]
    have := Nat.mod_lt τ (show 0 < n + 1 by omega)
    omega
  have h1 : (roundOf n F τ).1 ≤ (roundOf n F n).1 := by
    simp only [roundOf, isoForm]
    have a1 := Nat.mul_le_mul_right n hk
    have a2 := Nat.mul_le_mul_right (2 * n - 1) hk
    omega
  have h2 : (roundOf n F τ).2.1.length ≤ (roundOf n F n).2.1.length := by
    simp only [roundOf, isoForm_length]
    have := Nat.mul_le_mul_right (5 * n + 4 * (n - 1) + 4) hk
    omega
  have h3 : Nat.clog 2 ((roundOf n F τ).1 + (roundOf n F τ).2.1.length + 2) ≤
      sOf X (roundOf n F n).1 (roundOf n F n).2.1.length :=
    le_trans (Nat.clog_mono_right 2 (by omega)) (le_max_right _ _)
  exact max_eq_left h3

theorem sOf_round (s₀ N₀ : ℕ) (G : CNF) (τ : ℕ) :
    sOf (paramsOf s₀ N₀ G).s (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1
      (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).2.1.length = (paramsOf s₀ N₀ G).s :=
  sOf_round_le _ _ _ _

theorem not_sat_norm3 {G : CNF} (hG : ¬ Sat G) : ¬ Sat (norm3 G).2 := by
  rintro ⟨a, ha⟩
  refine hG ((norm3_sat_iff G).2 ⟨fun i => a i, ?_⟩)
  unfold Solution
  rw [← ha]
  refine holds_congr fun d hd l hl => ?_
  have hlt := ((norm3_exact3 G) d hd).2.2 l hl
  unfold Statements.ext
  simp only [hlt, ↓reduceDIte]

theorem rand_sat_frac (c : ℝ) (hc : √(Real.log 2) < c) (N₀ : ℕ) :
    ∃ s₀ : ℕ, 2 ≤ s₀ ∧ ∀ (s₁ : ℕ) (G : CNF) (A : Approximator) (D : ℕ → Word → ℝ),
      s₀ ≤ s₁ → Approximates A (fun N => if N < N₀ then 0 else 1 / 2 + c / √(N : ℝ)) →
      Sat G →
      (∀ idx w w', (∀ q < (paramsOf s₁ N₀ G).base, bitAt w q = bitAt w' q) → D idx w = D idx w') →
      98 / 100 ≤ cfrac (fun ω : Fin (paramsOf s₁ N₀ G).len → Bool =>
        (∃ τ < (paramsOf s₁ N₀ G).rounds, (paramsOf s₁ N₀ G).RoundResolved A τ (List.ofFn ω)) ∧
          ¬ (paramsOf s₁ N₀ G).NearThreshold D (List.ofFn ω)) := by
  obtain ⟨s₀, hs₀2, hgf⟩ := gap_frac c hc N₀
  refine ⟨s₀, hs₀2, fun s₁ G A D hs hA hG hD => ?_⟩
  have hps : s₀ ≤ (paramsOf s₁ N₀ G).s :=
    hs.trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_sOf _ _ _))
  have hn3 : 3 ≤ (paramsOf s₁ N₀ G).n := three_le_norm3 G
  have hF : Exact3 (paramsOf s₁ N₀ G).n (paramsOf s₁ N₀ G).F := norm3_exact3 G
  refine frac_sat (paramsOf s₁ N₀ G) A D rfl (paramsOf_base s₁ N₀ G) (by omega) hF
    ((norm3_sat_iff G).1 hG) ?_ hD (paramsOf_R_pow s₁ N₀ G) (paramsOf_leafCount s₁ N₀ G)
  intro τ _ π x hu
  obtain ⟨hN, h⟩ := hgf (paramsOf s₁ N₀ G).s
    (roundOf (paramsOf s₁ N₀ G).n (paramsOf s₁ N₀ G).F τ).1
    (roundOf (paramsOf s₁ N₀ G).n (paramsOf s₁ N₀ G).F τ).2.1.length hps
  rw [sOf_round] at hN h
  refine (cfrac_eq _ _).trans_le (h A _ _ _ π x rfl (iso_exact3 (by omega) hF)
    (hn3.trans (iso_le_size _ _)) (iso_pins_lt _ _ _) hu hA ?_)
  show _ ≤ ite _ _ _
  simp only [not_lt.2 hN, ↓reduceIte, le_refl]

theorem rand_unsat_frac (s₀ N₀ : ℕ) (G : CNF) (D : ℕ → Word → ℝ) (hG : ¬ Sat G)
    (hD : ∀ idx w w', (∀ q < (paramsOf s₀ N₀ G).base, bitAt w q = bitAt w' q) →
      D idx w = D idx w') :
    999 / 1000 ≤ cfrac (fun ω : Fin (paramsOf s₀ N₀ G).len → Bool =>
      ¬ (paramsOf s₀ N₀ G).NearThreshold D (List.ofFn ω) ∧
        ∀ (τ : ℕ) (π : ℕ → Bool)
          (w : Fin (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1 → Bool),
          ¬ (Solution (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1
              (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).2.1 w ∧
            Pinned (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1
              (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).2.2 π w)) :=
  frac_unsat (paramsOf s₀ N₀ G) D (not_sat_norm3 hG) hD (paramsOf_R_pow s₀ N₀ G)
    (paramsOf_leafCount s₀ N₀ G)

end B0016
