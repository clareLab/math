module

public import B0016.Main.Fraction
public import B0016.Main.Value
public import B0016.Leaf.Block

@[expose] public section

namespace B0016

open B0016.Statements Classical

theorem tv_le_one (A : Approximator) (C D : Sampler) : tv A C D ≤ 1 := by
  by_cases h : C.out.length = D.out.length
  · rw [tv_eq_tvd A C D _ rfl h.symm]
    exact tvd_le_one (isDistr_distrOf A _ _ rfl) (isDistr_distrOf A _ _ h.symm)
  · rw [tv_of_length_ne A C D h]

theorem tv_self (A : Approximator) (C : Sampler) : tv A C C = 0 := by
  unfold tv
  simp

theorem prob_constOne (A : Approximator) (b : Bool) (y : Word) :
    prob A ⟨[.const b], [0]⟩ y = if [b] = y then 1 else 0 := rfl

theorem tv_farPair (A : Approximator) : tv A farPair.1 farPair.2 = 1 := by
  rw [tv_eq_of_length A farPair.1 farPair.2 rfl]
  have e : ∀ y, |prob A farPair.1 y - prob A farPair.2 y| =
      prob A farPair.1 y + prob A farPair.2 y := by
    intro y
    show |prob A ⟨[.const false], [0]⟩ y - prob A ⟨[.const true], [0]⟩ y| =
      prob A ⟨[.const false], [0]⟩ y + prob A ⟨[.const true], [0]⟩ y
    rw [prob_constOne, prob_constOne]
    by_cases h0 : [false] = y
    · subst h0
      norm_num
    · rw [ite_eq_right h0]
      split_ifs <;> norm_num
  have h1 := sum_prob A farPair.1
  have h2 : ∑ y ∈ words farPair.1.out.length, prob A farPair.2 y = 1 := sum_prob A farPair.2
  rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib, h1, h2]
  norm_num

theorem tv_nearPair (A : Approximator) : tv A nearPair.1 nearPair.2 = 0 :=
  tv_self A nearPair.1

theorem satB_iff (G : CNF) : satB G = true ↔ Sat G := by
  unfold satB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a, -, h⟩
    exact ⟨_, h⟩
  · rintro ⟨a, ha⟩
    refine ⟨bitsNat (fun k : Fin (varCount G) => a k), List.mem_range.2 (bitsNat_lt _), ?_⟩
    refine (holds_congr fun c hc l hl => ?_).trans ha
    show (bitsNat (fun k : Fin (varCount G) => a k)).testBit l.1 = a l.1
    rw [testBit_bitsNat, ext_of_lt _ (lt_varCount hc hl)]

theorem tv_red_small (A : Approximator) (q : Polynomial ℕ) (s₀ N₀ L₀ : ℕ) (G : CNF)
    (h : (encCNF G).length < L₀ ∨ G = [] ∨ [] ∈ G) :
    tv A (red q s₀ N₀ L₀ G).1 (red q s₀ N₀ L₀ G).2 = if Sat G then 1 else 0 := by
  rw [red, ite_eq_left h]
  by_cases hs : Sat G
  · rw [ite_eq_left ((satB_iff G).2 hs), ite_eq_left hs]
    exact tv_farPair A
  · rw [ite_eq_right (fun hb => hs ((satB_iff G).1 hb)), ite_eq_right hs]
    exact tv_nearPair A

theorem avg_ge_of_frac {L : ℕ} (f : (Fin L → Bool) → ℝ) (P : (Fin L → Bool) → Prop) {a b : ℝ}
    (hf : ∀ σ, 0 ≤ f σ) (hb : 0 ≤ b) (hP : a ≤ cfrac P) (h : ∀ σ, P σ → b ≤ f σ) :
    a * b ≤ (∑ σ, f σ) / 2 ^ L := by
  have hc : (Fintype.card (Fin L → Bool) : ℝ) = 2 ^ L := by simp
  unfold cfrac at hP
  rw [hc, le_div_iff₀ (by positivity)] at hP
  rw [le_div_iff₀ (by positivity)]
  have hs : b * ∑ σ : Fin L → Bool, (if P σ then (1 : ℝ) else 0) ≤ ∑ σ, f σ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    split_ifs with hσ
    · rw [mul_one]
      exact h σ hσ
    · rw [mul_zero]
      exact hf σ
  calc a * b * 2 ^ L = b * (a * 2 ^ L) := by ring
    _ ≤ b * ∑ σ : Fin L → Bool, (if P σ then (1 : ℝ) else 0) :=
      mul_le_mul_of_nonneg_left hP hb
    _ ≤ ∑ σ, f σ := hs

theorem avg_le_of_frac {L : ℕ} (f : (Fin L → Bool) → ℝ) (P : (Fin L → Bool) → Prop) {a b : ℝ}
    (hf : ∀ σ, f σ ≤ 1) (hb : 0 ≤ b) (hP : a ≤ cfrac P) (h : ∀ σ, P σ → f σ ≤ b) :
    (∑ σ, f σ) / 2 ^ L ≤ b + (1 - a) := by
  have hc : (Fintype.card (Fin L → Bool) : ℝ) = 2 ^ L := by simp
  unfold cfrac at hP
  rw [hc, le_div_iff₀ (by positivity)] at hP
  rw [div_le_iff₀ (by positivity)]
  have hs : ∑ σ, f σ ≤ ∑ σ : Fin L → Bool, ((b + 1) - if P σ then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun σ _ => ?_
    split_ifs with hσ
    · linarith [h σ hσ]
    · linarith [hf σ]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc] at hs
  nlinarith

theorem tv_red_ge (A : Approximator) (q : Polynomial ℕ) (s₀ N₀ L₀ : ℕ) (G : CNF)
    (h : ¬ ((encCNF G).length < L₀ ∨ G = [] ∨ [] ∈ G))
    (P : (Fin (paramsOf s₀ N₀ G).len → Bool) → Prop) (hP : 98 / 100 ≤ cfrac P)
    (hs : ∀ σ, P σ → 99 / 100 ≤ tvS A (List.ofFn σ) (coreOf q s₀ N₀ G)) :
    97 / 100 ≤ tv A (red q s₀ N₀ L₀ G).1 (red q s₀ N₀ L₀ G).2 := by
  rw [tv_red A q s₀ N₀ L₀ G h]
  have := avg_ge_of_frac (fun σ => tvS A (List.ofFn σ) (coreOf q s₀ N₀ G)) P
    (fun σ => tvS_nonneg A _ _) (by norm_num) hP hs
  linarith

theorem tv_red_le (A : Approximator) (q : Polynomial ℕ) (s₀ N₀ L₀ : ℕ) (G : CNF)
    (h : ¬ ((encCNF G).length < L₀ ∨ G = [] ∨ [] ∈ G))
    (P : (Fin (paramsOf s₀ N₀ G).len → Bool) → Prop) (hP : 999 / 1000 ≤ cfrac P)
    (hs : ∀ σ, P σ → tvS A (List.ofFn σ) (coreOf q s₀ N₀ G) ≤ 1 / 100) :
    tv A (red q s₀ N₀ L₀ G).1 (red q s₀ N₀ L₀ G).2 ≤ 3 / 100 := by
  rw [tv_red A q s₀ N₀ L₀ G h]
  have := avg_le_of_frac (fun σ => tvS A (List.ofFn σ) (coreOf q s₀ N₀ G)) P
    (fun σ => tv_le_one A _ _) (by norm_num) hP hs
  linarith

theorem leaves_bal (op : Fml → Fml → Fml)
    (hop : ∀ a b, (op a b).leaves = a.leaves ++ b.leaves) :
    ∀ (fuel : ℕ) (l : List Fml), ∀ i ∈ (Fml.bal op fuel l).leaves,
      i = 0 ∨ ∃ f ∈ l, i ∈ f.leaves := by
  intro fuel
  induction fuel with
  | zero =>
    intro l i hi
    have e : Fml.bal op 0 l = .lit 0 true := rfl
    rw [e] at hi
    exact Or.inl (List.mem_singleton.1 hi)
  | succ k ih =>
    intro l i hi
    match l, hi with
    | [], hi =>
      have e : Fml.bal op (k + 1) [] = .lit 0 true := rfl
      rw [e] at hi
      exact Or.inl (List.mem_singleton.1 hi)
    | [a], hi =>
      have e : Fml.bal op (k + 1) [a] = a := rfl
      rw [e] at hi
      exact Or.inr ⟨a, List.mem_singleton_self a, hi⟩
    | a :: b :: r, hi =>
      have e : Fml.bal op (k + 1) (a :: b :: r) =
          op (Fml.bal op k ((a :: b :: r).take ((a :: b :: r).length / 2)))
            (Fml.bal op k ((a :: b :: r).drop ((a :: b :: r).length / 2))) := rfl
      rw [e, hop, List.mem_append] at hi
      rcases hi with hi | hi
      · rcases ih _ i hi with h0 | ⟨f, hf, hi⟩
        · exact Or.inl h0
        · exact Or.inr ⟨f, List.mem_of_mem_take hf, hi⟩
      · rcases ih _ i hi with h0 | ⟨f, hf, hi⟩
        · exact Or.inl h0
        · exact Or.inr ⟨f, List.mem_of_mem_drop hf, hi⟩

theorem leaves_decodeFml (G : CNF) (n q T i : ℕ) (hi : i ∈ (decodeFml G n q T).leaves) :
    i = 0 ∨ ∃ τ < T, ∃ u < q, ∃ v < q, ∃ c ∈ G, ∃ l ∈ c, i = leafIdx n q τ u v l.1 := by
  unfold decodeFml Fml.ors at hi
  rcases leaves_bal Fml.or (fun _ _ => rfl) _ _ i hi with h0 | ⟨f, hf, hi⟩
  · exact Or.inl h0
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hf
  obtain ⟨τ, hτ, u, hu, v, hv, rfl⟩ := hf
  unfold Fml.ands at hi
  rcases leaves_bal Fml.and (fun _ _ => rfl) _ _ i hi with h0 | ⟨g, hg, hi⟩
  · exact Or.inl h0
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
  rcases leaves_bal Fml.or (fun _ _ => rfl) _ _ i hi with h0 | ⟨g, hg, hi⟩
  · exact Or.inl h0
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
  exact Or.inr ⟨τ, hτ, u, hu, v, hv, c, hc, l, hl, List.mem_singleton.1 hi⟩

theorem leafIdx_lt {n q T τ u v j : ℕ} (hτ : τ < T) (hu : u < q) (hv : v < q) (hj : j < n) :
    leafIdx n q τ u v j < T * q * q * n :=
  mul_add_lt (mul_add_lt (mul_add_lt hτ hu) hv) hj

theorem varCount_pos {G : CNF} (hG : G ≠ []) (hc : [] ∉ G) : 0 < varCount G := by
  obtain ⟨c, hcG⟩ := List.exists_mem_of_ne_nil G hG
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c (fun e => hc (e ▸ hcG))
  exact lt_of_le_of_lt (Nat.zero_le _) (lt_varCount hcG hl)

theorem leaves_lt (s₀ N₀ : ℕ) (G : CNF) (hG : G ≠ []) (hc : [] ∉ G) :
    ∀ i ∈ (fmlOf s₀ N₀ G).leaves, i < (paramsOf s₀ N₀ G).leafCount := by
  intro i hi
  have hn : 0 < (paramsOf s₀ N₀ G).n₀ := varCount_pos hG hc
  have hq : 0 < 2 ^ deg (paramsOf s₀ N₀ G).s := Nat.two_pow_pos _
  have hT := rounds_pos s₀ N₀ G
  rcases leaves_decodeFml G (paramsOf s₀ N₀ G).n₀ (2 ^ deg (paramsOf s₀ N₀ G).s)
      (paramsOf s₀ N₀ G).rounds i hi with rfl | ⟨τ, hτ, u, hu, v, hv, c, hcG, l, hl, rfl⟩
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hT hq) hq) hn
  · exact leafIdx_lt hτ hu hv (lt_varCount hcG hl)

theorem div_mod_mul_add {X j n : ℕ} (hj : j < n) :
    (X * n + j) / n = X ∧ (X * n + j) % n = j := by
  have hn : 0 < n := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem leafOf_leafIdx (p : Params) (q : Polynomial ℕ) {τ u v j : ℕ} (hu : u < 2 ^ deg p.s)
    (hv : v < 2 ^ deg p.s) (hj : j < p.n₀) :
    p.leafOf q (leafIdx p.n₀ (2 ^ deg p.s) τ u v j) = p.edLeaf q τ j u v := by
  obtain ⟨a1, a2⟩ := div_mod_mul_add (X := (τ * 2 ^ deg p.s + u) * 2 ^ deg p.s + v) hj
  obtain ⟨b1, b2⟩ := div_mod_mul_add (X := τ * 2 ^ deg p.s + u) hv
  obtain ⟨c1, c2⟩ := div_mod_mul_add (X := τ) hu
  unfold Params.leafOf leafIdx
  rw [a1, a2, b1, b2, c1, c2]

theorem edLeaf_eq (p : Params) (q : Polynomial ℕ) {τ i : ℕ} (u v : ℕ)
    (hi : i < (roundOf p.n p.F τ).1) :
    p.edLeaf q τ i u v =
      (leafS q (p.layout τ) p.s (roundOf p.n p.F τ).1 (roundOf p.n p.F τ).2.1
          (roundOf p.n p.F τ).2.2 ⟨i, hi⟩ (natBits (deg p.s) u) (natBits (deg p.s) v) false,
        leafS q (p.layout τ) p.s (roundOf p.n p.F τ).1 (roundOf p.n p.F τ).2.1
          (roundOf p.n p.F τ).2.2 ⟨i, hi⟩ (natBits (deg p.s) u) (natBits (deg p.s) v) true) := by
  simp only [Params.edLeaf]
  rw [dite_eq_left hi]

theorem rand_bounds (p : Params) (τ B : ℕ) (hτ : randOff (deg p.s) p.n p.F (τ + 1) ≤ B) :
    (p.layout τ).vec0 + (roundOf p.n p.F τ).1 * deg p.s ≤ B ∧
      (p.layout τ).vec1 + (roundOf p.n p.F τ).1 * deg p.s ≤ B ∧
      (p.layout τ).pin + (roundOf p.n p.F τ).2.2.length ≤ B := by
  rw [randOff_add_one] at hτ
  unfold roundRand at hτ
  simp only [Params.layout]
  have e : 2 * (roundOf p.n p.F τ).1 * deg p.s =
      (roundOf p.n p.F τ).1 * deg p.s + (roundOf p.n p.F τ).1 * deg p.s := by ring
  omega

theorem round_le_base (s₀ N₀ : ℕ) (G : CNF) {τ : ℕ} (hτ : τ < (paramsOf s₀ N₀ G).rounds) :
    randOff (deg (paramsOf s₀ N₀ G).s) (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F (τ + 1) ≤
      (paramsOf s₀ N₀ G).base :=
  randOff_mono _ _ _ hτ

theorem base_le_len (p : Params) : p.base ≤ p.len := Nat.le_add_right _ _

theorem n₀_le_round (s₀ N₀ : ℕ) (G : CNF) (τ : ℕ) :
    (paramsOf s₀ N₀ G).n₀ ≤ (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1 :=
  le_trans (varCount_le_norm3 G) (iso_le_size _ _)

theorem idx_parts {T q n idx : ℕ} (h : idx < T * q * q * n) :
    idx % n < n ∧ idx / n / q / q < T := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  refine ⟨Nat.mod_lt _ hn, ?_⟩
  rw [Nat.div_lt_iff_lt_mul hq, Nat.div_lt_iff_lt_mul hq, Nat.div_lt_iff_lt_mul hn]
  exact h

theorem leafOf_eq (q : Polynomial ℕ) (s₀ N₀ : ℕ) (G : CNF) {idx : ℕ}
    (h : idx < (paramsOf s₀ N₀ G).leafCount) :
    ∃ τ < (paramsOf s₀ N₀ G).rounds, ∃ i,
      i < (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1 ∧ ∃ u v : ℕ,
        (paramsOf s₀ N₀ G).leafOf q idx = (paramsOf s₀ N₀ G).edLeaf q τ i u v := by
  obtain ⟨hi, hτ⟩ := idx_parts h
  exact ⟨_, hτ, _, lt_of_lt_of_le hi (n₀_le_round s₀ N₀ G _), _, _, rfl⟩

theorem rand_len (p : Params) (τ : ℕ) : (p.layout τ).len = p.len := rfl

theorem seqBlocks_out_lt {β : Type} (g : ℕ → β → List Instr × List ℕ)
    (hg : ∀ w t, ∀ o ∈ (g w t).2, o < w + instrsWidth (g w t).1) :
    ∀ (ts : List β) (w : ℕ), ∀ o ∈ (seqBlocks g ts w).2,
      o < w + instrsWidth (seqBlocks g ts w).1 := by
  intro ts
  induction ts with
  | nil =>
    intro w o ho
    simp [seqBlocks] at ho
  | cons t ts ih =>
    intro w o ho
    simp only [seqBlocks, List.mem_append] at ho
    simp only [seqBlocks, instrsWidth_append]
    rcases ho with ho | ho
    · have := hg w t o ho
      omega
    · have := ih _ o ho
      omega

theorem oracleAt_seqBlocks {β : Type} (g : ℕ → β → List Instr × List ℕ)
    (hg : ∀ w t, OracleAt w (g w t).1) :
    ∀ (ts : List β) (w : ℕ), OracleAt w (seqBlocks g ts w).1 := by
  intro ts
  induction ts with
  | nil =>
    intro w
    exact oracleAt_nil w
  | cons t ts ih =>
    intro w
    simp only [seqBlocks]
    exact oracleAt_append.2 ⟨hg w t, oracleAt_mono (Nat.le_add_right _ _) (ih _)⟩

theorem oracleAt_leafBlock (q : Polynomial ℕ) (S : RandLayout) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (i : ℕ) (u v : Bits (deg s)) (b : Bool) (w : ℕ) (t : Bits (deg s)) :
    OracleAt w (leafBlock q S s n G pins i u v b w t).1 := by
  rw [leafBlock_eq]
  dsimp only
  refine oracleAt_append.2 ⟨oracleAt_append.2 ⟨oracleAt_append.2 ⟨oracleAt_append.2
    ⟨oracleAt_append.2
    ⟨oracleAt_of_deterministic _ (rowsG_det _ _), oracleAt_of_deterministic _ ?_⟩,
    oracleAt_replicate_coin _ _⟩, oracleAt_of_deterministic _ (guardG_det _)⟩,
    oracleAt_replicate_coin _ _⟩, ?_⟩
  · intro g hg
    rw [List.mem_singleton.1 hg]
    rfl
  · intro N body r hm
    obtain ⟨-, -, rfl⟩ := Instr.oracle.inj (List.mem_singleton.1 hm)
    have := Nat.two_pow_pos (deg s)
    omega

theorem coinPrefixed_leafS (q : Polynomial ℕ) (S : RandLayout) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (i : Fin n) (u v : Bits (deg s)) (b : Bool) :
    CoinPrefixed S.len (leafS q S s n G pins i u v b) := by
  rw [leafS_eq]
  exact coinPrefixed_of_instrs _ rfl
    (oracleAt_seqBlocks _ (fun w t => oracleAt_leafBlock q S s n G pins i.val u v b w t) _ _)

theorem outBound_leafS (q : Polynomial ℕ) (S : RandLayout) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (i : Fin n) (u v : Bits (deg s)) (b : Bool) : OutBound (leafS q S s n G pins i u v b) := by
  rw [leafS_eq]
  intro o ho
  dsimp only at ho ⊢
  rw [instrsWidth_append, instrsWidth_replicate_coin]
  exact seqBlocks_out_lt _ (fun w t => leafBlock_out_lt q S s n G pins i.val u v b w t) _ _ o ho

theorem leafReg_leafS (q : Polynomial ℕ) (S : RandLayout) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (i : Fin n) (u v : Bits (deg s)) :
    LeafReg S.len (leafS q S s n G pins i u v false, leafS q S s n G pins i u v true) :=
  ⟨coinPrefixed_leafS q S s n G pins i u v false, coinPrefixed_leafS q S s n G pins i u v true,
    outBound_leafS q S s n G pins i u v false, outBound_leafS q S s n G pins i u v true⟩

theorem leafReg_leafOf (q : Polynomial ℕ) (s₀ N₀ : ℕ) (G : CNF) {idx : ℕ}
    (h : idx < (paramsOf s₀ N₀ G).leafCount) :
    LeafReg (paramsOf s₀ N₀ G).len ((paramsOf s₀ N₀ G).leafOf q idx) := by
  obtain ⟨τ, -, i, hi, u, v, e⟩ := leafOf_eq q s₀ N₀ G h
  rw [e, edLeaf_eq _ q u v hi, ← rand_len _ τ]
  exact leafReg_leafS _ _ _ _ _ _ _ _ _

theorem gapS_edLeaf (A : Approximator) (q : Polynomial ℕ) (hq : A.coins = q) (p : Params)
    {τ i : ℕ} (u v : ℕ)
    (hi : i < (roundOf p.n p.F τ).1) (hτ : randOff (deg p.s) p.n p.F (τ + 1) ≤ p.len)
    (ρ : Word) (hρ : ρ.length = p.len) :
    gapS A ρ (p.edLeaf q τ i u v) =
      score A p.s (roundOf p.n p.F τ).1 (roundOf p.n p.F τ).2.1 (roundOf p.n p.F τ).2.2
          (vecOf ρ (p.layout τ).vec0 (deg p.s) (roundOf p.n p.F τ).1)
          (vecOf ρ (p.layout τ).vec1 (deg p.s) (roundOf p.n p.F τ).1) (p.pinOf τ ρ) ⟨i, hi⟩
          (natBits (deg p.s) u) (natBits (deg p.s) v) true -
        score A p.s (roundOf p.n p.F τ).1 (roundOf p.n p.F τ).2.1 (roundOf p.n p.F τ).2.2
          (vecOf ρ (p.layout τ).vec0 (deg p.s) (roundOf p.n p.F τ).1)
          (vecOf ρ (p.layout τ).vec1 (deg p.s) (roundOf p.n p.F τ).1) (p.pinOf τ ρ) ⟨i, hi⟩
          (natBits (deg p.s) u) (natBits (deg p.s) v) false := by
  obtain ⟨h₀, h₁, h₂⟩ := rand_bounds p τ p.len hτ
  rw [edLeaf_eq p q u v hi]
  unfold gapS
  dsimp only
  rw [sEnt_leaf A q hq (p.layout τ) p.s _ _ _ ⟨i, hi⟩ _ _ false ρ hρ h₀ h₁ h₂,
    sEnt_leaf A q hq (p.layout τ) p.s _ _ _ ⟨i, hi⟩ _ _ true ρ hρ h₀ h₁ h₂]
  have hpin : p.pinOf τ ρ = fun k => bitAt ρ ((p.layout τ).pin + k) := rfl
  rw [hpin]
  ring

theorem gapS_leafOf_congr (A : Approximator) (q : Polynomial ℕ) (hq : A.coins = q) (s₀ N₀ : ℕ)
    (G : CNF) {idx : ℕ}
    (h : idx < (paramsOf s₀ N₀ G).leafCount) (ρ ρ' : Word) (hρ : ρ.length = (paramsOf s₀ N₀ G).len)
    (hρ' : ρ'.length = (paramsOf s₀ N₀ G).len)
    (hw : ∀ q < (paramsOf s₀ N₀ G).base, bitAt ρ q = bitAt ρ' q) :
    gapS A ρ ((paramsOf s₀ N₀ G).leafOf q idx) = gapS A ρ' ((paramsOf s₀ N₀ G).leafOf q idx) := by
  obtain ⟨τ, hτ, i, hi, u, v, e⟩ := leafOf_eq q s₀ N₀ G h
  have hoff := round_le_base s₀ N₀ G hτ
  have hlen := base_le_len (paramsOf s₀ N₀ G)
  rw [e, gapS_edLeaf A q hq _ u v hi (hoff.trans hlen) ρ hρ,
    gapS_edLeaf A q hq _ u v hi (hoff.trans hlen) ρ' hρ']
  obtain ⟨h₀, h₁, h₂⟩ := rand_bounds _ τ _ hoff
  have ha0 : vecOf ρ ((paramsOf s₀ N₀ G).layout τ).vec0 (deg (paramsOf s₀ N₀ G).s)
      (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1 =
      vecOf ρ' ((paramsOf s₀ N₀ G).layout τ).vec0 (deg (paramsOf s₀ N₀ G).s)
        (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1 := by
    funext l k
    have := mul_add_lt l.2 k.2
    exact hw _ (by omega)
  have ha1 : vecOf ρ ((paramsOf s₀ N₀ G).layout τ).vec1 (deg (paramsOf s₀ N₀ G).s)
      (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1 =
      vecOf ρ' ((paramsOf s₀ N₀ G).layout τ).vec1 (deg (paramsOf s₀ N₀ G).s)
        (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1 := by
    funext l k
    have := mul_add_lt l.2 k.2
    exact hw _ (by omega)
  have hpin : ∀ k < (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).2.2.length,
      (paramsOf s₀ N₀ G).pinOf τ ρ k = (paramsOf s₀ N₀ G).pinOf τ ρ' k :=
    fun k hk => hw _ (by omega)
  rw [ha0, ha1, score_pin_congr hpin, score_pin_congr hpin]

noncomputable def leafGap (A : Approximator) (q : Polynomial ℕ) (s₀ N₀ : ℕ) (G : CNF) (idx : ℕ)
    (w : Word) : ℝ :=
  if idx < (paramsOf s₀ N₀ G).leafCount then
    gapS A (List.ofFn fun j : Fin (paramsOf s₀ N₀ G).len => bitAt w j)
      ((paramsOf s₀ N₀ G).leafOf q idx)
  else 0

theorem leafGap_prefix (A : Approximator) (q : Polynomial ℕ) (hq : A.coins = q) (s₀ N₀ : ℕ)
    (G : CNF) :
    ∀ idx w w', (∀ j < (paramsOf s₀ N₀ G).base, bitAt w j = bitAt w' j) →
      leafGap A q s₀ N₀ G idx w = leafGap A q s₀ N₀ G idx w' := by
  intro idx w w' hw
  unfold leafGap
  split_ifs with h
  · have hlen := base_le_len (paramsOf s₀ N₀ G)
    refine gapS_leafOf_congr A q hq s₀ N₀ G h _ _ List.length_ofFn List.length_ofFn
      fun j hj => ?_
    rw [bitAt_ofFn_lt _ (lt_of_lt_of_le hj hlen), bitAt_ofFn_lt _ (lt_of_lt_of_le hj hlen)]
    exact hw j hj
  · rfl

theorem ofFn_bitAt_ofFn {L : ℕ} (σ : Fin L → Bool) :
    List.ofFn (fun q : Fin L => bitAt (List.ofFn σ) q) = List.ofFn σ :=
  congrArg List.ofFn (funext fun q => bitAt_ofFn_lt σ q.2)

theorem prom_of_not_nearThreshold (A : Approximator) (q : Polynomial ℕ) (s₀ N₀ : ℕ) (G : CNF)
    (hG : G ≠ []) (hc : [] ∉ G) (σ : Fin (paramsOf s₀ N₀ G).len → Bool)
    (hg : ¬ (paramsOf s₀ N₀ G).NearThreshold (leafGap A q s₀ N₀ G) (List.ofFn σ)) :
    ∀ i ∈ (fmlOf s₀ N₀ G).leaves,
      1 ≤ |gapS A (List.ofFn σ) ((paramsOf s₀ N₀ G).edPair q i)| := by
  intro i hi
  have hlt := leaves_lt s₀ N₀ G hG hc i hi
  have hng := gap_of_not_nearThreshold _ _ _ hg i hlt
  have e : leafGap A q s₀ N₀ G i (List.ofFn σ) =
      gapS A (List.ofFn σ) ((paramsOf s₀ N₀ G).leafOf q i) := by
    unfold leafGap
    rw [ite_eq_left hlt, ofFn_bitAt_ofFn]
  rw [e] at hng
  exact one_le_abs_gapS_edPair A q s₀ N₀ G i _ List.length_ofFn (leafReg_leafOf q s₀ N₀ G hlt)
    hng

theorem valS_leafIdx (A : Approximator) (q : Polynomial ℕ) (hq : A.coins = q) (s₀ N₀ : ℕ)
    (G : CNF)
    (σ : Fin (paramsOf s₀ N₀ G).len → Bool) {τ i u v : ℕ} (hτ : τ < (paramsOf s₀ N₀ G).rounds)
    (hu : u < 2 ^ deg (paramsOf s₀ N₀ G).s) (hv : v < 2 ^ deg (paramsOf s₀ N₀ G).s)
    (hi : i < (paramsOf s₀ N₀ G).n₀)
    (hit : i < (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1) (b : Bool)
    (hgap : 2 < score A (paramsOf s₀ N₀ G).s (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1
        (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).2.1
        (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).2.2
        (vecOf (List.ofFn σ) ((paramsOf s₀ N₀ G).layout τ).vec0 (deg (paramsOf s₀ N₀ G).s)
          (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1)
        (vecOf (List.ofFn σ) ((paramsOf s₀ N₀ G).layout τ).vec1 (deg (paramsOf s₀ N₀ G).s)
          (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1)
        ((paramsOf s₀ N₀ G).pinOf τ (List.ofFn σ)) ⟨i, hit⟩
        (natBits (deg (paramsOf s₀ N₀ G).s) u) (natBits (deg (paramsOf s₀ N₀ G).s) v) b -
      score A (paramsOf s₀ N₀ G).s (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1
        (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).2.1
        (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).2.2
        (vecOf (List.ofFn σ) ((paramsOf s₀ N₀ G).layout τ).vec0 (deg (paramsOf s₀ N₀ G).s)
          (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1)
        (vecOf (List.ofFn σ) ((paramsOf s₀ N₀ G).layout τ).vec1 (deg (paramsOf s₀ N₀ G).s)
          (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1)
        ((paramsOf s₀ N₀ G).pinOf τ (List.ofFn σ)) ⟨i, hit⟩
        (natBits (deg (paramsOf s₀ N₀ G).s) u) (natBits (deg (paramsOf s₀ N₀ G).s) v) (!b)) :
    valS A (List.ofFn σ) ((paramsOf s₀ N₀ G).edPair q)
      (leafIdx (paramsOf s₀ N₀ G).n₀ (2 ^ deg (paramsOf s₀ N₀ G).s) τ u v i) = b := by
  have hidx := leafIdx_lt hτ hu hv hi
  have hreg := leafReg_leafOf q s₀ N₀ G hidx
  have hg := gapS_edPair A q s₀ N₀ G _ (List.ofFn σ) List.length_ofFn hreg
  rw [leafOf_leafIdx _ q hu hv hi,
    gapS_edLeaf A q hq _ u v hit ((round_le_base s₀ N₀ G hτ).trans (base_le_len _)) _
      List.length_ofFn] at hg
  have hr := readBits_jw_lt s₀ N₀ G (List.ofFn σ)
  unfold valS
  cases b
  · simp only [Bool.not_false] at hgap
    rw [hg, decide_eq_false_iff_not, not_lt]
    refine le_of_lt (lt_trans (gap_neg hr ?_) (by norm_num))
    linarith
  · simp only [Bool.not_true] at hgap
    rw [hg, decide_eq_true_eq]
    refine lt_trans one_pos (gap_pos hr ?_)
    linarith

theorem good_of_roundResolved (A : Approximator) (q : Polynomial ℕ) (hq : A.coins = q) (s₀ N₀ : ℕ)
    (G : CNF)
    (σ : Fin (paramsOf s₀ N₀ G).len → Bool) {τ : ℕ} (hτ : τ < (paramsOf s₀ N₀ G).rounds)
    (hres : (paramsOf s₀ N₀ G).RoundResolved A τ (List.ofFn σ)) :
    ∃ τ < (paramsOf s₀ N₀ G).rounds, ∃ u < 2 ^ deg (paramsOf s₀ N₀ G).s,
      ∃ w < 2 ^ deg (paramsOf s₀ N₀ G).s,
        holds (fun i => valS A (List.ofFn σ) ((paramsOf s₀ N₀ G).edPair q)
          (leafIdx (paramsOf s₀ N₀ G).n₀ (2 ^ deg (paramsOf s₀ N₀ G).s) τ u w i)) G = true := by
  obtain ⟨x, hux, hgap⟩ := hres
  refine ⟨τ, hτ,
    bitsNat (tag (vecOf (List.ofFn σ) ((paramsOf s₀ N₀ G).layout τ).vec0 (deg (paramsOf s₀ N₀ G).s)
      (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1) x), bitsNat_lt _,
    bitsNat (tag (vecOf (List.ofFn σ) ((paramsOf s₀ N₀ G).layout τ).vec1 (deg (paramsOf s₀ N₀ G).s)
      (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1) x), bitsNat_lt _, ?_⟩
  have h1 : holds (ext x) (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).2.1 = true := hux.1
  have hsol : holds (ext x) (paramsOf s₀ N₀ G).F = true := by
    simp only [roundOf, isoForm_snd, holds, List.all_append, Bool.and_eq_true] at h1
    exact h1.1
  have hle : (paramsOf s₀ N₀ G).n ≤ (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1 :=
    iso_le_size _ _
  let y : Fin (norm3 G).1 → Bool := fun k => x ⟨k.1, lt_of_lt_of_le k.2 hle⟩
  have hy : Solution (norm3 G).1 (norm3 G).2 y := by
    refine (holds_congr fun c hc l hl => ?_).trans hsol
    have hl' : l.1 < (norm3 G).1 := ((norm3_exact3 G) c hc).2.2 l hl
    rw [ext_of_lt _ hl', ext_of_lt _ (lt_of_lt_of_le hl' hle)]
  refine (holds_congr fun c hc l hl => ?_).trans (norm3_restrict_bitAt hy)
  have hl' : l.1 < (paramsOf s₀ N₀ G).n₀ := lt_varCount hc hl
  have hit : l.1 < (roundOf (paramsOf s₀ N₀ G).n (paramsOf s₀ N₀ G).F τ).1 :=
    lt_of_lt_of_le hl' (n₀_le_round s₀ N₀ G τ)
  show valS A (List.ofFn σ) ((paramsOf s₀ N₀ G).edPair q)
      (leafIdx (paramsOf s₀ N₀ G).n₀ (2 ^ deg (paramsOf s₀ N₀ G).s) τ _ _ l.1) =
    bitAt (List.ofFn y) l.1
  rw [bitAt_ofFn, ext_of_lt _ (lt_of_lt_of_le hl' (varCount_le_norm3 G))]
  refine valS_leafIdx A q hq s₀ N₀ G σ hτ (bitsNat_lt _) (bitsNat_lt _) hl' hit _ ?_
  rw [natBits_bitsNat, natBits_bitsNat]
  exact hgap ⟨l.1, hit⟩

def LeafSound (q : Polynomial ℕ) (A : Approximator) (s₀ N₀ : ℕ) (G : CNF) : Prop :=
  ∀ σ : Word, σ.length = (paramsOf s₀ N₀ G).len → ∀ i ∈ (fmlOf s₀ N₀ G).leaves,
    EdSound A (paramsOf s₀ N₀ G).len σ ((paramsOf s₀ N₀ G).edPair q i) ∧
      EdSound A (paramsOf s₀ N₀ G).len σ (swapS ((paramsOf s₀ N₀ G).edPair q i))

theorem red_yes (c : ℝ) (hc : √(Real.log 2) < c) (N₀ : ℕ) :
    ∃ s₀ : ℕ, ∀ (q : Polynomial ℕ) (L₀ : ℕ) (A : Approximator) (G : CNF), A.coins = q →
      Approximates A (fun N => if N < N₀ then 0 else 1 / 2 + c / √(N : ℝ)) → Sat G →
        (G ≠ [] → [] ∉ G → LeafSound q A s₀ N₀ G) →
          97 / 100 ≤ tv A (red q s₀ N₀ L₀ G).1 (red q s₀ N₀ L₀ G).2 := by
  obtain ⟨s₀, -, hsf⟩ := rand_sat_frac c hc N₀
  refine ⟨s₀, fun q L₀ A G hq hA hS hed => ?_⟩
  by_cases hsm : (encCNF G).length < L₀ ∨ G = [] ∨ [] ∈ G
  · rw [tv_red_small A q s₀ N₀ L₀ G hsm, ite_eq_left hS]
    norm_num
  · have hG : G ≠ [] := fun e => hsm (Or.inr (Or.inl e))
    have hc0 : [] ∉ G := fun e => hsm (Or.inr (Or.inr e))
    refine tv_red_ge A q s₀ N₀ L₀ G hsm _
      (hsf s₀ G A (leafGap A q s₀ N₀ G) le_rfl hA hS (leafGap_prefix A q hq s₀ N₀ G)) ?_
    rintro σ ⟨⟨τ, hτ, hres⟩, hng⟩
    exact tvS_coreOf_sat A q s₀ N₀ G (List.ofFn σ) List.length_ofFn hG hc0
      (fun i hi => leafReg_leafOf q s₀ N₀ G (leaves_lt s₀ N₀ G hG hc0 i hi))
      (hed hG hc0 _ List.length_ofFn) (prom_of_not_nearThreshold A q s₀ N₀ G hG hc0 σ hng)
      (good_of_roundResolved A q hq s₀ N₀ G σ hτ hres)

theorem red_no (q : Polynomial ℕ) (s₀ N₀ L₀ : ℕ) (A : Approximator) (G : CNF)
    (hq : A.coins = q) (hS : ¬ Sat G) (hed : G ≠ [] → [] ∉ G → LeafSound q A s₀ N₀ G) :
    tv A (red q s₀ N₀ L₀ G).1 (red q s₀ N₀ L₀ G).2 ≤ 3 / 100 := by
  by_cases hsm : (encCNF G).length < L₀ ∨ G = [] ∨ [] ∈ G
  · rw [tv_red_small A q s₀ N₀ L₀ G hsm, ite_eq_right hS]
    norm_num
  · have hG : G ≠ [] := fun e => hsm (Or.inr (Or.inl e))
    have hc0 : [] ∉ G := fun e => hsm (Or.inr (Or.inr e))
    refine tv_red_le A q s₀ N₀ L₀ G hsm _
      (rand_unsat_frac s₀ N₀ G (leafGap A q s₀ N₀ G) hS (leafGap_prefix A q hq s₀ N₀ G)) ?_
    rintro σ ⟨hng, -⟩
    exact tvS_coreOf_unsat A q s₀ N₀ G (List.ofFn σ) List.length_ofFn hc0 hS
      (fun i hi => leafReg_leafOf q s₀ N₀ G (leaves_lt s₀ N₀ G hG hc0 i hi))
      (hed hG hc0 _ List.length_ofFn) (prom_of_not_nearThreshold A q s₀ N₀ G hG hc0 σ hng)

end B0016
