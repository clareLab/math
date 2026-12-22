module

public import B0016.Circuit.Close
public import B0016.ED.Circuit
public import B0016.SD.Formula
public import B0016.Leaf.Shift

@[expose] public section

namespace B0016

open B0016.Statements

def LeafReg (k : ℕ) (E : Sampler × Sampler) : Prop :=
  CoinPrefixed k E.1 ∧ CoinPrefixed k E.2 ∧ OutBound E.1 ∧ OutBound E.2

theorem leafReg_swapS {k : ℕ} {E : Sampler × Sampler} (h : LeafReg k E) :
    LeafReg k (swapS E) :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem outBound_hashS (G : List Instr) (ws xs : List ℕ) (ℓ : ℕ)
    (hws : ∀ i ∈ ws, i < instrsWidth G) : OutBound (hashS G (instrsWidth G) ws xs ℓ) := by
  intro j hj
  have hw : instrsWidth (hashS G (instrsWidth G) ws xs ℓ).instrs =
      instrsWidth G + keyLen ℓ xs.length +
        (toeplitzG (instrsWidth G + keyLen ℓ xs.length)
          ((List.range (keyLen ℓ xs.length)).map (instrsWidth G + ·)) xs ℓ).1.length := by
    simp only [hashS]
    rw [instrsWidth_append, instrsWidth_append, instrsWidth_replicate_coin,
      instrsWidth_det _ (toeplitzG_det _ _ _ _)]
  rw [hw]
  simp only [hashS, List.mem_append] at hj
  rcases hj with (hj | hj) | hj
  · have := hws j hj
    omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    have := List.mem_range.1 hi
    omega
  · have hl := List.length_pos_of_mem hj
    rw [toeplitzG_out_length] at hl
    have h0 : 0 < instrsWidth G + keyLen ℓ xs.length := by
      unfold keyLen
      omega
    refine toeplitzG_out_lt _ _ xs ℓ (fun i hi => ?_) h0 j hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
    have := List.mem_range.1 ha
    omega

theorem outBound_unifS (G : List Instr) (ws xs : List ℕ) (ℓ : ℕ)
    (hws : ∀ i ∈ ws, i < instrsWidth G) : OutBound (unifS G (instrsWidth G) ws xs ℓ) := by
  intro j hj
  have hw : instrsWidth (unifS G (instrsWidth G) ws xs ℓ).instrs =
      instrsWidth G + (keyLen ℓ xs.length + ℓ) := by
    simp only [unifS]
    rw [instrsWidth_append, instrsWidth_replicate_coin]
  rw [hw]
  simp only [unifS, List.mem_append] at hj
  rcases hj with (hj | hj) | hj
  · have := hws j hj
    omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    have := List.mem_range.1 hi
    omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    have := List.mem_range.1 hi
    omega

theorem regular_edSD (k c ℓ : ℕ) (C₀ C₁ : Sampler) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed k C₁)
    (o₀ : OutBound C₀) (o₁ : OutBound C₁) : Regular k (edSD k c ℓ C₀ C₁) := by
  refine ⟨coinPrefixed_edSD_fst k c ℓ C₀ C₁ h₀ h₁, coinPrefixed_edSD_snd k c ℓ C₀ C₁ h₀ h₁, ?_, ?_,
      ?_⟩
  · rw [edSD_fst]
    exact outBound_hashS _ _ _ ℓ (edVis_lt k c C₀ C₁ h₀ h₁ o₀ o₁)
  · rw [edSD_snd]
    exact outBound_unifS _ _ _ ℓ (edVis_lt k c C₀ C₁ h₀ h₁ o₀ o₁)
  · rw [edSD_fst_out_length, edSD_snd_out_length]

theorem outBound_constS (k : ℕ) (y : Word) : OutBound (constS k y) := by
  intro j hj
  simp only [constS] at hj ⊢
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
  have := List.mem_range.1 hi
  rw [instrsWidth_append, instrsWidth_replicate_coin, instrsWidth_map_const]
  omega

theorem foldl_det {β : Type} (f : List Instr × List ℕ → β → List Instr × List ℕ)
    (hf : ∀ acc b, Deterministic acc.1 → Deterministic (f acc b).1) :
    ∀ (l : List β) (acc : List Instr × List ℕ), Deterministic acc.1 →
      Deterministic (l.foldl f acc).1 := by
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons b l ih => intro acc h; exact ih _ (hf acc b h)

theorem maskedBitsS_eq (k : ℕ) (rw : List ℕ) (L : ℕ) :
    ∃ cmp : List Instr × List ℕ, Deterministic cmp.1 ∧ maskedBitsS k rw L =
      ⟨List.replicate (k + L) Instr.coin ++ cmp.1 ++
          (andPairsG (k + L + cmp.1.length)
            ((List.range L).map fun l => (k + l, cmp.2.getD l 0))).1,
        (andPairsG (k + L + cmp.1.length)
          ((List.range L).map fun l => (k + l, cmp.2.getD l 0))).2⟩ := by
  refine ⟨(List.range L).foldl (fun acc l =>
    let t := ltConstG (k + L + acc.1.length) rw (l / 4)
    (acc.1 ++ t.1, acc.2 ++ [t.2])) (([] : List Instr), ([] : List ℕ)), ?_, rfl⟩
  refine foldl_det _ ?_ _ _ deterministic_nil
  intro acc b h
  exact deterministic_append.mpr ⟨h, ltConstG_det _ _ _⟩

theorem outBound_maskedBitsS (k : ℕ) (rw : List ℕ) (L : ℕ) : OutBound (maskedBitsS k rw L) := by
  obtain ⟨cmp, hd, e⟩ := maskedBitsS_eq k rw L
  rw [e]
  intro j hj
  simp only at hj ⊢
  have := andPairsG_out_lt _ _ j hj
  rw [instrsWidth_append, instrsWidth_append, instrsWidth_replicate_coin, instrsWidth_det _ hd,
    instrsWidth_det _ (andPairsG_det _ _), andPairsG_length]
  simp only [List.length_map, List.length_range] at this ⊢
  omega

theorem leafReg_entShiftS {k : ℕ} (rw : List ℕ) (R : ℕ) {E : Sampler × Sampler}
    (h : LeafReg k E) : LeafReg k (entShiftS k rw R E.1 E.2) :=
  ⟨coinPrefixed_entShiftS_fst k rw R E.1 E.2 h.1, coinPrefixed_entShiftS_snd k rw R E.1 E.2 h.2.1,
    outBound_prodS (coinPrefixed_copiesS k _ h.1) (coinPrefixed_constS k _) (outBound_copiesS h.1
        h.2.2.1 _)
      (outBound_constS k _),
    outBound_prodS (coinPrefixed_copiesS k _ h.2.1) (coinPrefixed_maskedBitsS k rw _)
      (outBound_copiesS h.2.1 h.2.2.2 _) (outBound_maskedBitsS k rw _)⟩

def edOf (k : ℕ) (P : Sampler × Sampler) : Sampler × Sampler :=
  let M := P.1.out.length + P.2.out.length + (coinBits k P.1).length + (coinBits k P.2).length
  edSD k (flatCopies M) (hashLen k (flatCopies M) P.1) P.1 P.2

theorem toSD_eq (k occ : ℕ) (P : Sampler × Sampler) :
    toSD k occ P = polar k (polarExp occ) (edOf k P) := rfl

theorem regular_edOf {k : ℕ} {P : Sampler × Sampler} (h : LeafReg k P) : Regular k (edOf k P) :=
  regular_edSD k _ _ P.1 P.2 h.1 h.2.1 h.2.2.1 h.2.2.2

theorem regular_toSD {k : ℕ} (occ : ℕ) {P : Sampler × Sampler} (h : LeafReg k P) :
    Regular k (toSD k occ P) := by
  rw [toSD_eq]
  exact regular_polar (regular_edOf h) _

noncomputable def gapS (A : Approximator) (σ : Word) (P : Sampler × Sampler) : ℝ :=
  sEnt A (fixS σ P.1) - sEnt A (fixS σ P.2)

theorem gapS_swapS (A : Approximator) (σ : Word) (P : Sampler × Sampler) :
    gapS A σ (swapS P) = - gapS A σ P := by
  unfold gapS
  rw [swapS_fst, swapS_snd]
  ring

def EdSound (A : Approximator) (k : ℕ) (σ : Word) (P : Sampler × Sampler) : Prop :=
  (1 ≤ gapS A σ P → 9 / 10 ≤ tvS A σ (edOf k P)) ∧
    (gapS A σ P ≤ -1 → tvS A σ (edOf k P) ≤ 1 / 10)

theorem toSD_gap (A : Approximator) (k occ : ℕ) (σ : Word) (hσ : σ.length = k)
    (P : Sampler × Sampler) (h : LeafReg k P) (hs : EdSound A k σ P)
    (hs' : EdSound A k σ (swapS P)) :
    (1 ≤ gapS A σ P → 1 - 1 / (400 * ((occ : ℝ) + 1)) ≤ tvS A σ (toSD k occ P) ∧
        tvS A σ (toSD k occ (swapS P)) ≤ 1 / (400 * ((occ : ℝ) + 1))) ∧
      (gapS A σ P ≤ -1 → tvS A σ (toSD k occ P) ≤ 1 / (400 * ((occ : ℝ) + 1)) ∧
        1 - 1 / (400 * ((occ : ℝ) + 1)) ≤ tvS A σ (toSD k occ (swapS P))) := by
  have hε := four_div_two_pow_polarExp occ
  have r := regular_edOf h
  have r' := regular_edOf (leafReg_swapS h)
  have gs := gapS_swapS A σ P
  refine ⟨fun hg => ⟨?_, ?_⟩, fun hg => ⟨?_, ?_⟩⟩
  · exact polar_hi_ge A k _ σ hσ _ r _ hε (hs.1 hg)
  · exact polar_lo_le A k _ σ hσ _ r' _ hε (hs'.2 (by linarith))
  · exact polar_lo_le A k _ σ hσ _ r _ hε (hs.2 hg)
  · exact polar_hi_ge A k _ σ hσ _ r' _ hε (hs'.1 (by linarith))

noncomputable def valS (A : Approximator) (σ : Word) (L : ℕ → Sampler × Sampler) (i : ℕ) : Bool :=
  decide (0 < gapS A σ (L i))

theorem fml_value (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k)
    (L : ℕ → Sampler × Sampler) (f : Fml) (hreg : ∀ i ∈ f.leaves, LeafReg k (L i))
    (hed : ∀ i ∈ f.leaves, EdSound A k σ (L i) ∧ EdSound A k σ (swapS (L i)))
    (hprom : ∀ i ∈ f.leaves, 1 ≤ |gapS A σ (L i)|) :
    (f.eval (valS A σ L) = true → 399 / 400 ≤ tvS A σ (f.sd k (toSD k f.leaves.length) L)) ∧
      (f.eval (valS A σ L) = false → tvS A σ (f.sd k (toSD k f.leaves.length) L) ≤ 1 / 400) := by
  have hε : (0 : ℝ) ≤ 1 / (400 * ((f.leaves.length : ℝ) + 1)) := by positivity
  have hocc : (f.leaves.length : ℝ) * (1 / (400 * ((f.leaves.length : ℝ) + 1))) ≤ 1 / 400 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨h₁, h₂⟩ := fml_sd A k σ hσ (toSD k f.leaves.length) L _ hε (valS A σ L) f
    (fun i hi => ⟨regular_toSD _ (hreg i hi), regular_toSD _ (leafReg_swapS (hreg i hi))⟩)
    (fun i hi => by
      have g := toSD_gap A k f.leaves.length σ hσ (L i) (hreg i hi) (hed i hi).1 (hed i hi).2
      have hp := hprom i hi
      refine ⟨fun hv => g.1 ?_, fun hv => g.2 ?_⟩
      · have hpos : 0 < gapS A σ (L i) := by simpa [valS] using hv
        rwa [abs_of_pos hpos] at hp
      · have hnp : gapS A σ (L i) ≤ 0 := by simpa [valS] using hv
        rw [abs_of_nonpos hnp] at hp
        linarith)
  exact ⟨fun h => by linarith [h₁ h], fun h => by linarith [h₂ h]⟩

theorem Fml.eval_bal_or (v : ℕ → Bool) :
    ∀ (fuel : ℕ) (l : List Fml), l ≠ [] → l.length ≤ fuel →
      (Fml.bal .or fuel l).eval v = l.any (Fml.eval v) := by
  intro fuel
  induction fuel with
  | zero => intro l h hl; simp_all
  | succ f ih =>
    intro l h hlen
    match l, h, hlen with
    | [a], _, _ => simp [Fml.bal]
    | a :: b :: r, _, hlen =>
      have e : Fml.bal .or (f + 1) (a :: b :: r) =
          .or (Fml.bal .or f ((a :: b :: r).take ((a :: b :: r).length / 2)))
            (Fml.bal .or f ((a :: b :: r).drop ((a :: b :: r).length / 2))) := rfl
      rw [e]
      simp only [Fml.eval]
      set l := a :: b :: r with hl'
      have h2 : 2 ≤ l.length := by simp [hl']
      rw [ih (l.take (l.length / 2)) ?_ ?_, ih (l.drop (l.length / 2)) ?_ ?_,
        ← List.any_append, List.take_append_drop]
      · intro hn
        have := congrArg List.length hn
        simp only [List.length_drop, List.length_nil] at this
        omega
      · simp only [List.length_drop]
        omega
      · intro hn
        have := congrArg List.length hn
        simp only [List.length_take, List.length_nil] at this
        omega
      · simp only [List.length_take]
        omega

theorem Fml.eval_bal_and (v : ℕ → Bool) :
    ∀ (fuel : ℕ) (l : List Fml), l ≠ [] → l.length ≤ fuel →
      (Fml.bal .and fuel l).eval v = l.all (Fml.eval v) := by
  intro fuel
  induction fuel with
  | zero => intro l h hl; simp_all
  | succ f ih =>
    intro l h hlen
    match l, h, hlen with
    | [a], _, _ => simp [Fml.bal]
    | a :: b :: r, _, hlen =>
      have e : Fml.bal .and (f + 1) (a :: b :: r) =
          .and (Fml.bal .and f ((a :: b :: r).take ((a :: b :: r).length / 2)))
            (Fml.bal .and f ((a :: b :: r).drop ((a :: b :: r).length / 2))) := rfl
      rw [e]
      simp only [Fml.eval]
      set l := a :: b :: r with hl'
      have h2 : 2 ≤ l.length := by simp [hl']
      rw [ih (l.take (l.length / 2)) ?_ ?_, ih (l.drop (l.length / 2)) ?_ ?_,
        ← List.all_append, List.take_append_drop]
      · intro hn
        have := congrArg List.length hn
        simp only [List.length_drop, List.length_nil] at this
        omega
      · simp only [List.length_drop]
        omega
      · intro hn
        have := congrArg List.length hn
        simp only [List.length_take, List.length_nil] at this
        omega
      · simp only [List.length_take]
        omega

theorem Fml.eval_ors (v : ℕ → Bool) (l : List Fml) (h : l ≠ []) :
    (Fml.ors l).eval v = l.any (Fml.eval v) :=
  Fml.eval_bal_or v l.length l h le_rfl

theorem Fml.eval_ands (v : ℕ → Bool) (l : List Fml) (h : l ≠ []) :
    (Fml.ands l).eval v = l.all (Fml.eval v) :=
  Fml.eval_bal_and v l.length l h le_rfl

theorem eval_decodeFml (G : CNF) (n q T : ℕ) (v : ℕ → Bool) (hG : G ≠ []) (hc : [] ∉ G)
    (hq : 0 < q) (hT : 0 < T) :
    (decodeFml G n q T).eval v = true ↔
      ∃ τ < T, ∃ u < q, ∃ w < q, holds (fun i => v (leafIdx n q τ u w i)) G = true := by
  have key : ∀ τ u w : ℕ, (Fml.ands (G.map fun c =>
      Fml.ors (c.map fun l => .lit (leafIdx n q τ u w l.1) l.2))).eval v =
        holds (fun i => v (leafIdx n q τ u w i)) G := by
    intro τ u w
    rw [Fml.eval_ands _ _ (by rwa [Ne, List.map_eq_nil_iff])]
    unfold holds
    rw [List.all_map, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall₂_congr fun c hc' => ?_
    have hne : c.map (fun l => Fml.lit (leafIdx n q τ u w l.1) l.2) ≠ [] := by
      rw [Ne, List.map_eq_nil_iff]
      rintro rfl
      exact hc hc'
    rw [Function.comp_apply, Fml.eval_ors _ _ hne, List.any_map]
    rfl
  have hne : ((List.range T).flatMap fun τ => (List.range q).flatMap fun u =>
      (List.range q).map fun w => Fml.ands (G.map fun c =>
        Fml.ors (c.map fun l => .lit (leafIdx n q τ u w l.1) l.2))) ≠ [] := by
    refine List.ne_nil_of_mem (a := Fml.ands (G.map fun c =>
      Fml.ors (c.map fun l => .lit (leafIdx n q 0 0 0 l.1) l.2))) ?_
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨0, hT, 0, hq, 0, hq, rfl⟩
  unfold decodeFml
  rw [Fml.eval_ors _ _ hne, List.any_eq_true]
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨τ, hτ, u, hu, w, hw, rfl⟩, h⟩
    exact ⟨τ, hτ, u, hu, w, hw, by rwa [key] at h⟩
  · rintro ⟨τ, hτ, u, hu, w, hw, h⟩
    exact ⟨_, ⟨τ, hτ, u, hu, w, hw, rfl⟩, by rwa [key]⟩

theorem eval_decodeFml_of_not_sat (G : CNF) (n q T : ℕ) (v : ℕ → Bool) (hc : [] ∉ G)
    (hq : 0 < q) (hT : 0 < T) (hG : ¬ Sat G) : (decodeFml G n q T).eval v = false := by
  have hG' : G ≠ [] := by
    rintro rfl
    exact hG ⟨fun _ => false, rfl⟩
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨τ, -, u, -, w, -, hs⟩ := (eval_decodeFml G n q T v hG' hc hq hT).1 h
  exact hG ⟨_, hs⟩

def Params.leafOf (p : Params) (q : Polynomial ℕ) (idx : ℕ) : Sampler × Sampler :=
  p.edLeaf q (idx / p.n₀ / 2 ^ deg p.s / 2 ^ deg p.s) (idx % p.n₀)
    (idx / p.n₀ / 2 ^ deg p.s % 2 ^ deg p.s) (idx / p.n₀ % 2 ^ deg p.s)

theorem Params.edPair_eq (p : Params) (q : Polynomial ℕ) (idx : ℕ) :
    p.edPair q idx = entShiftS p.len p.jw p.R (p.leafOf q idx).1 (p.leafOf q idx).2 := rfl

theorem Params.jw_lt (p : Params) : ∀ i ∈ p.jw, i < p.len := by
  intro i hi
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
  have := List.mem_range.1 ha
  unfold Params.len
  omega

theorem readBits_lt (w : Word) (is : List ℕ) : readBits w is < 2 ^ is.length := by
  induction is with
  | nil => simp [readBits]
  | cons i is ih =>
    simp only [readBits, List.length_cons, Nat.pow_succ]
    cases bitAt w i <;> simp <;> omega

theorem paramsOf_R (s₀ N₀ : ℕ) (G : CNF) : (paramsOf s₀ N₀ G).R = 2 ^ (paramsOf s₀ N₀ G).jb := by
  simp only [paramsOf]
  rw [Nat.log_pow (by norm_num)]

theorem readBits_jw_lt (s₀ N₀ : ℕ) (G : CNF) (σ : Word) :
    readBits σ (paramsOf s₀ N₀ G).jw < (paramsOf s₀ N₀ G).R := by
  have h := readBits_lt σ (paramsOf s₀ N₀ G).jw
  rw [paramsOf_R]
  simpa [Params.jw] using h

theorem gapS_edPair (A : Approximator) (q : Polynomial ℕ) (s₀ N₀ : ℕ) (G : CNF) (idx : ℕ) (σ : Word)
    (hσ : σ.length = (paramsOf s₀ N₀ G).len)
    (h : LeafReg (paramsOf s₀ N₀ G).len ((paramsOf s₀ N₀ G).leafOf q idx)) :
    gapS A σ ((paramsOf s₀ N₀ G).edPair q idx) =
      4 * (paramsOf s₀ N₀ G).R * gapS A σ ((paramsOf s₀ N₀ G).leafOf q idx) -
        4 * readBits σ (paramsOf s₀ N₀ G).jw := by
  rw [Params.edPair_eq]
  exact sEnt_fixS_entShiftS_of_lt A _ _ _ _ _ σ hσ h.1 h.2.1 h.2.2.1 h.2.2.2 (Params.jw_lt _)
    (readBits_jw_lt s₀ N₀ G σ)

theorem one_le_abs_gapS_edPair (A : Approximator) (q : Polynomial ℕ) (s₀ N₀ : ℕ) (G : CNF)
    (idx : ℕ) (σ : Word)
    (hσ : σ.length = (paramsOf s₀ N₀ G).len)
    (h : LeafReg (paramsOf s₀ N₀ G).len ((paramsOf s₀ N₀ G).leafOf q idx))
    (hng : ¬ |4 * ((paramsOf s₀ N₀ G).R : ℝ) * gapS A σ ((paramsOf s₀ N₀ G).leafOf q idx) -
      4 * (readBits σ (paramsOf s₀ N₀ G).jw : ℝ)| ≤ 1) :
    1 ≤ |gapS A σ ((paramsOf s₀ N₀ G).edPair q idx)| := by
  rw [gapS_edPair A q s₀ N₀ G idx σ hσ h]
  exact (not_le.1 hng).le

def fmlOf (s₀ N₀ : ℕ) (G : CNF) : Fml :=
  decodeFml G (paramsOf s₀ N₀ G).n₀ (2 ^ deg (paramsOf s₀ N₀ G).s) (paramsOf s₀ N₀ G).rounds

def coreOf (q : Polynomial ℕ) (s₀ N₀ : ℕ) (G : CNF) : Sampler × Sampler :=
  (fmlOf s₀ N₀ G).sd (paramsOf s₀ N₀ G).len
    (toSD (paramsOf s₀ N₀ G).len (fmlOf s₀ N₀ G).leaves.length) ((paramsOf s₀ N₀ G).edPair q)

theorem red_eq (q : Polynomial ℕ) (s₀ N₀ L₀ : ℕ) (G : CNF)
    (h : ¬ ((encCNF G).length < L₀ ∨ G = [] ∨ [] ∈ G)) :
    red q s₀ N₀ L₀ G =
      (closeS (paramsOf s₀ N₀ G).len (coreOf q s₀ N₀ G).1,
        closeS (paramsOf s₀ N₀ G).len (coreOf q s₀ N₀ G).2) := by
  rw [red]
  split
  · contradiction
  · rfl

theorem tv_red (A : Approximator) (q : Polynomial ℕ) (s₀ N₀ L₀ : ℕ) (G : CNF)
    (h : ¬ ((encCNF G).length < L₀ ∨ G = [] ∨ [] ∈ G)) :
    tv A (red q s₀ N₀ L₀ G).1 (red q s₀ N₀ L₀ G).2 =
      (∑ σ : Fin (paramsOf s₀ N₀ G).len → Bool, tvS A (List.ofFn σ) (coreOf q s₀ N₀ G)) /
        2 ^ (paramsOf s₀ N₀ G).len := by
  rw [red_eq q s₀ N₀ L₀ G h]
  exact tv_closeS A _ _ _

theorem rounds_pos (s₀ N₀ : ℕ) (G : CNF) : 0 < (paramsOf s₀ N₀ G).rounds := by
  simp only [paramsOf, roundCount]
  omega

theorem tvS_coreOf (A : Approximator) (q : Polynomial ℕ) (s₀ N₀ : ℕ) (G : CNF) (σ : Word)
    (hσ : σ.length = (paramsOf s₀ N₀ G).len)
    (hreg : ∀ i ∈ (fmlOf s₀ N₀ G).leaves,
      LeafReg (paramsOf s₀ N₀ G).len ((paramsOf s₀ N₀ G).leafOf q i))
    (hed : ∀ i ∈ (fmlOf s₀ N₀ G).leaves,
      EdSound A (paramsOf s₀ N₀ G).len σ ((paramsOf s₀ N₀ G).edPair q i) ∧
        EdSound A (paramsOf s₀ N₀ G).len σ (swapS ((paramsOf s₀ N₀ G).edPair q i)))
    (hprom : ∀ i ∈ (fmlOf s₀ N₀ G).leaves, 1 ≤ |gapS A σ ((paramsOf s₀ N₀ G).edPair q i)|) :
    ((fmlOf s₀ N₀ G).eval (valS A σ ((paramsOf s₀ N₀ G).edPair q)) = true →
        399 / 400 ≤ tvS A σ (coreOf q s₀ N₀ G)) ∧
      ((fmlOf s₀ N₀ G).eval (valS A σ ((paramsOf s₀ N₀ G).edPair q)) = false →
        tvS A σ (coreOf q s₀ N₀ G) ≤ 1 / 400) :=
  fml_value A _ σ hσ _ _
    (fun i hi => by rw [Params.edPair_eq]; exact leafReg_entShiftS _ _ (hreg i hi)) hed hprom

theorem tvS_coreOf_sat (A : Approximator) (q : Polynomial ℕ) (s₀ N₀ : ℕ) (G : CNF) (σ : Word)
    (hσ : σ.length = (paramsOf s₀ N₀ G).len) (hG : G ≠ []) (hc : [] ∉ G)
    (hreg : ∀ i ∈ (fmlOf s₀ N₀ G).leaves,
      LeafReg (paramsOf s₀ N₀ G).len ((paramsOf s₀ N₀ G).leafOf q i))
    (hed : ∀ i ∈ (fmlOf s₀ N₀ G).leaves,
      EdSound A (paramsOf s₀ N₀ G).len σ ((paramsOf s₀ N₀ G).edPair q i) ∧
        EdSound A (paramsOf s₀ N₀ G).len σ (swapS ((paramsOf s₀ N₀ G).edPair q i)))
    (hprom : ∀ i ∈ (fmlOf s₀ N₀ G).leaves, 1 ≤ |gapS A σ ((paramsOf s₀ N₀ G).edPair q i)|)
    (hgood : ∃ τ < (paramsOf s₀ N₀ G).rounds, ∃ u < 2 ^ deg (paramsOf s₀ N₀ G).s,
      ∃ w < 2 ^ deg (paramsOf s₀ N₀ G).s,
        holds (fun i => valS A σ ((paramsOf s₀ N₀ G).edPair q)
          (leafIdx (paramsOf s₀ N₀ G).n₀ (2 ^ deg (paramsOf s₀ N₀ G).s) τ u w i)) G = true) :
    99 / 100 ≤ tvS A σ (coreOf q s₀ N₀ G) := by
  have he := (eval_decodeFml G _ _ _ (valS A σ ((paramsOf s₀ N₀ G).edPair q)) hG hc
    (by positivity) (rounds_pos s₀ N₀ G)).2 hgood
  have := (tvS_coreOf A q s₀ N₀ G σ hσ hreg hed hprom).1 he
  linarith

theorem tvS_coreOf_unsat (A : Approximator) (q : Polynomial ℕ) (s₀ N₀ : ℕ) (G : CNF) (σ : Word)
    (hσ : σ.length = (paramsOf s₀ N₀ G).len) (hc : [] ∉ G) (hG : ¬ Sat G)
    (hreg : ∀ i ∈ (fmlOf s₀ N₀ G).leaves,
      LeafReg (paramsOf s₀ N₀ G).len ((paramsOf s₀ N₀ G).leafOf q i))
    (hed : ∀ i ∈ (fmlOf s₀ N₀ G).leaves,
      EdSound A (paramsOf s₀ N₀ G).len σ ((paramsOf s₀ N₀ G).edPair q i) ∧
        EdSound A (paramsOf s₀ N₀ G).len σ (swapS ((paramsOf s₀ N₀ G).edPair q i)))
    (hprom : ∀ i ∈ (fmlOf s₀ N₀ G).leaves, 1 ≤ |gapS A σ ((paramsOf s₀ N₀ G).edPair q i)|) :
    tvS A σ (coreOf q s₀ N₀ G) ≤ 1 / 100 := by
  have he := eval_decodeFml_of_not_sat G (paramsOf s₀ N₀ G).n₀ (2 ^ deg (paramsOf s₀ N₀ G).s)
    (paramsOf s₀ N₀ G).rounds (valS A σ ((paramsOf s₀ N₀ G).edPair q)) hc (by positivity)
    (rounds_pos s₀ N₀ G) hG
  have := (tvS_coreOf A q s₀ N₀ G σ hσ hreg hed hprom).2 he
  linarith

end B0016
