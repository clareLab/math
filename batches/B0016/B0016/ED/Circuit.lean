module

public import B0016.Circuit.Logic
public import B0016.Circuit.Ops
public import B0016.Defs.ED
public import Mathlib.Algebra.Ring.BooleanRing

@[expose] public section

namespace B0016

open B0016.Statements

theorem bool_add_eq_xor (a b : Bool) : a + b = (a ^^ b) := by
  cases a <;> cases b <;> rfl

theorem bool_mul_eq_and (a b : Bool) : a * b = (a && b) := by
  cases a <;> cases b <;> rfl

theorem foldl_xor_range (L : ℕ) (f : ℕ → Bool) (c : Bool) :
    (List.range L).foldl (fun acc r => acc ^^ f r) c = c + ∑ r : Fin L, f r := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.foldl_append, ih, Fin.sum_univ_castSucc]
    simp only [List.foldl_cons, List.foldl_nil, Fin.val_castSucc, Fin.val_last]
    rw [← bool_add_eq_xor, add_assoc]

def hashBits (ℓ L : ℕ) (κ : Fin (keyLen ℓ L) → Bool) (x : Fin L → Bool) : Fin ℓ → Bool :=
  fun o => (∑ r : Fin L,
    κ ⟨o.1 + r.1, by have := o.2; have := r.2; unfold keyLen; omega⟩ * x r) +
    κ ⟨ℓ + L + o.1, by have := o.2; unfold keyLen; omega⟩

def readW (v : Word) (xs : List ℕ) : Fin xs.length → Bool := fun r => bitAt v (xs.getD r 0)

theorem map_bitAt_eq_ofFn (v : Word) (xs : List ℕ) :
    xs.map (bitAt v) = List.ofFn (readW v xs) := by
  apply List.ext_getElem (by simp)
  intro i h₁ _
  have hi : i < xs.length := by simpa using h₁
  rw [List.getElem_map, List.getElem_ofFn]
  simp only [readW]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem expect_div (A : Approximator) (gs : List Instr) (w : Word) (f : Word → ℝ) (c : ℝ) :
    expect A gs w (fun v => f v / c) = expect A gs w f / c := by
  simp only [div_eq_mul_inv]
  rw [show (fun v => f v * c⁻¹) = fun v => c⁻¹ * f v from funext fun v => mul_comm _ _,
    expect_smul, mul_comm]

theorem expect_coins_nil (A : Approximator) (k : ℕ) (w : Word) (f : Word → ℝ) :
    expect A (List.replicate k Instr.coin) w f =
      (∑ σ : Fin k → Bool, f (w ++ List.ofFn σ)) / 2 ^ k := by
  have := expect_coins A k [] w f
  rwa [List.append_nil] at this

theorem prob_congr_out (A : Approximator) (C D : Sampler) (y z : Word) (hg : C.instrs = D.instrs)
    (h : ∀ v : Word, C.out.map (bitAt v) = y ↔ D.out.map (bitAt v) = z) :
    prob A C y = prob A D z := by
  unfold prob
  rw [hg]
  congr 1
  funext v
  exact if_congr (h v) rfl rfl

theorem prob_of_out_nil (A : Approximator) (C : Sampler) (h : C.out = []) : prob A C [] = 1 := by
  unfold prob
  rw [h]
  simpa using expect_const A C.instrs [] 1

theorem append_swap_iff {p q s P Q S : Word} (h₁ : p.length = P.length)
    (h₂ : q.length = Q.length) :
    p ++ (q ++ s) = P ++ (Q ++ S) ↔ q ++ (p ++ s) = Q ++ (P ++ S) := by
  rw [append_eq_iff h₁, append_eq_iff h₂, append_eq_iff h₂, append_eq_iff h₁]
  tauto

theorem prob_marg_left (A : Approximator) (G : List Instr) (vs ws : List ℕ) (u : Word) :
    prob A ⟨G, ws⟩ u = ∑ a ∈ words vs.length, prob A ⟨G, vs ++ ws⟩ (a ++ u) := by
  show expect A G [] _ = ∑ a ∈ words vs.length, expect A G [] _
  rw [← expect_sum]
  congr 1
  funext v
  simp only [List.map_append]
  have e : ∀ a ∈ words vs.length,
      (if vs.map (bitAt v) ++ ws.map (bitAt v) = a ++ u then (1 : ℝ) else 0) =
        if vs.map (bitAt v) = a then (if ws.map (bitAt v) = u then 1 else 0) else 0 := by
    intro a ha
    simp only [append_eq_iff (by rw [List.length_map, (mem_words _ _).1 ha] :
      (vs.map (bitAt v)).length = a.length)]
    by_cases h : vs.map (bitAt v) = a <;> simp [h]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq, ite_eq_left ((mem_words _ _).2 (by simp))]

theorem prob_marg_right (A : Approximator) (G : List Instr) (ws xs : List ℕ) (u : Word)
    (hu : u.length = ws.length) :
    prob A ⟨G, ws⟩ u = ∑ x : Fin xs.length → Bool, prob A ⟨G, ws ++ xs⟩ (u ++ List.ofFn x) := by
  show expect A G [] _ = ∑ x : Fin xs.length → Bool, expect A G [] _
  rw [← expect_sum]
  congr 1
  funext v
  simp only [List.map_append, map_bitAt_eq_ofFn v xs]
  have e : ∀ x : Fin xs.length → Bool,
      (if ws.map (bitAt v) ++ List.ofFn (readW v xs) = u ++ List.ofFn x then (1 : ℝ) else 0) =
        if readW v xs = x then (if ws.map (bitAt v) = u then 1 else 0) else 0 := by
    intro x
    simp only [append_eq_iff (by rw [List.length_map, hu] : (ws.map (bitAt v)).length = u.length),
      List.ofFn_inj]
    by_cases h : readW v xs = x <;> simp [h]
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

theorem map_key_bitAt (w₀ K : ℕ) (v : Word) (hv : v.length = w₀) (κ : Fin K → Bool) (t : Word) :
    ((List.range K).map (w₀ + ·)).map (bitAt (v ++ List.ofFn κ ++ t)) = List.ofFn κ := by
  subst hv
  rw [List.map_map]
  have e : (bitAt (v ++ List.ofFn κ ++ t) ∘ (v.length + ·)) = bitAt (List.ofFn κ ++ t) := by
    funext i
    simp only [Function.comp_apply, List.append_assoc]
    exact bitAt_append_right v _ i
  rw [e, map_range_bitAt (List.ofFn κ) t K List.length_ofFn]

theorem key_getD_bitAt (w₀ K : ℕ) (v : Word) (hv : v.length = w₀) (κ : Fin K → Bool)
    (j : ℕ) (hj : j < K) :
    bitAt (v ++ List.ofFn κ) (((List.range K).map (w₀ + ·)).getD j 0) = κ ⟨j, hj⟩ := by
  have e : ((List.range K).map (w₀ + ·)).getD j 0 = w₀ + j := by
    simp [List.getD_eq_getElem?_getD, hj]
  subst hv
  rw [e, bitAt_append_right, bitAt_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]

theorem toeplitz_bits_ofFn (w₀ ℓ : ℕ) (xs : List ℕ) (v : Word) (hv : v.length = w₀)
    (hx : ∀ i ∈ xs, i < w₀) (κ : Fin (keyLen ℓ xs.length) → Bool) :
    (toeplitzG (w₀ + keyLen ℓ xs.length) ((List.range (keyLen ℓ xs.length)).map (w₀ + ·))
        xs ℓ).2.map (bitAt (v ++ List.ofFn κ ++ detVals (toeplitzG (w₀ + keyLen ℓ xs.length)
          ((List.range (keyLen ℓ xs.length)).map (w₀ + ·)) xs ℓ).1 (v ++ List.ofFn κ))) =
      List.ofFn (hashBits ℓ xs.length κ (readW v xs)) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [toeplitzG, toeplitzRows, hashFold]
  have hW : (v ++ List.ofFn κ).length = w₀ + keyLen ℓ xs.length := by simp [hv]
  have hk : ∀ i ∈ (List.range (keyLen ℓ xs.length)).map (w₀ + ·),
      i < w₀ + keyLen ℓ xs.length := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    rw [List.mem_range] at hj
    omega
  have hx' : ∀ i ∈ xs, i < w₀ + keyLen ℓ xs.length := fun i hi => by
    have := hx i hi
    omega
  have h0 : 0 < w₀ + keyLen ℓ xs.length := by unfold keyLen; omega
  rw [toeplitzG_bits _ _ _ ℓ _ hW hk hx' h0]
  apply List.ext_getElem (by simp)
  intro o h₁ _
  have ho : o < ℓ := by simpa using h₁
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, foldl_xor_range]
  simp only [hashBits, readW]
  rw [key_getD_bitAt w₀ _ v hv κ (ℓ + xs.length + o) (by unfold keyLen; omega), add_comm]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr := r.2
  rw [key_getD_bitAt w₀ _ v hv κ (o + r) (by unfold keyLen; omega),
    bitAt_append_left _ _ _ (by rw [hv]; exact getD_lt_of_lt xs r w₀ hx hr), bool_mul_eq_and]

def hashS (G : List Instr) (w₀ : ℕ) (ws xs : List ℕ) (ℓ : ℕ) : Sampler :=
  ⟨G ++ List.replicate (keyLen ℓ xs.length) .coin ++
      (toeplitzG (w₀ + keyLen ℓ xs.length)
        ((List.range (keyLen ℓ xs.length)).map (w₀ + ·)) xs ℓ).1,
    ws ++ (List.range (keyLen ℓ xs.length)).map (w₀ + ·) ++
      (toeplitzG (w₀ + keyLen ℓ xs.length)
        ((List.range (keyLen ℓ xs.length)).map (w₀ + ·)) xs ℓ).2⟩

def unifS (G : List Instr) (w₀ : ℕ) (ws xs : List ℕ) (ℓ : ℕ) : Sampler :=
  ⟨G ++ List.replicate (keyLen ℓ xs.length + ℓ) .coin,
    ws ++ (List.range (keyLen ℓ xs.length)).map (w₀ + ·) ++
      (List.range ℓ).map (w₀ + keyLen ℓ xs.length + ·)⟩

theorem hashS_out_length (G : List Instr) (w₀ : ℕ) (ws xs : List ℕ) (ℓ : ℕ) :
    (hashS G w₀ ws xs ℓ).out.length = ws.length + keyLen ℓ xs.length + ℓ := by
  simp [hashS, toeplitzG_out_length, Nat.add_assoc]

theorem unifS_out_length (G : List Instr) (w₀ : ℕ) (ws xs : List ℕ) (ℓ : ℕ) :
    (unifS G w₀ ws xs ℓ).out.length = ws.length + keyLen ℓ xs.length + ℓ := by
  simp [unifS, Nat.add_assoc]

theorem coinPrefixed_hashS (k : ℕ) (G : List Instr) (w₀ : ℕ) (ws xs : List ℕ) (ℓ : ℕ)
    (h : CoinPrefixed k ⟨G, []⟩) : CoinPrefixed k (hashS G w₀ ws xs ℓ) := by
  have hg : G = List.replicate k Instr.coin ++ G.drop k := h.instrs_eq
  refine coinPrefixed_of_instrs (G.drop k ++ List.replicate (keyLen ℓ xs.length) .coin ++
    (toeplitzG (w₀ + keyLen ℓ xs.length)
      ((List.range (keyLen ℓ xs.length)).map (w₀ + ·)) xs ℓ).1) ?_ ?_
  · show G ++ _ ++ _ = _
    conv_lhs => rw [hg]
    simp only [List.append_assoc]
  · exact oracleAt_append.2 ⟨oracleAt_append.2 ⟨h.2, oracleAt_replicate_coin _ _⟩,
      oracleAt_of_deterministic _ (toeplitzG_det _ _ _ _)⟩

theorem coinPrefixed_unifS (k : ℕ) (G : List Instr) (w₀ : ℕ) (ws xs : List ℕ) (ℓ : ℕ)
    (h : CoinPrefixed k ⟨G, []⟩) : CoinPrefixed k (unifS G w₀ ws xs ℓ) := by
  have hg : G = List.replicate k Instr.coin ++ G.drop k := h.instrs_eq
  refine coinPrefixed_of_instrs (G.drop k ++ List.replicate (keyLen ℓ xs.length + ℓ) .coin) ?_ ?_
  · show G ++ _ = _
    conv_lhs => rw [hg]
    simp only [List.append_assoc]
  · exact oracleAt_append.2 ⟨h.2, oracleAt_replicate_coin _ _⟩

theorem fixS_hashS (σ : Word) (G : List Instr) (w₀ : ℕ) (ws xs : List ℕ) (ℓ : ℕ)
    (h : σ.length ≤ G.length) :
    fixS σ (hashS G w₀ ws xs ℓ) = hashS (σ.map Instr.const ++ G.drop σ.length) w₀ ws xs ℓ := by
  simp only [fixS, hashS, List.append_assoc, List.drop_append_of_le_length h]

theorem fixS_unifS (σ : Word) (G : List Instr) (w₀ : ℕ) (ws xs : List ℕ) (ℓ : ℕ)
    (h : σ.length ≤ G.length) :
    fixS σ (unifS G w₀ ws xs ℓ) = unifS (σ.map Instr.const ++ G.drop σ.length) w₀ ws xs ℓ := by
  simp only [fixS, unifS, List.append_assoc, List.drop_append_of_le_length h]

theorem instrsWidth_consts (σ : Word) : instrsWidth (σ.map Instr.const) = σ.length := by
  induction σ with
  | nil => rfl
  | cons b σ ih =>
    rw [List.map_cons, instrsWidth_cons, ih, List.length_cons]
    show 1 + σ.length = σ.length + 1
    omega

theorem width_of_take {k : ℕ} {gs : List Instr} (h : gs.take k = List.replicate k Instr.coin) :
    instrsWidth gs = k + instrsWidth (gs.drop k) := by
  conv_lhs => rw [← List.take_append_drop k gs]
  rw [instrsWidth_append, h, instrsWidth_replicate_coin]

theorem length_le_of_take {k : ℕ} {gs : List Instr} (h : gs.take k = List.replicate k Instr.coin) :
    k ≤ gs.length := by
  have := congrArg List.length h
  rw [List.length_take, List.length_replicate] at this
  omega

theorem instrsWidth_fix (σ : Word) (G : List Instr)
    (h : G.take σ.length = List.replicate σ.length Instr.coin) :
    instrsWidth (σ.map Instr.const ++ G.drop σ.length) = instrsWidth G := by
  rw [instrsWidth_append, instrsWidth_consts, width_of_take h]

theorem prob_hashS (A : Approximator) (G : List Instr) (w₀ : ℕ) (ws xs : List ℕ) (ℓ : ℕ)
    (hG : instrsWidth G = w₀) (hws : ∀ i ∈ ws, i < w₀) (hxs : ∀ i ∈ xs, i < w₀) (u : Word)
    (hu : u.length = ws.length) (κ : Fin (keyLen ℓ xs.length) → Bool) (y : Fin ℓ → Bool) :
    prob A (hashS G w₀ ws xs ℓ) (u ++ List.ofFn κ ++ List.ofFn y) =
      (∑ x : Fin xs.length → Bool, if hashBits ℓ xs.length κ x = y then
        prob A ⟨G, ws ++ xs⟩ (u ++ List.ofFn x) else 0) / 2 ^ keyLen ℓ xs.length := by
  have hk0 : ∀ (v : Word), v.length = w₀ → ∀ τ : Fin (keyLen ℓ xs.length) → Bool,
      (ws ++ (List.range (keyLen ℓ xs.length)).map (w₀ + ·) ++
        (toeplitzG (w₀ + keyLen ℓ xs.length) ((List.range (keyLen ℓ xs.length)).map (w₀ + ·))
          xs ℓ).2).map (bitAt (v ++ List.ofFn τ ++ detVals (toeplitzG (w₀ + keyLen ℓ xs.length)
            ((List.range (keyLen ℓ xs.length)).map (w₀ + ·)) xs ℓ).1 (v ++ List.ofFn τ))) =
        ws.map (bitAt v) ++ List.ofFn τ ++ List.ofFn (hashBits ℓ xs.length τ (readW v xs)) := by
    intro v hv τ
    rw [List.map_append, List.map_append, map_key_bitAt w₀ _ v hv τ _,
      toeplitz_bits_ofFn w₀ ℓ xs v hv hxs τ]
    congr 2
    refine List.map_congr_left fun i hi => ?_
    simp only [List.append_assoc]
    rw [bitAt_append_left _ _ _ (by rw [hv]; exact hws i hi)]
  have hA : prob A (hashS G w₀ ws xs ℓ) (u ++ List.ofFn κ ++ List.ofFn y) =
      expect A G [] (fun v => if ws.map (bitAt v) = u ∧
        hashBits ℓ xs.length κ (readW v xs) = y then 1 else 0) / 2 ^ keyLen ℓ xs.length := by
    rw [← expect_div]
    dsimp only [prob, hashS]
    rw [expect_append, expect_append]
    apply expect_congr
    intro v hv
    simp only [List.nil_append] at hv ⊢
    rw [hG] at hv
    rw [expect_coins_nil]
    congr 1
    trans ∑ τ : Fin (keyLen ℓ xs.length) → Bool, if τ = κ then (if ws.map (bitAt v) = u ∧
        hashBits ℓ xs.length κ (readW v xs) = y then (1 : ℝ) else 0) else 0
    · refine Finset.sum_congr rfl fun τ _ => ?_
      rw [expect_det _ _ _ _ (toeplitzG_det _ _ _ _), hk0 v hv τ]
      simp only [append_eq_iff (by simp [hu] : (ws.map (bitAt v) ++ List.ofFn τ).length =
          (u ++ List.ofFn κ).length),
        append_eq_iff (by simp [hu] : (ws.map (bitAt v)).length = u.length), List.ofFn_inj]
      by_cases h : τ = κ
      · subst h
        simp
      · simp [h]
    · simp
  have hB : (∑ x : Fin xs.length → Bool, if hashBits ℓ xs.length κ x = y then
        prob A ⟨G, ws ++ xs⟩ (u ++ List.ofFn x) else 0) =
      expect A G [] (fun v => if ws.map (bitAt v) = u ∧
        hashBits ℓ xs.length κ (readW v xs) = y then 1 else 0) := by
    have e : ∀ x : Fin xs.length → Bool, (if hashBits ℓ xs.length κ x = y then
        prob A ⟨G, ws ++ xs⟩ (u ++ List.ofFn x) else 0) =
        expect A G [] (fun v => if hashBits ℓ xs.length κ x = y then
          (if (ws ++ xs).map (bitAt v) = u ++ List.ofFn x then 1 else 0) else 0) := by
      intro x
      by_cases h : hashBits ℓ xs.length κ x = y
      · simp only [h, ite_true]
        rfl
      · simp only [h, ite_false]
        exact (expect_const A G [] 0).symm
    rw [Finset.sum_congr rfl fun x _ => e x, ← expect_sum]
    congr 1
    funext v
    simp only [List.map_append, map_bitAt_eq_ofFn v xs]
    have e' : ∀ x : Fin xs.length → Bool, (if hashBits ℓ xs.length κ x = y then
        (if ws.map (bitAt v) ++ List.ofFn (readW v xs) = u ++ List.ofFn x then (1 : ℝ) else 0)
          else 0) = if readW v xs = x then (if ws.map (bitAt v) = u ∧
            hashBits ℓ xs.length κ (readW v xs) = y then 1 else 0) else 0 := by
      intro x
      simp only [append_eq_iff (by rw [List.length_map, hu] :
        (ws.map (bitAt v)).length = u.length), List.ofFn_inj]
      by_cases h : readW v xs = x
      · subst h
        by_cases h' : hashBits ℓ xs.length κ (readW v xs) = y <;> simp [h']
      · simp [h]
    rw [Finset.sum_congr rfl fun x _ => e' x, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rw [hA, hB]

theorem prob_unifS (A : Approximator) (G : List Instr) (w₀ : ℕ) (ws xs : List ℕ) (ℓ : ℕ)
    (hG : instrsWidth G = w₀) (hws : ∀ i ∈ ws, i < w₀) (u : Word) (hu : u.length = ws.length)
    (κ : Fin (keyLen ℓ xs.length) → Bool) (y : Fin ℓ → Bool) :
    prob A (unifS G w₀ ws xs ℓ) (u ++ List.ofFn κ ++ List.ofFn y) =
      prob A ⟨G, ws⟩ u / 2 ^ (keyLen ℓ xs.length + ℓ) := by
  have hr : (List.range (keyLen ℓ xs.length)).map (w₀ + ·) ++
      (List.range ℓ).map (w₀ + keyLen ℓ xs.length + ·) =
      (List.range (keyLen ℓ xs.length + ℓ)).map (w₀ + ·) := by
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    omega
  dsimp only [prob, unifS]
  rw [expect_append, ← expect_div]
  apply expect_congr
  intro v hv
  simp only [List.nil_append] at hv ⊢
  rw [hG] at hv
  rw [expect_coins_nil]
  congr 1
  have e : ∀ τ : Fin (keyLen ℓ xs.length + ℓ) → Bool,
      (ws ++ (List.range (keyLen ℓ xs.length)).map (w₀ + ·) ++
        (List.range ℓ).map (w₀ + keyLen ℓ xs.length + ·)).map (bitAt (v ++ List.ofFn τ)) =
        ws.map (bitAt v) ++ List.ofFn τ := by
    intro τ
    rw [List.append_assoc, hr, List.map_append]
    have := map_key_bitAt w₀ _ v hv τ []
    rw [List.append_nil] at this
    rw [this]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [bitAt_append_left _ _ _ (by rw [hv]; exact hws i hi)]
  simp only [e]
  by_cases hP : ws.map (bitAt v) = u
  · have hs := sum_ofFn_ind (keyLen ℓ xs.length + ℓ) (List.ofFn κ ++ List.ofFn y)
    rw [ite_eq_left (by simp)] at hs
    rw [ite_eq_left hP]
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) hs
    simp only [List.append_assoc, append_eq_iff (by rw [List.length_map, hu] :
      (ws.map (bitAt v)).length = u.length)]
    simp only [hP, true_and]
  · rw [ite_eq_right hP]
    refine Finset.sum_eq_zero fun τ _ => ?_
    simp only [List.append_assoc, append_eq_iff (by rw [List.length_map, hu] :
      (ws.map (bitAt v)).length = u.length)]
    simp only [hP, false_and, ↓reduceIte]

theorem coinBitsFrom_cons_coin (w : ℕ) (gs : List Instr) :
    coinBitsFrom w (Instr.coin :: gs) = w :: coinBitsFrom (w + 1) gs := rfl

theorem coinBitsFrom_cons_of_ne (w : ℕ) (g : Instr) (gs : List Instr) (hg : g ≠ Instr.coin) :
    coinBitsFrom w (g :: gs) = coinBitsFrom (w + instrWidth g) gs := by
  cases g with
  | coin => exact absurd rfl hg
  | const b => rfl
  | nand i j => rfl
  | oracle N body => rfl

theorem coinBitsFrom_append (gs hs : List Instr) (w : ℕ) :
    coinBitsFrom w (gs ++ hs) = coinBitsFrom w gs ++ coinBitsFrom (w + instrsWidth gs) hs := by
  induction gs generalizing w with
  | nil => simp [coinBitsFrom, instrsWidth_nil]
  | cons g gs ih =>
    rw [instrsWidth_cons, List.cons_append]
    by_cases hg : g = Instr.coin
    · subst hg
      have e : w + (instrWidth Instr.coin + instrsWidth gs) = w + 1 + instrsWidth gs := by
        show w + (1 + instrsWidth gs) = _
        omega
      rw [coinBitsFrom_cons_coin, coinBitsFrom_cons_coin, ih, List.cons_append, e]
    · rw [coinBitsFrom_cons_of_ne _ _ _ hg, coinBitsFrom_cons_of_ne _ _ _ hg, ih,
        Nat.add_assoc]

theorem coinBitsFrom_add (gs : List Instr) :
    ∀ w δ : ℕ, coinBitsFrom (w + δ) gs = (coinBitsFrom w gs).map (· + δ) := by
  induction gs with
  | nil => intro w δ; rfl
  | cons g gs ih =>
    intro w δ
    by_cases hg : g = Instr.coin
    · subst hg
      rw [coinBitsFrom_cons_coin, coinBitsFrom_cons_coin, List.map_cons,
        show w + δ + 1 = w + 1 + δ by omega, ih]
    · rw [coinBitsFrom_cons_of_ne _ _ _ hg, coinBitsFrom_cons_of_ne _ _ _ hg,
        show w + δ + instrWidth g = w + instrWidth g + δ by omega, ih]

theorem coinBitsFrom_bound (gs : List Instr) :
    ∀ w : ℕ, ∀ i ∈ coinBitsFrom w gs, w ≤ i ∧ i < w + instrsWidth gs := by
  induction gs with
  | nil => intro w i hi; simp [coinBitsFrom] at hi
  | cons g gs ih =>
    intro w i hi
    rw [instrsWidth_cons]
    by_cases hg : g = Instr.coin
    · subst hg
      rw [coinBitsFrom_cons_coin, List.mem_cons] at hi
      have e : instrWidth Instr.coin = 1 := rfl
      rw [e]
      rcases hi with rfl | hi
      · omega
      · have := ih _ i hi
        omega
    · rw [coinBitsFrom_cons_of_ne _ _ _ hg] at hi
      have := ih _ i hi
      omega

theorem coinBitsFrom_map_shift (k δ : ℕ) (gs : List Instr) :
    ∀ w : ℕ, coinBitsFrom w (gs.map (shiftInstr k δ)) = coinBitsFrom w gs := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    cases g with
    | coin =>
      show coinBitsFrom w (Instr.coin :: _) = _
      rw [coinBitsFrom_cons_coin, coinBitsFrom_cons_coin, ih]
    | const b => exact ih (w + 1)
    | nand i j => exact ih (w + 1)
    | oracle N body => exact ih (w + N)

theorem coinBits_prodS_of_take {k : ℕ} {C : Sampler} (D : Sampler)
    (hC : C.instrs.take k = List.replicate k Instr.coin) :
    coinBits k (prodS k C D) =
      coinBits k C ++ (coinBits k D).map (shiftIdx k (instrsWidth C.instrs - k)) := by
  unfold coinBits
  simp only [prodS, tailInstrs]
  rw [List.drop_append_of_le_length (length_le_of_take hC), coinBitsFrom_append,
    coinBitsFrom_map_shift]
  congr 1
  have hw := width_of_take hC
  rw [show instrsWidth C.instrs - k = instrsWidth (C.instrs.drop k) by omega, coinBitsFrom_add]
  refine List.map_congr_left fun i hi => ?_
  have := (coinBitsFrom_bound _ k i hi).1
  unfold shiftIdx
  rw [ite_eq_right (by omega)]

theorem copiesS_take (k r : ℕ) (C : Sampler) :
    (copiesS k r C).instrs.take k = List.replicate k Instr.coin := by
  induction r with
  | zero => simp [copiesS, randS]
  | succ r ih =>
    rw [copiesS_succ]
    simp only [prodS]
    rw [List.take_append_of_le_length (length_le_of_take ih), ih]

theorem coinBits_randS (k : ℕ) : coinBits k (randS k) = [] := by
  simp [coinBits, randS, coinBitsFrom]

theorem coinBits_copiesS_length (k r : ℕ) (C : Sampler) :
    (coinBits k (copiesS k r C)).length = r * (coinBits k C).length := by
  induction r with
  | zero => rw [copiesS_zero, coinBits_randS]; simp
  | succ r ih =>
    rw [copiesS_succ, coinBits_prodS_of_take C (copiesS_take k r C), List.length_append,
      List.length_map, ih]
    ring

def tapS (k : ℕ) (C : Sampler) : Sampler := ⟨C.instrs, C.out ++ coinBits k C⟩

def joinW {r n : ℕ} (y : Fin r → Fin n → Bool) : Word :=
  (List.ofFn fun i => List.ofFn (y i)).flatten

theorem joinW_zero {n : ℕ} (y : Fin 0 → Fin n → Bool) : joinW y = [] := by
  simp [joinW]

theorem joinW_succ {r n : ℕ} (y : Fin (r + 1) → Fin n → Bool) :
    joinW y = joinW (fun i : Fin r => y i.castSucc) ++ List.ofFn (y (Fin.last r)) := by
  simp only [joinW, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
    List.flatten_singleton]

theorem joinW_length {r n : ℕ} (y : Fin r → Fin n → Bool) : (joinW y).length = r * n := by
  induction r with
  | zero => simp [joinW_zero]
  | succ r ih =>
    rw [joinW_succ, List.length_append, ih, List.length_ofFn]
    ring

theorem prob_fixS_copiesS_joinW (A : Approximator) (k r : ℕ) (σ : Word) (C : Sampler)
    (hσ : σ.length = k) (hC : CoinPrefixed k C) (oC : OutBound C)
    (y : Fin r → Fin C.out.length → Bool) :
    prob A (fixS σ (copiesS k r C)) (joinW y) = ∏ i, prob A (fixS σ C) (List.ofFn (y i)) := by
  induction r with
  | zero =>
    rw [joinW_zero, Fin.prod_univ_zero]
    exact prob_of_out_nil A _ rfl
  | succ r ih =>
    rw [joinW_succ, prob_fixS_copiesS_succ A k r σ C hσ hC oC _ _ (by rw [joinW_length]), ih,
      Fin.prod_univ_castSucc]

theorem prob_fixS_copiesS_piDistr (A : Approximator) (k r : ℕ) (σ : Word) (C : Sampler)
    (hσ : σ.length = k) (hC : CoinPrefixed k C) (oC : OutBound C)
    (y : Fin r → Fin C.out.length → Bool) :
    prob A (fixS σ (copiesS k r C)) (joinW y) =
      piDistr (fun _ : Fin r => outDistr A (fixS σ C)) y :=
  prob_fixS_copiesS_joinW A k r σ C hσ hC oC y

def edBase (k c : ℕ) (C₀ C₁ : Sampler) : Sampler := prodS k (copiesS k c C₁) (copiesS k c C₀)

def edVis (k c : ℕ) (C₀ C₁ : Sampler) : List ℕ :=
  (edBase k c C₀ C₁).out.drop (copiesS k c C₁).out.length

def edHid (k c : ℕ) (C₀ C₁ : Sampler) : List ℕ :=
  (edBase k c C₀ C₁).out.take (copiesS k c C₁).out.length ++
    (coinBits k (copiesS k c C₀)).map (shiftIdx k (instrsWidth (copiesS k c C₁).instrs - k))

def edInner (k c : ℕ) (C₀ C₁ : Sampler) : Sampler :=
  ⟨(edBase k c C₀ C₁).instrs, edVis k c C₀ C₁ ++ edHid k c C₀ C₁⟩

def edOut (k c : ℕ) (C₀ C₁ : Sampler) : Sampler :=
  ⟨(edBase k c C₀ C₁).instrs, edVis k c C₀ C₁⟩

theorem edSD_fst (k c ℓ : ℕ) (C₀ C₁ : Sampler) :
    (edSD k c ℓ C₀ C₁).1 =
      hashS (edBase k c C₀ C₁).instrs (instrsWidth (edBase k c C₀ C₁).instrs) (edVis k c C₀ C₁)
        (edHid k c C₀ C₁) ℓ := rfl

theorem edSD_snd (k c ℓ : ℕ) (C₀ C₁ : Sampler) :
    (edSD k c ℓ C₀ C₁).2 =
      unifS (edBase k c C₀ C₁).instrs (instrsWidth (edBase k c C₀ C₁).instrs) (edVis k c C₀ C₁)
        (edHid k c C₀ C₁) ℓ := rfl

theorem edVis_eq (k c : ℕ) (C₀ C₁ : Sampler) :
    edVis k c C₀ C₁ =
      (copiesS k c C₀).out.map (shiftIdx k (instrsWidth (copiesS k c C₁).instrs - k)) := by
  simp only [edVis, edBase, prodS, List.drop_left]

theorem edHid_eq (k c : ℕ) (C₀ C₁ : Sampler) :
    edHid k c C₀ C₁ = (copiesS k c C₁).out ++
      (coinBits k (copiesS k c C₀)).map (shiftIdx k (instrsWidth (copiesS k c C₁).instrs - k)) := by
  simp only [edHid, edBase, prodS, List.take_left]

theorem edVis_length (k c : ℕ) (C₀ C₁ : Sampler) :
    (edVis k c C₀ C₁).length = c * C₀.out.length := by
  rw [edVis_eq, List.length_map, copiesS_out_length]

theorem edHid_length (k c : ℕ) (C₀ C₁ : Sampler) :
    (edHid k c C₀ C₁).length = c * C₁.out.length + c * (coinBits k C₀).length := by
  rw [edHid_eq, List.length_append, List.length_map, copiesS_out_length,
    coinBits_copiesS_length]

theorem coinPrefixed_edBase (k c : ℕ) (C₀ C₁ : Sampler) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed
    k C₁) :
    CoinPrefixed k (edBase k c C₀ C₁) :=
  coinPrefixed_prodS (coinPrefixed_copiesS k c h₁) (coinPrefixed_copiesS k c h₀)

theorem coinPrefixed_edSD_fst (k c ℓ : ℕ) (C₀ C₁ : Sampler) (h₀ : CoinPrefixed k C₀) (h₁ :
    CoinPrefixed k C₁) :
    CoinPrefixed k (edSD k c ℓ C₀ C₁).1 := by
  rw [edSD_fst]
  exact coinPrefixed_hashS k _ _ _ _ ℓ (coinPrefixed_edBase k c C₀ C₁ h₀ h₁)

theorem coinPrefixed_edSD_snd (k c ℓ : ℕ) (C₀ C₁ : Sampler) (h₀ : CoinPrefixed k C₀) (h₁ :
    CoinPrefixed k C₁) :
    CoinPrefixed k (edSD k c ℓ C₀ C₁).2 := by
  rw [edSD_snd]
  exact coinPrefixed_unifS k _ _ _ _ ℓ (coinPrefixed_edBase k c C₀ C₁ h₀ h₁)

theorem edSD_fst_out_length (k c ℓ : ℕ) (C₀ C₁ : Sampler) :
    (edSD k c ℓ C₀ C₁).1.out.length =
      c * C₀.out.length + keyLen ℓ (edHid k c C₀ C₁).length + ℓ := by
  rw [edSD_fst, hashS_out_length, edVis_length]

theorem edSD_snd_out_length (k c ℓ : ℕ) (C₀ C₁ : Sampler) :
    (edSD k c ℓ C₀ C₁).2.out.length =
      c * C₀.out.length + keyLen ℓ (edHid k c C₀ C₁).length + ℓ := by
  rw [edSD_snd, unifS_out_length, edVis_length]

theorem instrsWidth_edBase (k c : ℕ) (C₀ C₁ : Sampler) :
    instrsWidth (edBase k c C₀ C₁).instrs =
      instrsWidth (copiesS k c C₁).instrs + instrsWidth ((copiesS k c C₀).instrs.drop k) :=
  instrsWidth_prodS k _ _

theorem edVis_lt (k c : ℕ) (C₀ C₁ : Sampler) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed k C₁)
    (o₀ : OutBound C₀) (o₁ : OutBound C₁) :
    ∀ i ∈ edVis k c C₀ C₁, i < instrsWidth (edBase k c C₀ C₁).instrs := fun i hi =>
  outBound_prodS (coinPrefixed_copiesS k c h₁) (coinPrefixed_copiesS k c h₀) (outBound_copiesS h₁ o₁
      c)
    (outBound_copiesS h₀ o₀ c) i (List.mem_of_mem_drop hi)

theorem edHid_lt (k c : ℕ) (C₀ C₁ : Sampler) (h₁ : CoinPrefixed k C₁) (o₁ : OutBound C₁) :
    ∀ i ∈ edHid k c C₀ C₁, i < instrsWidth (edBase k c C₀ C₁).instrs := by
  intro i hi
  rw [edHid_eq, List.mem_append] at hi
  have hV := (coinPrefixed_copiesS k c h₁).width
  rw [instrsWidth_edBase]
  rcases hi with hi | hi
  · have := outBound_copiesS h₁ o₁ c i hi
    omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have hb := coinBitsFrom_bound _ k j hj
    unfold shiftIdx
    rw [ite_eq_right (by omega)]
    omega

theorem prob_fixS_edSD_fst (A : Approximator) (k c ℓ : ℕ) (C₀ C₁ : Sampler) (σ : Word)
    (hσ : σ.length = k) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed k C₁) (o₀ : OutBound C₀)
    (o₁ : OutBound C₁) (u : Word) (hu : u.length = c * C₀.out.length)
    (κ : Fin (keyLen ℓ (edHid k c C₀ C₁).length) → Bool) (y : Fin ℓ → Bool) :
    prob A (fixS σ (edSD k c ℓ C₀ C₁).1) (u ++ List.ofFn κ ++ List.ofFn y) =
      (∑ x : Fin (edHid k c C₀ C₁).length → Bool,
        if hashBits ℓ (edHid k c C₀ C₁).length κ x = y then
          prob A (fixS σ (edInner k c C₀ C₁)) (u ++ List.ofFn x) else 0) /
        2 ^ keyLen ℓ (edHid k c C₀ C₁).length := by
  have hs := coinPrefixed_edBase k c C₀ C₁ h₀ h₁
  rw [edSD_fst, fixS_hashS _ _ _ _ _ _ (by rw [hσ]; exact hs.length_le)]
  exact prob_hashS A _ _ _ _ ℓ (instrsWidth_fix σ _ (by rw [hσ]; exact hs.1))
    (edVis_lt k c C₀ C₁ h₀ h₁ o₀ o₁)
    (edHid_lt k c C₀ C₁ h₁ o₁) u (by rw [edVis_length, hu]) κ y

theorem prob_fixS_edSD_snd (A : Approximator) (k c ℓ : ℕ) (C₀ C₁ : Sampler) (σ : Word)
    (hσ : σ.length = k) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed k C₁) (o₀ : OutBound C₀)
    (o₁ : OutBound C₁) (u : Word) (hu : u.length = c * C₀.out.length)
    (κ : Fin (keyLen ℓ (edHid k c C₀ C₁).length) → Bool) (y : Fin ℓ → Bool) :
    prob A (fixS σ (edSD k c ℓ C₀ C₁).2) (u ++ List.ofFn κ ++ List.ofFn y) =
      prob A (fixS σ (edOut k c C₀ C₁)) u / 2 ^ (keyLen ℓ (edHid k c C₀ C₁).length + ℓ) := by
  have hs := coinPrefixed_edBase k c C₀ C₁ h₀ h₁
  rw [edSD_snd, fixS_unifS _ _ _ _ _ _ (by rw [hσ]; exact hs.length_le)]
  exact prob_unifS A _ _ _ _ ℓ (instrsWidth_fix σ _ (by rw [hσ]; exact hs.1))
    (edVis_lt k c C₀ C₁ h₀ h₁ o₀ o₁) u
    (by rw [edVis_length, hu]) κ y

theorem prob_fixS_edOut (A : Approximator) (k c : ℕ) (C₀ C₁ : Sampler) (σ : Word)
    (hσ : σ.length = k) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed k C₁) (o₁ : OutBound C₁) (u :
        Word) :
    prob A (fixS σ (edOut k c C₀ C₁)) u = prob A (fixS σ (copiesS k c C₀)) u := by
  have e := prob_marg_left A (fixS σ (edOut k c C₀ C₁)).instrs (copiesS k c C₁).out
    (edVis k c C₀ C₁) u
  have e₀ : (⟨(fixS σ (edOut k c C₀ C₁)).instrs, edVis k c C₀ C₁⟩ : Sampler) =
      fixS σ (edOut k c C₀ C₁) := rfl
  rw [e₀] at e
  rw [e]
  have e₂ : ∀ a ∈ words (copiesS k c C₁).out.length,
      prob A ⟨(fixS σ (edOut k c C₀ C₁)).instrs, (copiesS k c C₁).out ++ edVis k c C₀ C₁⟩
        (a ++ u) = prob A (fixS σ (copiesS k c C₁)) a * prob A (fixS σ (copiesS k c C₀)) u := by
    intro a ha
    rw [edVis_eq]
    exact prob_fixS_prodS A k σ _ _ hσ (coinPrefixed_copiesS k c h₁) (coinPrefixed_copiesS k c h₀)
      (outBound_copiesS h₁ o₁ c) a u
      ((mem_words _ _).1 ha)
  have hs := sum_prob A (fixS σ (copiesS k c C₁))
  rw [fixS_out] at hs
  rw [Finset.sum_congr rfl e₂, ← Finset.sum_mul, hs, one_mul]

theorem prob_fixS_edInner (A : Approximator) (k c : ℕ) (C₀ C₁ : Sampler) (σ : Word)
    (hσ : σ.length = k) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed k C₁) (o₁ : OutBound C₁) (u a
        r : Word)
    (hu : u.length = c * C₀.out.length) (ha : a.length = c * C₁.out.length) :
    prob A (fixS σ (edInner k c C₀ C₁)) (u ++ (a ++ r)) =
      prob A (fixS σ (copiesS k c C₁)) a * prob A (fixS σ (tapS k (copiesS k c C₀))) (u ++ r) := by
  rw [← prob_fixS_prodS A k σ _ (tapS k (copiesS k c C₀)) hσ (coinPrefixed_copiesS k c h₁)
    (coinPrefixed_copiesS k c h₀) (outBound_copiesS h₁ o₁ c) a (u ++ r)
    (by rw [ha, copiesS_out_length])]
  refine prob_congr_out _ _ _ _ _ ?_ ?_
  · rfl
  intro v
  simp only [fixS_out, edInner, edVis_eq, edHid_eq, prodS, tapS, List.map_append]
  exact append_swap_iff (by simp [hu, copiesS_out_length])
    (by simp [ha, copiesS_out_length])

end B0016
