import B0004.AddressSize

namespace B0004

open Finset Statements

section SAT

def bits3 (b0 b1 b2 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)

lemma bits3_spec : ∀ b0 b1 b2 : Bool, bits3 b0 b1 b2 < 8 ∧ (bits3 b0 b1 b2).testBit 0 = b0 ∧
    (bits3 b0 b1 b2).testBit 1 = b1 ∧ (bits3 b0 b1 b2).testBit 2 = b2 := by
  decide

lemma satCSP_len (H : SAT3) : (satCSP H).cons.length = H.clauses.length := by
  simp [satCSP]

theorem satCSP_sat (H : SAT3) : (satCSP H).Sat ↔ H.Sat := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun c hc => ?_⟩
    obtain ⟨u, hu, -, hbits⟩ := hx _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    simp only [mem_filter, mem_range] at hu
    obtain ⟨-, t, ht⟩ := hu
    exact ⟨t, by rw [← hbits t]; exact ht⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun c' hc' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨hu8, h0, h1, h2⟩ := bits3_spec (x (c 0).1) (x (c 1).1) (x (c 2).1)
    have hbits : ∀ t : Fin 3,
        (bits3 (x (c 0).1) (x (c 1).1) (x (c 2).1)).testBit t = x (c t).1 := by
      intro t
      match t with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
      | ⟨2, _⟩ => exact h2
      | ⟨n + 3, h⟩ => exact absurd h (by omega)
    obtain ⟨k, hk⟩ := hx c hc
    refine ⟨bits3 (x (c 0).1) (x (c 1).1) (x (c 2).1), ?_, by simpa [satCSP] using hu8, hbits⟩
    simp only [mem_filter, mem_range]
    exact ⟨hu8, k, by rw [hbits k]; exact hk⟩

end SAT

section Clique

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (k : ℕ)

lemma lt_bits (u : Fin N) : (u : ℕ) < 2 ^ bitsFor N :=
  lt_trans u.isLt (Nat.lt_pow_succ_log_self (by norm_num) N)

lemma testBit_pair {l p q : ℕ} (hp : p < 2 ^ l) (t : ℕ) :
    (p + 2 ^ l * q).testBit t = if t < l then p.testBit t else q.testBit (t - l) := by
  rw [add_comm, Nat.testBit_two_pow_mul_add q hp t]

lemma eq_of_low_bits {l p q : ℕ} (hp : p < 2 ^ l) (hq : q < 2 ^ l)
    (h : ∀ t < l, p.testBit t = q.testBit t) : p = q := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < l
  · exact h i hi
  · have h2 : 2 ^ l ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hp h2),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hq h2)]

lemma cliqueCSP_len : (cliqueCSP G k).cons.length = k * k := by
  simp only [cliqueCSP, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]

lemma mem_cliqueCSP (s s' : Fin k) :
    (pairScope s s', if s = s' then unaryWords N (bitsFor N) else edgeWords G (bitsFor N)) ∈
      (cliqueCSP G k).cons :=
  List.mem_flatMap.2 ⟨s, List.mem_finRange s, List.mem_map.2 ⟨s', List.mem_finRange s', rfl⟩⟩

lemma pairScope_val {l : ℕ} (s s' : Fin k) (t : Fin (2 * l)) :
    finProdFinEquiv.symm (pairScope s s' t) =
      if h : (t : ℕ) < l then (s, ⟨t, h⟩) else (s', ⟨t - l, by have := t.isLt; omega⟩) := by
  simp only [pairScope]
  split_ifs <;> simp

theorem cliqueCSP_sat : (cliqueCSP G k).Sat ↔ HasClique G k := by
  constructor
  · rintro ⟨x, hx⟩
    let xs : Fin k → Fin (bitsFor N) → Bool := fun s t => x (finProdFinEquiv (s, t))
    have hval : ∀ s : Fin k, ∃ v : Fin N, ∀ t : Fin (bitsFor N), (v : ℕ).testBit t = xs s t := by
      intro s
      obtain ⟨u, hu, -, hbits⟩ := hx _ (mem_cliqueCSP G k s s)
      have hu' : u ∈ unaryWords N (bitsFor N) := by simpa using hu
      simp only [unaryWords, mem_image, mem_univ, true_and] at hu'
      obtain ⟨v, rfl⟩ := hu'
      refine ⟨v, fun t => ?_⟩
      have h1 := hbits ⟨t, by have := t.isLt; simp only [cliqueCSP]; omega⟩
      rw [testBit_pair (lt_bits v), if_pos t.isLt] at h1
      rw [h1]
      simp only [xs, pairScope, dif_pos t.isLt]
    choose V hV using hval
    have hadj : ∀ s s' : Fin k, s ≠ s' → G.Adj (V s) (V s') := by
      intro s s' hne
      obtain ⟨u, hu, -, hbits⟩ := hx _ (mem_cliqueCSP G k s s')
      have hu' : u ∈ edgeWords G (bitsFor N) := by simpa [hne] using hu
      simp only [edgeWords, mem_image, mem_filter, mem_univ, true_and] at hu'
      obtain ⟨⟨p, q⟩, hpq, rfl⟩ := hu'
      have hp : (p : ℕ) = V s := by
        apply eq_of_low_bits (lt_bits p) (lt_bits (V s))
        intro t ht
        have h1 := hbits ⟨t, by simp only [cliqueCSP]; omega⟩
        rw [testBit_pair (lt_bits p), if_pos ht] at h1
        rw [h1, hV s ⟨t, ht⟩]
        simp only [xs, pairScope, dif_pos ht]
      have hq : (q : ℕ) = V s' := by
        apply eq_of_low_bits (lt_bits q) (lt_bits (V s'))
        intro t ht
        have h1 := hbits ⟨bitsFor N + t, by simp only [cliqueCSP]; omega⟩
        simp only at h1
        rw [testBit_pair (lt_bits p), if_neg (by omega), Nat.add_sub_cancel_left] at h1
        rw [h1, hV s' ⟨t, ht⟩]
        simp only [xs, pairScope, dif_neg (show ¬ (bitsFor N + t < bitsFor N) by omega)]
        congr 3
        apply Fin.ext
        simp
      have hp' : p = V s := Fin.ext hp
      have hq' : q = V s' := Fin.ext hq
      rw [← hp', ← hq']
      exact hpq
    have hinj : Function.Injective V := by
      intro s s' h
      by_contra hne
      have := hadj s s' hne
      rw [h] at this
      exact G.irrefl this
    refine ⟨univ.image V, ⟨?_, ?_⟩⟩
    · intro a ha b hb hab
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨s, rfl⟩ := ha
      obtain ⟨s', rfl⟩ := hb
      exact hadj s s' (fun h => hab (by rw [h]))
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · rintro ⟨S, hS⟩
    let v := S.orderEmbOfFin hS.card_eq
    let x : Fin (k * bitsFor N) → Bool := fun i =>
      ((v (finProdFinEquiv.symm i).1 : Fin N) : ℕ).testBit (finProdFinEquiv.symm i).2
    refine ⟨x, fun c hc => ?_⟩
    obtain ⟨s, -, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨s', -, rfl⟩ := List.mem_map.1 hc
    have hbits : ∀ t : Fin (2 * bitsFor N),
        ((v s : ℕ) + 2 ^ bitsFor N * (v s' : ℕ)).testBit t = x (pairScope s s' t) := by
      intro t
      rw [testBit_pair (lt_bits (v s))]
      simp only [x, pairScope_val]
      split_ifs <;> rfl
    have hlt : (v s : ℕ) + 2 ^ bitsFor N * (v s' : ℕ) < 2 ^ (2 * bitsFor N) := by
      have h1 := lt_bits (v s)
      have h2 := lt_bits (v s')
      rw [two_mul, pow_add]
      nlinarith
    refine ⟨(v s : ℕ) + 2 ^ bitsFor N * (v s' : ℕ), ?_, hlt, hbits⟩
    split_ifs with hss
    · subst hss
      simp only [unaryWords, mem_image, mem_univ, true_and]
      exact ⟨v s, rfl⟩
    · simp only [edgeWords, mem_image, mem_filter, mem_univ, true_and]
      refine ⟨(v s, v s'), ?_, rfl⟩
      apply hS.isClique (S.orderEmbOfFin_mem hS.card_eq s) (S.orderEmbOfFin_mem hS.card_eq s')
      intro h
      exact hss (v.injective h)

end Clique

end B0004
