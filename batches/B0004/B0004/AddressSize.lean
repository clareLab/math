import B0004.Size

namespace B0004

open Finset Statements

lemma list_filter_card {n : ℕ} (f : Fin n → Bool) :
    ((List.finRange n).filter f).length = (univ.filter fun i => f i = true).card := by
  rw [← List.toFinset_card_of_nodup (nodup_filter_fin f)]
  congr 1
  ext i
  simp

lemma list_filter_le {n : ℕ} (f : Fin n → Bool) : ((List.finRange n).filter f).length ≤ n :=
  (List.length_filter_le _ _).trans (List.length_finRange).le

lemma sum_map_le {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) (h : ∀ a ∈ l, f a ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  have := List.sum_le_card_nsmul (l.map f) c (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h a ha)
  simpa using this

section AddressSize

variable (P : CSP) (e : ℕ)

lemma conds_length : (addrSystem P e).conds.length = 3 * 2 ^ e * P.cons.length := by
  rw [conds_def, List.length_flatMap]
  have : ∀ j : Fin P.cons.length,
      ((([false, true].flatMap fun b => (List.finRange (2 ^ e)).map (prefixCond (n := P.n)
        (L := 2 ^ P.w) j b)) ++ (List.finRange (2 ^ e)).map fun p =>
          (⟨.sel j false p, [.look j (label P.w p), .one]⟩ : CondXor (AddrSym P e))).length) =
        3 * 2 ^ e := by
    intro j
    simp only [List.length_append, List.length_flatMap, List.length_map, List.length_finRange,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  rw [List.map_congr_left (fun j _ => this j), List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul]
  ring

lemma conds_sum_le :
    ((addrSystem P e).conds.map fun γ => 8 + γ.rhs.length).sum ≤
      (addrSystem P e).conds.length * 10 := by
  apply sum_map_le
  intro γ hγ
  rcases conds_cases P e γ hγ with ⟨j, ⟨b, p, rfl⟩ | ⟨p, rfl⟩⟩
  · simp only [prefixCond]
    split_ifs <;> simp
  · simp

lemma prefix_len (j : Fin P.cons.length) (b : Bool) (p : Fin (2 ^ e)) :
    (prefixEq (n := P.n) (L := 2 ^ P.w) j b p).length ≤ 3 := by
  simp only [prefixEq]
  split_ifs <;> simp

lemma bucket_len (hwe : P.w ≤ e) (j : Fin P.cons.length) (b : Bool) (u : Fin (2 ^ P.w)) :
    (bucketEq P e j b u).1.length = 1 + 2 ^ (e - P.w) := by
  simp only [bucketEq, List.length_cons, List.length_map]
  rw [list_filter_card, add_comm]
  congr 1
  rw [← card_label hwe u]
  congr 1
  ext p
  simp

lemma bitEq_len (j : Fin P.cons.length) (t : Fin P.w) :
    (bitEq P e j t).1.length ≤ 1 + 2 * 2 ^ P.w := by
  simp only [bitEq, List.length_cons, List.length_flatMap, List.length_map, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  have h1 := list_filter_le (fun u : Fin (2 ^ P.w) => u.val.testBit t.val)
  omega

lemma look_len (j : Fin P.cons.length) (u : Fin (2 ^ P.w)) :
    (lookEq P e j u).1.length ≤ 1 + 2 ^ P.w := by
  simp only [lookEq, List.length_cons, List.length_map]
  have h1 := list_filter_le (fun a : Fin (2 ^ P.w) => decide (a.val ∈ (P.cons.get j).2))
  omega

lemma body_le (hwe : 2 * P.w ≤ e) (j : Fin P.cons.length) :
    ((([false, true].flatMap fun b =>
        (List.finRange (2 ^ e)).map (fun p => (prefixEq j b p, false)) ++
        (([Sym.pre j b (lastPos e), Sym.one] : List (AddrSym P e)), false) ::
          (List.finRange (2 ^ P.w)).map (bucketEq P e j b)) ++
      (List.finRange P.w).map (bitEq P e j) ++
      (List.finRange (2 ^ P.w)).map (lookEq P e j)).map fun q : List (AddrSym P e) × Bool =>
        q.1.length).sum ≤ 19 * 2 ^ e := by
  have hwe' : P.w ≤ e := by omega
  have hside : ∀ b, (((List.finRange (2 ^ e)).map (fun p => (prefixEq j b p, false)) ++
      (([Sym.pre j b (lastPos e), Sym.one] : List (AddrSym P e)), false) ::
        (List.finRange (2 ^ P.w)).map (bucketEq P e j b)).map fun q : List (AddrSym P e) × Bool =>
          q.1.length).sum ≤ 3 * 2 ^ e + 2 + 2 ^ P.w * (1 + 2 ^ (e - P.w)) := by
    intro b
    rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map,
      List.map_map]
    have h1 : ((List.finRange (2 ^ e)).map ((fun q : List (AddrSym P e) × Bool => q.1.length) ∘
        fun p => (prefixEq j b p, false))).sum ≤ 2 ^ e * 3 := by
      have := sum_map_le (List.finRange (2 ^ e))
        (fun p => (prefixEq (n := P.n) (L := 2 ^ P.w) j b p).length) 3
        (fun p _ => prefix_len P e j b p)
      rw [List.length_finRange] at this
      exact this
    have h2 : ((List.finRange (2 ^ P.w)).map ((fun q : List (AddrSym P e) × Bool => q.1.length) ∘
        bucketEq P e j b)).sum = 2 ^ P.w * (1 + 2 ^ (e - P.w)) := by
      rw [show ((fun q : List (AddrSym P e) × Bool => q.1.length) ∘ bucketEq P e j b) =
          fun _ => 1 + 2 ^ (e - P.w) from funext fun u => bucket_len P e hwe' j b u,
        List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
    have h3 : ((Sym.pre j b (lastPos e), Sym.one) : AddrSym P e × AddrSym P e) =
        (Sym.pre j b (lastPos e), Sym.one) := rfl
    simp only [List.length_cons, List.length_nil] at h3 ⊢
    omega
  have hpay : (((List.finRange P.w).map (bitEq P e j)).map
      fun q : List (AddrSym P e) × Bool => q.1.length).sum ≤ P.w * (1 + 2 * 2 ^ P.w) := by
    rw [List.map_map]
    have := sum_map_le (List.finRange P.w) (fun t => (bitEq P e j t).1.length)
      (1 + 2 * 2 ^ P.w) (fun t _ => bitEq_len P e j t)
    rw [List.length_finRange] at this
    exact this
  have hlook : (((List.finRange (2 ^ P.w)).map (lookEq P e j)).map
      fun q : List (AddrSym P e) × Bool => q.1.length).sum ≤ 2 ^ P.w * (1 + 2 ^ P.w) := by
    rw [List.map_map]
    have := sum_map_le (List.finRange (2 ^ P.w)) (fun u => (lookEq P e j u).1.length)
      (1 + 2 ^ P.w) (fun u _ => look_len P e j u)
    rw [List.length_finRange] at this
    exact this
  have hb2 : ∀ f : Bool → ℕ, ([false, true].map f).sum = f false + f true := by
    intro f; simp
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append, sum_map_flatMap, hb2]
  have hs1 := hside false
  have hs2 := hside true
  have hQ : 2 ^ e = 2 ^ P.w * 2 ^ (e - P.w) := by rw [← pow_add]; congr 1; omega
  have hLL : 2 ^ P.w * 2 ^ P.w ≤ 2 ^ e := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwL : P.w ≤ 2 ^ P.w := (Nat.lt_two_pow_self).le
  have hL1 : 1 ≤ 2 ^ P.w := Nat.one_le_two_pow
  have hwLL : P.w * 2 ^ P.w ≤ 2 ^ P.w * 2 ^ P.w := Nat.mul_le_mul_right _ hwL
  have hLQ : 2 ^ P.w ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hwe'
  nlinarith

lemma eqs_sum_le (hwe : 2 * P.w ≤ e) :
    ((addrSystem P e).eqs.map fun q => q.1.length).sum ≤ 1 + 19 * 2 ^ e * P.cons.length := by
  rw [eqs_def, List.map_cons, List.sum_cons, sum_map_flatMap]
  have := sum_map_le (List.finRange P.cons.length) _ (19 * 2 ^ e) (fun j _ => body_le P e hwe j)
  simp only [List.length_finRange] at this
  simp only [List.length_cons, List.length_nil]
  nlinarith

theorem compile_card_le (hwe : 2 * P.w ≤ e) :
    (reduceCSP P e).card ≤ 1024 * (P.cons.length + 1) * 2 ^ e := by
  have h1 := card_compile_le (addrSystem P e)
  rw [cycleLen_eq] at h1
  have h2 := eqs_sum_le P e hwe
  have h3 := conds_sum_le P e
  have h4 := conds_length P e
  rw [h4] at h3 h1
  have hQ : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  rw [reduceCSP]
  nlinarith

theorem compile_card_ge (hne : P.cons ≠ []) : 2 ^ e ≤ (reduceCSP P e).card := by
  have h1 := condBits_le_vars (addrSystem P e)
  have h2 := vars_card_le (addrSystem P e) (addrSystem P e).compile
    (fun c hc => le_of_eq (compile_exact (addrSystem P e) (cycles_ne _ (sysOK_address P e)) c hc).1)
  rw [conds_length] at h1
  have hB : 1 ≤ P.cons.length := List.length_pos_iff.mpr hne
  rw [reduceCSP]
  nlinarith

theorem compile_exact3 : (reduceCSP P e).Exact3 :=
  compile_exact (addrSystem P e) (cycles_ne _ (sysOK_address P e))

end AddressSize

end B0004
