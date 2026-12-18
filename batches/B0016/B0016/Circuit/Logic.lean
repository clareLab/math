module

public import B0016.Circuit.Expect

@[expose] public section

namespace B0016

open B0016.Statements

theorem bitAt_cons_zero (b : Bool) (u : Word) : bitAt (b :: u) 0 = b := rfl

theorem bitAt_append_length (w u : Word) : bitAt (w ++ u) w.length = bitAt u 0 := by
  simpa using bitAt_append_right w u 0

theorem detVals_append (gs hs : List Instr) (w : Word) (h : Deterministic gs) :
    detVals (gs ++ hs) w = detVals gs w ++ detVals hs (w ++ detVals gs w) := by
  induction gs generalizing w with
  | nil => simp [detVals]
  | cons a gs ih =>
    rw [deterministic_cons] at h
    obtain ⟨ha, hgs⟩ := h
    cases a with
    | coin => simp [detInstr] at ha
    | const b => simp [detVals, ih _ hgs]
    | nand i j => simp [detVals, ih _ hgs]
    | ask N body r => simp [detInstr] at ha

theorem instrsWidth_det (gs : List Instr) (h : Deterministic gs) : instrsWidth gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons a gs ih =>
    rw [deterministic_cons] at h
    obtain ⟨ha, hgs⟩ := h
    rw [instrsWidth_cons, ih hgs, List.length_cons]
    cases a with
    | coin => simp [detInstr] at ha
    | const b => simp [instrWidth, add_comm]
    | nand i j => simp [instrWidth, add_comm]
    | ask N body r => simp [detInstr] at ha

theorem detVals_length_eq (gs : List Instr) (w : Word) (h : Deterministic gs) :
    (detVals gs w).length = gs.length := by
  rw [detVals_length gs w h, instrsWidth_det gs h]

theorem expect_det_append (A : Approximator) (gs hs : List Instr) (w : Word) (f : Word → ℝ)
    (h : Deterministic gs) :
    expect A (gs ++ hs) w f = expect A hs (w ++ detVals gs w) f := by
  rw [expect_append, expect_det A gs w _ h]

theorem foldl_congr_mem {α β : Type} (f g : α → β → α) (l : List β) (a : α)
    (h : ∀ x ∈ l, ∀ c, f c x = g c x) : l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp) a]
    exact ih _ fun y hy c => h y (by simp [hy]) c

theorem foldl_xor_map {α : Type} (l : List α) (f : α → Bool) (c : Bool) :
    l.foldl (fun acc x => acc ^^ f x) c = (l.map f).foldl (fun acc v => acc ^^ v) c := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => exact ih _

theorem foldl_xor_filter {α : Type} (l : List α) (p f : α → Bool) (c : Bool) :
    (l.filter p).foldl (fun acc k => acc ^^ f k) c =
      l.foldl (fun acc k => acc ^^ (p k && f k)) c := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    cases hp : p x
    · simp only [List.filter_cons, hp, List.foldl_cons, Bool.false_and, Bool.xor_false]
      exact ih c
    · simp only [List.filter_cons, hp, List.foldl_cons, Bool.true_and, ite_true]
      exact ih _

theorem foldl_xor_append (w u : Word) (is : List ℕ) (c : Bool)
    (h : ∀ i ∈ is, i < w.length) :
    is.foldl (fun acc i => acc ^^ bitAt (w ++ u) i) c = is.foldl (fun acc i => acc ^^ bitAt w i)
        c :=
  foldl_congr_mem _ _ is c fun i hi _ => by rw [bitAt_append_left w u i (h i hi)]

theorem getD_lt_of_lt (l : List ℕ) (r m : ℕ) (hl : ∀ i ∈ l, i < m) (hr : r < l.length) :
    l.getD r 0 < m := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  exact hl _ (List.getElem_mem hr)

theorem getD_lt (l : List ℕ) (r m : ℕ) (hl : ∀ i ∈ l, i < m) (h0 : 0 < m) : l.getD r 0 < m := by
  by_cases hr : r < l.length
  · exact getD_lt_of_lt l r m hl hr
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    exact h0

theorem bitAt_append_map (w : Word) (l : List ℕ) (g : ℕ → Bool) (k : ℕ) (hk : k < l.length) :
    bitAt (w ++ l.map g) (w.length + k) = g (l.getD k 0) := by
  rw [bitAt_append_right]
  simp [bitAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

theorem andG_det (n i j : ℕ) : Deterministic (andG n i j) := by
  simp [Deterministic, andG, detInstr]

theorem andG_vals (n i j : ℕ) (w : Word) (hn : w.length = n) :
    detVals (andG n i j) w = [!(bitAt w i && bitAt w j), bitAt w i && bitAt w j] := by
  subst hn
  simp [andG, detVals, bitAt_append_length, bitAt_cons_zero]

theorem orG_det (n i j : ℕ) : Deterministic (orG n i j) := by
  simp [Deterministic, orG, detInstr]

theorem xorG_det (n i j : ℕ) : Deterministic (xorG n i j) := by
  simp [Deterministic, xorG, detInstr]

theorem xorG_vals (n i j : ℕ) (w : Word) (hn : w.length = n) (hi : i < n) (hj : j < n) :
    detVals (xorG n i j) w =
      [!(bitAt w i && bitAt w j), !(bitAt w i && !(bitAt w i && bitAt w j)),
        !(bitAt w j && !(bitAt w i && bitAt w j)), bitAt w i ^^ bitAt w j] := by
  subst hn
  have ei : ∀ u : Word, bitAt (w ++ u) i = bitAt w i := fun u => bitAt_append_left w u i hi
  have ej : ∀ u : Word, bitAt (w ++ u) j = bitAt w j := fun u => bitAt_append_left w u j hj
  have e1 : ∀ a b c : Bool, bitAt (w ++ [a, b, c]) (w.length + 1) = b := fun a b c => by
    rw [bitAt_append_right]; rfl
  have e2 : ∀ a b c : Bool, bitAt (w ++ [a, b, c]) (w.length + 2) = c := fun a b c => by
    rw [bitAt_append_right]; rfl
  simp only [xorG, detVals, List.append_assoc, List.cons_append, List.nil_append, ei, ej, e1,
    e2, bitAt_append_length, bitAt_cons_zero]
  cases bitAt w i <;> cases bitAt w j <;> rfl

theorem guardG_det (l : List ℕ) : Deterministic (guardG l) := by
  simp [Deterministic, guardG, detInstr]

theorem guardG_length (l : List ℕ) : (guardG l).length = l.length := by
  simp [guardG]

theorem guardG_vals (l : List ℕ) (w : Word) (h : ∀ i ∈ l, i < w.length) :
    detVals (guardG l) w = l.map fun i => !bitAt w i := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    simp only [guardG, List.map_cons, detVals]
    have hi : i < w.length := h i (by simp)
    have ih' := ih (w ++ [!(bitAt w i && bitAt w i)]) fun j hj => by
      have := h j (by simp [hj])
      simp
      omega
    simp only [guardG] at ih'
    rw [ih', Bool.and_self]
    congr 1
    exact List.map_congr_left fun j hj => by
      rw [bitAt_append_left _ _ _ (h j (by simp [hj]))]

theorem expect_guardG (A : Approximator) (l : List ℕ) (gs : List Instr) (w : Word)
    (f : Word → ℝ) (h : ∀ i ∈ l, i < w.length) :
    expect A (guardG l ++ gs) w f = expect A gs (w ++ l.map fun i => !bitAt w i) f := by
  rw [expect_det_append A _ _ w f (guardG_det l), guardG_vals l w h]

theorem guardG_bitAt (l : List ℕ) (w : Word) (h : ∀ i ∈ l, i < w.length) (k : ℕ)
    (hk : k < l.length) (b : Bool) :
    bitAt (w ++ detVals (guardG l) w) (if b then l.getD k 0 else w.length + k) =
      (bitAt w (l.getD k 0) == b) := by
  rw [guardG_vals l w h]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [bitAt_append_map w l _ k hk]
    cases bitAt w (l.getD k 0) <;> rfl
  · simp only [ite_true]
    rw [bitAt_append_left _ _ _ (getD_lt_of_lt l k _ h hk)]
    cases bitAt w (l.getD k 0) <;> rfl

theorem guardG_evalGuard {n d : ℕ} (z : Fin n → Bits d) (π : ℕ → Bool) (P : Bits d → Bool)
    (l : List ℕ) (pos : Src → ℕ) (w : Word) (h : ∀ i ∈ l, i < w.length) (g : Guard)
    (hp : pos g.1 < l.length) (hv : bitAt w (l.getD (pos g.1) 0) = srcVal z π P g.1) :
    bitAt (w ++ detVals (guardG l) w) (if g.2 then l.getD (pos g.1) 0 else w.length + pos g.1) =
      evalGuard z π P g := by
  rw [guardG_bitAt l w h _ hp, hv]
  rfl

theorem xorFold_det (is : List ℕ) : ∀ n a : ℕ, Deterministic (xorFold n a is).1 := by
  induction is with
  | nil => intro n a; exact deterministic_nil
  | cons i is ih =>
    intro n a
    simp only [xorFold]
    exact deterministic_append.mpr ⟨xorG_det _ _ _, ih _ _⟩

theorem xorFold_length (is : List ℕ) : ∀ n a : ℕ, (xorFold n a is).1.length = 4 * is.length := by
  induction is with
  | nil => intro n a; rfl
  | cons i is ih =>
    intro n a
    simp only [xorFold, List.length_append, ih, List.length_cons]
    simp [xorG]
    ring

theorem xorFold_out_lt (is : List ℕ) :
    ∀ n a : ℕ, a < n → (xorFold n a is).2 < n + 4 * is.length := by
  induction is with
  | nil => intro n a h; simpa [xorFold] using h
  | cons i is ih =>
    intro n a _
    simp only [xorFold, List.length_cons]
    have := ih (n + 4) (n + 3) (by omega)
    omega

theorem xorFold_bitAt (is : List ℕ) :
    ∀ (n a : ℕ) (w : Word), w.length = n → a < n → (∀ i ∈ is, i < n) →
      bitAt (w ++ detVals (xorFold n a is).1 w) (xorFold n a is).2 =
        is.foldl (fun acc i => acc ^^ bitAt w i) (bitAt w a) := by
  induction is with
  | nil => intro n a w _ _ _; simp [xorFold, detVals]
  | cons i is ih =>
    intro n a w hn ha hi
    subst hn
    have hi0 : i < w.length := hi i (by simp)
    have hr : ∀ j ∈ is, j < w.length := fun j hj => hi j (by simp [hj])
    simp only [xorFold]
    rw [detVals_append _ _ _ (xorG_det _ _ _), xorG_vals _ _ _ w rfl ha hi0, ← List.append_assoc,
      ih (w.length + 4) (w.length + 3) _ (by simp) (by omega)
        (fun j hj => by have := hr j hj; omega),
      foldl_xor_append _ _ _ _ hr]
    have e : ∀ x y z v : Bool, bitAt (w ++ [x, y, z, v]) (w.length + 3) = v := fun x y z v => by
      rw [bitAt_append_right]; rfl
    rw [e]
    rfl

theorem xorAllG_det (n : ℕ) (b : Bool) (is : List ℕ) : Deterministic (xorAllG n b is).1 := by
  simp only [xorAllG]
  exact deterministic_cons.mpr ⟨rfl, xorFold_det _ _ _⟩

theorem xorAllG_length (n : ℕ) (b : Bool) (is : List ℕ) :
    (xorAllG n b is).1.length = 1 + 4 * is.length := by
  simp only [xorAllG, List.length_cons, xorFold_length]
  ring

theorem xorAllG_out_lt (n : ℕ) (b : Bool) (is : List ℕ) :
    (xorAllG n b is).2 < n + (xorAllG n b is).1.length := by
  rw [xorAllG_length]
  have := xorFold_out_lt is (n + 1) n (by omega)
  simp only [xorAllG]
  omega

theorem xorAllG_bitAt (n : ℕ) (b : Bool) (is : List ℕ) (w : Word) (hn : w.length = n)
    (hi : ∀ i ∈ is, i < n) :
    bitAt (w ++ detVals (xorAllG n b is).1 w) (xorAllG n b is).2 =
      is.foldl (fun acc i => acc ^^ bitAt w i) b := by
  subst hn
  simp only [xorAllG, detVals]
  rw [List.append_cons, xorFold_bitAt is (w.length + 1) w.length _ (by simp) (by omega)
      (fun j hj => by have := hi j hj; omega),
    foldl_xor_append _ _ _ _ hi, bitAt_append_length, bitAt_cons_zero]

theorem ltFold_det (c : ℕ) (xs : List ℕ) :
    ∀ r m g : ℕ, Deterministic (ltFold c r m g xs).1 := by
  induction xs with
  | nil => intro r m g; exact deterministic_nil
  | cons x xs ih =>
    intro r m g
    simp only [ltFold]
    split
    · exact deterministic_append.mpr ⟨andG_det _ _ _, ih _ _ _⟩
    · exact deterministic_append.mpr ⟨orG_det _ _ _, ih _ _ _⟩

theorem ltConstG_det (n : ℕ) (xs : List ℕ) (c : ℕ) : Deterministic (ltConstG n xs c).1 := by
  unfold ltConstG
  split
  · exact deterministic_cons.mpr ⟨rfl, ltFold_det _ _ _ _ _⟩
  · exact deterministic_cons.mpr ⟨rfl, deterministic_nil⟩

theorem rowsG_det (rows : List (Bool × List ℕ)) : ∀ n : ℕ, Deterministic (rowsG n rows).1 := by
  induction rows with
  | nil => intro n; exact deterministic_nil
  | cons r rs ih =>
    intro n
    simp only [rowsG]
    exact deterministic_append.mpr ⟨xorAllG_det _ _ _, ih _⟩

theorem rowsG_out_length (rows : List (Bool × List ℕ)) :
    ∀ n : ℕ, (rowsG n rows).2.length = rows.length := by
  induction rows with
  | nil => intro n; rfl
  | cons r rs ih =>
    intro n
    simp only [rowsG, List.length_cons, ih]

theorem rowsG_length (rows : List (Bool × List ℕ)) :
    ∀ n : ℕ, (rowsG n rows).1.length = (rows.map fun r => 1 + 4 * r.2.length).sum := by
  induction rows with
  | nil => intro n; rfl
  | cons r rs ih =>
    intro n
    simp only [rowsG, List.length_append, ih, xorAllG_length, List.map_cons, List.sum_cons]

theorem rowsG_out_lt (rows : List (Bool × List ℕ)) :
    ∀ n : ℕ, ∀ o ∈ (rowsG n rows).2, o < n + (rowsG n rows).1.length := by
  induction rows with
  | nil => intro n o h; simp [rowsG] at h
  | cons r rs ih =>
    intro n o ho
    simp only [rowsG, List.mem_cons, List.length_append] at ho ⊢
    rcases ho with rfl | ho
    · have := xorAllG_out_lt n r.1 r.2
      omega
    · have := ih _ o ho
      omega

theorem rowsG_bits (rows : List (Bool × List ℕ)) :
    ∀ (n : ℕ) (w : Word), w.length = n → (∀ r ∈ rows, ∀ i ∈ r.2, i < n) →
      (rowsG n rows).2.map (bitAt (w ++ detVals (rowsG n rows).1 w)) =
        rows.map fun r => r.2.foldl (fun acc i => acc ^^ bitAt w i) r.1 := by
  induction rows with
  | nil => intro n w _ _; rfl
  | cons r rs ih =>
    intro n w hn h
    subst hn
    have hd := xorAllG_det w.length r.1 r.2
    have hlen : (w ++ detVals (xorAllG w.length r.1 r.2).1 w).length =
        w.length + (xorAllG w.length r.1 r.2).1.length := by
      simp [detVals_length_eq _ _ hd]
    simp only [rowsG, List.map_cons]
    rw [detVals_append _ _ _ hd, ← List.append_assoc]
    congr 1
    · rw [bitAt_append_left _ _ _ (by rw [hlen]; exact xorAllG_out_lt _ _ _),
        xorAllG_bitAt _ _ _ w rfl (h r (by simp))]
    · rw [ih _ _ hlen fun r' hr' i hi => by
          have := h r' (by simp [hr']) i hi
          omega]
      exact List.map_congr_left fun r' hr' =>
        foldl_xor_append _ _ _ _ (h r' (by simp [hr']))

theorem andPairsG_det (pairs : List (ℕ × ℕ)) : ∀ n : ℕ, Deterministic (andPairsG n pairs).1 := by
  induction pairs with
  | nil => intro n; exact deterministic_nil
  | cons p ps ih =>
    intro n
    simp only [andPairsG]
    exact deterministic_append.mpr ⟨andG_det _ _ _, ih _⟩

theorem andPairsG_length (pairs : List (ℕ × ℕ)) :
    ∀ n : ℕ, (andPairsG n pairs).1.length = 2 * pairs.length := by
  induction pairs with
  | nil => intro n; rfl
  | cons p ps ih =>
    intro n
    simp only [andPairsG, List.length_append, ih, List.length_cons]
    simp [andG]
    ring

theorem andPairsG_out_length (pairs : List (ℕ × ℕ)) :
    ∀ n : ℕ, (andPairsG n pairs).2.length = pairs.length := by
  induction pairs with
  | nil => intro n; rfl
  | cons p ps ih =>
    intro n
    simp only [andPairsG, List.length_cons, ih]

theorem andPairsG_out_lt (pairs : List (ℕ × ℕ)) :
    ∀ n : ℕ, ∀ o ∈ (andPairsG n pairs).2, o < n + 2 * pairs.length := by
  induction pairs with
  | nil => intro n o h; simp [andPairsG] at h
  | cons p ps ih =>
    intro n o ho
    simp only [andPairsG, List.mem_cons, List.length_cons] at ho ⊢
    rcases ho with rfl | ho
    · omega
    · have := ih _ o ho
      omega

theorem andPairsG_bits (pairs : List (ℕ × ℕ)) :
    ∀ (n : ℕ) (w : Word), w.length = n → (∀ p ∈ pairs, p.1 < n ∧ p.2 < n) →
      (andPairsG n pairs).2.map (bitAt (w ++ detVals (andPairsG n pairs).1 w)) =
        pairs.map fun p => bitAt w p.1 && bitAt w p.2 := by
  induction pairs with
  | nil => intro n w _ _; rfl
  | cons p ps ih =>
    intro n w hn h
    subst hn
    simp only [andPairsG, List.map_cons]
    rw [detVals_append _ _ _ (andG_det _ _ _), andG_vals _ _ _ w rfl, ← List.append_assoc]
    congr 1
    · rw [bitAt_append_left _ _ _ (by simp), bitAt_append_right]
      rfl
    · rw [ih _ _ (by simp) fun q hq => by
          have := h q (by simp [hq])
          omega]
      exact List.map_congr_left fun q hq => by
        have := h q (by simp [hq])
        rw [bitAt_append_left _ _ _ this.1, bitAt_append_left _ _ _ this.2]

theorem hashRowG_det (n : ℕ) (pairs : List (ℕ × ℕ)) (b : ℕ) :
    Deterministic (hashRowG n pairs b).1 :=
  deterministic_append.mpr ⟨andPairsG_det _ _, xorFold_det _ _ _⟩

theorem hashRowG_length (n : ℕ) (pairs : List (ℕ × ℕ)) (b : ℕ) :
    (hashRowG n pairs b).1.length = 6 * pairs.length := by
  simp only [hashRowG, List.length_append, andPairsG_length, xorFold_length,
    andPairsG_out_length]
  ring

theorem hashRowG_out_lt (n : ℕ) (pairs : List (ℕ × ℕ)) (b : ℕ) (hb : b < n) :
    (hashRowG n pairs b).2 < n + (hashRowG n pairs b).1.length := by
  rw [hashRowG_length]
  have := xorFold_out_lt (andPairsG n pairs).2 (n + (andPairsG n pairs).1.length) b (by omega)
  simp only [andPairsG_length, andPairsG_out_length] at this
  simp only [hashRowG, andPairsG_length]
  omega

theorem hashRowG_bitAt (n : ℕ) (pairs : List (ℕ × ℕ)) (b : ℕ) (w : Word) (hn : w.length = n)
    (hb : b < n) (hp : ∀ p ∈ pairs, p.1 < n ∧ p.2 < n) :
    bitAt (w ++ detVals (hashRowG n pairs b).1 w) (hashRowG n pairs b).2 =
      pairs.foldl (fun acc p => acc ^^ (bitAt w p.1 && bitAt w p.2)) (bitAt w b) := by
  subst hn
  have hd := andPairsG_det pairs w.length
  have hlen : (w ++ detVals (andPairsG w.length pairs).1 w).length =
      w.length + (andPairsG w.length pairs).1.length := by
    simp [detVals_length_eq _ _ hd]
  simp only [hashRowG]
  rw [detVals_append _ _ _ hd, ← List.append_assoc,
    xorFold_bitAt _ _ _ _ hlen (by omega) fun o ho => by
      have := andPairsG_out_lt pairs w.length o ho
      rw [andPairsG_length]
      exact this,
    bitAt_append_left _ _ _ hb]
  have h1 := foldl_xor_map (andPairsG w.length pairs).2
    (bitAt (w ++ detVals (andPairsG w.length pairs).1 w)) (bitAt w b)
  have h2 := foldl_xor_map pairs (fun p => bitAt w p.1 && bitAt w p.2) (bitAt w b)
  rw [andPairsG_bits pairs w.length w rfl hp] at h1
  rw [h1, h2]

theorem hashFold_det (rows : List (List (ℕ × ℕ) × ℕ)) :
    ∀ n : ℕ, Deterministic (hashFold n rows).1 := by
  induction rows with
  | nil => intro n; exact deterministic_nil
  | cons r rs ih =>
    intro n
    simp only [hashFold]
    exact deterministic_append.mpr ⟨hashRowG_det _ _ _, ih _⟩

theorem hashFold_out_length (rows : List (List (ℕ × ℕ) × ℕ)) :
    ∀ n : ℕ, (hashFold n rows).2.length = rows.length := by
  induction rows with
  | nil => intro n; rfl
  | cons r rs ih =>
    intro n
    simp only [hashFold, List.length_cons, ih]

theorem hashFold_length (rows : List (List (ℕ × ℕ) × ℕ)) :
    ∀ n : ℕ, (hashFold n rows).1.length = (rows.map fun r => 6 * r.1.length).sum := by
  induction rows with
  | nil => intro n; rfl
  | cons r rs ih =>
    intro n
    simp only [hashFold, List.length_append, ih, hashRowG_length, List.map_cons, List.sum_cons]

theorem hashFold_out_lt (rows : List (List (ℕ × ℕ) × ℕ)) :
    ∀ n : ℕ, (∀ r ∈ rows, r.2 < n) → ∀ o ∈ (hashFold n rows).2,
      o < n + (hashFold n rows).1.length := by
  induction rows with
  | nil => intro n _ o h; simp [hashFold] at h
  | cons r rs ih =>
    intro n hb o ho
    simp only [hashFold, List.mem_cons, List.length_append] at ho ⊢
    rcases ho with rfl | ho
    · have := hashRowG_out_lt n r.1 r.2 (hb r (by simp))
      omega
    · have := ih _ (fun r' hr' => by have := hb r' (by simp [hr']); omega) o ho
      omega

theorem hashFold_bits (rows : List (List (ℕ × ℕ) × ℕ)) :
    ∀ (n : ℕ) (w : Word), w.length = n →
      (∀ r ∈ rows, r.2 < n ∧ ∀ p ∈ r.1, p.1 < n ∧ p.2 < n) →
      (hashFold n rows).2.map (bitAt (w ++ detVals (hashFold n rows).1 w)) =
        rows.map fun r =>
          r.1.foldl (fun acc p => acc ^^ (bitAt w p.1 && bitAt w p.2)) (bitAt w r.2) := by
  induction rows with
  | nil => intro n w _ _; rfl
  | cons r rs ih =>
    intro n w hn h
    subst hn
    have hr := h r (by simp)
    have hd := hashRowG_det w.length r.1 r.2
    have hlen : (w ++ detVals (hashRowG w.length r.1 r.2).1 w).length =
        w.length + (hashRowG w.length r.1 r.2).1.length := by
      simp [detVals_length_eq _ _ hd]
    simp only [hashFold, List.map_cons]
    rw [detVals_append _ _ _ hd, ← List.append_assoc]
    congr 1
    · rw [bitAt_append_left _ _ _ (by rw [hlen]; exact hashRowG_out_lt _ _ _ hr.1),
        hashRowG_bitAt _ _ _ w rfl hr.1 hr.2]
    · rw [ih _ _ hlen fun r' hr' => by
          have := h r' (by simp [hr'])
          refine ⟨by omega, fun p hp => ?_⟩
          have := this.2 p hp
          omega]
      refine List.map_congr_left fun r' hr' => ?_
      have := h r' (by simp [hr'])
      rw [bitAt_append_left _ _ _ this.1]
      exact foldl_congr_mem _ _ _ _ fun p hp _ => by
        rw [bitAt_append_left _ _ _ (this.2 p hp).1, bitAt_append_left _ _ _ (this.2 p hp).2]

theorem toeplitzG_det (n : ℕ) (key xs : List ℕ) (ℓ : ℕ) : Deterministic (toeplitzG n key xs ℓ).1 :=
  hashFold_det _ n

theorem toeplitzG_out_length (n : ℕ) (key xs : List ℕ) (ℓ : ℕ) :
    (toeplitzG n key xs ℓ).2.length = ℓ := by
  simp [toeplitzG, hashFold_out_length, toeplitzRows]

theorem toeplitzG_length (n : ℕ) (key xs : List ℕ) (ℓ : ℕ) :
    (toeplitzG n key xs ℓ).1.length = 6 * xs.length * ℓ := by
  simp [toeplitzG, hashFold_length, toeplitzRows, Function.comp_def, List.map_const',
    List.sum_replicate]
  ring

theorem toeplitzG_out_lt (n : ℕ) (key xs : List ℕ) (ℓ : ℕ) (hk : ∀ i ∈ key, i < n)
    (h0 : 0 < n) : ∀ o ∈ (toeplitzG n key xs ℓ).2, o < n + (toeplitzG n key xs ℓ).1.length :=
  hashFold_out_lt _ n fun r hr => by
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp hr
    exact getD_lt _ _ _ hk h0

theorem toeplitzG_bits (n : ℕ) (key xs : List ℕ) (ℓ : ℕ) (w : Word) (hn : w.length = n)
    (hk : ∀ i ∈ key, i < n) (hx : ∀ i ∈ xs, i < n) (h0 : 0 < n) :
    (toeplitzG n key xs ℓ).2.map (bitAt (w ++ detVals (toeplitzG n key xs ℓ).1 w)) =
      (List.range ℓ).map fun o => (List.range xs.length).foldl
        (fun acc r => acc ^^ (bitAt w (key.getD (o + r) 0) && bitAt w (xs.getD r 0)))
        (bitAt w (key.getD (ℓ + xs.length + o) 0)) := by
  unfold toeplitzG
  rw [hashFold_bits _ n w hn fun r hr => by
      obtain ⟨o, -, rfl⟩ := List.mem_map.mp hr
      refine ⟨getD_lt _ _ _ hk h0, fun p hp => ?_⟩
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
      exact ⟨getD_lt _ _ _ hk h0, getD_lt _ _ _ hx h0⟩]
  simp only [toeplitzRows, List.map_map]
  apply List.map_congr_left
  intro o _
  simp only [Function.comp_apply]
  rw [List.foldl_map]

end B0016
