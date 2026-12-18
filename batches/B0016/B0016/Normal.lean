module

public import B0016.QueryFormula.Shape

@[expose] public section

namespace B0016

open B0016.Statements

theorem le_foldl_max (l : List ℕ) (b : ℕ) : b ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => exact le_refl b
  | cons x l ih => exact le_trans (le_max_left b x) (ih (max b x))

theorem mem_le_foldl_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) (b : ℕ) : x ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right b x) (le_foldl_max l (max b x))
    · exact ih hx (max b y)

theorem lt_varCount {G : CNF} {c : Clause} (hc : c ∈ G) {l : Lit} (hl : l ∈ c) :
    l.1 < varCount G := by
  have h : l.1 + 1 ∈ G.flatMap fun c => c.map fun l => l.1 + 1 :=
    List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨l, hl, rfl⟩⟩
  have := mem_le_foldl_max h 0
  unfold varCount
  exact Nat.lt_of_succ_le this

theorem getD_lt_clause {c : Clause} {j : ℕ} (hj : j < c.length) : c.getD j (0, true) = c[j] := by
  simp [hj]

theorem getD_mem {c : Clause} {j : ℕ} (hj : j < c.length) : c.getD j (0, true) ∈ c := by
  rw [getD_lt_clause hj]
  exact List.getElem_mem hj

theorem fst_getD_ne {c : Clause} (hnd : (c.map Prod.fst).Nodup) {i j : ℕ} (hi : i < c.length)
    (hj : j < c.length) (hij : i ≠ j) : (c.getD i (0, true)).1 ≠ (c.getD j (0, true)).1 := by
  rw [getD_lt_clause hi, getD_lt_clause hj]
  intro h
  have hi' : i < (c.map Prod.fst).length := by simpa using hi
  have hj' : j < (c.map Prod.fst).length := by simpa using hj
  have h' : (c.map Prod.fst)[i] = (c.map Prod.fst)[j] := by simpa using h
  exact hij ((List.Nodup.getElem_inj hnd).1 h')

theorem any_iff_getD (p : Lit → Bool) (c : Clause) :
    c.any p = true ↔ ∃ j, j < c.length ∧ p (c.getD j (0, true)) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨j, hj, by rwa [getD_lt_clause hj]⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨_, List.getElem_mem hj, by rwa [getD_lt_clause hj] at h⟩

theorem any_agree {b b' : ℕ → Bool} {c : Clause} (h : ∀ l ∈ c, b l.1 = b' l.1) :
    c.any (litVal b) = c.any (litVal b') := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨l, hl, hv⟩
    refine ⟨l, hl, ?_⟩
    unfold litVal at hv ⊢
    rw [← h l hl]
    exact hv
  · rintro ⟨l, hl, hv⟩
    refine ⟨l, hl, ?_⟩
    unfold litVal at hv ⊢
    rw [h l hl]
    exact hv

theorem holds_congr {b b' : ℕ → Bool} {G : CNF} (h : ∀ d ∈ G, ∀ l ∈ d, b l.1 = b' l.1) :
    holds b G = holds b' G := by
  unfold holds
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro hG d hd
    rw [← any_agree (h d hd)]
    exact hG d hd
  · intro hG d hd
    rw [any_agree (h d hd)]
    exact hG d hd

theorem exact3_of_fst {N : ℕ} {G : CNF}
    (h : ∀ d ∈ G, ∃ x y z, d.map Prod.fst = [x, y, z] ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x < N ∧ y < N ∧ z < N) : Exact3 N G := by
  intro d hd
  obtain ⟨x, y, z, hm, hxy, hxz, hyz, hx, hy, hzr⟩ := h d hd
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg List.length hm
    simpa using this
  · rw [hm]
    simp [hxy, hxz, hyz]
  · intro l hl
    have hl' : l.1 ∈ d.map Prod.fst := List.mem_map.2 ⟨l, hl, rfl⟩
    rw [hm] at hl'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with e | e | e <;> rw [e] <;> assumption

def cleanCls (G : CNF) : List Clause := (G.map List.dedup).filter fun c => !tauto c

theorem mem_cleanCls {G : CNF} {c : Clause} (hc : c ∈ cleanCls G) :
    ∃ c₀ ∈ G, c = c₀.dedup ∧ tauto c = false := by
  unfold cleanCls at hc
  rw [List.mem_filter, List.mem_map] at hc
  obtain ⟨⟨c₀, h₀, rfl⟩, ht⟩ := hc
  exact ⟨c₀, h₀, rfl, by simpa using ht⟩

theorem nodup_fst {c : Clause} (hd : c.Nodup) (ht : tauto c = false) :
    (c.map Prod.fst).Nodup := by
  refine List.Nodup.map_on ?_ hd
  intro x hx y hy hxy
  have ht' : c.any (fun l => c.contains (l.1, !l.2)) = false := ht
  have hn := List.any_eq_false.1 ht' x hx
  obtain ⟨v, s⟩ := x
  obtain ⟨w, t⟩ := y
  have hvw : v = w := hxy
  subst hvw
  cases s <;> cases t
  · rfl
  · exact absurd (List.contains_iff_mem.2 hy) hn
  · exact absurd (List.contains_iff_mem.2 hy) hn
  · rfl

theorem cleanCls_nodup {G : CNF} {c : Clause} (hc : c ∈ cleanCls G) :
    (c.map Prod.fst).Nodup := by
  obtain ⟨c₀, -, rfl, ht⟩ := mem_cleanCls hc
  exact nodup_fst (List.nodup_dedup c₀) ht

theorem cleanCls_lt {G : CNF} {c : Clause} (hc : c ∈ cleanCls G) {l : Lit} (hl : l ∈ c) :
    l.1 < varCount G := by
  obtain ⟨c₀, h₀, rfl, -⟩ := mem_cleanCls hc
  exact lt_varCount h₀ (List.mem_dedup.1 hl)

theorem any_dedup (p : Lit → Bool) (c : Clause) : c.dedup.any p = c.any p := by
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, List.mem_dedup]

theorem any_of_tauto (a : ℕ → Bool) {c : Clause} (h : tauto c = true) :
    c.any (litVal a) = true := by
  have h' : c.any (fun l => c.contains (l.1, !l.2)) = true := h
  obtain ⟨⟨v, s⟩, hl, hm⟩ := List.any_eq_true.1 h'
  have hm' : (v, !s) ∈ c := List.contains_iff_mem.1 hm
  apply List.any_eq_true.2
  by_cases hv : litVal a (v, s) = true
  · exact ⟨_, hl, hv⟩
  · refine ⟨_, hm', ?_⟩
    simp only [litVal] at hv ⊢
    cases h₀ : a v <;> cases s <;> simp_all

theorem holds_iff_cleanCls (a : ℕ → Bool) (G : CNF) :
    holds a G = true ↔ ∀ c ∈ cleanCls G, c.any (litVal a) = true := by
  unfold holds
  rw [List.all_eq_true]
  constructor
  · intro h c hc
    obtain ⟨c₀, h₀, rfl, -⟩ := mem_cleanCls hc
    rw [any_dedup]
    exact h c₀ h₀
  · intro h c₀ h₀
    rw [← any_dedup (litVal a) c₀]
    cases ht : tauto c₀.dedup
    · have hm : c₀.dedup ∈ cleanCls G := by
        unfold cleanCls
        exact List.mem_filter.2 ⟨List.mem_map.2 ⟨c₀, h₀, rfl⟩, by simp [ht]⟩
      exact h _ hm
    · exact any_of_tauto a ht

def splitAll : ℕ → List Clause → CNF
  | _, [] => []
  | o, c :: cs => splitWide o c ++ splitAll (o + auxCount c) cs

theorem foldl_split (cs : List Clause) (o : ℕ) (acc : CNF) :
    cs.foldl (fun r c => (r.1 + auxCount c, r.2 ++ splitWide r.1 c)) (o, acc) =
      (o + (cs.map auxCount).sum, acc ++ splitAll o cs) := by
  induction cs generalizing o acc with
  | nil => simp [splitAll]
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp [splitAll, Nat.add_assoc]

theorem norm3_eq (G : CNF) :
    norm3 G = (max (varCount G) 3 + ((cleanCls G).map auxCount).sum,
      splitAll (max (varCount G) 3) (cleanCls G)) := by
  simp only [norm3]
  rw [foldl_split, List.nil_append]
  rfl

theorem norm3_fst (G : CNF) :
    (norm3 G).1 = max (varCount G) 3 + ((cleanCls G).map auxCount).sum := by
  rw [norm3_eq]

theorem norm3_snd (G : CNF) : (norm3 G).2 = splitAll (max (varCount G) 3) (cleanCls G) := by
  rw [norm3_eq]

theorem three_le_norm3 (G : CNF) : 3 ≤ (norm3 G).1 := by
  rw [norm3_fst]
  have := le_max_right (varCount G) 3
  omega

theorem varCount_le_norm3 (G : CNF) : varCount G ≤ (norm3 G).1 := by
  rw [norm3_fst]
  have := le_max_left (varCount G) 3
  omega

theorem spares_one (l : Lit) :
    (spares [l]).getD 0 0 < 3 ∧ (spares [l]).getD 1 0 < 3 ∧
      (spares [l]).getD 0 0 ≠ (spares [l]).getD 1 0 ∧ (spares [l]).getD 0 0 ≠ l.1 ∧
      (spares [l]).getD 1 0 ≠ l.1 := by
  obtain ⟨v, b⟩ := l
  rcases v with _ | _ | _ | _ | v <;> simp [spares]

theorem spares_two (l₁ l₂ : Lit) :
    (spares [l₁, l₂]).getD 0 0 < 3 ∧ (spares [l₁, l₂]).getD 0 0 ≠ l₁.1 ∧
      (spares [l₁, l₂]).getD 0 0 ≠ l₂.1 := by
  obtain ⟨v, b⟩ := l₁
  obtain ⟨w, d⟩ := l₂
  rcases v with _ | _ | _ | _ | v <;> rcases w with _ | _ | _ | _ | w <;> simp [spares]

theorem exact3_fill {N : ℕ} {c : Clause} (hN : 3 ≤ N) (hnd : (c.map Prod.fst).Nodup)
    (hlt : ∀ l ∈ c, l.1 < N) (hc : c.length ≤ 3) : Exact3 N (fill c) := by
  rcases c with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, _ | ⟨l₄, r⟩⟩⟩⟩
  · apply exact3_of_fst
    intro d hd
    simp only [fill, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨0, 1, 2, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · have h₁ := hlt l₁ (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨ha, hb, hab, ha₁, hb₁⟩ := spares_one l₁
    apply exact3_of_fst
    intro d hd
    simp only [fill, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      exact ⟨l₁.1, (spares [l₁]).getD 0 0, (spares [l₁]).getD 1 0, rfl, Ne.symm ha₁,
        Ne.symm hb₁, hab, h₁, by omega, by omega⟩
  · have h₁ := hlt l₁ (List.mem_cons.2 (Or.inl rfl))
    have h₂ := hlt l₂ (List.mem_cons_of_mem _ (List.mem_cons.2 (Or.inl rfl)))
    have h₁₂ : l₁.1 ≠ l₂.1 := by simpa using hnd
    obtain ⟨ha, ha₁, ha₂⟩ := spares_two l₁ l₂
    apply exact3_of_fst
    intro d hd
    simp only [fill, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;>
      exact ⟨l₁.1, l₂.1, (spares [l₁, l₂]).getD 0 0, rfl, h₁₂, Ne.symm ha₁, Ne.symm ha₂,
        h₁, h₂, by omega⟩
  · intro d hd
    have hd' : d ∈ [[l₁, l₂, l₃]] := hd
    rw [List.mem_singleton] at hd'
    subst hd'
    exact ⟨rfl, hnd, hlt⟩
  · simp only [List.length_cons] at hc
    omega

theorem exact3_wide {o : ℕ} {c : Clause} (hL : 4 ≤ c.length) (hnd : (c.map Prod.fst).Nodup)
    (hlt : ∀ l ∈ c, l.1 < o) : Exact3 (o + auxCount c) (splitWide o c) := by
  have hg : ∀ j, j < c.length → (c.getD j (0, true)).1 < o := fun j hj => hlt _ (getD_mem hj)
  have hL' : ¬ c.length ≤ 3 := by omega
  have ha : auxCount c = c.length - 3 := rfl
  rw [splitWide, ite_eq_right hL', ha]
  apply exact3_of_fst
  intro d hd
  rcases List.mem_append.1 hd with hd | hd
  · rcases List.mem_cons.1 hd with rfl | hd
    · have h₀ := hg 0 (by omega)
      have h₁ := hg 1 (by omega)
      exact ⟨(c.getD 0 (0, true)).1, (c.getD 1 (0, true)).1, o, rfl,
        fst_getD_ne hnd (by omega) (by omega) (by omega), by omega, by omega, by omega,
        by omega, by omega⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hd
      have hr' := List.mem_range.1 hr
      have h₂ := hg (r + 2) (by omega)
      exact ⟨o + r, (c.getD (r + 2) (0, true)).1, o + r + 1, rfl, by omega, by omega,
        by omega, by omega, by omega, by omega⟩
  · rw [List.mem_singleton] at hd
    subst hd
    have h₂ := hg (c.length - 2) (by omega)
    have h₁ := hg (c.length - 1) (by omega)
    exact ⟨o + c.length - 4, (c.getD (c.length - 2) (0, true)).1,
      (c.getD (c.length - 1) (0, true)).1, rfl, by omega, by omega,
      fst_getD_ne hnd (by omega) (by omega) (by omega), by omega, by omega, by omega⟩

theorem exact3_splitWide {o : ℕ} {c : Clause} (h3 : 3 ≤ o) (hnd : (c.map Prod.fst).Nodup)
    (hlt : ∀ l ∈ c, l.1 < o) : Exact3 (o + auxCount c) (splitWide o c) := by
  by_cases hs : c.length ≤ 3
  · rw [splitWide, ite_eq_left hs]
    exact exact3_fill (by omega) hnd (fun l hl => by have := hlt l hl; omega) hs
  · exact exact3_wide (by omega) hnd hlt

theorem exact3_splitAll {n : ℕ} (h3 : 3 ≤ n) :
    ∀ (cs : List Clause) (o : ℕ), n ≤ o → (∀ c ∈ cs, (c.map Prod.fst).Nodup) →
      (∀ c ∈ cs, ∀ l ∈ c, l.1 < n) → Exact3 (o + (cs.map auxCount).sum) (splitAll o cs)
  | [], _, _, _, _ => exact3_nil _
  | c :: cs, o, ho, hnd, hlt => by
    have hc : c ∈ c :: cs := List.mem_cons.2 (Or.inl rfl)
    have h₁ := exact3_splitWide (o := o) (c := c) (by omega) (hnd c hc)
      (fun l hl => lt_of_lt_of_le (hlt c hc l hl) ho)
    have h₂ := exact3_splitAll h3 cs (o + auxCount c) (by omega)
      (fun c' h' => hnd c' (List.mem_cons_of_mem _ h'))
      (fun c' h' => hlt c' (List.mem_cons_of_mem _ h'))
    rw [List.map_cons, List.sum_cons, ← Nat.add_assoc]
    exact exact3_append (exact3_mono (by omega) h₁) h₂

theorem norm3_exact3 (G : CNF) : Exact3 (norm3 G).1 (norm3 G).2 := by
  rw [norm3_fst, norm3_snd]
  exact exact3_splitAll (le_max_right _ _) (cleanCls G) _ le_rfl
    (fun c hc => cleanCls_nodup hc)
    (fun c hc l hl => lt_of_lt_of_le (cleanCls_lt hc hl) (le_max_left _ _))

def sufAny (b : ℕ → Bool) (c : Clause) (k : ℕ) : Bool :=
  (List.range c.length).any fun j => decide (k ≤ j) && litVal b (c.getD j (0, true))

theorem sufAny_iff (b : ℕ → Bool) (c : Clause) (k : ℕ) :
    sufAny b c k = true ↔
      ∃ j, j < c.length ∧ k ≤ j ∧ litVal b (c.getD j (0, true)) = true := by
  unfold sufAny
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j, hj, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨j, List.mem_range.1 hj, h.1, h.2⟩
  · rintro ⟨j, hj, hk, h⟩
    refine ⟨j, List.mem_range.2 hj, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hk, h⟩

def auxFill (b : ℕ → Bool) (o : ℕ) (c : Clause) (i : ℕ) : Bool :=
  if o ≤ i ∧ i < o + auxCount c then sufAny b c (i - o + 2) else b i

theorem auxFill_lt {b : ℕ → Bool} {o : ℕ} {c : Clause} {i : ℕ} (hi : i < o) :
    auxFill b o c i = b i := by
  have hn : ¬ (o ≤ i ∧ i < o + auxCount c) := fun h => absurd h.1 (Nat.not_le.2 hi)
  unfold auxFill
  rw [ite_eq_right hn]

theorem litVal_auxFill {b : ℕ → Bool} {o : ℕ} {c : Clause} {l : Lit} (hl : l.1 < o) :
    litVal (auxFill b o c) l = litVal b l := by
  unfold litVal
  rw [auxFill_lt hl]

theorem wide_sat {o : ℕ} {c : Clause} {b : ℕ → Bool} (hL : 4 ≤ c.length)
    (hlt : ∀ l ∈ c, l.1 < o) (h : c.any (litVal b) = true) :
    holds (auxFill b o c) (splitWide o c) = true := by
  have hv : ∀ j, j < c.length →
      litVal (auxFill b o c) (c.getD j (0, true)) = litVal b (c.getD j (0, true)) :=
    fun j hj => litVal_auxFill (hlt _ (getD_mem hj))
  have hx : ∀ r, r < c.length - 3 → (auxFill b o c (o + r) = true ↔
      ∃ j, j < c.length ∧ r + 2 ≤ j ∧ litVal b (c.getD j (0, true)) = true) := by
    intro r hr
    rw [← sufAny_iff]
    unfold auxFill auxCount
    have hin : o ≤ o + r ∧ o + r < o + (c.length - 3) := ⟨by omega, by omega⟩
    rw [ite_eq_left hin, Nat.add_sub_cancel_left]
  obtain ⟨j₀, hj₀, hp₀⟩ := (any_iff_getD _ c).1 h
  have hL' : ¬ c.length ≤ 3 := by omega
  rw [splitWide, ite_eq_right hL', holds, List.all_eq_true]
  intro d hd
  rcases List.mem_append.1 hd with hd | hd
  · rcases List.mem_cons.1 hd with rfl | hd
    · simp only [List.any_cons, List.any_nil, Bool.or_false, litVal_true]
      rcases (by omega : j₀ = 0 ∨ j₀ = 1 ∨ 2 ≤ j₀) with rfl | rfl | hj
      · rw [hv 0 (by omega), hp₀]
        simp
      · rw [hv 1 (by omega), hp₀]
        simp
      · have hy := (hx 0 (by omega)).2 ⟨j₀, hj₀, hj, hp₀⟩
        rw [Nat.add_zero] at hy
        simp [hy]
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hd
      have hr' := List.mem_range.1 hr
      simp only [List.any_cons, List.any_nil, Bool.or_false, litVal_true, litVal_false]
      cases hy : auxFill b o c (o + r)
      · simp
      · obtain ⟨j, hj, hrj, hpj⟩ := (hx r (by omega)).1 hy
        rcases (by omega : j = r + 2 ∨ r + 3 ≤ j) with rfl | hj3
        · rw [hv (r + 2) (by omega), hpj]
          simp
        · have hzr := (hx (r + 1) (by omega)).2 ⟨j, hj, by omega, hpj⟩
          rw [← Nat.add_assoc] at hzr
          simp [hzr]
  · rw [List.mem_singleton] at hd
    subst hd
    simp only [List.any_cons, List.any_nil, Bool.or_false, litVal_false]
    have e : o + c.length - 4 = o + (c.length - 4) := by omega
    rw [e]
    cases hy : auxFill b o c (o + (c.length - 4))
    · simp
    · obtain ⟨j, hj, hrj, hpj⟩ := (hx (c.length - 4) (by omega)).1 hy
      rcases (by omega : j = c.length - 2 ∨ j = c.length - 1) with rfl | rfl
      · rw [hv _ hj, hpj]
        simp
      · rw [hv _ hj, hpj]
        simp

theorem wide_any {o : ℕ} {c : Clause} {b : ℕ → Bool} (hL : 4 ≤ c.length)
    (h : holds b (splitWide o c) = true) : c.any (litVal b) = true := by
  have hL' : ¬ c.length ≤ 3 := by omega
  rw [splitWide, ite_eq_right hL', holds, List.all_eq_true] at h
  rw [any_iff_getD]
  by_contra hn
  have hall : ∀ j, j < c.length → litVal b (c.getD j (0, true)) = false := by
    intro j hj
    cases hv : litVal b (c.getD j (0, true))
    · rfl
    · exact (hn ⟨j, hj, hv⟩).elim
  have key : ∀ r, r ≤ c.length - 4 → b (o + r) = true := by
    intro r
    induction r with
    | zero =>
      intro _
      have h₀ := h _ (List.mem_append.2 (Or.inl (List.mem_cons.2 (Or.inl rfl))))
      simp only [List.any_cons, List.any_nil, Bool.or_false, litVal_true, hall 0 (by omega),
        hall 1 (by omega), Bool.false_or] at h₀
      simpa using h₀
    | succ r ih =>
      intro hr
      have hm := h _ (List.mem_append.2 (Or.inl (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨r, List.mem_range.2 (by omega), rfl⟩))))
      simp only [List.any_cons, List.any_nil, Bool.or_false, litVal_true, litVal_false,
        ih (by omega), hall (r + 2) (by omega), Bool.not_true, Bool.false_or] at hm
      simpa [Nat.add_assoc] using hm
  have hl := h _ (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)))
  have e : o + c.length - 4 = o + (c.length - 4) := by omega
  rw [e] at hl
  simp only [List.any_cons, List.any_nil, Bool.or_false, litVal_false, key _ le_rfl,
    hall (c.length - 2) (by omega), hall (c.length - 1) (by omega), Bool.not_true] at hl
  exact absurd hl (by decide)

theorem splitAll_sat {n : ℕ} (h3 : 3 ≤ n) :
    ∀ (cs : List Clause) (o : ℕ) (b : ℕ → Bool), n ≤ o → (∀ c ∈ cs, (c.map Prod.fst).Nodup) →
      (∀ c ∈ cs, ∀ l ∈ c, l.1 < n) → (∀ c ∈ cs, c.any (litVal b) = true) →
      ∃ b' : ℕ → Bool, (∀ i, i < o → b' i = b i) ∧ holds b' (splitAll o cs) = true
  | [], _, b, _, _, _, _ => ⟨b, fun _ _ => rfl, rfl⟩
  | c :: cs, o, b, ho, hnd, hlt, hs => by
    have hc : c ∈ c :: cs := List.mem_cons.2 (Or.inl rfl)
    have hlo : ∀ l ∈ c, l.1 < o := fun l hl => lt_of_lt_of_le (hlt c hc l hl) ho
    have h₁ : holds (auxFill b o c) (splitWide o c) = true := by
      by_cases hL : c.length ≤ 3
      · rw [splitWide, ite_eq_left hL, holds_fill, any_agree (fun l hl => auxFill_lt (hlo l hl))]
        exact hs c hc
      · exact wide_sat (by omega) hlo (hs c hc)
    obtain ⟨b', hb', h₂⟩ := splitAll_sat h3 cs (o + auxCount c) (auxFill b o c) (by omega)
      (fun c' h' => hnd c' (List.mem_cons_of_mem _ h'))
      (fun c' h' => hlt c' (List.mem_cons_of_mem _ h'))
      (fun c' h' => by
        rw [any_agree (fun l hl =>
          auxFill_lt (lt_of_lt_of_le (hlt c' (List.mem_cons_of_mem _ h') l hl) ho))]
        exact hs c' (List.mem_cons_of_mem _ h'))
    have hE := exact3_splitWide (o := o) (c := c) (by omega) (hnd c hc) hlo
    refine ⟨b', fun i hi => (hb' i (by omega)).trans (auxFill_lt hi), ?_⟩
    simp only [splitAll, holds_append, Bool.and_eq_true]
    refine ⟨?_, h₂⟩
    rw [holds_congr (b' := auxFill b o c) (fun d hd l hl => hb' l.1 ((hE d hd).2.2 l hl))]
    exact h₁

theorem splitAll_any {b : ℕ → Bool} :
    ∀ (cs : List Clause) (o : ℕ), holds b (splitAll o cs) = true →
      ∀ c ∈ cs, c.any (litVal b) = true
  | [], _, _ => fun c hc => by simp at hc
  | c :: cs, o, h => by
    simp only [splitAll, holds_append, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := h
    intro c' hc'
    rcases List.mem_cons.1 hc' with e | e
    · rw [e]
      by_cases hL : c.length ≤ 3
      · rw [splitWide, ite_eq_left hL, holds_fill] at h₁
        exact h₁
      · exact wide_any (by omega) h₁
    · exact splitAll_any cs (o + auxCount c) h₂ c' e

theorem norm3_extend {G : CNF} {a : ℕ → Bool} (h : holds a G = true) :
    ∃ x : Fin (norm3 G).1 → Bool, Solution (norm3 G).1 (norm3 G).2 x ∧
      ∀ i : Fin (norm3 G).1, i.1 < varCount G → x i = a i := by
  have hE := norm3_exact3 G
  obtain ⟨b', hb', hs⟩ := splitAll_sat (n := max (varCount G) 3) (le_max_right _ _)
    (cleanCls G) (max (varCount G) 3) a le_rfl (fun c hc => cleanCls_nodup hc)
    (fun c hc l hl => lt_of_lt_of_le (cleanCls_lt hc hl) (le_max_left _ _))
    ((holds_iff_cleanCls a G).1 h)
  rw [← norm3_snd] at hs
  refine ⟨fun i => b' i.1, ?_, fun i hi => hb' i.1 (lt_of_lt_of_le hi (le_max_left _ _))⟩
  have hx : ∀ d ∈ (norm3 G).2, ∀ l ∈ d,
      ext (fun i : Fin (norm3 G).1 => b' i.1) l.1 = b' l.1 := by
    intro d hd l hl
    have := (hE d hd).2.2 l hl
    simp [ext, this]
  exact (holds_congr hx).trans hs

theorem norm3_restrict_ext {G : CNF} {y : Fin (norm3 G).1 → Bool}
    (h : Solution (norm3 G).1 (norm3 G).2 y) : holds (ext y) G = true := by
  unfold Solution at h
  rw [norm3_snd] at h
  exact (holds_iff_cleanCls _ G).2 (splitAll_any _ _ h)

theorem bitAt_ofFn {N : ℕ} (y : Fin N → Bool) (i : ℕ) : bitAt (List.ofFn y) i = ext y i := by
  unfold bitAt ext
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : i < N <;> simp [h]

theorem norm3_restrict_bitAt {G : CNF} {y : Fin (norm3 G).1 → Bool}
    (h : Solution (norm3 G).1 (norm3 G).2 y) : holds (bitAt (List.ofFn y)) G = true := by
  have hx : ∀ d ∈ G, ∀ l ∈ d, bitAt (List.ofFn y) l.1 = ext y l.1 :=
    fun d _ l _ => bitAt_ofFn y l.1
  exact (holds_congr hx).trans (norm3_restrict_ext h)

theorem norm3_sat_iff (G : CNF) :
    Sat G ↔ ∃ x, Solution (norm3 G).1 (norm3 G).2 x := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨x, hx, -⟩ := norm3_extend ha
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨ext x, norm3_restrict_ext hx⟩

end B0016
