module

public import B0102.BranchAndBound.Feasibility

@[expose] public section

namespace B0102.BranchAndBound

open Finset

variable {n : ℕ} {A B : ℕ → ℕ → Bool}

def ExtensionsCostAtLeast (n bound : ℕ) (A B : ℕ → ℕ → Bool) (L : List (ℕ × ℕ)) : Prop :=
  ∀ π : Equiv.Perm (Fin n), Extends π L → bound < mismatchCount A B π

theorem branch_sound (I : Instance) (rec : List (ℕ × ℕ) → State → List ℕ → Result)
    (L : List (ℕ × ℕ)) (s : State) (row : Bool) (line : ℕ) (keep : ℕ → ℕ → Bool)
    (P : List (ℕ × ℕ) → Prop)
    (hrec : ∀ t, ((if row then s.colSet.testBit t else s.rowSet.testBit t) &&
        keep (if row then line else t) (if row then t else line)) = true →
      ∀ data rest D, rec ((if row then line else t, if row then t else line) :: L)
          (s.extend I (if row then line else t) (if row then t else line)) data =
          some (rest, D) → (∀ L' ∈ D, P L') →
        P ((if row then line else t, if row then t else line) :: L)) :
    ∀ k t data D0 rest D, branch I rec L s row line keep t k data D0 = some (rest, D) →
      (∀ L' ∈ D, P L') → (∀ L' ∈ D0, P L') ∧
        ∀ t', t ≤ t' → t' < t + k →
          ((if row then s.colSet.testBit t' else s.rowSet.testBit t') &&
            keep (if row then line else t') (if row then t' else line)) = true →
          P ((if row then line else t', if row then t' else line) :: L) := by
  intro k
  induction k with
  | zero =>
    intro t data D0 rest D h hD
    simp only [branch, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨hD, fun t' h1 h2 => by omega⟩
  | succ k ih =>
    intro t data D0 rest D h hD
    simp only [branch] at h
    by_cases hc : ((if row then s.colSet.testBit t else s.rowSet.testBit t) &&
        keep (if row then line else t) (if row then t else line)) = true
    · rw [ite_eq_left hc] at h
      cases hr : rec ((if row then line else t, if row then t else line) :: L)
          (s.extend I (if row then line else t) (if row then t else line)) data with
      | none => rw [hr] at h; simp at h
      | some res =>
        obtain ⟨data', D'⟩ := res
        rw [hr] at h
        simp only at h
        obtain ⟨h1, h2⟩ := ih (t + 1) data' (D0 ++ D') rest D h hD
        refine ⟨fun L' hL' => h1 L' (List.mem_append_left _ hL'), fun t' ht1 ht2 hc' => ?_⟩
        rcases Nat.eq_or_lt_of_le ht1 with rfl | hlt
        · exact hrec t hc data data' D' hr fun L' hL' => h1 L' (List.mem_append_right _ hL')
        · exact h2 t' (by omega) (by omega) hc'
    · rw [ite_eq_right hc] at h
      obtain ⟨h1, h2⟩ := ih (t + 1) data D0 rest D h hD
      refine ⟨h1, fun t' ht1 ht2 hc' => ?_⟩
      rcases Nat.eq_or_lt_of_le ht1 with rfl | hlt
      · exact absurd hc' hc
      · exact h2 t' (by omega) (by omega) hc'

theorem sum_range_eq_freeRows {L : List (ℕ × ℕ)} {α : ℕ → ℕ}
    (h0 : ∀ j < n, j ∈ L.map Prod.fst → α j = 0) :
    ∑ j ∈ range n, α j = ∑ x ∈ freeRows n L, α x := by
  rw [← Fin.sum_univ_eq_sum_range, freeRows, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · exact h0 x x.2 h
  · rfl

theorem sum_range_eq_freeCols {L : List (ℕ × ℕ)} {β : ℕ → ℕ}
    (h0 : ∀ j < n, j ∈ L.map Prod.snd → β j = 0) :
    ∑ j ∈ range n, β j = ∑ y ∈ freeCols n L, β y := by
  rw [← Fin.sum_univ_eq_sum_range, freeCols, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · exact h0 x x.2 h
  · rfl

theorem free_of_testBit {s : State} {L : List (ℕ × ℕ)} (hs : Invariant n A B s L) {i : ℕ} :
    (s.rowSet.testBit i = true → i < n ∧ i ∉ L.map Prod.fst) ∧
      (s.colSet.testBit i = true → i < n ∧ i ∉ L.map Prod.snd) := by
  constructor
  · intro h
    rw [hs.rowSet] at h
    simpa using h
  · intro h
    rw [hs.colSet] at h
    simpa using h

theorem entry_eq (hn : n ≤ 32) (bound : ℕ) {s : State} {L : List (ℕ × ℕ)} (hL : Valid n L)
    (hs : Invariant n A B s L) {x y : ℕ} (hx : x < n) (hy : y < n) :
    s.entry (Instance.ofGraphs n bound A B) x y = entryCost A B n L x y := by
  have hlen := hL.length_le
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  unfold State.entry entryCost
  simp only [Instance.ofGraphs]
  rw [hs.mismatch, hs.degRow, hs.degCol, field_packMatrix _ hx hy, field_packMatrix _ hx hy,
    field_packMatrix _ hx hy]
  · intro x' _ y' _
    have := freeDegreeCol_le (B := B) (n := n) L y'
    omega
  · intro x' _ y' _
    have := freeDegree_le (A := A) (n := n) L x'
    omega
  · intro x' _ y' _
    have := mismatch_le (A := A) (B := B) L x' y'
    omega

theorem extends_cons {π : Equiv.Perm (Fin n)} {L : List (ℕ × ℕ)} (hπ : Extends π L) (x : Fin n) :
    Extends π (((x : ℕ), ((π x : Fin n) : ℕ)) :: L) := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨x.2, rfl⟩
  · exact hπ p hp

theorem check_sound (hn : n ≤ 32) (hA : ∀ x y, A x y = A y x) (hB : ∀ x y, B x y = B y x)
    (hA0 : ∀ x, A x x = false) (hB0 : ∀ y, B y y = false) (bound : ℕ) :
    ∀ f L s data rest D, Valid n L → Invariant n A B s L →
      check (Instance.ofGraphs n bound A B) f L s data = some (rest, D) →
      (∀ L' ∈ D, ExtensionsCostAtLeast n bound A B L') → ExtensionsCostAtLeast n bound A B L := by
  intro f
  induction f with
  | zero => intro L s data rest D _ _ h; simp [check] at h
  | succ f ih =>
    intro L s data rest D hL hs h hD
    have hlen := hL.length_le
    simp only [check] at h
    by_cases h0 : (Instance.ofGraphs n bound A B).bound < s.cost
    · intro π hπ
      have := pathCost_le hA hB hL hπ
      rw [hs.cost] at h0
      exact lt_of_lt_of_le h0 this
    rw [ite_eq_right h0] at h
    rcases data with _ | ⟨r, _ | ⟨r', rest0⟩⟩
    · simp at h
    · simp at h
    simp only at h
    by_cases h3 : r % 4 = 3
    · rw [ite_eq_left h3] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hD L List.mem_cons_self
    rw [ite_eq_right h3] at h
    obtain ⟨α, hα1, hα2, hα3, hα4⟩ := spread_zero s.rowSet 16 n (r >>> 16)
    obtain ⟨β, hβ1, hβ2, hβ3, hβ4⟩ := spread_zero s.colSet (16 * n) n r'
    have hsize : (Instance.ofGraphs n bound A B).size = n := rfl
    simp only [hsize] at h
    generalize spread s.rowSet 16 0 n (r >>> 16) 0 0 = ra at h hα3 hα4
    generalize spread s.colSet (16 * n) 0 n r' 0 0 = rb at h hβ3 hβ4
    obtain ⟨va, sa, d⟩ := ra
    obtain ⟨vb, sb, d'⟩ := rb
    simp only at h hα3 hα4 hβ3 hβ4
    subst hα3 hα4 hβ3 hβ4
    have hK : (r >>> 7) % 256 < 256 := Nat.mod_lt _ (by norm_num)
    by_cases hf : s.feasible (Instance.ofGraphs n bound A B) (packStride 16 α n)
        (packStride (16 * n) β n) ((r >>> 7) % 256) = true
    swap
    · rw [ite_eq_right hf] at h
      simp at h
    rw [ite_eq_left hf] at h
    have hfeas : ∀ x ∈ freeRows n L, ∀ y ∈ freeCols n L,
        α x + β y ≤ entryCost A B n L x y + (r >>> 7) % 256 := by
      intro x hx y hy
      simp only [freeRows, freeCols, mem_filter, mem_univ, true_and] at hx hy
      exact feasible_spec hn bound hL hs hα1 hβ1 hK hf x.2 y.2 hx hy
    have hαz : ∀ j < n, j ∈ L.map Prod.fst → α j = 0 := fun j _ hj =>
      hα2 j (by rw [hs.rowSet]; simp [hj])
    have hβz : ∀ j < n, j ∈ L.map Prod.snd → β j = 0 := fun j _ hj =>
      hβ2 j (by rw [hs.colSet]; simp [hj])
    have hsa := sum_range_eq_freeRows hαz
    have hsb := sum_range_eq_freeCols hβz
    have hfree := hs.free
    have hcost := hs.cost
    have hbnd : (Instance.ofGraphs n bound A B).bound = bound := rfl
    simp only [hbnd] at h
    by_cases h4 : r % 4 = 0
    · rw [ite_eq_left h4] at h
      by_cases hlt : bound + s.free * ((r >>> 7) % 256) <
          ∑ j ∈ range n, α j + ∑ j ∈ range n, β j + s.cost
      swap
      · rw [ite_eq_right hlt] at h
        simp at h
      intro π hπ
      have hd := dual_bound hA hB hL hπ α β _ hfeas
      rw [hfree] at hlt
      omega
    rw [ite_eq_right h4] at h
    set line := (r >>> 2) % 32 with hline
    by_cases hl : (if r % 4 = 1 then s.rowSet.testBit line else s.colSet.testBit line) = true
    swap
    · rw [ite_eq_right hl] at h
      simp at h
    rw [ite_eq_left hl] at h
    set K := (r >>> 7) % 256 with hKdef
    have hkeep : ∀ x y, x < n → y < n →
        ((fun x y => decide (s.entry (Instance.ofGraphs n bound A B) x y + K +
          (∑ j ∈ range n, α j + ∑ j ∈ range n, β j + s.cost) ≤
            bound + s.free * K + field (packStride 16 α n) x +
              field (packStride (16 * n) β n) (n * y))) x y = false) →
        entryCost A B n L x y + K + (∑ j ∈ range n, α j + ∑ j ∈ range n, β j + s.cost) >
          bound + s.free * K + α x + β y := by
      intro x y hx hy hk
      simp only [decide_eq_false_iff_not, not_le] at hk
      rw [entry_eq hn bound hL hs hx hy,
        field_packStride _ hx fun j _ => lt_of_lt_of_le (hα1 j) (by norm_num),
        field_packStride_wide _ hy fun j => lt_of_lt_of_le (hβ1 j) (by norm_num)] at hk
      exact hk
    have hrec : ∀ t, ((if decide (r % 4 = 1) = true then s.colSet.testBit t
          else s.rowSet.testBit t) &&
          (fun x y => decide (s.entry (Instance.ofGraphs n bound A B) x y + K +
            (∑ j ∈ range n, α j + ∑ j ∈ range n, β j + s.cost) ≤
              bound + s.free * K + field (packStride 16 α n) x +
                field (packStride (16 * n) β n) (n * y)))
            (if decide (r % 4 = 1) = true then line else t)
            (if decide (r % 4 = 1) = true then t else line)) = true →
        ∀ data rest D, check (Instance.ofGraphs n bound A B) f
            ((if decide (r % 4 = 1) = true then line else t,
              if decide (r % 4 = 1) = true then t else line) :: L)
            (s.extend (Instance.ofGraphs n bound A B)
              (if decide (r % 4 = 1) = true then line else t)
              (if decide (r % 4 = 1) = true then t else line)) data = some (rest, D) →
          (∀ L' ∈ D, ExtensionsCostAtLeast n bound A B L') →
          ExtensionsCostAtLeast n bound A B ((if decide (r % 4 = 1) = true then line else t,
            if decide (r % 4 = 1) = true then t else line) :: L) := by
      intro t hc data1 rest1 D1 hr hD1
      have hxy : ∀ x y, (x < n ∧ x ∉ L.map Prod.fst) → (y < n ∧ y ∉ L.map Prod.snd) →
          check (Instance.ofGraphs n bound A B) f ((x, y) :: L)
            (s.extend (Instance.ofGraphs n bound A B) x y) data1 = some (rest1, D1) →
          ExtensionsCostAtLeast n bound A B ((x, y) :: L) := by
        intro x y hx hy hr'
        obtain ⟨hval, hinv⟩ := invariant_extend hn hA hB hA0 hB0 bound hL hs hx.1 hy.1 hx.2 hy.2
        exact ih _ _ _ _ _ hval hinv hr' hD1
      by_cases h1 : r % 4 = 1
      · simp only [h1, decide_true, ite_true, Bool.and_eq_true] at hc hr hl ⊢
        exact hxy _ _ ((free_of_testBit hs).1 hl) ((free_of_testBit hs).2 hc.1) hr
      · simp only [h1, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hc hr hl ⊢
        exact hxy _ _ ((free_of_testBit hs).1 hc.1) ((free_of_testBit hs).2 hl) hr
    obtain ⟨-, hgood⟩ :=
      branch_sound _ _ L s _ line _ (ExtensionsCostAtLeast n bound A B) hrec n 0 rest0 [] rest
        D h hD
    intro π hπ
    by_cases h1 : r % 4 = 1
    · simp only [h1, decide_true, ite_true] at hgood hl
      obtain ⟨hline_lt, hline_free⟩ := (free_of_testBit hs).1 hl
      set x0 : Fin n := ⟨line, hline_lt⟩
      have hy_free : ((π x0 : Fin n) : ℕ) ∉ L.map Prod.snd := by
        rw [← mem_snd_iff hπ x0]
        exact hline_free
      by_cases hk : (decide (s.entry (Instance.ofGraphs n bound A B) line (π x0) + K +
          (∑ j ∈ range n, α j + ∑ j ∈ range n, β j + s.cost) ≤
            bound + s.free * K + field (packStride 16 α n) line +
              field (packStride (16 * n) β n) (n * (π x0)))) = true
      · have hct : s.colSet.testBit (π x0) = true := by
          rw [hs.colSet]
          simp [hy_free]
        exact hgood (π x0) (Nat.zero_le _) (by simp) (by simp [hct, hk]) π (extends_cons hπ x0)
      · have hk' := hkeep line (π x0) hline_lt (π x0).2 (by simpa using hk)
        rw [hfree] at hk'
        have hd := dual_bound hA hB hL hπ α β K hfeas
        have hx0 : x0 ∈ freeRows n L := by
          simp only [freeRows, mem_filter, mem_univ, true_and]
          exact hline_free
        have hy0 : π x0 ∈ freeCols n L := by
          simp only [freeCols, mem_filter, mem_univ, true_and]
          exact hy_free
        have hr0 := single_le_sum
          (f := fun x : Fin n => entryCost A B n L x (π x) + K - α x - β (π x))
          (fun _ _ => Nat.zero_le _) hx0
        have hf0 := hfeas x0 hx0 (π x0) hy0
        rw [show ((x0 : Fin n) : ℕ) = line from rfl] at hr0 hf0
        omega
    · simp only [h1, decide_false, Bool.false_eq_true, ite_false] at hgood hl
      obtain ⟨hline_lt, hline_free⟩ := (free_of_testBit hs).2 hl
      set y0 : Fin n := ⟨line, hline_lt⟩
      set x0 : Fin n := π.symm y0
      have hpx : π x0 = y0 := π.apply_symm_apply y0
      have hx_free : (x0 : ℕ) ∉ L.map Prod.fst := by
        rw [mem_snd_iff hπ x0, hpx]
        exact hline_free
      by_cases hk : (decide (s.entry (Instance.ofGraphs n bound A B) x0 line + K +
          (∑ j ∈ range n, α j + ∑ j ∈ range n, β j + s.cost) ≤
            bound + s.free * K + field (packStride 16 α n) x0 +
              field (packStride (16 * n) β n) (n * line))) = true
      · have hct : s.rowSet.testBit x0 = true := by
          rw [hs.rowSet]
          simp [hx_free]
        have hext := extends_cons hπ x0
        rw [hpx] at hext
        exact hgood x0 (Nat.zero_le _) (by simp) (by simp [hct, hk]) π hext
      · have hk' := hkeep x0 line x0.2 hline_lt (by simpa using hk)
        rw [hfree] at hk'
        have hd := dual_bound hA hB hL hπ α β K hfeas
        have hx0 : x0 ∈ freeRows n L := by
          simp only [freeRows, mem_filter, mem_univ, true_and]
          exact hx_free
        have hy0 : π x0 ∈ freeCols n L := by
          simp only [freeCols, mem_filter, mem_univ, true_and, hpx]
          exact hline_free
        have hr0 := single_le_sum
          (f := fun x : Fin n => entryCost A B n L x (π x) + K - α x - β (π x))
          (fun _ _ => Nat.zero_le _) hx0
        have hf0 := hfeas x0 hx0 (π x0) hy0
        rw [hpx, show ((y0 : Fin n) : ℕ) = line from rfl] at hr0 hf0
        omega

theorem build_sound (hn : n ≤ 32) (hA : ∀ x y, A x y = A y x) (hB : ∀ x y, B x y = B y x)
    (hA0 : ∀ x, A x x = false) (hB0 : ∀ y, B y y = false) (bound : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (s : State), build (Instance.ofGraphs n bound A B) L = some s →
      Valid n L ∧ Invariant n A B s L := by
  intro L
  induction L with
  | nil =>
    intro s h
    simp only [build, Option.some.injEq] at h
    subst h
    exact ⟨⟨by simp, by simp, by simp, by simp⟩, invariant_start bound⟩
  | cons p L ih =>
    intro s h
    obtain ⟨x, y⟩ := p
    simp only [build] at h
    cases hb : build (Instance.ofGraphs n bound A B) L with
    | none => rw [hb] at h; simp at h
    | some s0 =>
      rw [hb] at h
      simp only at h
      obtain ⟨hL, hs⟩ := ih s0 hb
      by_cases hc : (s0.rowSet.testBit x && s0.colSet.testBit y) = true
      · rw [ite_eq_left hc] at h
        simp only [Option.some.injEq] at h
        subst h
        rw [Bool.and_eq_true] at hc
        obtain ⟨hx1, hx2⟩ := (free_of_testBit hs).1 hc.1
        obtain ⟨hy1, hy2⟩ := (free_of_testBit hs).2 hc.2
        exact invariant_extend hn hA hB hA0 hB0 bound hL hs hx1 hy1 hx2 hy2
      · rw [ite_eq_right hc] at h
        simp at h

theorem checkParts_subset (I : Instance) :
    ∀ (Ls : List (List (ℕ × ℕ))) (data : List ℕ) (acc D : List (List (ℕ × ℕ))),
      checkParts I Ls data acc D = true → ∀ x ∈ acc, x ∈ D := by
  intro Ls
  induction Ls with
  | nil =>
    intro data acc D h x hx
    simp only [checkParts, Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.2]
    exact hx
  | cons L Ls ih =>
    intro data acc D h x hx
    simp only [checkParts] at h
    cases hb : build I L with
    | none => rw [hb] at h; simp at h
    | some s =>
      rw [hb] at h
      simp only at h
      cases hc : check I (I.size + 1) L s data with
      | none => rw [hc] at h; simp at h
      | some res =>
        obtain ⟨rest, D'⟩ := res
        rw [hc] at h
        exact ih rest (acc ++ D') D h x (List.mem_append_left _ hx)

theorem checkParts_sound (hn : n ≤ 32) (hA : ∀ x y, A x y = A y x)
    (hB : ∀ x y, B x y = B y x) (hA0 : ∀ x, A x x = false) (hB0 : ∀ y, B y y = false)
    (bound : ℕ) :
    ∀ (Ls : List (List (ℕ × ℕ))) (data : List ℕ) (acc D : List (List (ℕ × ℕ))),
      checkParts (Instance.ofGraphs n bound A B) Ls data acc D = true →
      (∀ L' ∈ D, ExtensionsCostAtLeast n bound A B L') →
        ∀ L ∈ Ls, ExtensionsCostAtLeast n bound A B L := by
  intro Ls
  induction Ls with
  | nil => intro _ _ _ _ _ L hL; simp at hL
  | cons L Ls ih =>
    intro data acc D h hD L' hL'
    simp only [checkParts] at h
    cases hb : build (Instance.ofGraphs n bound A B) L with
    | none => rw [hb] at h; simp at h
    | some s =>
      rw [hb] at h
      simp only at h
      cases hc : check (Instance.ofGraphs n bound A B) ((Instance.ofGraphs n bound A B).size + 1)
          L s data with
      | none => rw [hc] at h; simp at h
      | some res =>
        obtain ⟨rest, D'⟩ := res
        rw [hc] at h
        rcases List.mem_cons.1 hL' with rfl | hL'
        · obtain ⟨hL, hs⟩ := build_sound hn hA hB hA0 hB0 bound _ s hb
          refine check_sound hn hA hB hA0 hB0 bound _ _ _ _ _ _ hL hs hc fun L'' hL'' => hD L'' ?_
          exact checkParts_subset _ _ _ _ _ h L'' (List.mem_append_right _ hL'')
        · exact ih rest (acc ++ D') D h hD L' hL'

end B0102.BranchAndBound
