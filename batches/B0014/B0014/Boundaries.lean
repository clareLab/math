module

public import B0014.Expansion
public import B0014.Trees
public import B0014.Deletion
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

namespace B0014

open Finset Filter Topology Statements

theorem sum_card_filter_comm {α β : Type} [Fintype α] (A : Finset β) (R : α → β → Prop)
    [∀ a p, Decidable (R a p)] :
    ∑ a, (A.filter (R a)).card = ∑ p ∈ A, (univ.filter fun a => R a p).card := by
  simp only [card_filter]
  exact sum_comm

theorem sum_sq_sub_mean {Ω₀ : Type} [Fintype Ω₀] (X : Ω₀ → ℝ) :
    ∑ ω, (X ω - (∑ ω', X ω') / Fintype.card Ω₀) ^ 2 =
      ∑ ω, X ω ^ 2 - (∑ ω, X ω) ^ 2 / Fintype.card Ω₀ := by
  rcases Nat.eq_zero_or_pos (Fintype.card Ω₀) with h | h
  · have : IsEmpty Ω₀ := Fintype.card_eq_zero_iff.1 h
    simp
  have hN : (Fintype.card Ω₀ : ℝ) ≠ 0 := by positivity
  set s := ∑ ω', X ω'
  have e : ∀ ω, (X ω - s / Fintype.card Ω₀) ^ 2 =
      X ω ^ 2 - 2 * (s / Fintype.card Ω₀) * X ω + (s / Fintype.card Ω₀) ^ 2 := fun ω => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul]
  field_simp
  ring

theorem withHighProb_of_eps {Ω : ℕ → Type} [∀ n, Finite (Ω n)] {E : ∀ n, Ω n → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (Nat.card {ω // ¬ E n ω} : ℝ) ≤ ε * Nat.card (Ω n)) :
    WithHighProb Ω E := by
  have hle : ∀ n, (Nat.card {ω // ¬ E n ω} : ℝ) ≤ Nat.card (Ω n) := by
    intro n
    have := natCard_add_not (E n)
    have h2 : (Nat.card {ω // ¬ E n ω} : ℝ) + Nat.card {ω // E n ω} = Nat.card (Ω n) := by
      rw [add_comm]
      exact_mod_cast this
    have : (0 : ℝ) ≤ Nat.card {ω // E n ω} := Nat.cast_nonneg _
    linarith
  refine withHighProb_of_bad (fun n => (Nat.card {ω // ¬ E n ω} : ℝ) / Nat.card (Ω n)) ?_
    (Eventually.of_forall fun n => ?_)
  · refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ?_, fun a ha => ?_⟩
    · exact lt_of_lt_of_le ha (by positivity)
    · filter_upwards [h (a / 2) (half_pos ha)] with n hn
      rcases eq_or_lt_of_le (Nat.cast_nonneg (Nat.card (Ω n)) : (0 : ℝ) ≤ Nat.card (Ω n))
        with h0 | h0
      · rw [← h0, div_zero]
        exact ha
      · rw [div_lt_iff₀ h0]
        nlinarith
  · rcases eq_or_lt_of_le (Nat.cast_nonneg (Nat.card (Ω n)) : (0 : ℝ) ≤ Nat.card (Ω n))
      with h0 | h0
    · have := hle n
      rw [← h0] at this ⊢
      simpa using this
    · rw [div_mul_cancel₀ _ h0.ne']

theorem geom_term_le {L y : ℝ} (hL : 1 ≤ L) (hy : 0 ≤ y) (hLy : (2 * L) ^ 4 * y ≤ 1)
    (j : ℕ) : L ^ j * y ^ max 1 (j / 4) ≤ y * (2 * L) ^ 7 * (1 / 2) ^ j := by
  have hjt : j ≤ 4 * max 1 (j / 4) + 3 := by
    rcases le_total 1 (j / 4) with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega
  obtain ⟨u, hu⟩ : ∃ u, max 1 (j / 4) = u + 1 := ⟨max 1 (j / 4) - 1, by omega⟩
  rw [hu] at hjt ⊢
  have h2L : 1 ≤ 2 * L := by linarith
  have e : L ^ j = (2 * L) ^ j * (1 / 2) ^ j := by
    rw [← mul_pow]
    ring_nf
  have h1 : (2 * L) ^ j ≤ (2 * L) ^ (4 * (u + 1) + 3) := pow_le_pow_right₀ h2L hjt
  have h2 : ((2 * L) ^ 4 * y) ^ u ≤ 1 := pow_le_one₀ (by positivity) hLy
  have e2 : (2 * L) ^ (4 * (u + 1) + 3) * y ^ (u + 1) =
      y * (2 * L) ^ 7 * ((2 * L) ^ 4 * y) ^ u := by
    rw [show 4 * (u + 1) + 3 = 7 + 4 * u by ring, pow_add, pow_mul]
    ring
  rw [e]
  calc (2 * L) ^ j * (1 / 2) ^ j * y ^ (u + 1)
      = (2 * L) ^ j * y ^ (u + 1) * (1 / 2) ^ j := by ring
    _ ≤ (2 * L) ^ (4 * (u + 1) + 3) * y ^ (u + 1) * (1 / 2) ^ j := by gcongr
    _ = y * (2 * L) ^ 7 * ((2 * L) ^ 4 * y) ^ u * (1 / 2) ^ j := by rw [e2]
    _ ≤ y * (2 * L) ^ 7 * 1 * (1 / 2) ^ j := by gcongr
    _ = y * (2 * L) ^ 7 * (1 / 2) ^ j := by ring

theorem boundary_exponent {b j x : ℕ} (hb : 3 ≤ b) (hj : 3 ≤ j)
    (h : 4 * b * j ≤ 4 * x + 9 * j) : b * max 1 (j / 4) ≤ x := by
  rcases lt_or_ge j 4 with hj4 | hj4
  · have e : j = 3 := by omega
    subst e
    have e1 : max 1 (3 / 4) = 1 := by norm_num
    rw [e1, mul_one]
    omega
  · have ht : 1 ≤ j / 4 := by omega
    rw [max_eq_right ht]
    have hd := Nat.div_add_mod j 4
    have hr := Nat.mod_lt j (show 0 < 4 by norm_num)
    set t := j / 4
    set r := j % 4
    have e : 4 * b * j = 16 * (b * t) + 4 * (b * r) := by rw [← hd]; ring
    have h1 : 3 * t ≤ b * t := Nat.mul_le_mul_right t hb
    have h2 : 3 * r ≤ b * r := Nat.mul_le_mul_right r hb
    rw [e] at h
    generalize b * t = P at *
    generalize b * r = Q at *
    omega

section

open Classical

variable {n b m : ℕ}

theorem mem_boundary_of_unique (S : Scopes n b m) {J : Finset (Fin m)} {i : Fin m} (hi : i ∈ J)
    {v : Fin n} (hv : v ∈ (S i).1) (hu : ∀ k ∈ J, v ∈ (S k).1 → k = i) :
    v ∈ boundary S J := by
  refine mem_filter.2 ⟨mem_biUnion.2 ⟨i, hi, hv⟩, card_eq_one.2 ⟨i, ?_⟩⟩
  ext k
  simp only [mem_filter, mem_singleton]
  exact ⟨fun h => hu k h.1 h.2, fun h => by subst h; exact ⟨hi, hv⟩⟩

theorem card_boundary_singleton (S : Scopes n b m) (i : Fin m) :
    b ≤ (boundary S {i}).card := by
  have h : (S i).1 ⊆ boundary S {i} := fun v hv =>
    mem_boundary_of_unique S (mem_singleton_self i) hv fun k hk _ => mem_singleton.1 hk
  have := card_le_card h
  rwa [(S i).2] at this

theorem card_boundary_pair (S : Scopes n b m) {i k : Fin m} (hik : i ≠ k)
    (h : ((S i).1 ∩ (S k).1).card ≤ 1) : 2 * b - 2 ≤ (boundary S {i, k}).card := by
  have h1 : (S i).1 \ (S k).1 ⊆ boundary S {i, k} := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    refine mem_boundary_of_unique S (mem_insert_self i {k}) hv.1 fun l hl hvl => ?_
    rcases mem_insert.1 hl with e | e
    · exact e
    · rw [mem_singleton] at e
      subst e
      exact absurd hvl hv.2
  have h2 : (S k).1 \ (S i).1 ⊆ boundary S {i, k} := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    refine mem_boundary_of_unique S (mem_insert_of_mem (mem_singleton_self k)) hv.1
      fun l hl hvl => ?_
    rcases mem_insert.1 hl with e | e
    · subst e
      exact absurd hvl hv.2
    · exact mem_singleton.1 e
  have hd : Disjoint ((S i).1 \ (S k).1) ((S k).1 \ (S i).1) :=
    disjoint_left.2 fun v h1 h2 => (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1
  have h3 := card_le_card (union_subset h1 h2)
  rw [card_union_of_disjoint hd] at h3
  have h4 := card_sdiff_add_card_inter (S i).1 (S k).1
  have h5 := card_sdiff_add_card_inter (S k).1 (S i).1
  rw [(S i).2] at h4
  rw [(S k).2, inter_comm] at h5
  omega

theorem expanding_nat {S : Scopes n b m} {s : ℕ} (hexp : Expanding S s ((b : ℝ) - 9 / 4))
    {J : Finset (Fin m)} (h1 : 1 ≤ J.card) (h2 : J.card ≤ s) :
    4 * b * J.card ≤ 4 * (boundary S J).card + 9 * J.card := by
  have h := hexp J h1 h2
  have h' : ((4 * b * J.card : ℕ) : ℝ) ≤ ((4 * (boundary S J).card + 9 * J.card : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast h'

theorem connected_of_eqOn {S S' : Scopes n b m} {J : Finset (Fin m)}
    (h : ∀ i ∈ J, S i = S' i) (hS : Connected S J) : Connected S' J := by
  refine ⟨hS.1, fun I hI hne hIJ => ?_⟩
  obtain ⟨i, hi, k, hk, hik⟩ := hS.2 I hI hne hIJ
  refine ⟨i, hi, k, hk, ?_⟩
  rwa [← h i (hI hi), ← h k (Finset.mem_sdiff.1 hk).1]

theorem connected_congr {S S' : Scopes n b m} {J : Finset (Fin m)}
    (h : ∀ i ∈ J, S i = S' i) : Connected S J ↔ Connected S' J :=
  ⟨connected_of_eqOn h, connected_of_eqOn fun i hi => (h i hi).symm⟩

theorem connected_union {S : Scopes n b m} {J K : Finset (Fin m)} (hJ : Connected S J)
    (hK : Connected S K) (hJK : (J ∩ K).Nonempty) : Connected S (J ∪ K) := by
  refine ⟨hJ.1.mono subset_union_left, fun W hW hne hWJK => ?_⟩
  obtain ⟨x, hx⟩ := hJK
  rw [mem_inter] at hx
  by_cases h1 : (W ∩ J).Nonempty ∧ W ∩ J ≠ J
  · obtain ⟨i, hi, k, hk, hik⟩ := hJ.2 (W ∩ J) inter_subset_right h1.1 h1.2
    refine ⟨i, (mem_inter.1 hi).1, k, ?_, hik⟩
    rw [Finset.mem_sdiff] at hk ⊢
    exact ⟨mem_union_left _ hk.1, fun hkW => hk.2 (mem_inter.2 ⟨hkW, hk.1⟩)⟩
  by_cases h2 : (W ∩ K).Nonempty ∧ W ∩ K ≠ K
  · obtain ⟨i, hi, k, hk, hik⟩ := hK.2 (W ∩ K) inter_subset_right h2.1 h2.2
    refine ⟨i, (mem_inter.1 hi).1, k, ?_, hik⟩
    rw [Finset.mem_sdiff] at hk ⊢
    exact ⟨mem_union_right _ hk.1, fun hkW => hk.2 (mem_inter.2 ⟨hkW, hk.1⟩)⟩
  exfalso
  have hJ' : W ∩ J = ∅ ∨ J ⊆ W := by
    by_cases e : (W ∩ J).Nonempty
    · right
      have e2 : W ∩ J = J := by
        by_contra e3
        exact h1 ⟨e, e3⟩
      rw [← e2]
      exact inter_subset_left
    · left
      exact not_nonempty_iff_eq_empty.1 e
  have hK' : W ∩ K = ∅ ∨ K ⊆ W := by
    by_cases e : (W ∩ K).Nonempty
    · right
      have e2 : W ∩ K = K := by
        by_contra e3
        exact h2 ⟨e, e3⟩
      rw [← e2]
      exact inter_subset_left
    · left
      exact not_nonempty_iff_eq_empty.1 e
  rcases hJ' with a | a <;> rcases hK' with c | c
  · obtain ⟨w, hw⟩ := hne
    rcases mem_union.1 (hW hw) with h | h
    · exact eq_empty_iff_forall_notMem.1 a w (mem_inter.2 ⟨hw, h⟩)
    · exact eq_empty_iff_forall_notMem.1 c w (mem_inter.2 ⟨hw, h⟩)
  · exact eq_empty_iff_forall_notMem.1 a x (mem_inter.2 ⟨c hx.2, hx.1⟩)
  · exact eq_empty_iff_forall_notMem.1 c x (mem_inter.2 ⟨a hx.1, hx.2⟩)
  · exact hWJK (Subset.antisymm hW (union_subset a c))

theorem connectedCount_pos {S : Scopes n b m} {j : ℕ} (h : 0 < connectedCount S j) :
    1 ≤ j ∧ j ≤ m := by
  obtain ⟨J, hJ⟩ := card_pos.1 h
  rw [mem_filter] at hJ
  obtain ⟨_, hj, hc⟩ := hJ
  refine ⟨hj ▸ card_pos.2 hc.1, hj ▸ ?_⟩
  simpa using card_le_univ J

theorem one_le_rate {M : ℝ} (hM : 1 ≤ M) (hb : 1 ≤ b) : 1 ≤ Real.exp 1 * M * b ^ 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have h2 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hb)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hM) h2

private noncomputable def disjointCount (S : Scopes n b m) (j : ℕ) : ℕ :=
  (((univ.filter fun J : Finset (Fin m) => J.card = j) ×ˢ
    (univ.filter fun J : Finset (Fin m) => J.card = j)).filter fun p =>
      Disjoint p.1 p.2 ∧ Connected S p.1 ∧ Connected S p.2).card

private noncomputable def pairCount (S : Scopes n b m) : ℕ :=
  ((univ : Finset (Finset (Fin m))).filter fun J => J.card = 2 ∧ (boundary S J).card < b).card

private theorem sq_connectedCount_le (S : Scopes n b m) (j : ℕ) :
    connectedCount S j ^ 2 ≤
      disjointCount S j + ∑ l ∈ Icc 1 (2 * j), 4 ^ l * connectedCount S l := by
  set C := (univ : Finset (Finset (Fin m))).filter fun J => J.card = j ∧ Connected S J with hC
  have hX : connectedCount S j = C.card := rfl
  rw [hX, sq, ← card_product,
    ← card_filter_add_card_filter_not (s := C ×ˢ C) fun p => Disjoint p.1 p.2]
  refine Nat.add_le_add (card_le_card fun p hp => ?_) ?_
  · obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    obtain ⟨hpa, hpb⟩ := mem_product.1 hp1
    obtain ⟨-, hja, hca⟩ := mem_filter.1 hpa
    obtain ⟨-, hjb, hcb⟩ := mem_filter.1 hpb
    refine mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, hp2, hca, hcb⟩
    · exact mem_filter.2 ⟨mem_univ _, hja⟩
    · exact mem_filter.2 ⟨mem_univ _, hjb⟩
  set O := (C ×ˢ C).filter fun p => ¬ Disjoint p.1 p.2 with hO
  set T := (univ : Finset (Finset (Fin m))).filter fun U =>
    U.card ∈ Icc 1 (2 * j) ∧ Connected S U with hT
  have hmaps : Set.MapsTo (fun p : Finset (Fin m) × Finset (Fin m) => p.1 ∪ p.2) O T := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.1 (mem_coe.1 hp)
    obtain ⟨hpa, hpb⟩ := mem_product.1 hp1
    obtain ⟨-, hja, hca⟩ := mem_filter.1 hpa
    obtain ⟨-, hjb, hcb⟩ := mem_filter.1 hpb
    have hU := connected_union hca hcb (not_disjoint_iff_nonempty_inter.1 hp2)
    have hle := card_union_le p.1 p.2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, mem_Icc.2 ⟨card_pos.2 hU.1, ?_⟩, hU⟩)
    exact hle.trans (by omega)
  rw [card_eq_sum_card_fiberwise hmaps]
  calc ∑ U ∈ T, (O.filter fun p => p.1 ∪ p.2 = U).card ≤ ∑ U ∈ T, 4 ^ U.card := by
        refine sum_le_sum fun U _ => ?_
        calc (O.filter fun p => p.1 ∪ p.2 = U).card ≤ (U.powerset ×ˢ U.powerset).card := by
              refine card_le_card fun p hp => ?_
              have e := (mem_filter.1 hp).2
              rw [mem_product, mem_powerset, mem_powerset]
              constructor
              · rw [← e]
                exact subset_union_left
              · rw [← e]
                exact subset_union_right
          _ = 4 ^ U.card := by
              rw [card_product, card_powerset, ← mul_pow]
              norm_num
    _ = ∑ l ∈ Icc 1 (2 * j), 4 ^ l * connectedCount S l := by
        rw [← sum_fiberwise_of_maps_to (g := card) (t := Icc 1 (2 * j))
          fun U hU => (mem_filter.1 hU).2.1]
        refine sum_congr rfl fun l hl => ?_
        have h4 : ∀ U ∈ T.filter (fun U => U.card = l), 4 ^ U.card = 4 ^ l :=
          fun U hU => by rw [(mem_filter.1 hU).2]
        rw [sum_congr rfl h4, sum_const, smul_eq_mul, mul_comm]
        congr 1
        unfold connectedCount
        congr 1
        ext U
        simp only [hT, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, h⟩, e⟩
          exact ⟨e, h⟩
        · rintro ⟨e, h⟩
          exact ⟨⟨e ▸ hl, h⟩, e⟩

private theorem card_mul_sum_disjoint_le (j : ℕ) :
    Fintype.card (Scopes n b m) * ∑ S : Scopes n b m, disjointCount S j ≤
      (∑ S : Scopes n b m, connectedCount S j) ^ 2 := by
  have hX : ∑ S : Scopes n b m, connectedCount S j =
      ∑ J ∈ univ.filter (fun J : Finset (Fin m) => J.card = j),
        (univ.filter fun S : Scopes n b m => Connected S J).card := by
    calc ∑ S : Scopes n b m, connectedCount S j =
        ∑ S : Scopes n b m, ((univ.filter fun J : Finset (Fin m) => J.card = j).filter
          fun J => Connected S J).card := by
          refine sum_congr rfl fun S _ => ?_
          unfold connectedCount
          congr 1
          ext J
          simp
      _ = _ := sum_card_filter_comm _ _
  have hY : ∑ S : Scopes n b m, disjointCount S j =
      ∑ p ∈ (univ.filter fun J : Finset (Fin m) => J.card = j) ×ˢ
        (univ.filter fun J : Finset (Fin m) => J.card = j),
        (univ.filter fun S : Scopes n b m =>
          Disjoint p.1 p.2 ∧ Connected S p.1 ∧ Connected S p.2).card :=
    sum_card_filter_comm _ _
  rw [hY, hX, mul_sum, sq, sum_mul_sum, sum_product]
  refine sum_le_sum fun J _ => sum_le_sum fun K _ => ?_
  by_cases hd : Disjoint J K
  · have h := card_pi_indep (β := {s : Finset (Fin n) // s.card = b}) J
      (fun S => Connected S J) (fun S => Connected S K)
      (fun x y h => connected_congr h)
      (fun x y h => connected_congr fun i hi => h i (disjoint_right.1 hd hi))
    have e : (univ.filter fun S : Scopes n b m =>
        Disjoint (J, K).1 (J, K).2 ∧ Connected S (J, K).1 ∧ Connected S (J, K).2) =
        univ.filter fun S => Connected S J ∧ Connected S K := by
      ext S
      simp [hd]
    rw [e, mul_comm]
    exact h.le
  · have e : (univ.filter fun S : Scopes n b m =>
        Disjoint (J, K).1 (J, K).2 ∧ Connected S (J, K).1 ∧ Connected S (J, K).2) = ∅ := by
      ext S
      simp [hd]
    rw [e, card_empty, mul_zero]
    exact Nat.zero_le _

private theorem variance_le {M : ℝ} (hM : 1 ≤ M) (hm : (m : ℝ) ≤ M * n) (hb : 1 ≤ b)
    (j : ℕ) :
    ∑ S : Scopes n b m, ((connectedCount S j : ℝ) -
      (∑ S' : Scopes n b m, (connectedCount S' j : ℝ)) / Fintype.card (Scopes n b m)) ^ 2 ≤
        2 * j * n * 16 ^ j * ((Real.exp 1 * M * b ^ 2) ^ 2) ^ j *
          Fintype.card (Scopes n b m) := by
  have ha := one_le_rate hM hb
  rw [sum_sq_sub_mean]
  rcases Nat.eq_zero_or_pos (Fintype.card (Scopes n b m)) with hN | hN
  · have : IsEmpty (Scopes n b m) := Fintype.card_eq_zero_iff.1 hN
    simp
  have hN' : (0 : ℝ) < Fintype.card (Scopes n b m) := by exact_mod_cast hN
  have h1 : ∑ S : Scopes n b m, (connectedCount S j : ℝ) ^ 2 ≤
      ∑ S : Scopes n b m, (disjointCount S j : ℝ) +
        ∑ l ∈ Icc 1 (2 * j), (4 : ℝ) ^ l * ∑ S : Scopes n b m, (connectedCount S l : ℝ) := by
    simp_rw [mul_sum]
    rw [sum_comm (s := Icc 1 (2 * j)), ← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    exact_mod_cast sq_connectedCount_le S j
  have h2 : (Fintype.card (Scopes n b m) : ℝ) * ∑ S : Scopes n b m, (disjointCount S j : ℝ) ≤
      (∑ S : Scopes n b m, (connectedCount S j : ℝ)) ^ 2 := by
    exact_mod_cast card_mul_sum_disjoint_le j
  have h3 : ∑ l ∈ Icc 1 (2 * j), (4 : ℝ) ^ l * ∑ S : Scopes n b m, (connectedCount S l : ℝ) ≤
      2 * j * n * 16 ^ j * ((Real.exp 1 * M * b ^ 2) ^ 2) ^ j *
        Fintype.card (Scopes n b m) := by
    calc _ ≤ ∑ l ∈ Icc 1 (2 * j), (4 : ℝ) ^ l *
          (n * (Real.exp 1 * M * b ^ 2) ^ l * Fintype.card (Scopes n b m)) := by
          refine sum_le_sum fun l hl => ?_
          gcongr
          exact sum_connectedCount_le M hM hm l (mem_Icc.1 hl).1 hb
      _ ≤ ∑ l ∈ Icc 1 (2 * j), (n : ℝ) * Fintype.card (Scopes n b m) *
          (16 ^ j * ((Real.exp 1 * M * b ^ 2) ^ 2) ^ j) := by
          refine sum_le_sum fun l hl => ?_
          have h4 : (4 * (Real.exp 1 * M * b ^ 2)) ^ l ≤
              (4 * (Real.exp 1 * M * b ^ 2)) ^ (2 * j) :=
            pow_le_pow_right₀ (by linarith) (mem_Icc.1 hl).2
          have e : (4 * (Real.exp 1 * M * b ^ 2)) ^ (2 * j) =
              16 ^ j * ((Real.exp 1 * M * b ^ 2) ^ 2) ^ j := by
            rw [pow_mul, mul_pow, mul_pow]
            norm_num
          calc (4 : ℝ) ^ l * (n * (Real.exp 1 * M * b ^ 2) ^ l * Fintype.card (Scopes n b m))
              = n * Fintype.card (Scopes n b m) * (4 * (Real.exp 1 * M * b ^ 2)) ^ l := by
                rw [mul_pow]
                ring
            _ ≤ n * Fintype.card (Scopes n b m) * (4 * (Real.exp 1 * M * b ^ 2)) ^ (2 * j) := by
                gcongr
            _ = _ := by rw [e]
      _ = _ := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          push_cast
          ring
  have h4 : ∑ S : Scopes n b m, (disjointCount S j : ℝ) ≤
      (∑ S : Scopes n b m, (connectedCount S j : ℝ)) ^ 2 / Fintype.card (Scopes n b m) := by
    rw [le_div_iff₀ hN']
    linarith
  linarith

private theorem card_large_markov {M : ℝ} (hM : 1 ≤ M) (hm : (m : ℝ) ≤ M * n) (hb : 1 ≤ b)
    (hn : 1 ≤ n) {j : ℕ} (hj : 1 ≤ j) :
    ((univ.filter fun S : Scopes n b m =>
      (n : ℝ) * (2 * (Real.exp 1 * M * b ^ 2)) ^ j < connectedCount S j).card : ℝ) ≤
        (1 / 2) ^ j * Fintype.card (Scopes n b m) := by
  have ha := one_le_rate hM hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have haj : (0 : ℝ) < (Real.exp 1 * M * b ^ 2) ^ j := pow_pos (by linarith) j
  have ht : (0 : ℝ) < n * (2 * (Real.exp 1 * M * b ^ 2)) ^ j :=
    mul_pos hn' (pow_pos (by linarith) j)
  have hmk := markov_count (fun S : Scopes n b m => (connectedCount S j : ℝ))
    (fun _ => Nat.cast_nonneg _) ht
  have hsum := sum_connectedCount_le M hM hm j hj hb
  have hc : ((univ.filter fun S : Scopes n b m =>
      (n : ℝ) * (2 * (Real.exp 1 * M * b ^ 2)) ^ j < connectedCount S j).card : ℝ) ≤
      ((univ.filter fun S : Scopes n b m =>
        (n : ℝ) * (2 * (Real.exp 1 * M * b ^ 2)) ^ j ≤ connectedCount S j).card : ℝ) := by
    exact_mod_cast card_le_card fun S hS =>
      mem_filter.2 ⟨mem_univ _, le_of_lt (mem_filter.1 hS).2⟩
  have key : (n * (Real.exp 1 * M * b ^ 2) ^ j) * (2 ^ j * ((univ.filter fun S : Scopes n b m =>
      (n : ℝ) * (2 * (Real.exp 1 * M * b ^ 2)) ^ j < connectedCount S j).card : ℝ)) ≤
      (n * (Real.exp 1 * M * b ^ 2) ^ j) * Fintype.card (Scopes n b m) := by
    calc _ = (n * (2 * (Real.exp 1 * M * b ^ 2)) ^ j) * ((univ.filter fun S : Scopes n b m =>
          (n : ℝ) * (2 * (Real.exp 1 * M * b ^ 2)) ^ j < connectedCount S j).card : ℝ) := by
          rw [mul_pow]
          ring
      _ ≤ (n * (2 * (Real.exp 1 * M * b ^ 2)) ^ j) * ((univ.filter fun S : Scopes n b m =>
          (n : ℝ) * (2 * (Real.exp 1 * M * b ^ 2)) ^ j ≤ connectedCount S j).card : ℝ) := by
          gcongr
      _ ≤ _ := hmk
      _ ≤ _ := hsum
  have h2 := le_of_mul_le_mul_left key (mul_pos hn' haj)
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  linarith

private theorem card_large_cheb {M : ℝ} (hM : 1 ≤ M) (hm : (m : ℝ) ≤ M * n) (hb : 1 ≤ b)
    (hn : 1 ≤ n) {j : ℕ} (hj : 1 ≤ j) :
    ((univ.filter fun S : Scopes n b m =>
      (n : ℝ) * (2 * (Real.exp 1 * M * b ^ 2)) ^ j < connectedCount S j).card : ℝ) * n ≤
        2 * j * 16 ^ j * Fintype.card (Scopes n b m) := by
  have ha := one_le_rate hM hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have haj : (0 : ℝ) < (Real.exp 1 * M * b ^ 2) ^ j := pow_pos (by linarith) j
  have hτ : (0 : ℝ) < n * (Real.exp 1 * M * b ^ 2) ^ j := mul_pos hn' haj
  have hsum := sum_connectedCount_le M hM hm j hj hb
  have hμ : (∑ S' : Scopes n b m, (connectedCount S' j : ℝ)) / Fintype.card (Scopes n b m) ≤
      n * (Real.exp 1 * M * b ^ 2) ^ j := by
    rcases Nat.eq_zero_or_pos (Fintype.card (Scopes n b m)) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]
      exact hτ.le
    · rw [div_le_iff₀ (by exact_mod_cast h0)]
      exact hsum
  have h2j : (2 : ℝ) ≤ 2 ^ j := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have hsub : (univ.filter fun S : Scopes n b m =>
      (n : ℝ) * (2 * (Real.exp 1 * M * b ^ 2)) ^ j < connectedCount S j) ⊆
      univ.filter fun S : Scopes n b m => (n : ℝ) * (Real.exp 1 * M * b ^ 2) ^ j ≤
        |(connectedCount S j : ℝ) -
          (∑ S' : Scopes n b m, (connectedCount S' j : ℝ)) / Fintype.card (Scopes n b m)| := by
    intro S hS
    have hS' := (mem_filter.1 hS).2
    refine mem_filter.2 ⟨mem_univ _, le_trans ?_ (le_abs_self _)⟩
    have e : (n : ℝ) * (2 * (Real.exp 1 * M * b ^ 2)) ^ j =
        2 ^ j * (n * (Real.exp 1 * M * b ^ 2) ^ j) := by
      rw [mul_pow]
      ring
    have h3 : (2 : ℝ) * (n * (Real.exp 1 * M * b ^ 2) ^ j) ≤
        2 ^ j * (n * (Real.exp 1 * M * b ^ 2) ^ j) := mul_le_mul_of_nonneg_right h2j hτ.le
    linarith
  have hch := chebyshev_count (fun S : Scopes n b m => (connectedCount S j : ℝ)) hτ
  have hvar := variance_le hM hm hb j
  have key : (n * (Real.exp 1 * M * b ^ 2) ^ j) ^ 2 * ((univ.filter fun S : Scopes n b m =>
      (n : ℝ) * (2 * (Real.exp 1 * M * b ^ 2)) ^ j < connectedCount S j).card : ℝ) ≤
      2 * j * n * 16 ^ j * ((Real.exp 1 * M * b ^ 2) ^ 2) ^ j * Fintype.card (Scopes n b m) := by
    calc _ ≤ (n * (Real.exp 1 * M * b ^ 2) ^ j) ^ 2 * ((univ.filter fun S : Scopes n b m =>
          (n : ℝ) * (Real.exp 1 * M * b ^ 2) ^ j ≤
            |(connectedCount S j : ℝ) - (∑ S' : Scopes n b m, (connectedCount S' j : ℝ)) /
              Fintype.card (Scopes n b m)|).card : ℝ) := by
          gcongr
      _ ≤ _ := hch
      _ ≤ _ := hvar
  have hpos : (0 : ℝ) < n * ((Real.exp 1 * M * b ^ 2) ^ 2) ^ j :=
    mul_pos hn' (pow_pos (by nlinarith) j)
  refine le_of_mul_le_mul_right ?_ hpos
  calc _ = (n * (Real.exp 1 * M * b ^ 2) ^ j) ^ 2 * ((univ.filter fun S : Scopes n b m =>
        (n : ℝ) * (2 * (Real.exp 1 * M * b ^ 2)) ^ j < connectedCount S j).card : ℝ) := by
        ring
    _ ≤ _ := key
    _ = _ := by ring

private theorem card_bad_le {M : ℝ} (hM : 1 ≤ M) (hm : (m : ℝ) ≤ M * n) (hb : 1 ≤ b)
    (hn : 1 ≤ n) (J0 : ℕ) :
    ((univ.filter fun S : Scopes n b m => ¬ ∀ j,
      (connectedCount S j : ℝ) ≤ n * (2 * (Real.exp 1 * M * b ^ 2)) ^ j).card : ℝ) ≤
        ((∑ j ∈ Icc 1 J0, (2 * j * 16 ^ j : ℝ)) / n + (1 / 2) ^ J0) *
          Fintype.card (Scopes n b m) := by
  have ha := one_le_rate hM hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : (univ.filter fun S : Scopes n b m => ¬ ∀ j,
      (connectedCount S j : ℝ) ≤ n * (2 * (Real.exp 1 * M * b ^ 2)) ^ j) ⊆
      (Icc 1 m).biUnion fun j => univ.filter fun S : Scopes n b m =>
        (n : ℝ) * (2 * (Real.exp 1 * M * b ^ 2)) ^ j < connectedCount S j := by
    intro S hS
    have hS' := (mem_filter.1 hS).2
    simp only [not_forall, not_le] at hS'
    obtain ⟨j, hj⟩ := hS'
    have hpos : 0 < connectedCount S j := by
      have h0 : (0 : ℝ) ≤ n * (2 * (Real.exp 1 * M * b ^ 2)) ^ j :=
        mul_nonneg hn'.le (pow_nonneg (by linarith) j)
      have : (0 : ℝ) < connectedCount S j := lt_of_le_of_lt h0 hj
      exact_mod_cast this
    obtain ⟨h1, h2⟩ := connectedCount_pos hpos
    exact mem_biUnion.2 ⟨j, mem_Icc.2 ⟨h1, h2⟩, mem_filter.2 ⟨mem_univ _, hj⟩⟩
  have h1 : ((univ.filter fun S : Scopes n b m => ¬ ∀ j,
      (connectedCount S j : ℝ) ≤ n * (2 * (Real.exp 1 * M * b ^ 2)) ^ j).card : ℝ) ≤
      ∑ j ∈ Icc 1 m, ((univ.filter fun S : Scopes n b m =>
        (n : ℝ) * (2 * (Real.exp 1 * M * b ^ 2)) ^ j < connectedCount S j).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine h1.trans ?_
  rw [← sum_filter_add_sum_filter_not (Icc 1 m) (fun j => j ≤ J0)]
  have hA : ∑ j ∈ (Icc 1 m).filter (fun j => j ≤ J0), ((univ.filter fun S : Scopes n b m =>
      (n : ℝ) * (2 * (Real.exp 1 * M * b ^ 2)) ^ j < connectedCount S j).card : ℝ) ≤
      (∑ j ∈ Icc 1 J0, (2 * j * 16 ^ j : ℝ)) / n * Fintype.card (Scopes n b m) := by
    calc _ ≤ ∑ j ∈ (Icc 1 m).filter (fun j => j ≤ J0),
          (2 * j * 16 ^ j : ℝ) / n * Fintype.card (Scopes n b m) := by
          refine sum_le_sum fun j hj => ?_
          have hj1 := (mem_Icc.1 (mem_filter.1 hj).1).1
          rw [div_mul_eq_mul_div, le_div_iff₀ hn']
          exact card_large_cheb hM hm hb hn hj1
      _ ≤ ∑ j ∈ Icc 1 J0, (2 * j * 16 ^ j : ℝ) / n * Fintype.card (Scopes n b m) := by
          refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => by positivity
          obtain ⟨h1, h2⟩ := mem_filter.1 hj
          exact mem_Icc.2 ⟨(mem_Icc.1 h1).1, h2⟩
      _ = _ := by
          rw [← sum_mul]
          congr 1
          simp only [div_eq_mul_inv, sum_mul]
  have hB : ∑ j ∈ (Icc 1 m).filter (fun j => ¬ j ≤ J0), ((univ.filter fun S : Scopes n b m =>
      (n : ℝ) * (2 * (Real.exp 1 * M * b ^ 2)) ^ j < connectedCount S j).card : ℝ) ≤
      (1 / 2) ^ J0 * Fintype.card (Scopes n b m) := by
    calc _ ≤ ∑ j ∈ (Icc 1 m).filter (fun j => ¬ j ≤ J0),
          (1 / 2 : ℝ) ^ j * Fintype.card (Scopes n b m) := by
          refine sum_le_sum fun j hj => ?_
          exact card_large_markov hM hm hb hn (mem_Icc.1 (mem_filter.1 hj).1).1
      _ ≤ ∑ j ∈ Ico (J0 + 1) (m + 1), (1 / 2 : ℝ) ^ j * Fintype.card (Scopes n b m) := by
          refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => by positivity
          obtain ⟨h1, h2⟩ := mem_filter.1 hj
          have := mem_Icc.1 h1
          exact mem_Ico.2 ⟨by omega, by omega⟩
      _ = (∑ j ∈ Ico (J0 + 1) (m + 1), (1 / 2 : ℝ) ^ j) * Fintype.card (Scopes n b m) := by
          rw [sum_mul]
      _ ≤ ((1 / 2) ^ (J0 + 1) * 2) * Fintype.card (Scopes n b m) := by
          gcongr
          rw [sum_Ico_eq_sum_range]
          calc ∑ k ∈ range (m + 1 - (J0 + 1)), (1 / 2 : ℝ) ^ (J0 + 1 + k)
              = (1 / 2) ^ (J0 + 1) * ∑ k ∈ range (m + 1 - (J0 + 1)), (1 / 2 : ℝ) ^ k := by
                rw [mul_sum]
                exact sum_congr rfl fun k _ => pow_add _ _ _
            _ ≤ (1 / 2) ^ (J0 + 1) * 2 := by
                gcongr
                exact sum_geometric_two_le _
      _ = (1 / 2) ^ J0 * Fintype.card (Scopes n b m) := by
          rw [pow_succ]
          ring
  linarith

private theorem connectedCount_whp (b : ℕ) (hb : 1 ≤ b) (α : ℝ) (hα : 0 < α) :
    WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
      ∀ j, (connectedCount S j : ℝ) ≤ n * (2 * (Real.exp 1 * max 1 α * b ^ 2)) ^ j := by
  refine withHighProb_of_eps fun ε hε => ?_
  obtain ⟨J0, hJ0⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have hK := (tendsto_const_div_atTop_nhds_zero_nat
    (∑ j ∈ Icc 1 J0, (2 * j * 16 ^ j : ℝ))).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hK, eventually_ge_atTop 1] with n h1 hn
  have hm : (clauseCount α n : ℝ) ≤ max 1 α * n :=
    (Nat.floor_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 α) (Nat.cast_nonneg n))
  rw [natCard_subtype_eq, Nat.card_eq_fintype_card]
  refine (card_bad_le (le_max_left 1 α) hm hb hn J0).trans ?_
  gcongr
  linarith

private theorem card_superset_eq {P : Finset (Fin n)} (hP : P.card ≤ b) :
    ((univ : Finset {s : Finset (Fin n) // s.card = b}).filter fun s => P ⊆ s.1).card =
      (n - P.card).choose (b - P.card) := by
  have hc : Pᶜ.card = n - P.card := by rw [card_compl, Fintype.card_fin]
  rw [← hc, ← card_powersetCard]
  refine card_bij (fun s _ => s.1 \ P) ?_ ?_ ?_
  · intro s hs
    have hPs := (mem_filter.1 hs).2
    refine mem_powersetCard.2 ⟨fun x hx => mem_compl.2 (Finset.mem_sdiff.1 hx).2, ?_⟩
    have := card_sdiff_add_card_inter s.1 P
    rw [inter_eq_right.2 hPs, s.2] at this
    omega
  · intro s hs t ht e
    apply Subtype.ext
    rw [← sdiff_union_of_subset (mem_filter.1 hs).2, ← sdiff_union_of_subset (mem_filter.1 ht).2,
      e]
  · intro u hu
    obtain ⟨hu1, hu2⟩ := mem_powersetCard.1 hu
    have hd : Disjoint u P := disjoint_left.2 fun x hx hxP => mem_compl.1 (hu1 hx) hxP
    refine ⟨⟨u ∪ P, ?_⟩, mem_filter.2 ⟨mem_univ _, subset_union_right⟩, ?_⟩
    · rw [card_union_of_disjoint hd, hu2]
      omega
    · exact union_sdiff_cancel_right hd

private theorem card_overlap_mul_le (T : Finset (Fin n)) (hT : T.card = b) :
    ((univ : Finset {s : Finset (Fin n) // s.card = b}).filter fun s =>
      2 ≤ (s.1 ∩ T).card).card * n.choose 2 ≤ b.choose 2 ^ 2 * n.choose b := by
  rcases lt_or_ge b 2 with hb | hb
  · have e : ((univ : Finset {s : Finset (Fin n) // s.card = b}).filter fun s =>
        2 ≤ (s.1 ∩ T).card) = ∅ := by
      refine filter_false_of_mem fun s _ h => ?_
      have := card_le_card (inter_subset_left : s.1 ∩ T ⊆ s.1)
      rw [s.2] at this
      omega
    rw [e, card_empty, zero_mul]
    exact Nat.zero_le _
  have hsub : ((univ : Finset {s : Finset (Fin n) // s.card = b}).filter fun s =>
      2 ≤ (s.1 ∩ T).card) ⊆
      (T.powersetCard 2).biUnion fun P =>
        (univ : Finset {s : Finset (Fin n) // s.card = b}).filter fun s => P ⊆ s.1 := by
    intro s hs
    obtain ⟨P, hP, hP2⟩ := exists_subset_card_eq (mem_filter.1 hs).2
    exact mem_biUnion.2 ⟨P, mem_powersetCard.2 ⟨hP.trans inter_subset_right, hP2⟩,
      mem_filter.2 ⟨mem_univ _, hP.trans inter_subset_left⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 : ∀ P ∈ T.powersetCard 2, ((univ : Finset {s : Finset (Fin n) // s.card = b}).filter
      fun s => P ⊆ s.1).card = (n - 2).choose (b - 2) := by
    intro P hP
    have hP2 := (mem_powersetCard.1 hP).2
    rw [card_superset_eq (by omega), hP2]
  rw [sum_congr rfl h2, sum_const, card_powersetCard, hT, smul_eq_mul] at h1
  have h3 := Nat.choose_mul (n := n) (k := b) (s := 2) hb
  calc _ ≤ b.choose 2 * (n - 2).choose (b - 2) * n.choose 2 := Nat.mul_le_mul_right _ h1
    _ = b.choose 2 * (n.choose 2 * (n - 2).choose (b - 2)) := by ring
    _ = b.choose 2 * (n.choose b * b.choose 2) := by rw [h3]
    _ = b.choose 2 ^ 2 * n.choose b := by ring

private theorem card_scopes_overlap {i k : Fin m} (hik : i ≠ k) :
    ((univ.filter fun S : Scopes n b m => 2 ≤ ((S i).1 ∩ (S k).1).card).card : ℝ) *
      n.choose 2 ≤ b.choose 2 ^ 2 * Fintype.card (Scopes n b m) := by
  rcases Nat.eq_zero_or_pos (n.choose 2) with h0 | h0
  · rw [h0, Nat.cast_zero, mul_zero]
    positivity
  rcases Nat.eq_zero_or_pos (n.choose b) with hc | hc
  · have : IsEmpty {s : Finset (Fin n) // s.card = b} := by
      rw [← Fintype.card_eq_zero_iff, card_scope_type, hc]
    have : IsEmpty (Scopes n b m) := ⟨fun S => isEmptyElim (S i)⟩
    simp
  have h0' : (0 : ℝ) < n.choose 2 := by exact_mod_cast h0
  have hc' : (0 : ℝ) < n.choose b := by exact_mod_cast hc
  have hQ : ∀ x : Scopes n b m,
      ((univ.filter fun v : {s : Finset (Fin n) // s.card = b} =>
        2 ≤ (((Function.update x i v) i).1 ∩ ((Function.update x i v) k).1).card).card : ℝ) ≤
        (b.choose 2 ^ 2 * n.choose b : ℕ) / (n.choose 2 : ℝ) := by
    intro x
    have e : (univ.filter fun v : {s : Finset (Fin n) // s.card = b} =>
        2 ≤ (((Function.update x i v) i).1 ∩ ((Function.update x i v) k).1).card) =
        univ.filter fun v => 2 ≤ (v.1 ∩ (x k).1).card := by
      refine filter_congr fun v _ => ?_
      rw [Function.update_self, Function.update_of_ne hik.symm]
    rw [e, le_div_iff₀ h0']
    exact_mod_cast card_overlap_mul_le (x k).1 (x k).2
  have key := card_filter_and_update_le (β := {s : Finset (Fin n) // s.card = b}) i
    (fun _ => True) (fun S => 2 ≤ ((S i).1 ∩ (S k).1).card) (fun _ _ => Iff.rfl) _ hQ
  rw [card_scope_type] at key
  have e1 : (univ.filter fun S : Scopes n b m => True ∧ 2 ≤ ((S i).1 ∩ (S k).1).card) =
      univ.filter fun S => 2 ≤ ((S i).1 ∩ (S k).1).card := by
    ext S
    simp
  have e2 : (univ.filter fun _ : Scopes n b m => True) = univ := by
    ext S
    simp
  rw [e1, e2, card_univ] at key
  push_cast at key
  rw [div_mul_eq_mul_div, le_div_iff₀ h0'] at key
  refine le_of_mul_le_mul_right ?_ hc'
  calc _ = ((univ.filter fun S : Scopes n b m => 2 ≤ ((S i).1 ∩ (S k).1).card).card : ℝ) *
        n.choose b * n.choose 2 := by ring
    _ ≤ _ := key
    _ = _ := by ring

private theorem sum_pairCount_le (hb : 2 ≤ b) :
    (∑ S : Scopes n b m, (pairCount S : ℝ)) * n.choose 2 ≤
      m.choose 2 * (b.choose 2 ^ 2 * Fintype.card (Scopes n b m)) := by
  have hswap : ∑ S : Scopes n b m, pairCount S =
      ∑ J ∈ univ.filter (fun J : Finset (Fin m) => J.card = 2),
        (univ.filter fun S : Scopes n b m => (boundary S J).card < b).card := by
    calc ∑ S : Scopes n b m, pairCount S =
        ∑ S : Scopes n b m, ((univ.filter fun J : Finset (Fin m) => J.card = 2).filter
          fun J => (boundary S J).card < b).card := by
          refine sum_congr rfl fun S _ => ?_
          unfold pairCount
          congr 1
          ext J
          simp
      _ = _ := sum_card_filter_comm _ _
  have hJ : ∀ J ∈ univ.filter (fun J : Finset (Fin m) => J.card = 2),
      ((univ.filter fun S : Scopes n b m => (boundary S J).card < b).card : ℝ) *
        n.choose 2 ≤ b.choose 2 ^ 2 * Fintype.card (Scopes n b m) := by
    intro J hJ
    obtain ⟨i, k, hik, rfl⟩ := card_eq_two.1 (mem_filter.1 hJ).2
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      (card_scopes_overlap hik)
    have hsub : (univ.filter fun S : Scopes n b m => (boundary S {i, k}).card < b) ⊆
        univ.filter fun S : Scopes n b m => 2 ≤ ((S i).1 ∩ (S k).1).card := by
      intro S hS
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have hlt := (mem_filter.1 hS).2
      by_contra h
      have := card_boundary_pair S hik (by omega)
      omega
    exact_mod_cast card_le_card hsub
  have hcard : ((univ.filter fun J : Finset (Fin m) => J.card = 2).card) = m.choose 2 := by
    have e : (univ.filter fun J : Finset (Fin m) => J.card = 2) = powersetCard 2 univ := by
      ext J
      simp [mem_powersetCard]
    rw [e, card_powersetCard, card_univ, Fintype.card_fin]
  calc (∑ S : Scopes n b m, (pairCount S : ℝ)) * n.choose 2 =
      ∑ J ∈ univ.filter (fun J : Finset (Fin m) => J.card = 2),
        ((univ.filter fun S : Scopes n b m => (boundary S J).card < b).card : ℝ) *
          n.choose 2 := by
        rw [← sum_mul]
        congr 1
        exact_mod_cast hswap
    _ ≤ ∑ J ∈ univ.filter (fun J : Finset (Fin m) => J.card = 2),
        (b.choose 2 ^ 2 * Fintype.card (Scopes n b m) : ℝ) := sum_le_sum hJ
    _ = _ := by
        rw [sum_const, hcard, nsmul_eq_mul]

private theorem pairCount_whp (b : ℕ) (hb : 2 ≤ b) (α : ℝ) (hα : 0 < α) :
    WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
      (pairCount S : ℝ) ≤ Real.sqrt n := by
  have hM : (1 : ℝ) ≤ max 1 α := le_max_left 1 α
  refine withHighProb_of_eps fun ε hε => ?_
  filter_upwards [eventually_ge_atTop
    (max 2 ⌈(2 * max 1 α ^ 2 * (b.choose 2 ^ 2 : ℝ) / ε) ^ 2⌉₊)] with n hn
  have hn2 : 2 ≤ n := le_of_max_le_left hn
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hK0 : (0 : ℝ) ≤ 2 * max 1 α ^ 2 * (b.choose 2 ^ 2 : ℝ) := by positivity
  have hnK : (2 * max 1 α ^ 2 * (b.choose 2 ^ 2 : ℝ) / ε) ^ 2 ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have hsq : 2 * max 1 α ^ 2 * (b.choose 2 ^ 2 : ℝ) / ε ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (div_nonneg hK0 hε.le)]
    exact Real.sqrt_le_sqrt hnK
  have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hm : (clauseCount α n : ℝ) ≤ max 1 α * n :=
    (Nat.floor_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 α) (Nat.cast_nonneg n))
  rw [natCard_subtype_eq, Nat.card_eq_fintype_card]
  have hmk := markov_count (fun S : Scopes n b (clauseCount α n) => (pairCount S : ℝ))
    (fun _ => Nat.cast_nonneg _) hsqpos
  have hsum := sum_pairCount_le (n := n) (m := clauseCount α n) hb
  have hm0 : (0 : ℝ) ≤ clauseCount α n := Nat.cast_nonneg _
  have hratio : ((clauseCount α n).choose 2 : ℝ) ≤ 2 * max 1 α ^ 2 * n.choose 2 := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    have h1 : (clauseCount α n : ℝ) * (clauseCount α n - 1) ≤ (max 1 α * n) ^ 2 := by
      nlinarith
    have h2 : (n : ℝ) ^ 2 ≤ 2 * (n * (n - 1)) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (max 1 α))
    nlinarith
  have h0 : (0 : ℝ) < n.choose 2 := by
    rw [Nat.cast_choose_two]
    nlinarith
  have hS : ∑ S : Scopes n b (clauseCount α n), (pairCount S : ℝ) ≤
      2 * max 1 α ^ 2 * (b.choose 2 ^ 2 : ℝ) * Fintype.card (Scopes n b (clauseCount α n)) := by
    refine le_of_mul_le_mul_right ?_ h0
    refine hsum.trans ?_
    have hN : (0 : ℝ) ≤ (b.choose 2 ^ 2 : ℕ) * Fintype.card (Scopes n b (clauseCount α n)) := by
      positivity
    push_cast at hN ⊢
    nlinarith
  have hc : ((univ.filter fun S : Scopes n b (clauseCount α n) =>
      ¬ (pairCount S : ℝ) ≤ Real.sqrt n).card : ℝ) ≤
      ((univ.filter fun S : Scopes n b (clauseCount α n) =>
        Real.sqrt n ≤ (pairCount S : ℝ)).card : ℝ) := by
    exact_mod_cast card_le_card fun S hS =>
      mem_filter.2 ⟨mem_univ _, le_of_lt (not_le.1 (mem_filter.1 hS).2)⟩
  have hKε : 2 * max 1 α ^ 2 * (b.choose 2 ^ 2 : ℝ) ≤ ε * Real.sqrt n := by
    rw [div_le_iff₀ hε] at hsq
    linarith
  have hN0 : (0 : ℝ) ≤ Fintype.card (Scopes n b (clauseCount α n)) := Nat.cast_nonneg _
  refine le_of_mul_le_mul_right ?_ hsqpos
  have h5 := mul_le_mul_of_nonneg_right hKε hN0
  have h6 := mul_le_mul_of_nonneg_left hc hsqpos.le
  nlinarith

private theorem weight_le (hb : 3 ≤ b) (hn : 1 ≤ n) {s : ℕ} {S : Scopes n b m}
    (hexp : Expanding S s ((b : ℝ) - 9 / 4)) {L : ℝ} (hL : 1 ≤ L)
    (hX : ∀ j, (connectedCount S j : ℝ) ≤ n * L ^ j) (hD : (pairCount S : ℝ) ≤ Real.sqrt n)
    {q : ℝ} (hq : 1 / Real.sqrt n ≤ q) (hq1 : q ≤ 1) (hq0 : (2 * L) ^ 4 * q ^ b ≤ 1) :
    LayerDeletion.weight (boundaryFamily S s) q ≤ (2 * (2 * L) ^ 7 + 1) * n * q ^ b := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hq0' : 0 ≤ q := le_trans (by positivity) hq
  have hy : 0 ≤ q ^ b := pow_nonneg hq0' b
  have step1 : LayerDeletion.weight (boundaryFamily S s) q ≤
      ∑ J ∈ (univ : Finset (Finset (Fin m))).filter (fun J => Connected S J ∧ J.card ≤ s),
        q ^ (boundary S J).card := by
    unfold LayerDeletion.weight boundaryFamily
    exact sum_image_le_of_nonneg fun u _ => pow_nonneg hq0' _
  have hgood : ∀ J ∈ (univ : Finset (Finset (Fin m))).filter
      (fun J => Connected S J ∧ J.card ≤ s), ¬ (J.card = 2 ∧ (boundary S J).card < b) →
        b * max 1 (J.card / 4) ≤ (boundary S J).card := by
    intro J hJ hbad
    obtain ⟨hc, hs⟩ := (mem_filter.1 hJ).2
    have h1 : 1 ≤ J.card := card_pos.2 hc.1
    rcases lt_or_ge J.card 3 with h3 | h3
    · have e0 : J.card / 4 = 0 := by omega
      rw [e0, max_eq_left (Nat.zero_le 1), mul_one]
      rcases (show J.card = 1 ∨ J.card = 2 by omega) with e1 | e2
      · obtain ⟨i, rfl⟩ := card_eq_one.1 e1
        exact card_boundary_singleton S i
      · by_contra h
        exact hbad ⟨e2, by omega⟩
    · exact boundary_exponent hb h3 (expanding_nat hexp h1 hs)
  have hbad : ∀ J ∈ (univ : Finset (Finset (Fin m))).filter
      (fun J => Connected S J ∧ J.card ≤ s), (J.card = 2 ∧ (boundary S J).card < b) →
        b = 3 ∧ 2 ≤ (boundary S J).card := by
    intro J hJ h
    obtain ⟨hc, hs⟩ := (mem_filter.1 hJ).2
    have := expanding_nat hexp (by omega) hs
    rw [h.1] at this
    have := h.2
    constructor <;> omega
  have hJb : ∀ J ∈ (univ : Finset (Finset (Fin m))).filter
      (fun J => Connected S J ∧ J.card ≤ s), q ^ (boundary S J).card ≤
        (q ^ b) ^ max 1 (J.card / 4) +
          if (J.card = 2 ∧ (boundary S J).card < b) then q ^ 2 else 0 := by
    intro J hJ
    split_ifs with h
    · have h' : q ^ (boundary S J).card ≤ q ^ 2 :=
        pow_le_pow_of_le_one hq0' hq1 (hbad J hJ h).2
      have : 0 ≤ (q ^ b) ^ max 1 (J.card / 4) := by positivity
      linarith
    · rw [← pow_mul, add_zero]
      exact pow_le_pow_of_le_one hq0' hq1 (hgood J hJ h)
  have hgoodsum : ∑ J ∈ (univ : Finset (Finset (Fin m))).filter
      (fun J => Connected S J ∧ J.card ≤ s), (q ^ b) ^ max 1 (J.card / 4) ≤
        2 * (2 * L) ^ 7 * n * q ^ b := by
    calc _ ≤ ∑ J ∈ (univ : Finset (Finset (Fin m))).filter (fun J => Connected S J),
          (q ^ b) ^ max 1 (J.card / 4) := by
          refine sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) fun _ _ _ => by positivity
          exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hJ).2.1⟩
      _ = ∑ j ∈ range (m + 1), (connectedCount S j : ℝ) * (q ^ b) ^ max 1 (j / 4) := by
          rw [← sum_fiberwise_of_maps_to (g := card) (t := range (m + 1))
            fun J _ => mem_range.2 (Nat.lt_succ_of_le (by simpa using card_le_univ J))]
          refine sum_congr rfl fun j _ => ?_
          have h4 : ∀ J ∈ ((univ : Finset (Finset (Fin m))).filter
              (fun J => Connected S J)).filter (fun J => J.card = j),
              (q ^ b) ^ max 1 (J.card / 4) = (q ^ b) ^ max 1 (j / 4) :=
            fun J hJ => by rw [(mem_filter.1 hJ).2]
          rw [sum_congr rfl h4, sum_const, nsmul_eq_mul]
          congr 2
          unfold connectedCount
          congr 1
          ext J
          simp [and_comm]
      _ ≤ ∑ j ∈ range (m + 1), (n * L ^ j) * (q ^ b) ^ max 1 (j / 4) := by
          gcongr with j
          exact hX j
      _ ≤ ∑ j ∈ range (m + 1), n * (q ^ b * (2 * L) ^ 7 * (1 / 2) ^ j) := by
          refine sum_le_sum fun j _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (geom_term_le hL hy hq0 j) (Nat.cast_nonneg n)
      _ = n * (q ^ b * (2 * L) ^ 7) * ∑ j ∈ range (m + 1), (1 / 2 : ℝ) ^ j := by
          rw [← mul_sum, ← mul_sum]
          ring
      _ ≤ n * (q ^ b * (2 * L) ^ 7) * 2 := by
          gcongr
          exact sum_geometric_two_le _
      _ = 2 * (2 * L) ^ 7 * n * q ^ b := by ring
  have hbadsum : ∑ J ∈ (univ : Finset (Finset (Fin m))).filter
      (fun J => Connected S J ∧ J.card ≤ s),
        (if (J.card = 2 ∧ (boundary S J).card < b) then q ^ 2 else 0) ≤ n * q ^ b := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hb3 : b = 3
    · have hcard : ((((univ : Finset (Finset (Fin m))).filter
          (fun J => Connected S J ∧ J.card ≤ s)).filter
            fun J => J.card = 2 ∧ (boundary S J).card < b).card : ℝ) ≤ pairCount S := by
        unfold pairCount
        exact_mod_cast card_le_card fun J hJ =>
          mem_filter.2 ⟨mem_univ _, (mem_filter.1 hJ).2⟩
      have h1 : 1 ≤ q * Real.sqrt n := by
        rwa [div_le_iff₀ hsq] at hq
      have e : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
      have h2 : Real.sqrt n ≤ n * q := by nlinarith
      subst hb3
      calc _ ≤ Real.sqrt n * q ^ 2 := by
            gcongr
            exact hcard.trans hD
        _ ≤ (n * q) * q ^ 2 := by gcongr
        _ = n * q ^ 3 := by ring
    · have e : (((univ : Finset (Finset (Fin m))).filter
          (fun J => Connected S J ∧ J.card ≤ s)).filter
            fun J => J.card = 2 ∧ (boundary S J).card < b) = ∅ :=
        filter_false_of_mem fun J hJ h => hb3 (hbad J hJ h).1
      rw [e, card_empty, Nat.cast_zero, zero_mul]
      positivity
  calc _ ≤ _ := step1
    _ ≤ _ := sum_le_sum hJb
    _ = _ := sum_add_distrib
    _ ≤ 2 * (2 * L) ^ 7 * n * q ^ b + n * q ^ b := add_le_add hgoodsum hbadsum
    _ = (2 * (2 * L) ^ 7 + 1) * n * q ^ b := by ring

end

theorem boundary_weight (b : ℕ) (hb : 3 ≤ b) (α : ℝ) (hα : 0 < α) (γ : ℝ) :
    ∃ q₀ C : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ 0 < C ∧
      WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
        Expanding S ⌊γ * n⌋₊ ((b : ℝ) - 9 / 4) → ∀ q : ℝ, 1 / Real.sqrt n ≤ q → q ≤ q₀ →
          LayerDeletion.weight (boundaryFamily S ⌊γ * n⌋₊) q ≤ C * n * q ^ b := by
  have ha := one_le_rate (b := b) (le_max_left 1 α) (by omega)
  have hL : 1 ≤ 2 * (Real.exp 1 * max 1 α * b ^ 2) := by linarith
  have h2L : 1 ≤ 2 * (2 * (Real.exp 1 * max 1 α * b ^ 2)) := by linarith
  have hq₁ : 1 / (2 * (2 * (Real.exp 1 * max 1 α * b ^ 2))) ^ 4 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ h2L
  refine ⟨1 / (2 * (2 * (Real.exp 1 * max 1 α * b ^ 2))) ^ 4,
    2 * (2 * (2 * (Real.exp 1 * max 1 α * b ^ 2))) ^ 7 + 1, by positivity, hq₁,
    by positivity, ?_⟩
  have hA := connectedCount_whp b (by omega) α hα
  have hB := pairCount_whp b (by omega) α hα
  refine WithHighProb.mono (WithHighProb.and hA hB) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rintro S ⟨hX, hD⟩ hexp q hq hq0
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hqpos : 0 ≤ q := le_trans (by positivity) hq
  have hq1 : q ≤ 1 := hq0.trans hq₁
  have hqb : q ^ b ≤ q := pow_le_of_le_one hqpos hq1 (by omega)
  have hLq : (2 * (2 * (Real.exp 1 * max 1 α * b ^ 2))) ^ 4 * q ^ b ≤ 1 := by
    calc (2 * (2 * (Real.exp 1 * max 1 α * b ^ 2))) ^ 4 * q ^ b ≤
        (2 * (2 * (Real.exp 1 * max 1 α * b ^ 2))) ^ 4 *
          (1 / (2 * (2 * (Real.exp 1 * max 1 α * b ^ 2))) ^ 4) := by
          gcongr
          exact hqb.trans hq0
      _ = 1 := by field_simp
  exact weight_le hb hn hexp hL hX hD hq hq1 hLq

theorem random_scopes (b : ℕ) (hb : 3 ≤ b) (α : ℝ) (hα : 0 < α) :
    ∃ γ q₀ C : ℝ, 0 < γ ∧ γ * b ≤ 1 ∧ 0 < q₀ ∧ q₀ ≤ 1 ∧ 0 < C ∧
      WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
        Expanding S ⌊γ * n⌋₊ ((b : ℝ) - 9 / 4) ∧ ∀ q : ℝ, 1 / Real.sqrt n ≤ q → q ≤ q₀ →
          LayerDeletion.weight (boundaryFamily S ⌊γ * n⌋₊) q ≤ C * n * q ^ b := by
  obtain ⟨γ, hγ, hγb, hexp⟩ := expansion b hb α hα
  obtain ⟨q₀, C, hq₀, hq₁, hC, hw⟩ := boundary_weight b hb α hα γ
  exact ⟨γ, q₀, C, hγ, hγb, hq₀, hq₁, hC,
    WithHighProb.mono (WithHighProb.and hexp hw)
      (Eventually.of_forall fun n S h => ⟨h.1, h.2 h.1⟩)⟩

end B0014
