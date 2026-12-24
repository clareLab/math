module

public import B0093.DecisionTrees
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0093

open Finset DecisionTree

variable {I S : Type} [DecidableEq I]

theorem exists_unqueried_mem {d q r : ℕ} {c : Finset I → S} {p : S → Finset I → DecisionTree I}
    (hp : DecidesWithProbes d q r c p) (hqd : q < d) {W E : Finset I} (hW : W.card = d)
    (hEW : Disjoint E W) :
    ∃ i ∈ W, i ∉ (p (c E) W).queried (charVec E) ∧
      ∀ G : Finset I, (∀ x ∈ (p (c E) W).queried (charVec E), (x ∈ G ↔ x ∈ E)) → i ∈ G →
        c G ≠ c E := by
  obtain ⟨h1, h2, -⟩ := hp W hW E
  set T := p (c E) W
  have hex : (W \ T.queried (charVec E)).Nonempty := by
    apply nonempty_of_ne_empty
    intro h0
    have := card_sdiff_add_card_inter W (T.queried (charVec E))
    rw [h0, card_empty, zero_add] at this
    omega
  obtain ⟨i, hi⟩ := hex
  obtain ⟨hiW, hiQ⟩ := mem_sdiff.mp hi
  refine ⟨i, hiW, hiQ, fun G hG hiG hc => ?_⟩
  obtain ⟨g1, -, -⟩ := hp W hW G
  rw [hc] at g1
  have hagree : ∀ x ∈ T.queried (charVec E), charVec E x = charVec G x := by
    intro x hx
    simp [charVec, (hG x hx).symm]
  have := (T.eval_eq_of_agree hagree).1
  rw [g1, h1] at this
  have hdis : Disjoint G W := by simpa [hEW] using this
  exact disjoint_left.mp hdis hiG hiW

theorem twoStateProbeBound [Fintype I] [Fintype S] (d q r : ℕ) (c : Finset I → S)
    (p : S → Finset I → DecisionTree I) (hp : DecidesWithProbes d q r c p)
    (hS : Fintype.card S ≤ 2) (hqd : q < d) (W : Finset I) (hW : W.card = d) :
    Fintype.card I ≤ ((p (c ∅) W).queried (charVec ∅)).card + d ∧
      Fintype.card I ≤ ((p (c ∅) W).queried (charVec ∅) \ W).card + q + d ∧
      Fintype.card I ≤ r + q + d := by
  obtain ⟨-, hq, hr⟩ := hp W hW ∅
  set A := (p (c ∅) W).queried (charVec ∅) with hAdef
  have hsplit := card_sdiff_add_card_inter A W
  have hAW : (A ∩ W).card ≤ q := by rw [inter_comm]; exact hq
  have hmain : Fintype.card I ≤ A.card + d := by
    classical
    by_contra hlt
    rw [not_le, hAdef] at hlt
    obtain ⟨i, hiW, hiA, hi⟩ := exists_unqueried_mem hp hqd hW (disjoint_empty_left W)
    set V := (univ \ A).erase i
    have hV : d ≤ V.card := by
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, hiA⟩), card_sdiff_of_subset
        (subset_univ _), card_univ]
      omega
    obtain ⟨Z, hZV, hZc⟩ := exists_subset_card_eq (s := V) (n := d) hV
    have hiZ : i ∉ Z := fun h => notMem_erase i _ (hZV h)
    have hiZd : Disjoint {i} Z := disjoint_singleton_left.mpr hiZ
    obtain ⟨j, hjZ, hjA', hj⟩ := exists_unqueried_mem hp hqd hZc hiZd
    have hjV := hZV hjZ
    have hjA : j ∉ A := (mem_sdiff.mp (mem_of_mem_erase hjV)).2
    have hji : j ≠ i := ne_of_mem_erase hjV
    have hA_i : c {i} ≠ c ∅ := hi {i} (fun x hx => by
      simp only [mem_singleton, notMem_empty, iff_false]
      rintro rfl
      exact hiA hx) (mem_singleton_self i)
    have hA_ij : c {i, j} ≠ c ∅ := hi {i, j} (fun x hx => by
      simp only [mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro (rfl | rfl)
      · exact hiA hx
      · exact hjA hx) (mem_insert_self _ _)
    have hB : c {i, j} ≠ c {i} := hj {i, j} (fun x hx => by
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · rfl
        · exact absurd hx hjA'
      · intro h
        exact Or.inl h) (by simp)
    have h3 : Fintype.card S ≥ 3 := by
      have : ({c ∅, c {i}, c {i, j}} : Finset S).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simpa using hB.symm
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hA_i.symm, hA_ij.symm⟩
      rw [← this]
      exact card_le_univ _
    omega
  refine ⟨hmain, by omega, by omega⟩

def AgreeOutside (𝓕 : Finset (Finset I)) (U : Finset I) : Prop :=
  ∀ E ∈ 𝓕, ∀ E' ∈ 𝓕, E \ U = E' \ U

theorem card_le_of_agreeOutside {𝓕 : Finset (Finset I)} {U : Finset I} (h : AgreeOutside 𝓕 U) :
    𝓕.card ≤ 2 ^ U.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun E => E ∩ U)
  · intro E _
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
    exact inter_subset_right
  · intro E hE E' hE' heq
    simp only at heq
    rw [← sdiff_union_inter E U, ← sdiff_union_inter E' U, heq, h E hE E' hE']

theorem agreeOutside_mono {𝓕 𝓖 : Finset (Finset I)} {U : Finset I} (h : AgreeOutside 𝓕 U)
    (h𝓖 : 𝓖 ⊆ 𝓕) : AgreeOutside 𝓖 U := fun E hE E' hE' => h E (h𝓖 hE) E' (h𝓖 hE')

theorem card_le_of_missing_pattern {𝓕 : Finset (Finset I)} {U W X₀ : Finset I} (α β : ℕ)
    (h𝓕 : AgreeOutside 𝓕 U) (hWU : W ⊆ U) (hX₀ : X₀ ⊆ W) (hmiss : ∀ E ∈ 𝓕, E ∩ W ≠ X₀)
    (hsub : ∀ 𝓖 ⊆ 𝓕, AgreeOutside 𝓖 (U \ W) → α * 𝓖.card ≤ β * 2 ^ (U \ W).card) :
    2 ^ W.card * α * 𝓕.card ≤ (2 ^ W.card - 1) * β * 2 ^ U.card := by
  have hfib := card_eq_sum_card_fiberwise (f := fun E => E ∩ W) (s := 𝓕)
    (t := W.powerset.erase X₀) (by
      intro E hE
      exact mem_erase.mpr ⟨hmiss E hE, mem_powerset.mpr inter_subset_right⟩)
  have hclass : ∀ X ∈ W.powerset.erase X₀,
      α * (𝓕.filter fun E => E ∩ W = X).card ≤ β * 2 ^ (U \ W).card := by
    intro X _
    apply hsub _ (filter_subset _ _)
    intro E hE E' hE'
    obtain ⟨hE1, hE2⟩ := mem_filter.mp hE
    obtain ⟨hE'1, hE'2⟩ := mem_filter.mp hE'
    have hpin := h𝓕 E hE1 E' hE'1
    ext x
    simp only [mem_sdiff, not_and, not_not]
    by_cases hxU : x ∈ U
    · by_cases hxW : x ∈ W
      · have h1 : x ∈ E ↔ x ∈ E ∩ W := by simp [hxW]
        have h2 : x ∈ E' ↔ x ∈ E' ∩ W := by simp [hxW]
        rw [h1, h2, hE2, hE'2]
      · simp [hxU, hxW]
    · have := congrArg (fun F => x ∈ F) hpin
      simp only [mem_sdiff, hxU, not_false_eq_true, and_true, eq_iff_iff] at this
      simp [hxU, this]
  have hsum : α * 𝓕.card ≤ (2 ^ W.card - 1) * (β * 2 ^ (U \ W).card) := by
    rw [hfib, mul_sum]
    calc ∑ X ∈ W.powerset.erase X₀, α * (𝓕.filter fun E => E ∩ W = X).card
        ≤ ∑ _X ∈ W.powerset.erase X₀, β * 2 ^ (U \ W).card := sum_le_sum hclass
      _ = _ := by
        rw [sum_const_nat (fun _ _ => rfl), card_erase_of_mem (mem_powerset.mpr hX₀), card_powerset]
  have hU : 2 ^ U.card = 2 ^ (U \ W).card * 2 ^ W.card := by
    rw [← pow_add, card_sdiff_of_subset hWU, Nat.sub_add_cancel (card_le_card hWU)]
  rw [hU]
  calc 2 ^ W.card * α * 𝓕.card = 2 ^ W.card * (α * 𝓕.card) := by ring
    _ ≤ 2 ^ W.card * ((2 ^ W.card - 1) * (β * 2 ^ (U \ W).card)) :=
        Nat.mul_le_mul_left _ hsum
    _ = _ := by ring

theorem exists_restriction_of_tree (T : DecisionTree I) (W : Finset I) (α β : ℕ) :
    ∀ (𝓕 : Finset (Finset I)) (U Z : Finset I) (r : ℕ), AgreeOutside 𝓕 U → W ⊆ U → Z ⊆ W →
      β * 2 ^ U.card < α * 𝓕.card →
      (∀ E ∈ 𝓕, Disjoint E Z → T.eval (charVec E) = decide (Disjoint E W) ∧
        (Z ∪ (W ∩ T.queried (charVec E))).card < W.card ∧
        ((T.queried (charVec E) \ W) ∩ U).card ≤ r) →
      ∃ (V : Finset I) (𝓖 : Finset (Finset I)) (X₀ : Finset I), W ⊆ V ∧ V ⊆ U ∧
        U.card ≤ V.card + r ∧ 𝓖 ⊆ 𝓕 ∧ AgreeOutside 𝓖 V ∧ β * 2 ^ V.card < α * 𝓖.card ∧
        X₀ ⊆ W ∧ ∀ E ∈ 𝓖, E ∩ W ≠ X₀ := by
  induction T with
  | leaf y =>
    intro 𝓕 U Z r h𝓕 hWU hZW hbig hT
    by_cases hex : ∃ E ∈ 𝓕, Disjoint E W
    · obtain ⟨E, hE, hEW⟩ := hex
      obtain ⟨hy, hZc, -⟩ := hT E hE (disjoint_of_subset_right hZW hEW)
      simp only [eval, queried, inter_empty, union_empty] at hy hZc
      rw [decide_eq_true hEW] at hy
      obtain ⟨i, hi⟩ : (W \ Z).Nonempty := by
        apply nonempty_of_ne_empty
        intro h0
        have := card_le_card (sdiff_eq_empty_iff_subset.mp h0)
        omega
      obtain ⟨hiW, hiZ⟩ := mem_sdiff.mp hi
      refine ⟨U, 𝓕, {i}, hWU, subset_rfl, by omega, subset_rfl, h𝓕, hbig,
        singleton_subset_iff.mpr hiW, fun G hG hGW => ?_⟩
      have hGZ : Disjoint G Z := by
        rw [disjoint_left]
        intro x hxG hxZ
        have : x ∈ G ∩ W := mem_inter.mpr ⟨hxG, hZW hxZ⟩
        rw [hGW, mem_singleton] at this
        exact hiZ (this ▸ hxZ)
      have := (hT G hG hGZ).1
      simp only [eval] at this
      rw [hy] at this
      have hiG : i ∈ G ∩ W := by rw [hGW]; exact mem_singleton_self i
      have hdis := of_decide_eq_true this.symm
      exact disjoint_left.mp hdis (mem_inter.mp hiG).1 hiW
    · simp only [not_exists, not_and] at hex
      refine ⟨U, 𝓕, ∅, hWU, subset_rfl, by omega, subset_rfl, h𝓕, hbig, empty_subset _,
        fun E hE h0 => hex E hE (disjoint_iff_inter_eq_empty.mpr h0)⟩
  | node i next ih =>
    intro 𝓕 U Z r h𝓕 hWU hZW hbig hT
    by_cases hiW : i ∈ W
    · obtain ⟨V, 𝓖, X₀, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih false 𝓕 U (insert i Z) r h𝓕 hWU
        (insert_subset hiW hZW) hbig (by
          intro E hE hEZ
          have hiE : i ∉ E := fun h => disjoint_left.mp hEZ h (mem_insert_self _ _)
          have hEZ' : Disjoint E Z := disjoint_of_subset_right (subset_insert _ _) hEZ
          obtain ⟨g1, g2, g3⟩ := hT E hE hEZ'
          have hx : charVec E i = false := by simp [charVec, hiE]
          simp only [eval, queried, hx] at g1 g2 g3
          refine ⟨g1, lt_of_le_of_lt (card_le_card ?_) g2, le_trans (card_le_card ?_) g3⟩
          · intro x hx
            simp only [mem_union, mem_insert, mem_inter] at hx ⊢
            rcases hx with (rfl | hx) | ⟨hx1, hx2⟩
            · exact Or.inr ⟨hiW, Or.inl rfl⟩
            · exact Or.inl hx
            · exact Or.inr ⟨hx1, Or.inr hx2⟩
          · intro x hx
            simp only [mem_inter, mem_sdiff, mem_insert] at hx ⊢
            tauto)
      exact ⟨V, 𝓖, X₀, h1, h2, h3, h4, h5, h6, h7, h8⟩
    by_cases hiU : i ∈ U
    · by_cases hex : ∃ E ∈ 𝓕, Disjoint E Z
      · obtain ⟨E0, hE0, hE0Z⟩ := hex
        have hr : 1 ≤ r := by
          have := (hT E0 hE0 hE0Z).2.2
          have hmem : i ∈ ((node i next).queried (charVec E0) \ W) ∩ U := by
            simp [queried, hiW, hiU]
          have := card_pos.mpr ⟨i, hmem⟩
          omega
        have hsplit := card_filter_add_card_filter_not (s := 𝓕) (fun E => i ∈ E)
        obtain ⟨b, hb⟩ : ∃ b : Bool, 𝓕.card ≤ 2 * (𝓕.filter fun E => decide (i ∈ E) = b).card := by
          by_cases h : (𝓕.filter fun E => i ∈ E).card ≥ (𝓕.filter fun E => ¬i ∈ E).card
          · refine ⟨true, ?_⟩
            simp only [decide_eq_true_eq]
            omega
          · refine ⟨false, ?_⟩
            simp only [decide_eq_false_iff_not]
            omega
        set 𝓕b := 𝓕.filter fun E => decide (i ∈ E) = b
        have hpin : AgreeOutside 𝓕b (U.erase i) := by
          intro E hE E' hE'
          obtain ⟨hE1, hE2⟩ := mem_filter.mp hE
          obtain ⟨hE'1, hE'2⟩ := mem_filter.mp hE'
          have hp := h𝓕 E hE1 E' hE'1
          ext x
          by_cases hxi : x = i
          · subst hxi
            have : (x ∈ E) ↔ (x ∈ E') := by
              rw [← decide_eq_decide, hE2, hE'2]
            simp [this]
          · have := congrArg (fun F => x ∈ F) hp
            simp only [mem_sdiff, eq_iff_iff] at this
            simp [mem_sdiff, mem_erase, hxi, this]
        have hUc : U.card = (U.erase i).card + 1 := (card_erase_add_one hiU).symm
        have hbig' : β * 2 ^ (U.erase i).card < α * 𝓕b.card := by
          rw [hUc, pow_succ] at hbig
          have : α * 𝓕.card ≤ 2 * (α * 𝓕b.card) := by
            calc α * 𝓕.card ≤ α * (2 * 𝓕b.card) := Nat.mul_le_mul_left _ hb
              _ = 2 * (α * 𝓕b.card) := by ring
          nlinarith
        have hWU' : W ⊆ U.erase i := fun x hx => mem_erase.mpr ⟨fun h => hiW (h ▸ hx), hWU hx⟩
        obtain ⟨V, 𝓖, X₀, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih b 𝓕b (U.erase i) Z (r - 1) hpin hWU'
          hZW hbig' (by
            intro E hE hEZ
            obtain ⟨hE1, hE2⟩ := mem_filter.mp hE
            obtain ⟨g1, g2, g3⟩ := hT E hE1 hEZ
            have hx : charVec E i = b := hE2
            simp only [eval, queried, hx] at g1 g2 g3
            refine ⟨g1, lt_of_le_of_lt (card_le_card ?_) g2, ?_⟩
            · intro x hx
              simp only [mem_union, mem_insert, mem_inter] at hx ⊢
              tauto
            · have hsub : insert i (((next b).queried (charVec E) \ W) ∩ U.erase i) ⊆
                  (insert i ((next b).queried (charVec E)) \ W) ∩ U := by
                intro x hx
                simp only [mem_insert, mem_inter, mem_sdiff, mem_erase] at hx ⊢
                rcases hx with rfl | hx
                · exact ⟨⟨Or.inl rfl, hiW⟩, hiU⟩
                · exact ⟨⟨Or.inr hx.1.1, hx.1.2⟩, hx.2.2⟩
              have hnot : i ∉ ((next b).queried (charVec E) \ W) ∩ U.erase i := by
                simp
              have := card_le_card hsub
              rw [card_insert_of_notMem hnot] at this
              omega)
        exact ⟨V, 𝓖, X₀, h1, h2.trans (erase_subset _ _), by omega, h4.trans (filter_subset _ _),
          h5, h6, h7, h8⟩
      · simp only [not_exists, not_and] at hex
        refine ⟨U, 𝓕, ∅, hWU, subset_rfl, by omega, subset_rfl, h𝓕, hbig, empty_subset _,
          fun E hE h0 => ?_⟩
        apply hex E hE
        rw [disjoint_iff_inter_eq_empty]
        apply eq_empty_of_forall_notMem
        intro x hx
        have : x ∈ E ∩ W := mem_inter.mpr ⟨(mem_inter.mp hx).1, hZW (mem_inter.mp hx).2⟩
        rw [h0] at this
        exact notMem_empty x this
    · have hne : 𝓕.Nonempty := by
        apply nonempty_of_ne_empty
        intro h0
        rw [h0, card_empty, mul_zero] at hbig
        omega
      obtain ⟨E1, hE1⟩ := hne
      have hsame : ∀ E ∈ 𝓕, charVec E i = charVec E1 i := by
        intro E hE
        have := congrArg (fun F => i ∈ F) (h𝓕 E hE E1 hE1)
        simp only [mem_sdiff, hiU, not_false_eq_true, and_true, eq_iff_iff] at this
        simp [charVec, this]
      obtain ⟨V, 𝓖, X₀, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih (charVec E1 i) 𝓕 U Z r h𝓕 hWU hZW
        hbig (by
          intro E hE hEZ
          obtain ⟨g1, g2, g3⟩ := hT E hE hEZ
          simp only [eval, queried, hsame E hE] at g1 g2 g3
          refine ⟨g1, lt_of_le_of_lt (card_le_card ?_) g2, le_trans (card_le_card ?_) g3⟩
          · intro x hx
            simp only [mem_union, mem_insert, mem_inter] at hx ⊢
            tauto
          · intro x hx
            simp only [mem_inter, mem_sdiff, mem_insert] at hx ⊢
            tauto)
      exact ⟨V, 𝓖, X₀, h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem pow_mul_card_le_of_agreeOutside {d q r : ℕ} {c : Finset I → S}
    {p : S → Finset I → DecisionTree I} (hp : DecidesWithProbes d q r c p) (hqd : q < d) (s : S)
    (t : ℕ) :
    ∀ (𝓕 : Finset (Finset I)) (U : Finset I), AgreeOutside 𝓕 U → (∀ E ∈ 𝓕, c E = s) →
      t * (d + r) ≤ U.card + r → (2 ^ d) ^ t * 𝓕.card ≤ (2 ^ d - 1) ^ t * 2 ^ U.card := by
  induction t with
  | zero =>
    intro 𝓕 U h𝓕 _ _
    simpa using card_le_of_agreeOutside h𝓕
  | succ t ih =>
    intro 𝓕 U h𝓕 hs ht
    by_contra hlt
    rw [not_le] at hlt
    have hUd : d ≤ U.card := by
      have : (t + 1) * (d + r) = t * (d + r) + (d + r) := by ring
      omega
    obtain ⟨W, hWU, hWc⟩ := exists_subset_card_eq (s := U) (n := d) hUd
    obtain ⟨V, 𝓖, X₀, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      exists_restriction_of_tree (p s W) W ((2 ^ d) ^ (t + 1)) ((2 ^ d - 1) ^ (t + 1)) 𝓕 U ∅ r
        h𝓕 hWU (empty_subset _) hlt (by
          intro E hE _
          obtain ⟨g1, g2, g3⟩ := hp W hWc E
          rw [hs E hE] at g1 g2 g3
          refine ⟨g1, ?_, le_trans (card_le_card inter_subset_left) g3⟩
          rw [empty_union, hWc]
          omega)
    have hVW : (V \ W).card = V.card - d := by rw [card_sdiff_of_subset h1, hWc]
    have hVd : d ≤ V.card := hWc ▸ card_le_card h1
    have key := card_le_of_missing_pattern ((2 ^ d) ^ t) ((2 ^ d - 1) ^ t) h5 h1 h7 h8 (by
      intro 𝓖' h𝓖' hpin
      apply ih 𝓖' (V \ W) hpin (fun E hE => hs E (h4 (h𝓖' hE)))
      rw [hVW]
      have : (t + 1) * (d + r) = t * (d + r) + (d + r) := by ring
      omega)
    rw [hWc] at key
    have e1 : (2 ^ d) ^ (t + 1) * 𝓖.card = 2 ^ d * (2 ^ d) ^ t * 𝓖.card := by ring
    have e2 : (2 ^ d - 1) ^ (t + 1) * 2 ^ V.card = (2 ^ d - 1) * (2 ^ d - 1) ^ t * 2 ^ V.card := by
      ring
    rw [e1, e2] at h6
    exact absurd key (not_le.mpr h6)

theorem probeLimitedIndexSize_bound [Fintype I] [Fintype S] (d q r t : ℕ) (c : Finset I → S)
    (p : S → Finset I → DecisionTree I) (hp : DecidesWithProbes d q r c p) (hqd : q < d)
    (ht : t * (d + r) ≤ Fintype.card I + r) :
    (2 ^ d) ^ t ≤ Fintype.card S * (2 ^ d - 1) ^ t := by
  classical
  have hclass : ∀ s : S, (2 ^ d) ^ t * ((univ : Finset (Finset I)).filter fun E => c E = s).card
      ≤ (2 ^ d - 1) ^ t * 2 ^ Fintype.card I := by
    intro s
    have := pow_mul_card_le_of_agreeOutside hp hqd s t
      ((univ : Finset (Finset I)).filter fun E => c E = s) univ
      (fun E _ E' _ => by
      rw [sdiff_eq_empty_iff_subset.mpr (subset_univ E),
        sdiff_eq_empty_iff_subset.mpr (subset_univ E')]) (fun E hE =>
      (mem_filter.mp hE).2) (by rw [card_univ]; exact ht)
    rwa [card_univ] at this
  have hsum : ∑ s : S, ((univ : Finset (Finset I)).filter fun E => c E = s).card =
      2 ^ Fintype.card I := by
    rw [← card_eq_sum_card_fiberwise (fun E _ => mem_univ (c E)), card_univ, Fintype.card_finset]
  have htot : (2 ^ d) ^ t * 2 ^ Fintype.card I ≤
      Fintype.card S * ((2 ^ d - 1) ^ t * 2 ^ Fintype.card I) := by
    calc (2 ^ d) ^ t * 2 ^ Fintype.card I
        = ∑ s : S, (2 ^ d) ^ t * ((univ : Finset (Finset I)).filter fun E => c E = s).card := by
          rw [← mul_sum, hsum]
      _ ≤ ∑ _s : S, (2 ^ d - 1) ^ t * 2 ^ Fintype.card I := sum_le_sum fun s _ => hclass s
      _ = _ := by rw [sum_const_nat (fun _ _ => rfl), card_univ]
  have hpos : 0 < 2 ^ Fintype.card I := by positivity
  rw [← mul_assoc] at htot
  exact Nat.le_of_mul_le_mul_right htot hpos

end B0093
