module

public import B0014.Defs

@[expose] public section

namespace B0014

open Finset Filter Topology Statements

theorem natCard_subtype_eq {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Nat.card {a // P a} = (univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem natCard_le_of_imp {α : Type} [Finite α] {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    Nat.card {a // P a} ≤ Nat.card {a // Q a} := by
  classical
  have := Fintype.ofFinite α
  rw [natCard_subtype_eq, natCard_subtype_eq]
  refine card_le_card fun a ha => ?_
  rw [mem_filter] at ha ⊢
  exact ⟨ha.1, h a ha.2⟩

theorem natCard_add_not {α : Type} [Finite α] (P : α → Prop) :
    Nat.card {a // P a} + Nat.card {a // ¬ P a} = Nat.card α := by
  classical
  have := Fintype.ofFinite α
  rw [natCard_subtype_eq, natCard_subtype_eq, Nat.card_eq_fintype_card, ← card_univ]
  convert card_filter_add_card_filter_not (s := univ) P

theorem natCard_and {α : Type} [Finite α] (P Q : α → Prop) :
    Nat.card {a // P a} + Nat.card {a // Q a} ≤ Nat.card α + Nat.card {a // P a ∧ Q a} := by
  classical
  have := Fintype.ofFinite α
  rw [natCard_subtype_eq, natCard_subtype_eq, natCard_subtype_eq, Nat.card_eq_fintype_card,
    ← card_univ, ← card_union_add_card_inter]
  refine Nat.add_le_add (card_le_card (subset_univ _)) (card_le_card fun a ha => ?_)
  rw [mem_inter, mem_filter, mem_filter] at ha
  exact mem_filter.2 ⟨ha.1.1, ha.1.2, ha.2.2⟩

open Classical

variable {Ω : ℕ → Type} {E E' : ∀ n, Ω n → Prop}

theorem WithHighProb.mono [∀ n, Finite (Ω n)] (h : WithHighProb Ω E)
    (hE : ∀ᶠ n in atTop, ∀ ω, E n ω → E' n ω) : WithHighProb Ω E' := by
  obtain ⟨ε, hε, hb⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hE
  refine ⟨fun n => if N ≤ n then ε n else 1, ?_, fun n => ?_⟩
  · refine hε.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (ite_eq_left hn).symm
  · dsimp only
    split_ifs with hn
    · exact (hb n).trans (by exact_mod_cast natCard_le_of_imp (hN n hn))
    · rw [sub_self, zero_mul]
      exact Nat.cast_nonneg _

theorem WithHighProb.and [∀ n, Finite (Ω n)] (h : WithHighProb Ω E) (h' : WithHighProb Ω E') :
    WithHighProb Ω fun n ω => E n ω ∧ E' n ω := by
  obtain ⟨ε, hε, hb⟩ := h
  obtain ⟨ε', hε', hb'⟩ := h'
  refine ⟨fun n => ε n + ε' n, by simpa using hε.add hε', fun n => ?_⟩
  have h1 := hb n
  have h2 := hb' n
  have h3 : (Nat.card {ω // E n ω} : ℝ) + Nat.card {ω // E' n ω} ≤
      Nat.card (Ω n) + Nat.card {ω // E n ω ∧ E' n ω} := by
    exact_mod_cast natCard_and (E n) (E' n)
  linarith

theorem withHighProb_of_bad [∀ n, Finite (Ω n)] (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, (Nat.card {ω // ¬ E n ω} : ℝ) ≤ δ n * Nat.card (Ω n)) :
    WithHighProb Ω E := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨fun n => if N ≤ n then δ n else 1, ?_, fun n => ?_⟩
  · refine hδ.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (ite_eq_left hn).symm
  · dsimp only
    split_ifs with hn
    · have h1 := hN n hn
      have h2 : (Nat.card {ω // E n ω} : ℝ) + Nat.card {ω // ¬ E n ω} = Nat.card (Ω n) := by
        exact_mod_cast natCard_add_not (E n)
      linarith
    · rw [sub_self, zero_mul]
      exact Nat.cast_nonneg _

theorem card_scopes (n b m : ℕ) : Nat.card (Scopes n b m) = n.choose b ^ m := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_finset_len, Fintype.card_fin,
    Fintype.card_fin]

theorem card_scope_subset {n b : ℕ} (U : Finset (Fin n)) :
    ((univ : Finset {s : Finset (Fin n) // s.card = b}).filter fun s => s.1 ⊆ U).card =
      U.card.choose b := by
  rw [← card_powersetCard b U]
  refine card_bij (fun s _ => s.1) ?_ ?_ ?_
  · intro s hs
    rw [mem_filter] at hs
    exact mem_powersetCard.2 ⟨hs.2, s.2⟩
  · intro s _ t _ h
    exact Subtype.ext h
  · intro t ht
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 ht
    exact ⟨⟨t, h2⟩, mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩

theorem choose_mul_pow_le {n u : ℕ} (hu : u ≤ n) (b : ℕ) :
    u.choose b * n ^ b ≤ n.choose b * u ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have key : (u - b) * n ≤ (n - b) * u := by
      rw [Nat.sub_mul, Nat.sub_mul, mul_comm n u]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left b hu) _
    have h1 := Nat.choose_succ_right_eq u b
    have h2 := Nat.choose_succ_right_eq n b
    have h3 : (u.choose (b + 1) * n ^ (b + 1)) * (b + 1) ≤
        (n.choose (b + 1) * u ^ (b + 1)) * (b + 1) := by
      calc (u.choose (b + 1) * n ^ (b + 1)) * (b + 1)
          = (u.choose (b + 1) * (b + 1)) * n ^ b * n := by ring
        _ = (u.choose b * (u - b)) * n ^ b * n := by rw [h1]
        _ = (u.choose b * n ^ b) * ((u - b) * n) := by ring
        _ ≤ (n.choose b * u ^ b) * ((n - b) * u) := Nat.mul_le_mul ih key
        _ = (n.choose b * (n - b)) * u ^ b * u := by ring
        _ = (n.choose (b + 1) * (b + 1)) * u ^ b * u := by rw [h2]
        _ = (n.choose (b + 1) * u ^ (b + 1)) * (b + 1) := by ring
    exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos b)

theorem choose_div_choose_le {n u b : ℕ} (hu : u ≤ n) :
    (u.choose b : ℝ) / n.choose b ≤ ((u : ℝ) / n) ^ b := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hu0 : u = 0 := by omega
    subst hu0
    rcases b with _ | b <;> simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos (n.choose b) with hc | hc
  · rw [hc, Nat.cast_zero, div_zero]
    positivity
  have hc' : (0 : ℝ) < n.choose b := by exact_mod_cast hc
  rw [div_pow, div_le_div_iff₀ hc' (pow_pos hn' b), mul_comm _ (n.choose b : ℝ)]
  exact_mod_cast choose_mul_pow_le hu b

theorem mul_choose_sub_le (n b : ℕ) : n * (n.choose b - (n - 1).choose b) ≤ b * n.choose b := by
  rcases n with _ | n
  · simp
  rcases b with _ | b
  · simp
  have h1 : (n + 1).choose (b + 1) = n.choose b + n.choose (b + 1) := Nat.choose_succ_succ n b
  have h2 : (n + 1) * n.choose b = (n + 1).choose (b + 1) * (b + 1) :=
    Nat.add_one_mul_choose_eq n b
  have h3 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [h3, h1, Nat.add_sub_cancel, h2, ← h1]
  exact (Nat.mul_comm _ _).le

theorem card_scope_mem {n b : ℕ} (v : Fin n) :
    ((univ : Finset {s : Finset (Fin n) // s.card = b}).filter fun s => v ∈ s.1).card =
      n.choose b - (n - 1).choose b := by
  have h1 := card_scope_subset (b := b) (univ.erase v)
  have h2 := card_scope_subset (b := b) (univ : Finset (Fin n))
  rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at h1
  rw [card_univ, Fintype.card_fin] at h2
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset {s : Finset (Fin n) //
    s.card = b})) fun s => s.1 ⊆ univ.erase v
  have h4 : ((univ : Finset {s : Finset (Fin n) // s.card = b}).filter fun s =>
      s.1 ⊆ (univ : Finset (Fin n))) = univ := filter_true_of_mem fun s _ => subset_univ _
  have h5 : ((univ : Finset {s : Finset (Fin n) // s.card = b}).filter fun s =>
      ¬ s.1 ⊆ univ.erase v) = (univ.filter fun s => v ∈ s.1) := by
    refine filter_congr fun s _ => ?_
    constructor
    · intro hs
      by_contra hv
      exact hs fun x hx => mem_erase.2 ⟨fun hxv => hv (hxv ▸ hx), mem_univ x⟩
    · intro hv hs
      exact (notMem_erase v univ) (hs hv)
  rw [h4] at h2
  rw [h5, h1, h2] at h3
  omega

theorem card_scope_meets {n b : ℕ} (V : Finset (Fin n)) :
    (((univ : Finset {s : Finset (Fin n) // s.card = b}).filter
      fun s => (s.1 ∩ V).Nonempty).card : ℝ) ≤ b * V.card / n * n.choose b := by
  have hsub : ((univ : Finset {s : Finset (Fin n) // s.card = b}).filter
      fun s => (s.1 ∩ V).Nonempty) ⊆
        V.biUnion fun v => (univ : Finset {s : Finset (Fin n) // s.card = b}).filter
          fun s => v ∈ s.1 := by
    intro s hs
    rw [mem_filter] at hs
    obtain ⟨v, hv⟩ := hs.2
    rw [mem_inter] at hv
    exact mem_biUnion.2 ⟨v, hv.2, mem_filter.2 ⟨mem_univ _, hv.1⟩⟩
  have hle := (card_le_card hsub).trans card_biUnion_le
  rw [sum_congr rfl fun v _ => card_scope_mem (b := b) v, sum_const, smul_eq_mul] at hle
  have key := mul_choose_sub_le n b
  generalize n.choose b - (n - 1).choose b = c at hle key
  have hle' : (((univ : Finset {s : Finset (Fin n) // s.card = b}).filter
      fun s => (s.1 ∩ V).Nonempty).card : ℝ) ≤ V.card * c := by
    exact_mod_cast hle
  have key' : (n : ℝ) * c ≤ b * n.choose b := by exact_mod_cast key
  refine hle'.trans ?_
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hV : V.card = 0 := by
      have := card_le_univ V
      rw [Fintype.card_fin] at this
      omega
    simp [hV]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, le_div_iff₀ hn']
  have hV : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left key' hV
  linarith

theorem card_pi_indep {β : Type} [Fintype β] {m : ℕ} (I : Finset (Fin m))
    (P Q : (Fin m → β) → Prop) (hP : ∀ x y, (∀ i ∈ I, x i = y i) → (P x ↔ P y))
    (hQ : ∀ x y, (∀ i ∉ I, x i = y i) → (Q x ↔ Q y)) :
    (univ.filter fun x => P x ∧ Q x).card * Fintype.card (Fin m → β) =
      (univ.filter P).card * (univ.filter Q).card := by
  let sp : (Fin m → β) → (Fin m → β) → (Fin m → β) := fun x y i => if i ∈ I then x i else y i
  have hin : ∀ x y, ∀ i ∈ I, sp x y i = x i := fun x y i hi => ite_eq_left hi
  have hout : ∀ x y, ∀ i ∉ I, sp x y i = y i := fun x y i hi => ite_eq_right hi
  have hinv : ∀ x y, sp (sp x y) (sp y x) = x := by
    intro x y
    funext i
    by_cases hi : i ∈ I
    · rw [hin _ _ i hi, hin _ _ i hi]
    · rw [hout _ _ i hi, hout _ _ i hi]
  rw [← card_univ, ← card_product, ← card_product]
  refine card_nbij' (fun p => (sp p.1 p.2, sp p.2 p.1)) (fun p => (sp p.1 p.2, sp p.2 p.1))
    ?_ ?_ ?_ ?_
  · rintro ⟨z, w⟩ h
    simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and, and_true] at h ⊢
    exact ⟨(hP _ _ (hin z w)).2 h.1, (hQ _ _ (hout w z)).2 h.2⟩
  · rintro ⟨x, y⟩ h
    simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and, and_true] at h ⊢
    exact ⟨(hP _ _ (hin x y)).2 h.1, (hQ _ _ (hout x y)).2 h.2⟩
  · rintro ⟨z, w⟩ _
    exact Prod.ext (hinv z w) (hinv w z)
  · rintro ⟨x, y⟩ _
    exact Prod.ext (hinv x y) (hinv y x)

theorem card_pi_forall {β : Type} [Fintype β] {m : ℕ} (I : Finset (Fin m))
    (A : Fin m → Finset β) :
    (univ.filter fun x : Fin m → β => ∀ i ∈ I, x i ∈ A i).card =
      (∏ i ∈ I, (A i).card) * Fintype.card β ^ (m - I.card) := by
  have h : (univ.filter fun x : Fin m → β => ∀ i ∈ I, x i ∈ A i) =
      Fintype.piFinset fun i => if i ∈ I then A i else univ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hx i
      split_ifs with hi
      · exact hx i hi
      · exact mem_univ _
    · intro hx i hi
      have := hx i
      rwa [ite_eq_left hi] at this
  have hc : ∀ i, (if i ∈ I then A i else univ).card =
      if i ∈ I then (A i).card else Fintype.card β := by
    intro i
    by_cases hi : i ∈ I <;> simp [hi]
  have hI : (univ.filter fun i : Fin m => i ∈ I) = I := by
    ext i
    simp
  have hI' : (univ.filter fun i : Fin m => ¬ i ∈ I) = Iᶜ := by
    ext i
    simp
  rw [h, Fintype.card_piFinset]
  simp only [hc]
  rw [prod_ite, hI, hI', prod_const, card_compl, Fintype.card_fin]

theorem markov_count {Ω₀ : Type} [Fintype Ω₀] (X : Ω₀ → ℝ) (hX : ∀ ω, 0 ≤ X ω) {t : ℝ}
    (ht : 0 < t) : t * ((univ.filter fun ω => t ≤ X ω).card : ℝ) ≤ ∑ ω, X ω := by
  have _ : 0 ≤ t := ht.le
  calc t * ((univ.filter fun ω => t ≤ X ω).card : ℝ)
      = ∑ ω ∈ univ.filter (fun ω => t ≤ X ω), t := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ ω ∈ univ.filter (fun ω => t ≤ X ω), X ω :=
        sum_le_sum fun ω hω => (mem_filter.1 hω).2
    _ ≤ ∑ ω, X ω := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => hX ω

theorem chebyshev_count {Ω₀ : Type} [Fintype Ω₀] (X : Ω₀ → ℝ) {t : ℝ} (ht : 0 < t) :
    t ^ 2 * ((univ.filter fun ω =>
      t ≤ |X ω - (∑ ω', X ω') / Fintype.card Ω₀|).card : ℝ) ≤
        ∑ ω, (X ω - (∑ ω', X ω') / Fintype.card Ω₀) ^ 2 := by
  set μ := (∑ ω', X ω') / Fintype.card Ω₀
  calc t ^ 2 * ((univ.filter fun ω => t ≤ |X ω - μ|).card : ℝ)
      = ∑ ω ∈ univ.filter (fun ω => t ≤ |X ω - μ|), t ^ 2 := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ ω ∈ univ.filter (fun ω => t ≤ |X ω - μ|), (X ω - μ) ^ 2 := by
        refine sum_le_sum fun ω hω => ?_
        rw [← sq_abs (X ω - μ)]
        exact pow_le_pow_left₀ ht.le (mem_filter.1 hω).2 2
    _ ≤ ∑ ω, (X ω - μ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => sq_nonneg _

end B0014
