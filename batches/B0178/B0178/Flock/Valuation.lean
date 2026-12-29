module

public import B0178.Flock.Potential

@[expose] public section

noncomputable section

namespace B0178

open Module

variable {K α : Type} [Field K] [Fintype α] [DecidableEq α]
  {V : (α → ℤ) → Submodule K (α → K)} {r : ℕ}

omit [Fintype α] in
theorem sum_single_apply (B : Finset α) (d : α → ℤ) (e : α) :
    (∑ i ∈ B, Pi.single i (d i) : α → ℤ) e = if e ∈ B then d e else 0 := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert j B hj ih =>
    rw [Finset.sum_insert hj, Pi.add_apply, ih]
    by_cases he : e = j
    · subst he
      simp [hj]
    · simp [he]

theorem le_of_le_of_forall_add_single {f : (α → ℤ) → ℤ}
    (h : ∀ a i, f a ≤ f (a + Pi.single i 1)) {a b : α → ℤ} (hab : a ≤ b) : f a ≤ f b := by
  have hstep : ∀ (c : α → ℤ) (i : α) (n : ℕ), f c ≤ f (c + Pi.single i (n : ℤ)) := by
    intro c i n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : c + Pi.single i ((n + 1 : ℕ) : ℤ) = c + Pi.single i (n : ℤ) + Pi.single i 1 := by
        rw [add_assoc, ← Pi.single_add, Nat.cast_succ]
      rw [e]
      exact ih.trans (h _ i)
  have key : ∀ s : Finset α,
      f a ≤ f (a + ∑ i ∈ s, Pi.single i (((b i - a i).toNat : ℕ) : ℤ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, add_comm (Pi.single _ _) _, ← add_assoc]
      exact ih.trans (hstep _ j _)
  have hb : a + ∑ i ∈ Finset.univ, Pi.single i (((b i - a i).toNat : ℕ) : ℤ) = b := by
    funext e
    rw [Pi.add_apply, sum_single_apply]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [Int.toNat_of_nonneg (sub_nonneg.2 (hab e))]
    ring
  have := key Finset.univ
  rwa [hb] at this

theorem potential_add_indicator (hV : IsFlock K r V) (J : Finset α) :
    ∀ a : α → ℤ, potential V r (a + Set.indicator (↑J : Set α) 1) =
      potential V r a + projectionRank V a J := by
  induction J using Finset.induction_on with
  | empty =>
    intro a
    have h0 : Set.indicator (↑(∅ : Finset α) : Set α) (1 : α → ℤ) = 0 := by
      funext e
      simp
    rw [h0, add_zero, projectionRank_empty, Nat.cast_zero, add_zero]
  | insert i J hi ih =>
    intro a
    rw [indicator_insert hi, ← add_assoc a, ih, potential_add_single hV,
      projectionRank_insert hV hi]
    push_cast
    ring

theorem potential_add_const (hV : IsFlock K r V) (a : α → ℤ) (n : ℕ) :
    potential V r (a + fun _ => (n : ℤ)) = potential V r a + n * r := by
  induction n with
  | zero =>
    have h0 : (fun _ : α => ((0 : ℕ) : ℤ)) = 0 := by
      funext e
      simp
    rw [h0, add_zero, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    have h : (a + fun _ => ((n + 1 : ℕ) : ℤ)) =
        (a + fun _ => (n : ℤ)) + Set.indicator (↑(Finset.univ : Finset α) : Set α) 1 := by
      funext e
      simp only [Pi.add_apply, Finset.coe_univ, Set.indicator_univ, Pi.one_apply,
        Nat.cast_succ]
      ring
    rw [h, potential_add_indicator hV, ih, projectionRank_univ, hV.1]
    push_cast
    ring

theorem potential_le_add_single (hV : IsFlock K r V) (a : α → ℤ) (i : α) :
    potential V r a ≤ potential V r (a + Pi.single i 1) := by
  rw [potential_add_single hV]
  omega

theorem card_eq_of_bijective (hV : IsFlock K r V) {a : α → ℤ} {B : Finset α}
    (hB : Function.Bijective (restrictTo (V a) ↑B)) : B.card = r := by
  have := finrank_eq_ncard_of_bijective hB
  rw [hV.1, Set.ncard_coe_finset] at this
  exact this.symm

theorem bijective_add_single_pow (hV : IsFlock K r V) {B : Set α} {i : α}
    (hi : i ∈ B) (n : ℕ) : ∀ c : α → ℤ, Function.Bijective (restrictTo (V c) B) →
      Function.Bijective (restrictTo (V (c + Pi.single i (n : ℤ))) B) ∧
        potential V r (c + Pi.single i (n : ℤ)) = potential V r c + n := by
  induction n with
  | zero =>
    intro c hc
    have h0 : c + Pi.single i ((0 : ℕ) : ℤ) = c := by simp
    rw [h0]
    exact ⟨hc, by simp⟩
  | succ n ih =>
    intro c hc
    obtain ⟨h₁, h₂⟩ := ih c hc
    have e : c + Pi.single i ((n + 1 : ℕ) : ℤ) = c + Pi.single i (n : ℤ) + Pi.single i 1 := by
      rw [add_assoc, ← Pi.single_add, Nat.cast_succ]
    rw [e]
    refine ⟨bijective_restrictTo_add_single_of_mem hV hi h₁, ?_⟩
    rw [potential_add_single hV, projectionRank_singleton_of_bijective hi h₁, h₂]
    push_cast
    ring

theorem bijective_add_sum_single (hV : IsFlock K r V) {a : α → ℤ} {B : Finset α}
    (hB : Function.Bijective (restrictTo (V a) ↑B)) (d : α → ℕ) :
    ∀ s ⊆ B, Function.Bijective (restrictTo (V (a + ∑ i ∈ s, Pi.single i (d i : ℤ))) ↑B) ∧
      potential V r (a + ∑ i ∈ s, Pi.single i (d i : ℤ)) =
        potential V r a + ∑ i ∈ s, (d i : ℤ) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    have h0 : a + ∑ i ∈ (∅ : Finset α), Pi.single i (d i : ℤ) = a := by simp
    rw [h0]
    exact ⟨hB, by simp⟩
  | insert j s hj ih =>
    intro hs
    obtain ⟨h₁, h₂⟩ := ih ((Finset.subset_insert j s).trans hs)
    have hjB : j ∈ (B : Set α) := Finset.mem_coe.2 (hs (Finset.mem_insert_self j s))
    obtain ⟨h₃, h₄⟩ := bijective_add_single_pow hV hjB (d j) _ h₁
    rw [Finset.sum_insert hj, add_comm (Pi.single _ _) _, ← add_assoc, Finset.sum_insert hj]
    refine ⟨h₃, ?_⟩
    rw [h₄, h₂]
    ring

theorem potential_add_sum_le (hV : IsFlock K r V) {a : α → ℤ} {B : Finset α}
    (hB : Function.Bijective (restrictTo (V a) ↑B)) (β : α → ℤ) :
    potential V r a + ∑ i ∈ B, (β i - a i) ≤ potential V r β := by
  have hcard := card_eq_of_bijective hV hB
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ e, a e ≤ β e + n := by
    refine ⟨∑ e, (a e - β e).toNat, fun e => ?_⟩
    have h₁ : (a e - β e).toNat ≤ ∑ e, (a e - β e).toNat :=
      Finset.single_le_sum (f := fun e => (a e - β e).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ e)
    have h₂ := Int.self_le_toNat (a e - β e)
    have h₃ : ((a e - β e).toNat : ℤ) ≤ ((∑ e, (a e - β e).toNat : ℕ) : ℤ) := by
      exact_mod_cast h₁
    linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : α → ℤ, γ = β + fun _ => (n : ℤ) := ⟨_, rfl⟩
  have hγe : ∀ e, γ e = β e + n := fun e => by rw [hγ]; rfl
  obtain ⟨-, hpot⟩ := bijective_add_sum_single hV hB (fun e => (γ e - a e).toNat) B le_rfl
  have hle : a + ∑ i ∈ B, Pi.single i (((γ i - a i).toNat : ℕ) : ℤ) ≤ γ := by
    intro e
    change (a + ∑ i ∈ B, Pi.single i (((γ i - a i).toNat : ℕ) : ℤ)) e ≤ γ e
    rw [Pi.add_apply, sum_single_apply]
    have h₁ := hn e
    have h₂ := hγe e
    split_ifs
    · have h0 : 0 ≤ γ e - a e := by omega
      rw [Int.toNat_of_nonneg h0]
      omega
    · omega
  have hmono := le_of_le_of_forall_add_single (potential_le_add_single hV) hle
  have hsum : ∑ i ∈ B, (((γ i - a i).toNat : ℕ) : ℤ) = ∑ i ∈ B, (β i - a i) + n * B.card := by
    have h₁ : ∀ i ∈ B, (((γ i - a i).toNat : ℕ) : ℤ) = (β i - a i) + n := by
      intro i _
      have h0 : 0 ≤ γ i - a i := by have := hn i; have := hγe i; omega
      rw [Int.toNat_of_nonneg h0, hγe i]
      ring
    rw [Finset.sum_congr rfl h₁, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hpot, hsum, hγ, potential_add_const hV, hcard] at hmono
  linarith

open scoped Classical in
def flockValuation (V : (α → ℤ) → Submodule K (α → K)) (r : ℕ) (B : Finset α) : ℤ :=
  if h : ∃ a, Function.Bijective (restrictTo (V a) ↑B) then
    ∑ i ∈ B, h.choose i - potential V r h.choose
  else 0

theorem flockValuation_eq (hV : IsFlock K r V) {a : α → ℤ} {B : Finset α}
    (hB : Function.Bijective (restrictTo (V a) ↑B)) :
    flockValuation V r B = ∑ i ∈ B, a i - potential V r a := by
  have h : ∃ a, Function.Bijective (restrictTo (V a) ↑B) := ⟨a, hB⟩
  rw [flockValuation, dite_eq_left h]
  have h₁ := potential_add_sum_le hV h.choose_spec a
  have h₂ := potential_add_sum_le hV hB h.choose
  rw [Finset.sum_sub_distrib] at h₁ h₂
  linarith

theorem sum_sub_flockValuation_le (hV : IsFlock K r V) {a : α → ℤ}
    {B : Finset α} (hB : Function.Bijective (restrictTo (V a) ↑B)) (β : α → ℤ) :
    ∑ i ∈ B, β i - flockValuation V r B ≤ potential V r β := by
  rw [flockValuation_eq hV hB]
  have := potential_add_sum_le hV hB β
  rw [Finset.sum_sub_distrib] at this
  linarith

theorem bijective_of_potential_le (hV : IsFlock K r V) {a β : α → ℤ}
    {B : Finset α} (hB : Function.Bijective (restrictTo (V a) ↑B))
    (h : potential V r β ≤ ∑ i ∈ B, β i - flockValuation V r B) :
    Function.Bijective (restrictTo (V β) ↑B) := by
  have hcard := card_eq_of_bijective hV hB
  have h₁ := sum_sub_flockValuation_le hV hB (β + Set.indicator (↑B : Set α) 1)
  rw [potential_add_indicator hV] at h₁
  have hs : ∑ i ∈ B, (β + Set.indicator (↑B : Set α) 1 : α → ℤ) i = ∑ i ∈ B, β i + B.card := by
    rw [Finset.sum_congr rfl fun i hi =>
      show (β + Set.indicator (↑B : Set α) 1 : α → ℤ) i = β i + 1 by simp [hi],
      Finset.sum_add_distrib]
    simp
  rw [hs, hcard] at h₁
  have hR : projectionRank V β B = r :=
    le_antisymm ((projectionRank_le β B).trans (hV.1 β).le) (by omega)
  refine bijective_restrictTo_of_finrank ?_ (by rw [hV.1, hcard])
  unfold projectionRank at hR
  rw [hR, hV.1]

theorem bijective_iff_forall_le (hV : IsFlock K r V) (a : α → ℤ) (B : Finset α) :
    Function.Bijective (restrictTo (V a) ↑B) ↔
      (∃ b, Function.Bijective (restrictTo (V b) ↑B)) ∧
        ∀ C : Finset α, (∃ b, Function.Bijective (restrictTo (V b) ↑C)) →
          ∑ i ∈ C, a i - flockValuation V r C ≤ ∑ i ∈ B, a i - flockValuation V r B := by
  constructor
  · intro h
    refine ⟨⟨a, h⟩, fun C ⟨b, hC⟩ => ?_⟩
    have h₁ := sum_sub_flockValuation_le hV hC a
    rw [flockValuation_eq hV h]
    linarith
  · rintro ⟨⟨b, hb⟩, hmax⟩
    obtain ⟨C, hC⟩ := exists_bijective_restrictTo (V a)
    have hC' : Function.Bijective (restrictTo (V a) ↑(Set.toFinite C).toFinset) := by
      rw [Set.Finite.coe_toFinset]
      exact hC
    have h₁ := hmax _ ⟨a, hC'⟩
    rw [flockValuation_eq hV hC'] at h₁
    exact bijective_of_potential_le hV hb (by linarith)

theorem bijective_iff_mem_initialBases (hV : IsFlock K r V) {M : Matroid α}
    (hM : ∀ B : Set α, M.IsBase B ↔ ∃ a, Function.Bijective (restrictTo (V a) B))
    (a : α → ℤ) (B : Finset α) :
    Function.Bijective (restrictTo (V a) ↑B) ↔ B ∈ initialBases M (flockValuation V r) a := by
  rw [bijective_iff_forall_le hV]
  change _ ↔ (M.IsBase (B : Set α) ∧ ∀ C : Finset α, M.IsBase (C : Set α) →
    flockValuation V r B - ∑ i ∈ B, a i ≤ flockValuation V r C - ∑ i ∈ C, a i)
  simp only [hM]
  refine and_congr Iff.rfl ⟨fun h C hC => ?_, fun h C hC => ?_⟩
  · have := h C hC
    linarith
  · have := h C hC
    linarith

end B0178
