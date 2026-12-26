module

public import B0135.Statements.Main

@[expose] public section

namespace B0135

open Filter

theorem logCard_mono {n m : ℕ} (h : n ≤ m) : logCard n ≤ logCard m := by
  unfold logCard
  split_ifs with hn hm hm
  · exact le_rfl
  · exact bot_le
  · omega
  · exact EReal.coe_le_coe_iff.2
      (Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) (by exact_mod_cast h))

theorem natCast_nonneg_ereal (n : ℕ) : (0 : EReal) ≤ n := by
  rw [← EReal.coe_natCast]
  exact EReal.coe_nonneg.2 (Nat.cast_nonneg n)

theorem logCard_div_mono {n m d : ℕ} (h : n ≤ m) :
    logCard n / (d : EReal) ≤ logCard m / (d : EReal) :=
  EReal.div_le_div_right_of_nonneg (natCast_nonneg_ereal d) (logCard_mono h)

def forbiddenPoints {Γ V A : Type*} [Group Γ] [MulAction Γ V] (X : Set (Γ → A)) (W : Finset Γ)
    (φ : V → A) : Set V :=
  {v | ¬ ∃ x ∈ X, ∀ w ∈ W, x w = nameOn φ v w}

def topMicrostatesOn {Γ A : Type*} [Group Γ] (V : Type*) [MulAction Γ V] (X : Set (Γ → A))
    (W : Finset Γ) (δ : ℝ) : Set (V → A) :=
  {φ | ((forbiddenPoints X W φ).ncard : ℝ) ≤ δ * Nat.card V}

def topMicrostates {Γ A : Type*} [Group Γ] (V : ℕ → Type*) [∀ j, MulAction Γ (V j)]
    (X : Set (Γ → A)) (W : Finset Γ) (δ : ℝ) (j : ℕ) : Set (V j → A) :=
  topMicrostatesOn (V j) X W δ

theorem topEntropyOn_eq {Γ A : Type*} [Group Γ] (V : ℕ → Type*) [∀ j, MulAction Γ (V j)]
    (X : Set (Γ → A)) : topEntropyOn V X = ⨅ (W : Finset Γ) (δ : ℝ) (_ : 0 < δ),
      limsup (fun j => logCard (topMicrostates V X W δ j).ncard / (Nat.card (V j) : EReal)) atTop :=
  rfl

theorem topEntropyOn_le_topEntropyOn {Γ Γ' A A' : Type*} [Group Γ] [Group Γ']
    (V : ℕ → Type*) [∀ j, MulAction Γ (V j)] (V' : ℕ → Type*) [∀ j, MulAction Γ' (V' j)]
    (X : Set (Γ → A)) (X' : Set (Γ' → A'))
    (h : ∀ (W' : Finset Γ') (δ' : ℝ), 0 < δ' → ∃ (W : Finset Γ) (δ : ℝ), 0 < δ ∧
      ∀ᶠ j in atTop, logCard (topMicrostates V X W δ j).ncard / (Nat.card (V j) : EReal) ≤
        logCard (topMicrostates V' X' W' δ' j).ncard / (Nat.card (V' j) : EReal)) :
    topEntropyOn V X ≤ topEntropyOn V' X' := by
  rw [topEntropyOn_eq, topEntropyOn_eq]
  refine le_iInf fun W' => le_iInf fun δ' => le_iInf fun hδ' => ?_
  obtain ⟨W, δ, hδ, hj⟩ := h W' δ' hδ'
  exact (iInf_le _ W).trans ((iInf_le _ δ).trans ((iInf_le _ hδ).trans (limsup_le_limsup hj)))

theorem ereal_le_of_forall_pos_le_add {a b : EReal}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ (ε : EReal) + b) : a ≤ b := by
  induction b using EReal.rec with
  | bot =>
    have := h 1 one_pos
    rwa [EReal.add_bot] at this
  | top => exact le_top
  | coe b =>
    induction a using EReal.rec with
    | bot => exact bot_le
    | top =>
      have := h 1 one_pos
      rw [← EReal.coe_add] at this
      exact absurd this (not_le.2 (EReal.coe_lt_top _))
    | coe a =>
      refine EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun ε hε => ?_)
      have := h ε hε
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at this
      linarith

theorem limsup_const_add_le (ε : ℝ) (u : ℕ → EReal) :
    limsup (fun j => (ε : EReal) + u j) atTop ≤ (ε : EReal) + limsup u atTop := by
  have h := EReal.limsup_add_le (f := atTop) (u := fun _ => (ε : EReal)) (v := u)
    (by rw [limsup_const]; exact Or.inl (EReal.coe_ne_bot ε))
    (by rw [limsup_const]; exact Or.inl (EReal.coe_ne_top ε))
  rwa [limsup_const] at h

theorem topEntropyOn_le_topEntropyOn_of_add {Γ Γ' A A' : Type*} [Group Γ] [Group Γ']
    (V : ℕ → Type*) [∀ j, MulAction Γ (V j)] (V' : ℕ → Type*) [∀ j, MulAction Γ' (V' j)]
    (X : Set (Γ → A)) (X' : Set (Γ' → A'))
    (h : ∀ (W' : Finset Γ') (δ' : ℝ), 0 < δ' → ∀ ε : ℝ, 0 < ε →
      ∃ (W : Finset Γ) (δ : ℝ), 0 < δ ∧
      ∀ᶠ j in atTop, logCard (topMicrostates V X W δ j).ncard / (Nat.card (V j) : EReal) ≤
        (ε : EReal) + logCard (topMicrostates V' X' W' δ' j).ncard / (Nat.card (V' j) : EReal)) :
    topEntropyOn V X ≤ topEntropyOn V' X' := by
  rw [topEntropyOn_eq, topEntropyOn_eq]
  refine le_iInf fun W' => le_iInf fun δ' => le_iInf fun hδ' => ?_
  refine ereal_le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨W, δ, hδ, hj⟩ := h W' δ' hδ' ε hε
  exact (iInf_le _ W).trans ((iInf_le _ δ).trans ((iInf_le _ hδ).trans
    ((limsup_le_limsup hj).trans (limsup_const_add_le ε _))))

theorem logCard_div_eq {N : ℕ} (hN : N ≠ 0) (n : ℕ) :
    logCard N / (n : EReal) = ((Real.log N / n : ℝ) : EReal) := by
  simp only [logCard, hN, ↓reduceIte]
  rw [← EReal.coe_natCast, ← EReal.coe_div]

theorem logCard_zero_div (n : ℕ) (hn : n ≠ 0) : logCard 0 / (n : EReal) = ⊥ := by
  simp only [logCard, ↓reduceIte]
  refine EReal.bot_div_of_pos_ne_top ?_ (EReal.natCast_ne_top n)
  rw [← Nat.cast_zero (R := EReal)]
  exact EReal.natCast_lt_iff.2 (Nat.pos_of_ne_zero hn)

theorem topMicrostatesOn_mono {Γ V A : Type*} [Group Γ] [MulAction Γ V] (X : Set (Γ → A))
    (W : Finset Γ) {κ δ : ℝ} (h : κ ≤ δ) :
    topMicrostatesOn V X W κ ⊆ topMicrostatesOn V X W δ :=
  fun _ hφ => le_trans hφ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

end B0135
