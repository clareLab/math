module

public import B0120.Lattice.Maximiser
public import B0120.Statements.Main

@[expose] public section

namespace B0120

open Module

variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
  (ρ : Representation K G V)

theorem finrank_map_representation (g : G) (W : Submodule K V) :
    finrank K ↥(W.map (ρ g)) = finrank K W :=
  LinearEquiv.finrank_map_eq (LinearEquiv.ofBijective (ρ g) (ρ.apply_bijective g)) W

variable [FiniteDimensional K V]

theorem map_representation_eq {P : Submodule K V} (hP : ∀ g, P.map (ρ g) ≤ P) (g : G) :
    P.map (ρ g) = P :=
  Submodule.eq_of_le_of_finrank_le (hP g) (finrank_map_representation ρ g P).ge

omit [FiniteDimensional K V] in
theorem map_representation_inf (g : G) (A W : Submodule K V) :
    (A ⊓ W).map (ρ g) = A.map (ρ g) ⊓ W.map (ρ g) :=
  Submodule.map_inf _ (ρ.apply_bijective g).1

omit [FiniteDimensional K V] in
theorem map_representation_mul (g h : G) (A : Submodule K V) :
    A.map (ρ (g * h)) = (A.map (ρ h)).map (ρ g) := by
  rw [map_mul]; exact Submodule.map_comp (ρ h) (ρ g) A

variable [Fintype G]

omit [FiniteDimensional K V] in
theorem sum_finrank_map_inf_map (A W : Submodule K V) (h : G) :
    ∑ g, finrank K ↥(A.map (ρ g) ⊓ W.map (ρ h)) = ∑ g, finrank K ↥(A.map (ρ g) ⊓ W) := by
  rw [← Equiv.sum_comp (Equiv.mulLeft h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  have e : A.map (ρ (Equiv.mulLeft h g)) ⊓ W.map (ρ h) = (A.map (ρ g) ⊓ W).map (ρ h) := by
    rw [map_representation_inf, Equiv.coe_mulLeft, map_representation_mul]
  rw [e, finrank_map_representation]

theorem sum_finrank_map_inf_invariant (A W : Submodule K V) (hW : ∀ g, W.map (ρ g) ≤ W) :
    ∑ g, finrank K ↥(A.map (ρ g) ⊓ W) = Fintype.card G * finrank K ↥(A ⊓ W) := by
  rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun g _ => ?_
  have e : A.map (ρ g) ⊓ W = (A ⊓ W).map (ρ g) := by
    rw [map_representation_inf, map_representation_eq ρ hW g]
  rw [e, finrank_map_representation]

theorem sum_finrank_inf_le (B A H : Submodule K V) (hB : ∀ g, B.map (ρ g) ≤ B) (hBA : B ≤ A)
    (hBH : B ≤ H) (s : ℝ)
    (hs : ∀ R : Submodule K V, (∀ g, R.map (ρ g) ≤ R) → B ≤ R →
      (finrank K ↥(A ⊓ R) : ℝ) - finrank K B ≤ s * (finrank K R - finrank K B)) :
    (∑ g, (finrank K ↥(A.map (ρ g) ⊓ H) : ℝ)) ≤
      Fintype.card G * (finrank K B + s * (finrank K H - finrank K B)) := by
  have _ := hBA
  set c : ℝ := (Fintype.card G : ℝ) with hc
  let u : Submodule K V → ℕ := fun W => ∑ g, finrank K ↥(A.map (ρ g) ⊓ W)
  let f : Submodule K V → ℝ := fun W => (u W : ℝ) - c * s * finrank K W
  have hu : ∀ W, u W ≤ Fintype.card G * finrank K V + finrank K V := fun W => by
    have : u W ≤ Fintype.card G * finrank K V := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun g => finrank K ↥(A.map (ρ g) ⊓ W))
        (finrank K V) (fun g _ => Submodule.finrank_le _)
      simpa [Finset.card_univ] using this
    omega
  have hfin : (f '' {W | B ≤ W}).Finite :=
    finite_image_of_eq f u (fun W => finrank K W) _ (fun a b => (a : ℝ) - c * s * b) hu
      (fun W => by have := Submodule.finrank_le W; omega) (fun W => rfl) _
  have hsm : ∀ X Y : Submodule K V, B ≤ X → B ≤ Y → f X + f Y ≤ f (X ⊔ Y) + f (X ⊓ Y) := by
    intro X Y _ _
    have h1 : u X + u Y ≤ u (X ⊔ Y) + u (X ⊓ Y) := by
      simp only [u, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun g _ => finrank_inf_add_finrank_inf_le _ X Y
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq X Y
    have h1' : (u X : ℝ) + u Y ≤ u (X ⊔ Y) + u (X ⊓ Y) := by exact_mod_cast h1
    have h2' : (finrank K ↥(X ⊔ Y) : ℝ) + finrank K ↥(X ⊓ Y) = finrank K X + finrank K Y := by
      exact_mod_cast h2
    have h3 : c * s * finrank K ↥(X ⊔ Y) + c * s * finrank K ↥(X ⊓ Y) =
        c * s * finrank K X + c * s * finrank K Y := by
      rw [← mul_add, ← mul_add, h2']
    simp only [f]
    linarith
  obtain ⟨W, hBW, hmax, hlarge⟩ := exists_largest_maximiser (fun W => B ≤ W) f ⟨B, le_rfl⟩
    (fun _ _ h _ => le_sup_of_le_left h) (fun _ _ h1 h2 => le_inf h1 h2) hfin hsm
  have hWinv : ∀ g, W.map (ρ g) ≤ W := by
    intro g
    refine hlarge _ ?_ ?_
    · rw [← map_representation_eq ρ hB g]; exact Submodule.map_mono hBW
    · simp only [f, u, sum_finrank_map_inf_map, finrank_map_representation]
  have hfW : f W = c * finrank K ↥(A ⊓ W) - c * s * finrank K W := by
    simp only [f, u, sum_finrank_map_inf_invariant ρ A W hWinv, hc]
    push_cast; ring
  have hfH := hmax H hBH
  have hsW := hs W hWinv hBW
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have key : c * ((finrank K ↥(A ⊓ W) : ℝ) - finrank K B) ≤
      c * (s * (finrank K W - finrank K B)) := mul_le_mul_of_nonneg_left hsW hc0
  have hfH' : f H = (∑ g, (finrank K ↥(A.map (ρ g) ⊓ H) : ℝ)) - c * s * finrank K H := by
    simp only [f, u]; push_cast; rfl
  rw [hfW, hfH'] at hfH
  nlinarith [key]

theorem orbit_bound_top (A H : Submodule K V) (hA : ⊤ ≤ A) (hH : ⊤ ≤ H) (σ : ℝ) (hσ : 0 ≤ σ) :
    ((finrank K A : ℝ) - finrank K (⊤ : Submodule K V)) ^ 2 ≤
        0 * (finrank K V - finrank K (⊤ : Submodule K V)) ∧
      ∀ δ : ℝ, (∀ P : Submodule K V, (∀ g, P.map (ρ g) ≤ P) → ⊤ ≤ P →
        (finrank K ↥(A ⊓ P) : ℝ) + finrank K ↥(H ⊓ P) - finrank K P -
          finrank K (⊤ : Submodule K V) ≤ δ) →
      (∑ g, (finrank K ↥(A.map (ρ g) ⊓ H) : ℝ)) ≤
        Fintype.card G * (finrank K A - 0 + σ * δ) := by
  rw [top_le_iff] at hA hH
  subst hA hH
  refine ⟨by simp, fun δ hδ => ?_⟩
  have h0 := hδ ⊤ (fun g => le_top) le_rfl
  have e : finrank K ↥((⊤ : Submodule K V) ⊓ ⊤) = finrank K (⊤ : Submodule K V) := by
    rw [inf_idem]
  rw [e] at h0
  have hδ0 : 0 ≤ δ := by linarith
  have hsum : ∑ g, (finrank K ↥((⊤ : Submodule K V).map (ρ g) ⊓ ⊤) : ℝ) =
      Fintype.card G * finrank K (⊤ : Submodule K V) := by
    have := sum_finrank_map_inf_invariant ρ ⊤ ⊤ (fun g => le_top)
    rw [e] at this
    exact_mod_cast this
  rw [hsum]
  have hc0 : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  nlinarith [mul_nonneg hc0 (mul_nonneg hσ hδ0)]

theorem orbit_bound (n : ℕ) : ∀ B A H : Submodule K V, finrank K V - finrank K B ≤ n →
    (∀ g, B.map (ρ g) ≤ B) → B ≤ A → B ≤ H → ∀ σ : ℝ, 0 ≤ σ →
    (∀ P : Submodule K V, (∀ g, P.map (ρ g) ≤ P) → B ≤ P →
      (finrank K ↥(A ⊓ P) : ℝ) - finrank K B ≤ σ * (finrank K P - finrank K B)) →
    ∃ Q : ℝ, 0 ≤ Q ∧ ((finrank K A : ℝ) - finrank K B) ^ 2 ≤ Q * (finrank K V - finrank K B) ∧
      ∀ δ : ℝ, (∀ P : Submodule K V, (∀ g, P.map (ρ g) ≤ P) → B ≤ P →
        (finrank K ↥(A ⊓ P) : ℝ) + finrank K ↥(H ⊓ P) - finrank K P - finrank K B ≤ δ) →
      (∑ g, (finrank K ↥(A.map (ρ g) ⊓ H) : ℝ)) ≤
        Fintype.card G * (finrank K A - Q + σ * δ) := by
  induction n with
  | zero =>
    intro B A H hn _ hBA hBH σ hσ _
    have hB : B = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le B) (by omega))
    subst hB
    obtain ⟨hQ, hS⟩ := orbit_bound_top ρ A H hBA hBH σ hσ
    exact ⟨0, le_rfl, hQ, fun δ hδ => by simpa using hS δ hδ⟩
  | succ n ih =>
    intro B A H hn hB hBA hBH σ hσ hσA
    by_cases hBtop : B = ⊤
    · subst hBtop
      obtain ⟨hQ, hS⟩ := orbit_bound_top ρ A H hBA hBH σ hσ
      exact ⟨0, le_rfl, hQ, fun δ hδ => by simpa using hS δ hδ⟩
    set b : ℝ := (finrank K B : ℝ) with hb
    let sl : Submodule K V → ℝ := fun P => ((finrank K ↥(A ⊓ P) : ℝ) - b) / (finrank K P - b)
    let C : Set (Submodule K V) := {P | (∀ g, P.map (ρ g) ≤ P) ∧ B ≤ P ∧ P ≠ B}
    have hCne : C.Nonempty := ⟨⊤, fun g => le_top, le_top, Ne.symm hBtop⟩
    have hCfin : (sl '' C).Finite :=
      finite_image_of_eq sl (fun P => finrank K ↥(A ⊓ P)) (fun P => finrank K P) (finrank K V)
        (fun x y => ((x : ℝ) - b) / (y - b)) (fun P => Submodule.finrank_le _)
        (fun P => Submodule.finrank_le _) (fun P => rfl) C
    obtain ⟨_, ⟨P₁, ⟨hP₁inv, hBP₁, hP₁B⟩, rfl⟩, hP₁max⟩ :=
      Set.exists_max_image (sl '' C) id hCfin (hCne.image sl)
    set s₁ := sl P₁ with hs₁
    have hBlt : finrank K B < finrank K P₁ :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hBP₁ (Ne.symm hP₁B))
    have hx : (0 : ℝ) < finrank K P₁ - b := by
      rw [hb, sub_pos]; exact_mod_cast hBlt
    have hκB : b ≤ finrank K ↥(A ⊓ P₁) := by
      rw [hb]; exact_mod_cast Submodule.finrank_mono (le_inf hBA hBP₁)
    have hκ : (finrank K ↥(A ⊓ P₁) : ℝ) - b = s₁ * (finrank K P₁ - b) := by
      rw [hs₁]; simp only [sl]; field_simp
    have hs₁0 : 0 ≤ s₁ := div_nonneg (by linarith) hx.le
    have hslope : ∀ P : Submodule K V, (∀ g, P.map (ρ g) ≤ P) → B ≤ P →
        (finrank K ↥(A ⊓ P) : ℝ) - b ≤ s₁ * (finrank K P - b) := by
      intro P hP hBP
      by_cases hPB : P = B
      · subst hPB; rw [inf_eq_right.2 hBA]; simp [hb]
      · have hlt : finrank K B < finrank K P :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hBP (Ne.symm hPB))
        have hpos : (0 : ℝ) < finrank K P - b := by rw [hb, sub_pos]; exact_mod_cast hlt
        have : sl P ≤ sl P₁ := hP₁max _ ⟨P, ⟨hP, hBP, hPB⟩, rfl⟩
        simp only [sl] at this
        rw [div_le_iff₀ hpos] at this
        linarith
    have hs₁σ : s₁ ≤ σ := by
      have := hσA P₁ hP₁inv hBP₁
      rw [hκ] at this
      exact le_of_mul_le_mul_right this hx
    have hlayer := sum_finrank_inf_le ρ B (A ⊓ P₁) (H ⊓ P₁) hB (le_inf hBA hBP₁)
      (le_inf hBH hBP₁) s₁ (by
        intro R hR hBR
        have hPR : ∀ g, (P₁ ⊓ R).map (ρ g) ≤ P₁ ⊓ R := fun g =>
          (Submodule.map_inf_le _).trans (inf_le_inf (hP₁inv g) (hR g))
        have h1 := hslope (P₁ ⊓ R) hPR (le_inf hBP₁ hBR)
        have h2 : (finrank K ↥(P₁ ⊓ R) : ℝ) ≤ finrank K R := by
          exact_mod_cast Submodule.finrank_mono inf_le_right
        rw [inf_assoc]
        nlinarith [mul_le_mul_of_nonneg_left h2 hs₁0])
    obtain ⟨Q', hQ'0, hQ', hδ'⟩ := ih P₁ (A ⊔ P₁) (H ⊔ P₁) (by omega) hP₁inv le_sup_right
      le_sup_right s₁ hs₁0 (by
        intro P hP hP₁P
        have e := finrank_sup_inf_of_le (A := A) hP₁P
        have e' : (finrank K ↥((A ⊔ P₁) ⊓ P) : ℝ) + finrank K ↥(A ⊓ P₁) =
            finrank K ↥(A ⊓ P) + finrank K P₁ := by exact_mod_cast e
        have h1 := hslope P hP (hBP₁.trans hP₁P)
        linarith)
    have hA' : (finrank K ↥(A ⊔ P₁) : ℝ) + finrank K ↥(A ⊓ P₁) = finrank K A + finrank K P₁ := by
      exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A P₁
    refine ⟨s₁ ^ 2 * (finrank K P₁ - b) + Q', by positivity, ?_, fun δ hδ => ?_⟩
    · have hy : (0 : ℝ) ≤ finrank K V - finrank K P₁ := by
        rw [sub_nonneg]; exact_mod_cast Submodule.finrank_le P₁
      set x : ℝ := finrank K P₁ - b
      set y : ℝ := (finrank K V : ℝ) - finrank K P₁
      set k' : ℝ := (finrank K ↥(A ⊔ P₁) : ℝ) - finrank K P₁
      have hsplit : (finrank K A : ℝ) - b = s₁ * x + k' := by
        simp only [k']; linarith
      have hnb : (finrank K V : ℝ) - b = x + y := by simp only [x, y]; ring
      rw [hsplit, hnb]
      have hE : 0 ≤ s₁ ^ 2 * y + Q' - 2 * s₁ * k' := by
        rcases hy.lt_or_eq with hy' | hy'
        · have : 0 ≤ y * (s₁ ^ 2 * y + Q' - 2 * s₁ * k') := by
            linarith only [hQ', sq_nonneg (s₁ * y - k')]
          exact (mul_nonneg_iff_of_pos_left hy').1 this
        · have hk2 : k' ^ 2 = 0 := by
            rw [← hy'] at hQ'
            exact le_antisymm (by simpa using hQ') (sq_nonneg _)
          have hk : k' = 0 := pow_eq_zero_iff two_ne_zero |>.1 hk2
          rw [hk, ← hy']
          linarith only [hQ'0]
      linarith only [hQ', mul_nonneg hx.le hE]
    · have hc0 : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
      have hδ0 : 0 ≤ δ := by
        have := hδ B hB le_rfl
        rw [inf_eq_right.2 hBA, inf_eq_right.2 hBH] at this
        linarith
      have hS' := hδ' (δ - ((finrank K ↥(A ⊓ P₁) : ℝ) + finrank K ↥(H ⊓ P₁) - finrank K P₁ - b))
        (by
          intro P hP hP₁P
          have eA' : (finrank K ↥((A ⊔ P₁) ⊓ P) : ℝ) + finrank K ↥(A ⊓ P₁) =
              finrank K ↥(A ⊓ P) + finrank K P₁ := by
            exact_mod_cast finrank_sup_inf_of_le (A := A) hP₁P
          have eH' : (finrank K ↥((H ⊔ P₁) ⊓ P) : ℝ) + finrank K ↥(H ⊓ P₁) =
              finrank K ↥(H ⊓ P) + finrank K P₁ := by
            exact_mod_cast finrank_sup_inf_of_le (A := H) hP₁P
          have := hδ P hP (hBP₁.trans hP₁P)
          linarith)
      have hdec : ∀ g, (finrank K ↥(A.map (ρ g) ⊓ H) : ℝ) + finrank K P₁ ≤
          finrank K ↥((A ⊓ P₁).map (ρ g) ⊓ (H ⊓ P₁)) +
            finrank K ↥((A ⊔ P₁).map (ρ g) ⊓ (H ⊔ P₁)) := by
        intro g
        have hP := map_representation_eq ρ hP₁inv g
        have e1 : A.map (ρ g) ⊓ H ⊓ P₁ = (A ⊓ P₁).map (ρ g) ⊓ (H ⊓ P₁) := by
          rw [map_representation_inf, hP]
          ext v; simp only [Submodule.mem_inf]; tauto
        have e2 : A.map (ρ g) ⊓ H ⊔ P₁ ≤ (A ⊔ P₁).map (ρ g) ⊓ (H ⊔ P₁) := by
          rw [Submodule.map_sup, hP]
          exact sup_le (inf_le_inf le_sup_left le_sup_left) (le_inf le_sup_right le_sup_right)
        have e3 := Submodule.finrank_sup_add_finrank_inf_eq (A.map (ρ g) ⊓ H) P₁
        have e4 := Submodule.finrank_mono e2
        rw [e1] at e3
        have : finrank K ↥(A.map (ρ g) ⊓ H) + finrank K P₁ ≤
            finrank K ↥((A ⊓ P₁).map (ρ g) ⊓ (H ⊓ P₁)) +
              finrank K ↥((A ⊔ P₁).map (ρ g) ⊓ (H ⊔ P₁)) := by omega
        exact_mod_cast this
      have hsum := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hdec g
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at hsum
      have hX : b + s₁ * ((finrank K ↥(H ⊓ P₁) : ℝ) - b) + ((finrank K ↥(A ⊔ P₁) : ℝ) - Q' +
          s₁ * (δ - ((finrank K ↥(A ⊓ P₁) : ℝ) + finrank K ↥(H ⊓ P₁) - finrank K P₁ - b))) -
          finrank K P₁ ≤ finrank K A - (s₁ ^ 2 * (finrank K P₁ - b) + Q') + σ * δ := by
        have e1 : s₁ * ((finrank K ↥(A ⊓ P₁) : ℝ) - b) =
            s₁ * (s₁ * (finrank K P₁ - b)) := by rw [hκ]
        linarith only [e1, mul_nonneg (sub_nonneg.2 hs₁σ) hδ0, hA', hκ]
      have hfin := mul_le_mul_of_nonneg_left hX hc0
      linarith only [hfin, hsum, hlayer, hS']

theorem orbitIntersectionBound : Statements.OrbitIntersectionBound := by
  intro K V G _ _ _ _ _ _ ρ A H δ hδ
  obtain ⟨Q, hQ0, hQ, hS⟩ := orbit_bound ρ (finrank K V) ⊥ A H (by simp) (fun g => by simp)
    bot_le bot_le 1 zero_le_one (fun P _ _ => by
      simp only [finrank_bot, Nat.cast_zero, sub_zero, one_mul]
      exact_mod_cast Submodule.finrank_mono inf_le_right)
  have h := hS δ (fun P hP _ => by simpa using hδ P hP)
  simp only [finrank_bot, Nat.cast_zero, sub_zero] at hQ
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc]
  have hQ' : (finrank K A : ℝ) ^ 2 / finrank K V ≤ Q := by
    rcases Nat.eq_zero_or_pos (finrank K V) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]; exact hQ0
    · rw [div_le_iff₀ (by exact_mod_cast h0)]; exact hQ
  nlinarith

theorem orbitIntersectionDisjoint : Statements.OrbitIntersectionDisjoint := by
  intro K V G _ _ _ _ _ _ ρ A H ⟨g₀, hg₀⟩
  have h := orbitIntersectionBound K V G ρ A H 0 (fun P hP => by
    have e : finrank K ↥(A ⊓ P) = finrank K ↥(A.map (ρ g₀) ⊓ P) := by
      rw [← finrank_map_representation ρ g₀ (A ⊓ P), map_representation_inf,
        map_representation_eq ρ hP g₀]
    have hle : A.map (ρ g₀) ⊓ P ⊓ (H ⊓ P) = ⊥ := by
      rw [eq_bot_iff, ← hg₀]
      exact inf_le_inf inf_le_left inf_le_left
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (A.map (ρ g₀) ⊓ P) (H ⊓ P)
    rw [hle, finrank_bot, add_zero] at hsum
    have hP' : finrank K ↥(A.map (ρ g₀) ⊓ P ⊔ H ⊓ P) ≤ finrank K P :=
      Submodule.finrank_mono (sup_le inf_le_right inf_le_right)
    have hn : finrank K ↥(A.map (ρ g₀) ⊓ P) + finrank K ↥(H ⊓ P) ≤ finrank K P := by
      rw [← hsum]
      exact hP'
    have hr : (finrank K ↥(A.map (ρ g₀) ⊓ P) : ℝ) + finrank K ↥(H ⊓ P) ≤ finrank K P := by
      exact_mod_cast hn
    rw [e]
    linarith)
  simpa using h

theorem orbitIntersectionSemistable : Statements.OrbitIntersectionSemistable := by
  intro K V G _ _ _ _ _ _ ρ A H s hs
  have h := sum_finrank_inf_le ρ ⊥ A H (fun g => by simp) bot_le bot_le s
    (fun R hR _ => by simpa using hs R hR)
  simp only [finrank_bot, Nat.cast_zero, sub_zero, zero_add] at h
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc]
  linarith

theorem orbitIntersection : Statements.OrbitIntersection :=
  ⟨orbitIntersectionBound, orbitIntersectionDisjoint, orbitIntersectionSemistable⟩

end B0120
