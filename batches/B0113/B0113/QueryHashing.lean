module

public import B0113.TreeWeight

@[expose] public section

namespace B0113

open Finset

variable {h w t B E : ℕ}

theorem pathWeight_bad_mul_le (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) {s q K : ℕ} (ht : 2 ≤ t) (hs : t * s < h + t)
    (hK1 : 1 ≤ K) (hK : K ≤ 2 ^ (2 * t)) (hG : G.card ≤ 2 * q)
    (hgr : (2 * t + 4) * s * (4 * q) + 16 * q ≤ 2 ^ E) (u : Word (Fin h)) :
    (univ.filter fun σ : Fin h × Word (Fin h) → Word (Fin E) =>
        (2 : ℝ) ^ (10 * t) < pathWeight t B Λ G s 0 u σ).card * 2 ^ (4 * t * K) ≤
      Fintype.card (Fin h × Word (Fin h) → Word (Fin E)) := by
  set N : ℝ := ((Fintype.card (Fin h × Word (Fin h) → Word (Fin E)) : ℕ) : ℝ) with hN
  set p : ℝ := (G.card : ℝ) / 2 ^ E with hp
  set bad := (univ.filter fun σ : Fin h × Word (Fin h) → Word (Fin E) =>
    (2 : ℝ) ^ (10 * t) < pathWeight t B Λ G s 0 u σ).card with hbad
  have hE0 : (0 : ℝ) < 2 ^ E := by positivity
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have h2t : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have hA1 : (1 : ℝ) ≤ 2 * 2 ^ t * K := by nlinarith
  have hp8 : 8 * (G.card : ℝ) ≤ 2 ^ E := by
    have : 8 * G.card ≤ 2 ^ E := by omega
    exact_mod_cast this
  have hgrow : ((1 + 2 * p) ^ t * (1 + 4 * p)) ^ s ≤ 2 := by
    refine growth_le_two (by positivity) ?_
    rw [hp, mul_div_assoc', div_le_iff₀ hE0]
    have h1 : (2 * t + 4) * s * (4 * q) ≤ 2 ^ E := by omega
    have h1' : ((2 * t + 4) * s * (4 * q) : ℝ) ≤ 2 ^ E := by exact_mod_cast h1
    have h2 : (G.card : ℝ) ≤ 2 * q := by exact_mod_cast hG
    have h3 : (0 : ℝ) ≤ (2 * t + 4) * s := by positivity
    nlinarith
  have hmom := pathWeight_moment (t := t) (B := B) Λ G (K := K) (A := 2 * 2 ^ t * K)
    (by omega) hA1 le_rfl hp8 s 0 u (by rw [Nat.zero_add]; exact hs) K hK1 le_rfl
  have hfact : ((K.factorial : ℕ) : ℝ) ≤ (K : ℝ) ^ K := by exact_mod_cast Nat.factorial_le_pow K
  have hKt : (K : ℝ) ≤ 2 ^ (2 * t) := by exact_mod_cast hK
  have hApow : (2 * 2 ^ t * K : ℝ) ^ (K - 1) ≤ (2 * 2 ^ t * K) ^ K :=
    pow_le_pow_right₀ hA1 (Nat.sub_le K 1)
  have hφ0 : 0 ≤ ((1 + 2 * p) ^ t * (1 + 4 * p)) ^ s := by positivity
  have hφK : (((1 + 2 * p) ^ t * (1 + 4 * p)) ^ s) ^ K ≤ 2 ^ K := pow_le_pow_left₀ hφ0 hgrow K
  have hbound : ((K.factorial : ℕ) : ℝ) * (2 * 2 ^ t * K) ^ (K - 1) *
      (((1 + 2 * p) ^ t * (1 + 4 * p)) ^ s) ^ K ≤ 2 ^ ((5 * t + 2) * K) := by
    calc ((K.factorial : ℕ) : ℝ) * (2 * 2 ^ t * K) ^ (K - 1) *
          (((1 + 2 * p) ^ t * (1 + 4 * p)) ^ s) ^ K
        ≤ (K : ℝ) ^ K * (2 * 2 ^ t * K) ^ K * 2 ^ K := by
          gcongr
      _ = (2 * 2 ^ t * K * K * 2 : ℝ) ^ K := by rw [mul_pow, mul_pow, mul_pow]; ring
      _ ≤ ((2 : ℝ) ^ (5 * t + 2)) ^ K := by
          apply pow_le_pow_left₀ (by positivity)
          calc (2 * 2 ^ t * K * K * 2 : ℝ) ≤ 2 * 2 ^ t * 2 ^ (2 * t) * 2 ^ (2 * t) * 2 := by
                gcongr
            _ = 2 ^ (5 * t + 2) := by ring
      _ = 2 ^ ((5 * t + 2) * K) := by rw [← pow_mul]
  have hmk := card_mul_pow_le_sum (fun σ => pathWeight t B Λ G s 0 u σ)
    (fun σ => pathWeight_nonneg (t := t) Λ G s 0 u σ) (T := 2 ^ (10 * t)) (by positivity) K
  have hexp : 4 * t * K + (5 * t + 2) * K ≤ 10 * t * K := by
    have := Nat.mul_le_mul_right K ht
    nlinarith
  have hkey : (bad : ℝ) * 2 ^ (4 * t * K) * 2 ^ ((5 * t + 2) * K) ≤
      N * 2 ^ ((5 * t + 2) * K) := by
    calc (bad : ℝ) * 2 ^ (4 * t * K) * 2 ^ ((5 * t + 2) * K)
        = bad * 2 ^ (4 * t * K + (5 * t + 2) * K) := by rw [pow_add]; ring
      _ ≤ bad * ((2 : ℝ) ^ (10 * t)) ^ K := by
          gcongr
          rw [← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) hexp
      _ ≤ ∑ σ, pathWeight t B Λ G s 0 u σ ^ K := hmk
      _ ≤ N * ((K.factorial : ℕ) * (2 * 2 ^ t * K) ^ (K - 1) *
          (((1 + 2 * p) ^ t * (1 + 4 * p)) ^ s) ^ K) := hmom
      _ ≤ N * 2 ^ ((5 * t + 2) * K) := by gcongr
  have hfin : (bad : ℝ) * 2 ^ (4 * t * K) ≤ N := le_of_mul_le_mul_right hkey (by positivity)
  rw [hN] at hfin
  exact_mod_cast hfin

theorem exists_queryHash (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2) {s q K L : ℕ}
    (ht : 2 ≤ t) (hs : h ≤ t * s) (hs' : t * s < h + t) (hK1 : 1 ≤ K) (hK : K ≤ 2 ^ (2 * t))
    (hgr : (2 * t + 4) * s * (4 * q) + 16 * q ≤ 2 ^ E)
    (hL : Fintype.card (Fin h × Address B E) + 1 ≤ 2 ^ L) (hKL : 2 * q * L < 4 * t * K) :
    ∃ σ : Fin h × Word (Fin h) → Word (Fin E), ∀ G : Finset (Fin h × Address B E),
      G.card ≤ 2 * q → ∑ x, ((2 : ℝ) ^ cleanCount t B Λ G σ x)⁻¹ ≤ 2 ^ (10 * t) := by
  classical
  set Gs := (univ : Finset (Finset (Fin h × Address B E))).filter fun G => G.card ≤ 2 * q
    with hGsdef
  let u : Word (Fin h) := fun _ => false
  let bad : Finset (Fin h × Address B E) → Finset (Fin h × Word (Fin h) → Word (Fin E)) :=
    fun G => univ.filter fun σ => (2 : ℝ) ^ (10 * t) < pathWeight t B Λ G s 0 u σ
  set N := Fintype.card (Fin h × Word (Fin h) → Word (Fin E)) with hN
  have hNpos : 0 < N := Fintype.card_pos
  have hGs : Gs.card ≤ 2 ^ (2 * q * L) := by
    calc Gs.card ≤ (Fintype.card (Fin h × Address B E) + 1) ^ (2 * q) := card_small_finsets_le _
      _ ≤ (2 ^ L) ^ (2 * q) := Nat.pow_le_pow_left hL _
      _ = 2 ^ (2 * q * L) := by rw [← pow_mul, mul_comm L]
  have hsum : (∑ G ∈ Gs, (bad G).card) * 2 ^ (4 * t * K) ≤ Gs.card * N := by
    rw [Finset.sum_mul]
    calc ∑ G ∈ Gs, (bad G).card * 2 ^ (4 * t * K) ≤ ∑ _G ∈ Gs, N := by
          refine Finset.sum_le_sum fun G hG => ?_
          exact pathWeight_bad_mul_le Λ G ht hs' hK1 hK (mem_filter.mp hG).2 hgr u
      _ = Gs.card * N := by rw [sum_const, smul_eq_mul]
  have hlt : ∑ G ∈ Gs, (bad G).card < N := by
    by_contra hc
    push Not at hc
    have h1 : N * 2 ^ (4 * t * K) ≤ N * 2 ^ (2 * q * L) := by
      calc N * 2 ^ (4 * t * K) ≤ (∑ G ∈ Gs, (bad G).card) * 2 ^ (4 * t * K) :=
            Nat.mul_le_mul_right _ hc
        _ ≤ Gs.card * N := hsum
        _ ≤ 2 ^ (2 * q * L) * N := Nat.mul_le_mul_right _ hGs
        _ = N * 2 ^ (2 * q * L) := mul_comm _ _
    have h2 : 2 ^ (2 * q * L) < 2 ^ (4 * t * K) := Nat.pow_lt_pow_right (by norm_num) hKL
    have h3 : N * 2 ^ (2 * q * L) < N * 2 ^ (4 * t * K) := (Nat.mul_lt_mul_left hNpos).2 h2
    exact absurd h1 (not_le.mpr h3)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∉ Gs.biUnion bad := by
    by_contra hc
    push Not at hc
    have : (univ : Finset (Fin h × Word (Fin h) → Word (Fin E))).card ≤
        (Gs.biUnion bad).card := card_le_card fun σ _ => hc σ
    rw [card_univ] at this
    exact absurd (this.trans card_biUnion_le) (not_le.mpr hlt)
  refine ⟨σ, fun G hG => ?_⟩
  have hnot : σ ∉ bad G := fun hb =>
    hσ (mem_biUnion.mpr ⟨G, mem_filter.mpr ⟨mem_univ _, hG⟩, hb⟩)
  simp only [bad, mem_filter, mem_univ, true_and, not_lt] at hnot
  rw [← pathWeight_eq_sum Λ G σ hs u]
  exact hnot

end B0113
