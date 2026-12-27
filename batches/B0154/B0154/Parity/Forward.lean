module

public import B0154.Parity.InducedMatchings
public import B0154.Parity.Parameters

@[expose] public section

namespace B0154

open Finset Real Classical Filter Topology

noncomputable section

variable {Ω S S' T T' : Type} [Fintype Ω]

theorem mutualInfo_congr {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → S} {f' : Ω → S'}
    {g : Ω → T} {g' : Ω → T'} (hf : ∀ ω ω', f ω = f ω' ↔ f' ω = f' ω')
    (hg : ∀ ω ω', g ω = g ω' ↔ g' ω = g' ω') : mutualInfo μ f g = mutualInfo μ f' g' := by
  unfold mutualInfo
  rw [entropy_congr hμ fun ω ω' _ _ => hf ω ω', entropy_congr hμ fun ω ω' _ _ => hg ω ω',
    entropy_congr hμ (f := fun ω => (f ω, g ω)) (g := fun ω => (f' ω, g' ω))
      fun ω ω' _ _ => by simp only [Prod.mk.injEq, hf, hg]]

def imageFactorization (X : Ω → S) : Ω → {s // s ∈ univ.image X} :=
  fun ω => ⟨X ω, mem_image_of_mem X (mem_univ ω)⟩

theorem imageFactorization_eq_iff (X : Ω → S) (ω ω' : Ω) :
    X ω = X ω' ↔ imageFactorization X ω = imageFactorization X ω' :=
  ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem nat_floor_ge_half {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ ⌊x⌋₊ := by
  have h1 := Nat.lt_floor_add_one x
  have h0 : 0 < ⌊x⌋₊ := Nat.floor_pos.2 hx
  have h2 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h0
  linarith

set_option maxHeartbeats 1000000 in
theorem parity_one_scale (c : ℝ) (hc : 0 < c) : ∃ α₀ L₂ : ℝ, 0 < α₀ ∧ ∀ ε τ : ℝ, 0 < ε →
    L₂ ≤ log (1 / ε) → 0 ≤ τ → PaletteParityLaw c ε τ → ∃ n : ℕ,
      c * (exp (-8 / c) / 2) / 2 / 2 * (c * (exp (-8 / c) / 2)) * log (1 / ε) ≤ log n ∧
      log n ≤ 5 * log (1 / ε) ∧
      HasInducedMatchings (Fin n) (Fin n) ((n : ℝ) ^ (1 / 2 + c * (exp (-8 / c) / 2) / 2 / 32))
        (α₀ * n) := by
  have hE₀pos : 0 < exp (-8 / c) / 2 := half_pos (exp_pos _)
  have hc₁pos : 0 < c * (exp (-8 / c) / 2) / 2 := half_pos (mul_pos hc hE₀pos)
  obtain ⟨L₁, -, hpar⟩ := parity_parameters c hc
  obtain ⟨α₀, L₀, hα₀, hD⟩ := hasInducedMatchings_of_colour_entropy (2 / c)
    (c * (exp (-8 / c) / 2) / 2) (div_pos two_pos hc).le hc₁pos
  refine ⟨α₀, max (max L₁ (|L₀| / (c * (exp (-8 / c) / 2))))
    (4 * |log (4 / (c * log 2))| + 3), hα₀, ?_⟩
  intro ε τ hε hL hτ hlaw
  have hLL₁ : L₁ ≤ log (1 / ε) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLL₀ : |L₀| / (c * (exp (-8 / c) / 2)) ≤ log (1 / ε) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLk : 4 * |log (4 / (c * log 2))| + 3 ≤ log (1 / ε) := le_trans (le_max_right _ _) hL
  obtain ⟨Ω, _, μ, d, α, β, X, Y, Z, U, P, Q, hμ, hU, hPQ, hM, hE1, hE3, hΔ⟩ := hlaw
  obtain ⟨hMI, he1, -, he3, -, hdef⟩ := paletteParityLaw_entropies hμ hU hPQ
  have hM' : 0 < (d : ℝ) * log 2 - entropy μ Z + τ := by
    rw [← hMI]
    exact hM
  have hXZ : mutualInfo μ X Z ≤ ε * ((d : ℝ) * log 2 - entropy μ Z + τ) := by
    rw [← he1, ← hMI]
    exact hE1
  have hYZ : mutualInfo μ Y Z ≤ ε * ((d : ℝ) * log 2 - entropy μ Z + τ) := by
    rw [← he3, ← hMI]
    exact hE3
  have hΔ' : c * ε * log (1 / ε) * ((d : ℝ) * log 2 - entropy μ Z + τ) ≤
      entropy μ Z - mutualInfo μ X Z - mutualInfo μ Y Z - mutualInfo μ X Y := by
    rw [← hdef, ← hMI]
    exact hΔ
  obtain ⟨hXZ2, hYZ2, hlow, hup, hcore⟩ :=
    hpar Ω α β d μ X Y Z P Q ε τ hμ hPQ hε hLL₁ hτ hM' hXZ hYZ hΔ'
  have hX' := imageFactorization_eq_iff X
  have hY' := imageFactorization_eq_iff Y
  have hXZ' : mutualInfo μ (imageFactorization X) Z ≤ 2 / c := by
    rw [← mutualInfo_congr hμ.1 (g := Z) (g' := Z) hX' (fun _ _ => Iff.rfl)]
    exact hXZ2
  have hYZ' : mutualInfo μ (imageFactorization Y) Z ≤ 2 / c := by
    rw [← mutualInfo_congr hμ.1 (g := Z) (g' := Z) hY' (fun _ _ => Iff.rfl)]
    exact hYZ2
  have hH' : c * (exp (-8 / c) / 2) / 2 * log d ≤
      entropy μ Z - mutualInfo μ (imageFactorization X) (imageFactorization Y) := by
    rw [← mutualInfo_congr hμ.1 hX' hY']
    exact hcore
  have hL₀' : L₀ ≤ log d := by
    have := (div_le_iff₀ (mul_pos hc hE₀pos)).1 hLL₀
    linarith [le_abs_self L₀]
  obtain ⟨m, hm1, hm2, Hm⟩ := hD Ω {s // s ∈ univ.image X} {s // s ∈ univ.image Y} d μ
    (imageFactorization X) (imageFactorization Y) Z (fun a => P a.1) (fun b => Q b.1) hμ hPQ
    hXZ' hYZ' hH' hL₀'
  refine ⟨m, ?_, ?_, Hm⟩
  · have := mul_le_mul_of_nonneg_left hlow (half_pos hc₁pos).le
    linarith
  · have := le_abs_self (log (4 / (c * log 2)))
    linarith

set_option maxHeartbeats 1000000 in
theorem parity_all_scales (c : ℝ) (hc : 0 < c)
    (h : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∃ τ ≥ 0, PaletteParityLaw c ε τ) :
    ∃ α : ℝ, 0 < α ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      RuzsaSzemerediGraph N ((N : ℝ) ^ (1 / 2 + c * exp (-8 / c) / 256)) (α * N) := by
  obtain ⟨ε₀, hε₀, hlaw⟩ := h
  obtain ⟨α₀, L₂, hα₀, hone⟩ := parity_one_scale c hc
  set δ₀ := c * (exp (-8 / c) / 2) / 2 / 32 with hδ₀
  have hE : 0 < exp (-8 / c) / 2 := half_pos (exp_pos _)
  have hδ₀pos : 0 < δ₀ := div_pos (half_pos (mul_pos hc hE)) (by norm_num)
  set a := c * (exp (-8 / c) / 2) / 2 / 2 * (c * (exp (-8 / c) / 2)) with ha
  have hapos : 0 < a := mul_pos (half_pos (half_pos (mul_pos hc hE))) (mul_pos hc hE)
  set α₁ := min α₀ 1 with hα₁
  have hα₁pos : 0 < α₁ := lt_min hα₀ one_pos
  have hα₁1 : α₁ ≤ 1 := min_le_right _ _
  set r : ℕ := ⌈max 5 (5 * (1 + 2 * δ₀) / δ₀)⌉₊ with hr
  have hr5 : (5 : ℝ) ≤ r := (le_max_left _ _).trans (Nat.le_ceil _)
  have hrδ : 5 * (1 + 2 * δ₀) / δ₀ ≤ r := (le_max_right _ _).trans (Nat.le_ceil _)
  have hrpos : (0 : ℝ) < r := by linarith
  set ra : ℕ := ⌈(r : ℝ) / a⌉₊ with hra
  set T₀ := max (max L₂ (log (1 / ε₀))) 0 + 1 with hT₀
  refine ⟨α₁ ^ ra / 2, half_pos (pow_pos hα₁pos _), ⌈exp (r * T₀)⌉₊, fun N hN => ?_⟩
  have hNexp : exp (r * T₀) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < N := (exp_pos _).trans_le hNexp
  have hlogN : r * T₀ ≤ log N := by
    rw [le_log_iff_exp_le hNpos]
    exact hNexp
  set T := log (N : ℝ) / r with hT
  have hTT₀ : T₀ ≤ T := by
    rw [hT, le_div_iff₀ hrpos]
    linarith
  have hm1 := le_max_left (max L₂ (log (1 / ε₀))) 0
  have hm2 := le_max_right (max L₂ (log (1 / ε₀))) 0
  have hTL₂ : L₂ ≤ T := by linarith [le_max_left L₂ (log (1 / ε₀))]
  have hTε₀ : log (1 / ε₀) < T := by linarith [le_max_right L₂ (log (1 / ε₀))]
  have hTpos : 0 < T := by linarith
  have hlogε : log (1 / exp (-T)) = T := by
    rw [one_div, ← exp_neg, neg_neg, log_exp]
  have hεlt : exp (-T) < ε₀ := by
    have : exp (-T) < exp (-log (1 / ε₀)) := exp_lt_exp.2 (by linarith)
    rwa [one_div, log_inv, neg_neg, exp_log hε₀] at this
  obtain ⟨τ, hτ, hl⟩ := hlaw (exp (-T)) (exp_pos _) hεlt
  obtain ⟨n, hn1, hn2, Hn⟩ := hone (exp (-T)) τ (exp_pos _) (by rw [hlogε]; exact hTL₂) hτ hl
  rw [hlogε] at hn1 hn2
  have hlogn : 0 < log (n : ℝ) := lt_of_lt_of_le (mul_pos hapos hTpos) hn1
  have hn1' : (1 : ℝ) < n := by
    by_contra h'
    push Not at h'
    have : log (n : ℝ) ≤ 0 := log_nonpos (Nat.cast_nonneg n) h'
    linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogNT : log (N : ℝ) = r * T := by
    rw [hT]
    field_simp
  set s := ⌊log (N : ℝ) / log n⌋₊ with hs
  have hratio : (r : ℝ) / 5 ≤ log (N : ℝ) / log n := by
    rw [div_le_div_iff₀ (by norm_num) hlogn, hlogNT]
    nlinarith [mul_le_mul_of_nonneg_left hn2 hrpos.le]
  have hs1 : 1 ≤ s := by
    rw [hs, Nat.one_le_floor_iff]
    have : (1 : ℝ) ≤ r / 5 := by rw [le_div_iff₀ (by norm_num)]; linarith
    linarith
  have hsle : (s : ℝ) * log n ≤ log N := by
    have := Nat.floor_le (div_nonneg (log_natCast_nonneg N) hlogn.le)
    rw [← hs, le_div_iff₀ hlogn] at this
    exact this
  have hsgt : log (N : ℝ) < (s + 1) * log n := by
    have := Nat.lt_floor_add_one (log (N : ℝ) / log n)
    rw [← hs, div_lt_iff₀ hlogn] at this
    exact this
  have hsra : s ≤ ra := by
    have h1 : (s : ℝ) ≤ r / a := by
      have h2 : (s : ℝ) * (a * T) ≤ r * T := by
        have := mul_le_mul_of_nonneg_left hn1 (Nat.cast_nonneg s)
        linarith
      rw [le_div_iff₀ hapos]
      nlinarith
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hns : ((n : ℝ) ^ s) ≤ N := by
    rw [← exp_log hNpos, ← exp_log (pow_pos hnpos s), log_pow]
    exact exp_le_exp.2 hsle
  have hnspos : (0 : ℝ) < (n : ℝ) ^ s := pow_pos hnpos s
  set t := ⌊(N : ℝ) / (n : ℝ) ^ s⌋₊ with ht
  have hx1 : (1 : ℝ) ≤ N / (n : ℝ) ^ s := by rw [le_div_iff₀ hnspos]; linarith
  have ht1 : 1 ≤ t := by rw [ht, Nat.one_le_floor_iff]; exact hx1
  have htn : (t : ℝ) * (n : ℝ) ^ s ≤ N := by
    have := Nat.floor_le (le_trans zero_le_one hx1)
    rw [← ht, le_div_iff₀ hnspos] at this
    exact this
  have htn2 : (N : ℝ) / 2 ≤ t * (n : ℝ) ^ s := by
    have h1 : (N : ℝ) / (n : ℝ) ^ s / 2 ≤ t := nat_floor_ge_half hx1
    have h2 := mul_le_mul_of_nonneg_right h1 hnspos.le
    have e : (N : ℝ) / (n : ℝ) ^ s / 2 * (n : ℝ) ^ s = N / 2 := by
      rw [div_right_comm, div_mul_cancel₀ _ hnspos.ne']
    linarith
  have Hn' := Hn.mono le_rfl (mul_le_mul_of_nonneg_right (min_le_left α₀ 1) hnpos.le)
  have hk0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 2 + δ₀) := rpow_nonneg hnpos.le _
  obtain ⟨L', R', _, _, hL', hR', Hp⟩ := Hn'.pow hk0 (mul_nonneg hα₁pos.le hnpos.le) s
  have Hc := Hp.copies (t := t) (by omega)
  rw [Fintype.card_fin] at hL' hR'
  have hcard : Fintype.card (Fin t × L') ≤ N := by
    rw [Fintype.card_prod, Fintype.card_fin, hL']
    exact_mod_cast htn
  have hcard' : Fintype.card (Fin t × R') ≤ N := by
    rw [Fintype.card_prod, Fintype.card_fin, hR']
    exact_mod_cast htn
  refine ruzsaSzemerediGraph_of_hasInducedMatchings (Hc.mono ?_ ?_) hcard hcard'
  · rw [← rpow_natCast, ← rpow_mul hnpos.le, rpow_def_of_pos hNpos, rpow_def_of_pos hnpos]
    refine exp_le_exp.2 ?_
    have h1 : log (N : ℝ) - log n ≤ s * log n := by linarith
    have hlogn5 : log (n : ℝ) ≤ 5 * log N / r := by
      rw [le_div_iff₀ hrpos, hlogNT]
      nlinarith [mul_le_mul_of_nonneg_left hn2 hrpos.le]
    have hyr : 5 * (1 / 2 + δ₀) / r ≤ δ₀ / 2 := by
      rw [div_le_iff₀ hrpos]
      rw [div_le_iff₀ hδ₀pos] at hrδ
      linarith
    have hlogN0 : 0 ≤ log (N : ℝ) := log_natCast_nonneg N
    have e : c * exp (-8 / c) / 256 = δ₀ / 2 := by rw [hδ₀]; ring
    rw [e]
    have h2 : (1 / 2 + δ₀) * (log (N : ℝ) - 5 * log N / r) ≤ (1 / 2 + δ₀) * (s * log n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : (1 / 2 + δ₀) * (5 * log N / r) ≤ δ₀ / 2 * log N := by
      have := mul_le_mul_of_nonneg_right hyr hlogN0
      calc (1 / 2 + δ₀) * (5 * log N / r) = 5 * (1 / 2 + δ₀) / r * log N := by ring
        _ ≤ δ₀ / 2 * log N := this
    linarith
  · have hpow : α₁ ^ ra ≤ α₁ ^ s := pow_le_pow_of_le_one hα₁pos.le hα₁1 hsra
    rw [mul_pow]
    calc α₁ ^ ra / 2 * N = α₁ ^ ra * (N / 2) := by ring
      _ ≤ α₁ ^ s * (t * (n : ℝ) ^ s) :=
          mul_le_mul hpow htn2 (by positivity) (pow_nonneg hα₁pos.le _)
      _ = t * (α₁ ^ s * (n : ℝ) ^ s) := by ring

end

end B0154
