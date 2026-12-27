module

public import B0154.Parity.Parameters
public import B0154.Graph.Average

@[expose] public section

namespace B0154

open Finset Real Classical

noncomputable section

variable {Ω₀ S T : Type} [Fintype Ω₀] {d : ℕ}

theorem card_cube : Fintype.card (Fin d → ZMod 2) = 2 ^ d := by simp

theorem isLaw_uniform (h : 0 < Fintype.card Ω₀) :
    IsLaw (fun _ : Ω₀ × (Fin d → ZMod 2) => 1 / ((Fintype.card Ω₀ : ℝ) * 2 ^ d)) := by
  refine ⟨fun _ => by positivity, ?_⟩
  rw [sum_const, card_univ, Fintype.card_prod, card_cube, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card Ω₀ := by exact_mod_cast h
  push_cast
  field_simp

theorem isUniformIndep_prod (κ : ℝ) (g : Ω₀ → T) :
    IsUniformIndep (fun _ : Ω₀ × (Fin d → ZMod 2) => κ) (fun ω => ω.2) (fun ω => g ω.1) := by
  intro u w
  simp only [law, sum_const, nsmul_eq_mul]
  have h1 : (univ.filter fun p : Ω₀ × (Fin d → ZMod 2) => (p.2, g p.1) = (u, w)) =
      (univ.filter fun a => g a = w) ×ˢ {u} := by
    ext ⟨a, v⟩
    simp [and_comm]
    exact fun _ => eq_comm
  have h2 : (univ.filter fun p : Ω₀ × (Fin d → ZMod 2) => g p.1 = w) =
      (univ.filter fun a => g a = w) ×ˢ univ := by
    ext ⟨a, v⟩
    simp
  rw [h1, h2, card_product, card_product, card_singleton, card_univ, card_cube]
  push_cast
  field_simp

theorem entropy_uniform_of_injective (h : 0 < Fintype.card Ω₀) {g : Ω₀ → S}
    (hg : Function.Injective g) :
    entropy (fun _ : Ω₀ × (Fin d → ZMod 2) => 1 / ((Fintype.card Ω₀ : ℝ) * 2 ^ d))
      (fun ω => g ω.1) = log (Fintype.card Ω₀) := by
  have hn : (0 : ℝ) < Fintype.card Ω₀ := by exact_mod_cast h
  have hlaw : ∀ ω : Ω₀ × (Fin d → ZMod 2),
      law (fun _ : Ω₀ × (Fin d → ZMod 2) => 1 / ((Fintype.card Ω₀ : ℝ) * 2 ^ d))
        (fun ω => g ω.1) (g ω.1) = 1 / Fintype.card Ω₀ := by
    intro ω
    simp only [law, sum_const, nsmul_eq_mul]
    have e : (univ.filter fun p : Ω₀ × (Fin d → ZMod 2) => g p.1 = g ω.1) = {ω.1} ×ˢ univ := by
      ext ⟨a, v⟩
      simp [hg.eq_iff]
      exact eq_comm
    rw [e, card_product, card_singleton, card_univ, card_cube]
    push_cast
    field_simp
  rw [entropy_eq (fun _ => by positivity), sum_congr rfl fun ω _ => by rw [hlaw ω]]
  simp only [one_div, log_inv, neg_neg, sum_const, card_univ, Fintype.card_prod, card_cube,
    nsmul_eq_mul]
  push_cast
  field_simp

variable {N : ℕ}

theorem paletteParityLaw_of_graph {E : Finset (Fin N × Fin N)} {col : Fin N × Fin N → ℕ}
    (hE : IsInducedMatchingPartition E col) (hd : (E.image col).card = d) (hne : E.Nonempty)
    {c ε : ℝ}
    (h : ∀ HX HY HZ : ℝ, HX ≤ log N → HY ≤ log N → 0 ≤ HZ → HZ ≤ log d →
      0 < d * log 2 - HZ ∧ HX + HZ - log E.card ≤ ε * (d * log 2 - HZ) ∧
      HY + HZ - log E.card ≤ ε * (d * log 2 - HZ) ∧
      c * ε * log (1 / ε) * (d * log 2 - HZ) ≤ 3 * log E.card - HZ - 2 * HX - 2 * HY) :
    PaletteParityLaw c ε 0 := by
  obtain ⟨eT⟩ : Nonempty ((E.image col) ≃ Fin d) :=
    ⟨(E.image col).equivFin.trans (finCongr hd)⟩
  let zof : {e // e ∈ E} → Fin d := fun e => eT ⟨col e.1, mem_image_of_mem col e.2⟩
  let μ : {e // e ∈ E} × (Fin d → ZMod 2) → ℝ :=
    fun _ => 1 / ((Fintype.card {e // e ∈ E} : ℝ) * 2 ^ d)
  let X : {e // e ∈ E} × (Fin d → ZMod 2) → Fin N := fun ω => ω.1.1.1
  let Y : {e // e ∈ E} × (Fin d → ZMod 2) → Fin N := fun ω => ω.1.1.2
  let Z : {e // e ∈ E} × (Fin d → ZMod 2) → Fin d := fun ω => zof ω.1
  let U : {e // e ∈ E} × (Fin d → ZMod 2) → (Fin d → ZMod 2) := fun ω => ω.2
  let P : Fin N → Finset (Fin d) :=
    fun x => univ.filter fun z => ∃ e ∈ E, e.1 = x ∧ col e = (eT.symm z).1
  let Q : Fin N → Finset (Fin d) :=
    fun y => univ.filter fun z => ∃ e ∈ E, e.2 = y ∧ col e = (eT.symm z).1
  have hcard : 0 < Fintype.card {e // e ∈ E} := by
    rw [Fintype.card_coe]
    exact hne.card_pos
  have hμ : IsLaw μ := isLaw_uniform hcard
  have hU : IsUniformIndep μ U (fun ω => (X ω, Y ω, Z ω)) :=
    isUniformIndep_prod _ (fun e => (e.1.1, e.1.2, zof e))
  have hzof : ∀ e e' : {e // e ∈ E}, zof e = zof e' → col e.1 = col e'.1 := fun e e' h' =>
    congrArg Subtype.val (eT.injective h')
  have hPQ : ∀ ω, 0 < μ ω → P (X ω) ∩ Q (Y ω) = {Z ω} := by
    rintro ⟨⟨⟨x, y⟩, hxy⟩, u⟩ _
    ext z
    simp only [P, Q, X, Y, Z, zof, mem_inter, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨⟨x1, y1⟩, he1, hx1, hc1⟩, ⟨⟨x2, y2⟩, he2, hy2, hc2⟩⟩
      simp only at hx1 hy2 hc1 hc2
      subst hx1 hy2
      have hi := hE.2 x1 x2 y2 y1 hxy he1 he2 (hc1.trans hc2.symm)
      rw [eq_comm, ← Equiv.eq_symm_apply, Subtype.ext_iff]
      exact hi.trans hc1
    · rintro rfl
      refine ⟨⟨(x, y), hxy, rfl, ?_⟩, ⟨(x, y), hxy, rfl, ?_⟩⟩ <;> simp
  obtain ⟨hMI, he1, -, he3, -, hdef⟩ := paletteParityLaw_entropies hμ hU hPQ
  have hXY : entropy μ (fun ω => (X ω, Y ω)) = log E.card := by
    rw [← Fintype.card_coe E]
    exact entropy_uniform_of_injective hcard Subtype.val_injective
  have hedge : ∀ ω ω' : {e // e ∈ E} × (Fin d → ZMod 2),
      zof ω.1 = zof ω'.1 → (X ω = X ω' ∨ Y ω = Y ω') → (X ω, Y ω) = (X ω', Y ω') := by
    intro ω ω' hz hxy
    have hc := hzof _ _ hz
    by_contra hne'
    have hne'' : ω.1.1 ≠ ω'.1.1 := fun h' => hne' (by simp only [X, Y, h'])
    have := hE.1 _ ω.1.2 _ ω'.1.2 hc hne''
    rcases hxy with h' | h'
    · exact this.1 h'
    · exact this.2 h'
  have hXZ : entropy μ (fun ω => (X ω, Z ω)) = log E.card := by
    rw [← hXY]
    refine entropy_congr hμ.1 fun ω ω' _ _ => ⟨fun h' => ?_, fun h' => ?_⟩
    · rw [Prod.mk.injEq] at h'
      exact hedge ω ω' h'.2 (Or.inl h'.1)
    · have e : ω.1 = ω'.1 := Subtype.ext h'
      simp only [X, Z, e]
  have hYZ : entropy μ (fun ω => (Y ω, Z ω)) = log E.card := by
    rw [← hXY]
    refine entropy_congr hμ.1 fun ω ω' _ _ => ⟨fun h' => ?_, fun h' => ?_⟩
    · rw [Prod.mk.injEq] at h'
      exact hedge ω ω' h'.2 (Or.inr h'.1)
    · have e : ω.1 = ω'.1 := Subtype.ext h'
      simp only [Y, Z, e]
  obtain ⟨h1, h2, h3, h4⟩ := h _ _ _ (entropy_le_log_dim hμ X) (entropy_le_log_dim hμ Y)
    (entropy_nonneg hμ Z) (entropy_le_log_dim hμ Z)
  refine ⟨{e // e ∈ E} × (Fin d → ZMod 2), inferInstance, μ, d, Fin N, Fin N, X, Y, Z, U, P, Q,
    ?_⟩
  show IsLaw μ ∧ IsUniformIndep μ U (fun ω => (X ω, Y ω, Z ω)) ∧
    (∀ ω, 0 < μ ω → P (X ω) ∩ Q (Y ω) = {Z ω}) ∧ 0 < mutualInfo μ U (addUnitVector U Z) + 0 ∧
    condMutualInfo μ U (withParity X P U) (addUnitVector U Z) ≤
      ε * (mutualInfo μ U (addUnitVector U Z) + 0) ∧
    condMutualInfo μ U (withParity Y Q U) (addUnitVector U Z) ≤
      ε * (mutualInfo μ U (addUnitVector U Z) + 0) ∧
    c * ε * log (1 / ε) * (mutualInfo μ U (addUnitVector U Z) + 0) ≤
      ingletonDeficit μ U (addUnitVector U Z) (withParity X P U) (withParity Y Q U)
  simp only [mutualInfo] at he1 he3 hdef
  simp only [add_zero]
  rw [hMI]
  rw [hXZ] at he1
  rw [hYZ] at he3
  rw [hXY] at hdef
  refine ⟨hμ, hU, hPQ, h1, ?_, ?_, ?_⟩
  · rw [he1]; exact h2
  · rw [he3]; exact h3
  · rw [hdef]; linarith

theorem exists_partition_card_eq {E : Finset (Fin N × Fin N)} {col : Fin N × Fin N → ℕ}
    (hE : IsInducedMatchingPartition E col) (hdk : d ≤ (E.image col).card) (hd : 0 < d) {s : ℝ}
    (hs : s * ((E.image col).card : ℝ) ≤ E.card) :
    ∃ E' : Finset (Fin N × Fin N), IsInducedMatchingPartition E' col ∧
      (E'.image col).card = d ∧ s * d ≤ E'.card := by
  obtain ⟨T, hT, hTd, hsum⟩ := exists_subset_card_mul_sum_ge
    (fun i => ((E.filter fun e => col e = i).card : ℝ)) d _ (E.image col) rfl hdk
  have hfib := card_eq_sum_card_fiberwise (f := col) (s := E) (t := E.image col)
    fun e he => mem_image_of_mem col he
  have hsumE : ∑ i ∈ E.image col, ((E.filter fun e => col e = i).card : ℝ) = E.card := by
    rw [hfib, Nat.cast_sum]
  have hcard : ((E.filter fun e => col e ∈ T).card : ℝ) =
      ∑ i ∈ T, ((E.filter fun e => col e = i).card : ℝ) := by
    have h := card_eq_sum_card_fiberwise (f := col) (s := E.filter fun e => col e ∈ T) (t := T)
      fun e he => (mem_filter.1 he).2
    rw [h, Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [filter_filter]
    have e : (E.filter fun e => col e ∈ T ∧ col e = i) = E.filter fun e => col e = i :=
      filter_congr fun e _ => ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hi, h⟩⟩
    rw [e]
  refine ⟨E.filter fun e => col e ∈ T, IsInducedMatchingDecomposition.filter hE T, ?_, ?_⟩
  · rw [← hTd]
    congr 1
    ext i
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨e, ⟨_, he⟩, rfl⟩
      exact he
    · intro hi
      obtain ⟨e, he, rfl⟩ := mem_image.1 (hT hi)
      exact ⟨e, ⟨he, hi⟩, rfl⟩
  · rw [hsumE, ← hcard] at hsum
    have hk : (0 : ℝ) < (E.image col).card := by exact_mod_cast lt_of_lt_of_le hd hdk
    refine le_of_mul_le_mul_right ?_ hk
    calc s * d * ((E.image col).card : ℝ) = s * ((E.image col).card : ℝ) * d := by ring
      _ ≤ E.card * d := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg d)
      _ ≤ _ := hsum

set_option maxHeartbeats 1000000 in
theorem paletteParityLaw_of_graphs {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {N₀ : ℕ}
    (hG : ∀ N ≥ N₀, RuzsaSzemerediGraphAvg N ((N : ℝ) ^ (1 / 2 + δ)) (α * N)) :
    ∃ c > 0, c = δ / (3 * (1 + 2 * δ) * log (2 / min α 1)) ∧
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → PaletteParityLaw c ε 0 := by
  set a := min α 1 with ha
  have ha0 : 0 < a := lt_min hα one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  have haα : a ≤ α := min_le_left _ _
  set t := log (2 / a) with ht
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hta : log a = log 2 - t := by
    rw [ht, log_div two_ne_zero ha0.ne']
    ring
  have hloga : log a ≤ 0 := log_nonpos ha0.le ha1
  have ht2 : log 2 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  set ρ := 2 / (1 + 2 * δ) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ2 : ρ < 2 := by
    rw [hρ, div_lt_iff₀ (by linarith)]
    linarith
  have hρδ : ρ * (1 / 2 + δ) = 1 := by
    rw [hρ]
    field_simp
  set c := (2 - ρ) / (12 * t) with hc
  have hc0 : 0 < c := div_pos (by linarith) (by linarith)
  have hceq : c = δ / (3 * (1 + 2 * δ) * t) := by
    rw [hc, hρ]
    field_simp
    ring
  set K := max ((log 2 + 3 * t) / (3 / 4 * (2 - ρ))) (log ((N₀ : ℝ) + 1) / ρ) with hK
  refine ⟨c, hc0, hceq, min (1 / 2) (exp (-K)), lt_min (by norm_num) (exp_pos _),
    fun ε hε hε₀ => ?_⟩
  have hε2 : ε < 1 / 2 := lt_of_lt_of_le hε₀ (min_le_left _ _)
  have hεK : ε < exp (-K) := lt_of_lt_of_le hε₀ (min_le_right _ _)
  set Lε := log (1 / ε) with hL
  have hLK : K < Lε := by
    have := log_lt_log hε hεK
    rw [log_exp] at this
    rw [hL, one_div, log_inv]
    linarith
  have hK1 : (log 2 + 3 * t) / (3 / 4 * (2 - ρ)) < Lε := lt_of_le_of_lt (le_max_left _ _) hLK
  have hK2 : log ((N₀ : ℝ) + 1) / ρ < Lε := lt_of_le_of_lt (le_max_right _ _) hLK
  have hb : log 2 + 3 * t ≤ 3 / 4 * (2 - ρ) * Lε := by
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 3 / 4 * (2 - ρ))).1 hK1
    linarith
  have hb' : log ((N₀ : ℝ) + 1) ≤ ρ * Lε := by
    have := (div_lt_iff₀ hρ0).1 hK2
    linarith
  have hL0 : 0 < Lε := by
    rw [hL]
    exact log_pos ((one_lt_div hε).2 (by linarith))
  set d := ⌈2 * t / (ε * log 2)⌉₊ with hd
  have hεl : 0 < ε * log 2 := mul_pos hε hl2
  have hd1 : 2 * t / (ε * log 2) ≤ d := Nat.le_ceil _
  have hd2 : (d : ℝ) < 2 * t / (ε * log 2) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdε : 2 * t ≤ ε * log 2 * d := by
    have := (div_le_iff₀ hεl).1 hd1
    linarith
  have hdε' : ε * log 2 * d ≤ 2 * t + ε * log 2 := by
    have := mul_lt_mul_of_pos_left hd2 hεl
    rw [mul_add, mul_div_cancel₀ _ hεl.ne', mul_one] at this
    linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hεd : 2 ≤ ε * d := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hd4 : (4 : ℝ) ≤ d := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hdpos : (0 : ℝ) < d := by linarith
  have hlogd : Lε ≤ log d := by
    rw [hL]
    refine log_le_log (by positivity) ?_
    rw [div_le_iff₀ hε]
    linarith
  set x := (d : ℝ) ^ ρ with hx
  have hx1 : 1 ≤ x := one_le_rpow (by linarith) hρ0.le
  set N := ⌈x⌉₊ with hN
  have hNx : x ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 2 * x := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
    linarith
  have hlogx : log x = ρ * log d := log_rpow hdpos ρ
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogN : log N ≤ log 2 + ρ * log d := by
    rw [← hlogx, ← log_mul two_ne_zero (by linarith)]
    exact log_le_log hNpos hN2
  have hNN₀ : N₀ ≤ N := by
    have h1 : log ((N₀ : ℝ) + 1) ≤ log x := by
      rw [hlogx]
      nlinarith
    have h2 := (log_le_log_iff (by positivity) (by linarith)).1 h1
    have : (N₀ : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hNd : (d : ℝ) ≤ (N : ℝ) ^ (1 / 2 + δ) := by
    calc (d : ℝ) = x ^ (1 / 2 + δ) := by rw [hx, ← rpow_mul hdpos.le, hρδ, rpow_one]
      _ ≤ (N : ℝ) ^ (1 / 2 + δ) := rpow_le_rpow (by linarith) hNx (by linarith)
  obtain ⟨E, col, hE, hk, hs⟩ := hG N hNN₀
  have hdk : d ≤ (E.image col).card := by exact_mod_cast hNd.trans hk
  obtain ⟨E', hE'part, hE'd, hE'big'⟩ :=
    exists_partition_card_eq hE hdk (by exact_mod_cast hdpos) hs
  have hE'big : a * N * d ≤ E'.card :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haα hNpos.le) hd0) hE'big'
  have hE'pos : (0 : ℝ) < E'.card :=
    lt_of_lt_of_le (mul_pos (mul_pos ha0 hNpos) hdpos) hE'big
  have hne' : E'.Nonempty := by
    rw [← card_pos]
    exact_mod_cast hE'pos
  refine paletteParityLaw_of_graph hE'part hE'd hne' ?_
  intro HX HY HZ hX hY hZ0 hZ
  have hη : log a + log N + log d ≤ log E'.card := by
    rw [← log_mul ha0.ne' hNpos.ne', ← log_mul (by positivity) hdpos.ne']
    exact log_le_log (by positivity) hE'big
  have hhalf := log_le_half_mul_log_two hd4
  have hM : d * log 2 / 2 ≤ d * log 2 - HZ := by linarith
  have hMpos : 0 < (d : ℝ) * log 2 / 2 := by positivity
  have hMle : d * log 2 - HZ ≤ d * log 2 := by linarith
  have hεt : t ≤ ε * (d * log 2 / 2) := by linarith
  have hεM2 : ε * (d * log 2 / 2) ≤ ε * (d * log 2 - HZ) := mul_le_mul_of_nonneg_left hM hε.le
  have hεM : ε * (d * log 2 - HZ) ≤ 3 * t := by
    have h1 : ε * (d * log 2 - HZ) ≤ ε * (d * log 2) := mul_le_mul_of_nonneg_left hMle hε.le
    have h2 : ε * log 2 ≤ t := by nlinarith
    linarith
  have hΔ : (2 - ρ) * Lε / 4 ≤ 3 * log E'.card - HZ - 2 * HX - 2 * HY := by
    have : (2 - ρ) * Lε ≤ (2 - ρ) * log d := mul_le_mul_of_nonneg_left hlogd (by linarith)
    linarith
  have hcL : c * Lε * (3 * t) = (2 - ρ) * Lε / 4 := by
    rw [hc]
    field_simp
    ring
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  calc c * ε * Lε * (d * log 2 - HZ) = c * Lε * (ε * (d * log 2 - HZ)) := by ring
    _ ≤ c * Lε * (3 * t) := mul_le_mul_of_nonneg_left hεM (mul_pos hc0 hL0).le
    _ = (2 - ρ) * Lε / 4 := hcL
    _ ≤ _ := hΔ

end

end B0154
