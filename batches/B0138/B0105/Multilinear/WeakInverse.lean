module

public import B0105.Multilinear.ConvolutionApproximation
public import B0105.Multilinear.StrongInverse
public import B0105.Multilinear.Homogenise

@[expose] public section

namespace B0105

open B0055
open B0057

open Finset Function Module
open scoped Classical BigOperators ComplexConjugate

noncomputable section

theorem inv_pow_le_div_of_le {q : ℝ} (hq : 2 ≤ q) (P a : ℕ) :
    (q ^ (P + a + 3))⁻¹ ≤ (q ^ P)⁻¹ / (2 ^ a * 8) := by
  have hP : 0 < q ^ P := pow_pos (by linarith) P
  have h1 : (2 : ℝ) ^ a ≤ q ^ a := pow_le_pow_left₀ (by norm_num) hq a
  have h2 : (2 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq 3
  have e1 : q ^ (P + a + 3) = q ^ P * q ^ a * q ^ 3 := by ring
  rw [e1, div_eq_mul_inv, ← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  have h8 : (8 : ℝ) ≤ q ^ 3 := by norm_num at h2; exact h2
  calc q ^ P * (2 ^ a * 8) ≤ q ^ P * (q ^ a * q ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h8 (by norm_num) (by positivity)) hP.le
    _ = q ^ P * q ^ a * q ^ 3 := by ring

theorem weakInverseWith_of_convApproxWith {m C : ℕ} (hCv : ConvApproxWith (m + 1) (m + 1) C) :
    ∃ C', WeakInverseWith (m + 1) C' := by
  set C₁ := m + 8 + 2 * 2 ^ (m + 1) + 1
  set C₂ := C * (1 + C₁) ^ C + C₁ * C
  refine ⟨2 ^ (2 * (m + 1)) * 2 * C₂ + (2 ^ (2 * (m + 1)) * 2) + C₂, ?_⟩
  intro K V ι H _ _ _ _ _ _ _ _ _ _ I A c hI hA hc
  set q := Fintype.card K with hq
  set N := Fintype.card (ι → V) with hN
  set P := c * 2 ^ (m + 1) with hP
  set ρ := P + (m + 1) + 3 with hρ
  set e := P + 0 + 3 with he
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  set κr : ℝ := ((q : ℝ) ^ P)⁻¹ with hκr
  have hκpos : 0 < κr := by positivity
  obtain ⟨h, hh⟩ := exists_outer_approximation (K := K) (H := H) (fun _ : Fin 1 => A) ρ
  have hh1 : #{x | A x ≠ 0 ∧ h (A x) = 0} * q ^ ρ ≤ N := by
    have := hh fun _ => 1
    simp only [Fin.sum_univ_one, one_smul] at this
    exact this
  let α : Fin (1 + ρ) → (ι → V) → K := fun w x => h (A x) w
  have hα : ∀ w, IsMultilinear K I (α w) := fun w =>
    hA.linearMap_comp ((LinearMap.proj w).comp h)
  set cs := I.toList
  have hcsl : cs.length = m + 1 := by rw [length_toList, hI]
  obtain ⟨κ, _, β, g, G, E, hκ, hGc, hβ, hg, hGm, -, hEs, hEc, happ⟩ :=
    hCv K V ι I (1 + ρ) α cs e hI hcsl (nodup_toList I) (fun d hd => mem_toList.1 hd) hα
  let indA : (ι → V) → ℝ := fun x => if A x = 0 then 1 else 0
  set f := iteratedConvolution cs (zeroIndicator α)
  set f' := iteratedConvolution cs indA
  have hzI : ∀ x, zeroIndicator α x = if h (A x) = 0 then 1 else 0 := fun x => by
    unfold zeroIndicator
    exact if_congr ⟨fun h' => funext h', fun h' w => congr_fun h' w⟩ rfl rfl
  have hindA0 : ∀ x, 0 ≤ indA x := fun x => by simp only [indA]; split_ifs <;> norm_num
  have hindle : ∀ x, indA x ≤ zeroIndicator α x := fun x => by
    rw [hzI]
    simp only [indA]
    split_ifs with h1 h2 <;> norm_num
    exact h2 (by rw [h1, map_zero])
  have hEind : (q : ℝ) ^ c * 𝔼 x, indA x ≥ 1 := by
    have hc' : (N : ℝ) ≤ (q : ℝ) ^ c * #{x | A x = 0} := by
      have : Nat.card {x // A x = 0} = #{x | A x = 0} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [this] at hc
      exact_mod_cast hc
    rw [expect_eq_sum_div_card, card_univ, ← hN]
    have hs : ∑ x, indA x = (#{x | A x = 0} : ℝ) := by
      simp only [indA]
      rw [sum_boole]
    rw [hs, mul_div_assoc', ge_iff_le, le_div_iff₀ hNpos, one_mul]
    exact hc'
  have hEf : κr ≤ 𝔼 x, f x := by
    have h1 := pow_expect_le_expect_iteratedConvolution cs (zeroIndicator_nonneg α)
    rw [hcsl] at h1
    refine le_trans ?_ h1
    have h2 : 𝔼 x, indA x ≤ 𝔼 x, zeroIndicator α x := expect_le_expect fun x _ => hindle x
    have h3 : ((q : ℝ) ^ c)⁻¹ ≤ 𝔼 x, indA x := by
      rw [inv_le_iff_one_le_mul₀' (by positivity)]
      exact hEind
    have h4 := pow_le_pow_left₀ (by positivity) (h3.trans h2) (2 ^ (m + 1))
    rw [hκr, hP, pow_mul, ← inv_pow]
    exact h4
  have hf0 : ∀ x, 0 ≤ f x := iteratedConvolution_nonneg cs (zeroIndicator_nonneg α)
  have hf1 : ∀ x, f x ≤ 1 :=
    iteratedConvolution_le_one cs (zeroIndicator_nonneg α) (zeroIndicator_le_one α)
  have heκ : ((q : ℝ) ^ e)⁻¹ ≤ κr / 8 := by
    have := inv_pow_le_div_of_le hqR P 0
    simpa using this
  have hEcR : (#{x | x ∈ E} : ℝ) ≤ N * ((q : ℝ) ^ e)⁻¹ := by
    have h' : (#{x | x ∈ E} : ℝ) * (q : ℝ) ^ e ≤ N := by exact_mod_cast hEc
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h'
  obtain ⟨x₀, hx₀E, hx₀⟩ : ∃ x₀, x₀ ∉ E ∧ κr / 2 ≤ f x₀ := by
    by_contra hne
    simp only [not_exists, not_and, not_le] at hne
    have hs : ∑ x, f x = ∑ x ∈ univ.filter (fun x => x ∈ E), f x +
        ∑ x ∈ univ.filter (fun x => x ∉ E), f x := (sum_filter_add_sum_filter_not _ _ _).symm
    have hs1 : ∑ x ∈ univ.filter (fun x => x ∈ E), f x ≤ #{x | x ∈ E} := by
      have := sum_le_sum (s := univ.filter (fun x => x ∈ E)) fun x _ => hf1 x
      simpa using this
    have hs2 : ∑ x ∈ univ.filter (fun x => x ∉ E), f x ≤ #{x | x ∉ E} * (κr / 2) := by
      have := sum_le_sum (s := univ.filter (fun x => x ∉ E)) fun x hx =>
        (hne x (mem_filter.1 hx).2).le
      simpa using this
    have hcE : (#{x | x ∉ E} : ℝ) ≤ N := by
      have : #{x | x ∉ E} ≤ N := by rw [hN, ← card_univ]; exact card_filter_le _ _
      exact_mod_cast this
    have hEf' : κr * N ≤ ∑ x, f x := by
      rw [expect_eq_sum_div_card, card_univ, ← hN, le_div_iff₀ hNpos] at hEf
      linarith
    nlinarith
  have hD : ∀ x, (∀ j, β j x = β j x₀) → (∀ φ ∈ G, φ x = φ x₀) → A x = 0 := by
    intro x hxβ hxG
    have hxE : x ∉ E := fun hx => hx₀E (hEs x x₀ hxG hx)
    have hgx : g x = g x₀ := hg.eq_of_eq hxβ
    have a1 := happ x hxE
    have a2 := happ x₀ hx₀E
    rw [hgx] at a1
    have hdiff : |f x₀ - f x| ≤ 2 * ((q : ℝ) ^ e)⁻¹ := by
      have : ‖((f x₀ - f x : ℝ) : ℂ)‖ ≤ 2 * ((q : ℝ) ^ e)⁻¹ := by
        have e3 : ((f x₀ - f x : ℝ) : ℂ) = ((f x₀ : ℂ) - g x₀) - ((f x : ℂ) - g x₀) := by
          push_cast; ring
        rw [e3]
        exact (norm_sub_le _ _).trans (by linarith)
      rwa [Complex.norm_real, Real.norm_eq_abs] at this
    have hfx : κr / 4 ≤ f x := by
      have := (abs_le.1 hdiff).2
      linarith
    have hcmp := iteratedConvolution_sub_le (cs := cs) (nodup_toList I) hindA0 hindle
      (zeroIndicator_le_one α) x
    rw [hcsl] at hcmp
    have hsl : sliceAverage cs.toFinset (fun z => zeroIndicator α z - indA z) x =
        𝔼 z, (zeroIndicator α z - indA z) := by
      refine sliceAverage_eq_expect (I := I) (fun i hi => by simpa [cs] using hi) ?_ x
      intro z z' hzz'
      have h1 : A z = A z' := hA.1 z z' hzz'
      simp only [hzI, indA, h1]
    have hδ : 𝔼 z, (zeroIndicator α z - indA z) ≤ ((q : ℝ) ^ ρ)⁻¹ := by
      have hs : ∑ z, (zeroIndicator α z - indA z) = (#{x | A x ≠ 0 ∧ h (A x) = 0} : ℝ) := by
        rw [← sum_boole]
        refine sum_congr rfl fun z _ => ?_
        rw [hzI]
        simp only [indA]
        by_cases h1 : A z = 0
        · simp [h1]
        · by_cases h2 : h (A z) = 0 <;> simp [h1, h2]
      rw [expect_eq_sum_div_card, card_univ, ← hN, hs, div_le_iff₀ hNpos]
      have h' : (#{x | A x ≠ 0 ∧ h (A x) = 0} : ℝ) * (q : ℝ) ^ ρ ≤ N := by exact_mod_cast hh1
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      linarith
    have hρκ : (2 : ℝ) ^ (m + 1) * ((q : ℝ) ^ ρ)⁻¹ ≤ κr / 8 := by
      have := inv_pow_le_div_of_le hqR P (m + 1)
      have h2 : (0 : ℝ) < 2 ^ (m + 1) := by positivity
      rw [le_div_iff₀ (by positivity)] at this
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
      calc 2 ^ (m + 1) * ((q : ℝ) ^ ρ)⁻¹ * 8 = ((q : ℝ) ^ ρ)⁻¹ * (2 ^ (m + 1) * 8) := by ring
        _ ≤ κr := this
    have hf'pos : 0 < f' x := by
      rw [hsl] at hcmp
      have := mul_le_mul_of_nonneg_left hδ (by positivity : (0 : ℝ) ≤ 2 ^ (m + 1))
      linarith
    exact eq_zero_of_iteratedConvolution_pos (A := A) (cs := cs)
      (fun d hd x s t => hA.update_add (mem_toList.1 hd) x s t) hindA0
      (fun z hz => by
        by_contra h'
        simp only [indA, ite_eq_right h', lt_irrefl] at hz) x hf'pos
  let F : κ ⊕ G → (ι → V) → K := Sum.elim β fun φ => φ.1
  let σ := Fintype.equivFin (κ ⊕ G)
  let fr : Fin (Fintype.card (κ ⊕ G)) → (ι → V) → K := fun j => F (σ.symm j)
  have hfr : ∀ j, IsMultiaffine K I (fr j) := by
    intro j
    rcases hj : σ.symm j with i | φ
    · simp only [fr, F, hj, Sum.elim_inl]
      exact hβ i
    · simp only [fr, F, hj, Sum.elim_inr]
      obtain ⟨d, hd⟩ : ∃ d, d ∈ cs.getLast? := by
        rcases h' : cs.getLast? with _ | d
        · rw [List.getLast?_eq_none_iff] at h'
          simp [h'] at hcsl
        · exact ⟨d, rfl⟩
      exact (hGm d hd φ.1 φ.2).mono (erase_subset d I)
  obtain ⟨R', J, δ, hR', hJ, hδ⟩ := homogenisation hA fr (fun j => fr j x₀) hfr ⟨x₀, fun j => rfl⟩
    (fun x hx => hD x (fun j => by
      have := hx (σ (Sum.inl j))
      simpa [fr, F] using this) (fun φ hφ => by
      have := hx (σ (Sum.inr ⟨φ, hφ⟩))
      simpa [fr, F] using this))
  refine ⟨R', J, δ, ?_, hJ, hδ⟩
  have hR : Fintype.card (κ ⊕ G) ≤ 2 * polyBound C (1 + ρ + e) := by
    rw [Fintype.card_sum, Fintype.card_coe]
    omega
  have hlin : 1 + ρ + e ≤ polyBound C₁ c := by
    have := linear_le_polyBound (m + 8) (2 * 2 ^ (m + 1)) c
    refine le_trans (le_of_eq ?_) this
    simp only [hρ, he, hP]
    ring
  have hpc : polyBound C (1 + ρ + e) ≤ polyBound C₂ c := polyBound_comp hlin
  have hconst : 2 ^ (2 * (m + 1)) * 2 ≤ polyBound (2 ^ (2 * (m + 1)) * 2) c :=
    le_polyBound_const _ c
  rw [hI] at hR'
  calc R' ≤ 2 ^ (2 * (m + 1)) * Fintype.card (κ ⊕ G) := hR'
    _ ≤ 2 ^ (2 * (m + 1)) * 2 * polyBound C₂ c := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ polyBound (2 ^ (2 * (m + 1)) * 2 * C₂ + (2 ^ (2 * (m + 1)) * 2) + C₂) c :=
        polyBound_mul hconst le_rfl

end

end B0105
