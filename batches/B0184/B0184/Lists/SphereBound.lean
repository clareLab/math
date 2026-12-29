module

public import B0184.Lists.Sphere

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

theorem entropy_le_log_fintype {Ω β : Type} [Fintype Ω] [Fintype β] {μ : Ω → ℝ} (hμ : IsLaw μ)
    (f : Ω → β) : entropy μ f ≤ log (Fintype.card β) := by
  refine (entropy_le_log_card hμ f).trans ?_
  have hpos : 0 < (supportImage μ f).card := by
    obtain ⟨ω, hω⟩ : ∃ ω, 0 < μ ω := by
      by_contra h
      simp only [not_exists, not_lt] at h
      have := hμ.2
      have : ∑ ω, μ ω ≤ 0 := sum_nonpos fun ω _ => h ω
      linarith
    exact card_pos.2 ⟨_, mem_supportImage.2 ⟨ω, hω, rfl⟩⟩
  exact Real.log_le_log (by exact_mod_cast hpos)
    (by exact_mod_cast (card_le_univ (supportImage μ f)))

section Bound

variable {m s b : ℕ}

theorem sphereLists_deficit (hm : 0 < m) (h : m ≤ b ^ s) (hb : 0 < b)
    (L : Finset (Fin s → Fin b)) (t : ℕ) (hL : ∀ r ∈ L, sqNorm r = t) (hne : L.Nonempty)
    (hcard : (b : ℝ) ^ s / ((s : ℝ) * b ^ 2 + 1) ≤ (L.card : ℝ)) :
    log m - ((s : ℝ) * log b - log m + 3 * log ((s : ℝ) * b ^ 2 + 1) + 4 * (s : ℝ) * log 2) ≤
      (sphereLists hm h L t hL hne).deficit := by
  set g := sphereLists hm h L t hL hne with hg
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hLR : (0 : ℝ) < L.card := Nat.cast_pos.2 (card_pos.2 hne)
  have hcardΩ : (Fintype.card g.Ω : ℝ) = m * L.card := by
    rw [hg]
    show (Fintype.card (Fin m × {r // r ∈ L}) : ℝ) = _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    push_cast
    ring
  have hμc : ∀ ω, g.μ ω = 1 / ((m : ℝ) * L.card) := fun _ => rfl
  have hc : 1 / ((m : ℝ) * L.card) * Fintype.card g.Ω = 1 := by
    rw [hcardΩ]
    field_simp
  have hS : entropy g.μ g.S = log m := entropy_uniform_fin hm g.uniform
  have hSA : entropy g.μ (fun ω => (g.S ω, g.A ω)) = log m + log L.card := by
    rw [entropy_uniform_injective hμc hc, hcardΩ, Real.log_mul hmR.ne' hLR.ne']
    rintro ⟨i, r⟩ ⟨i', r'⟩ e
    change (i, vecCode s (intVec (sphereEmbedding h i) + intVec r.1)) =
      (i', vecCode s (intVec (sphereEmbedding h i') + intVec r'.1)) at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, e2⟩ := e
    have := vecCode_injective s e2
    simp only [add_right_inj] at this
    exact Prod.ext rfl (Subtype.ext (intVec_injective this))
  have hSB : entropy g.μ (fun ω => (g.S ω, g.B ω)) = log m + log L.card := by
    rw [entropy_uniform_injective hμc hc, hcardΩ, Real.log_mul hmR.ne' hLR.ne']
    rintro ⟨i, r⟩ ⟨i', r'⟩ e
    change (i, vecCode s (intVec (sphereEmbedding h i) - intVec r.1)) =
      (i', vecCode s (intVec (sphereEmbedding h i') - intVec r'.1)) at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, e2⟩ := e
    have := vecCode_injective s e2
    simp only [sub_right_inj] at this
    exact Prod.ext rfl (Subtype.ext (intVec_injective this))
  have hAB : entropy g.μ (fun ω => (g.A ω, g.B ω)) = log m + log L.card := by
    rw [entropy_uniform_injective hμc hc, hcardΩ, Real.log_mul hmR.ne' hLR.ne']
    rintro ⟨i, r⟩ ⟨i', r'⟩ e
    change (vecCode s (intVec (sphereEmbedding h i) + intVec r.1),
      vecCode s (intVec (sphereEmbedding h i) - intVec r.1)) =
      (vecCode s (intVec (sphereEmbedding h i') + intVec r'.1),
      vecCode s (intVec (sphereEmbedding h i') - intVec r'.1)) at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have h1 := vecCode_injective s e1
    have h2 := vecCode_injective s e2
    have hz : intVec (sphereEmbedding h i) = intVec (sphereEmbedding h i') := by
      funext k
      have a := congrFun h1 k
      have c := congrFun h2 k
      simp only [Pi.add_apply, Pi.sub_apply] at a c
      linarith
    have hi := sphereEmbedding_injective h (intVec_injective hz)
    subst hi
    rw [hz] at h1
    simp only [add_right_inj] at h1
    exact Prod.ext rfl (Subtype.ext (intVec_injective h1))
  have hA : entropy g.μ g.A ≤ (s : ℝ) * (log 2 + log b) := by
    let A' : g.Ω → (Fin s → Fin (2 * b)) := fun ω k =>
      ⟨(sphereEmbedding h ω.1 k : ℕ) + (ω.2.1 k : ℕ), by
        have := (sphereEmbedding h ω.1 k).2
        have := (ω.2.1 k).2
        omega⟩
    have hφ : Function.Injective (fun w : Fin s → Fin (2 * b) => vecCode s fun k => (w k : ℤ)) := by
      intro w w' e
      have := vecCode_injective s e
      funext k
      have := congrFun this k
      simp only [Nat.cast_inj] at this
      exact Fin.ext this
    have e : entropy g.μ g.A = entropy g.μ (fun ω => vecCode s fun k => ((A' ω k : ℕ) : ℤ)) := by
      congr 1
    rw [e, entropy_comp_injective g.isLaw.1 A' hφ]
    refine (entropy_le_log_fintype g.isLaw A').trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [Real.log_pow, Real.log_mul (by norm_num) (by exact_mod_cast hb.ne')]
  have hB : entropy g.μ g.B ≤ (s : ℝ) * (log 2 + log b) := by
    let B' : g.Ω → (Fin s → Fin (2 * b)) := fun ω k =>
      ⟨(sphereEmbedding h ω.1 k : ℕ) + (b - 1 - (ω.2.1 k : ℕ)), by
        have := (sphereEmbedding h ω.1 k).2
        have := (ω.2.1 k).2
        omega⟩
    have hφ : Function.Injective
        (fun w : Fin s → Fin (2 * b) => vecCode s fun k => (w k : ℤ) - ((b - 1 : ℕ) : ℤ)) := by
      intro w w' e
      have := vecCode_injective s e
      funext k
      have := congrFun this k
      simp only [sub_left_inj, Nat.cast_inj] at this
      exact Fin.ext this
    have e : entropy g.μ g.B = entropy g.μ
        (fun ω => vecCode s fun k => ((B' ω k : ℕ) : ℤ) - ((b - 1 : ℕ) : ℤ)) := by
      congr 1
      funext ω
      change vecCode s (intVec (sphereEmbedding h ω.1) - intVec ω.2.1) = _
      congr 1
      funext k
      simp only [B', intVec, Pi.sub_apply]
      have h1 := (ω.2.1 k).2
      have h2 : (ω.2.1 k : ℕ) ≤ b - 1 := by omega
      push_cast [Nat.cast_sub h2, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hb.ne')]
      ring
    rw [e, entropy_comp_injective g.isLaw.1 B' hφ]
    refine (entropy_le_log_fintype g.isLaw B').trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [Real.log_pow, Real.log_mul (by norm_num) (by exact_mod_cast hb.ne')]
  have hLlog : (s : ℝ) * log b - log ((s : ℝ) * b ^ 2 + 1) ≤ log L.card := by
    have hpos : (0 : ℝ) < (b : ℝ) ^ s / ((s : ℝ) * b ^ 2 + 1) := by
      have : (0 : ℝ) < b := Nat.cast_pos.2 hb
      positivity
    have := Real.log_le_log hpos hcard
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at this
    exact this
  simp only [PositionLists.deficit, mutualInfo]
  rw [hS, hSA, hSB, hAB]
  linarith

end Bound

end B0184
