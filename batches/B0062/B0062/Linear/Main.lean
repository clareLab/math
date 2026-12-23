module

public import B0062.Linear.Words
public import B0062.Linear.Lower
public import B0062.Statements.Main
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace B0062

open Statements Matrix GroupApproximation

noncomputable section

section

variable {K : Type*} [CommRing K] {G : Type*} [Group G]

def entryCount (X : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G)) : ℕ :=
  ∑ p, ∑ q, (X p q).coeff.support.card

omit [Group G] in
theorem card_support_le_entryCount (X : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G))
    (p q : Fin 4) : (X p q).coeff.support.card ≤ entryCount X := by
  unfold entryCount
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p))
  exact Finset.single_le_sum (f := fun q => (X p q).coeff.support.card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)

theorem exists_entry_ne_zero {X : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G)} (hX : X ≠ 0) :
    ∃ p q, X p q ≠ 0 := by
  by_contra h
  push Not at h
  exact hX (Matrix.ext fun p q => h p q)

theorem one_le_card_support {r : MonoidAlgebra K G} (hr : r ≠ 0) : 1 ≤ r.coeff.support.card := by
  refine Finset.card_pos.mpr ?_
  rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty, MonoidAlgebra.coeff_eq_zero]
  exact hr

theorem one_le_entryCount {X : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G)} (hX : X ≠ 0) :
    1 ≤ entryCount X := by
  obtain ⟨p, q, h⟩ := exists_entry_ne_zero hX
  exact (one_le_card_support h).trans (card_support_le_entryCount X p q)

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*} [Field k]
variable {K : Type*} [CommRing K] {G : Type*} [Group G] [DecidableEq G]

theorem rank_blockModel_sub_one_ge (f : K →+* k) (hf : Function.Injective f)
    (σ : G → Equiv.Perm ι) (hσ : σ 1 = 1) (E : Finset G) (d : ℝ) (hd0 : 0 ≤ d)
    (hd : ∀ v ∈ E, ∀ w ∈ E, (defect σ v w : ℝ) ≤ d)
    (hfx : ∀ v ∈ E, v ≠ 1 → (fixCount (σ v) : ℝ) ≤ d)
    (X : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G)) (hX : X - 1 ≠ 0)
    (hE1 : entrySupport (X - 1) ⊆ E)
    (hE2 : ∀ v ∈ entrySupport (X - 1), ∀ w ∈ entrySupport (X - 1), w⁻¹ * v ∈ E) :
    (Fintype.card ι : ℝ) * (((entryCount (X - 1) : ℕ) : ℝ) ^ 2)⁻¹ - 2 * d ≤
      ((blockModel f σ X - 1).rank : ℝ) := by
  obtain ⟨p, q, hr⟩ := exists_entry_ne_zero hX
  have ht1 := one_le_card_support hr
  have htT := card_support_le_entryCount (X - 1) p q
  have hlow := rank_permModel_lower f hf σ ((X - 1) p q) hr
  have hR : (permModel f σ ((X - 1) p q)).rank ≤ (blockModel f σ X - 1).rank := by
    rw [blockModel_sub_one f σ hσ]
    exact rank_permModel_le_blockModel f σ (X - 1) p q
  set S := ((X - 1) p q).coeff.support with hS
  have hB : ((∑ v ∈ S, ∑ w ∈ S.erase v,
      (fixCount (σ (w⁻¹ * v)) + defect σ w (w⁻¹ * v)) : ℕ) : ℝ) ≤
      (S.card : ℝ) * (S.card : ℝ) * (2 * d) := by
    push_cast
    have hterm : ∀ v ∈ S, ∀ w ∈ S.erase v,
        ((fixCount (σ (w⁻¹ * v)) : ℝ) + (defect σ w (w⁻¹ * v) : ℝ)) ≤ 2 * d := by
      intro v hv w hw
      obtain ⟨hwv, hwS⟩ := Finset.mem_erase.mp hw
      have hvE : v ∈ entrySupport (X - 1) := mem_entrySupport hv
      have hwE : w ∈ entrySupport (X - 1) := mem_entrySupport hwS
      have hne : w⁻¹ * v ≠ 1 := fun h => hwv (inv_mul_eq_one.mp h)
      have h1 := hfx _ (hE2 v hvE w hwE) hne
      have h2 := hd w (hE1 hwE) _ (hE2 v hvE w hwE)
      linarith
    calc ∑ v ∈ S, ∑ w ∈ S.erase v,
          ((fixCount (σ (w⁻¹ * v)) : ℝ) + (defect σ w (w⁻¹ * v) : ℝ))
        ≤ ∑ v ∈ S, ∑ _w ∈ S.erase v, 2 * d :=
          Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => hterm v hv w hw
      _ ≤ ∑ _v ∈ S, (S.card : ℝ) * (2 * d) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact_mod_cast Finset.card_erase_le
      _ = (S.card : ℝ) * (S.card : ℝ) * (2 * d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hlowR : (Fintype.card ι : ℝ) ≤
      (S.card : ℝ) * (S.card : ℝ) * ((permModel f σ ((X - 1) p q)).rank : ℝ) +
        (S.card : ℝ) * (S.card : ℝ) * (2 * d) := by
    have := (Nat.cast_le (α := ℝ)).mpr hlow
    push_cast at this hB
    linarith
  have htpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast ht1
  have htT' : (S.card : ℝ) ≤ ((entryCount (X - 1) : ℕ) : ℝ) := by exact_mod_cast htT
  have hinv : (((entryCount (X - 1) : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((S.card : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos htpos 2) (pow_le_pow_left₀ htpos.le htT' 2)
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h1 : (Fintype.card ι : ℝ) * ((S.card : ℝ) ^ 2)⁻¹ ≤
      ((permModel f σ ((X - 1) p q)).rank : ℝ) + 2 * d := by
    have h2 : (Fintype.card ι : ℝ) ≤
        (((permModel f σ ((X - 1) p q)).rank : ℝ) + 2 * d) * (S.card : ℝ) ^ 2 := by
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (sq_nonneg (S.card : ℝ)))
    rwa [mul_inv_cancel_right₀ (pow_pos htpos 2).ne'] at h3
  have h4 : (Fintype.card ι : ℝ) * (((entryCount (X - 1) : ℕ) : ℝ) ^ 2)⁻¹ ≤
      (Fintype.card ι : ℝ) * ((S.card : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hcard
  have h5 : (((permModel f σ ((X - 1) p q)).rank : ℕ) : ℝ) ≤
      (((blockModel f σ X - 1).rank : ℕ) : ℝ) := by exact_mod_cast hR
  linarith

theorem rank_wordModel_sub_wordModel_le (f : K →+* k) (σ : G → Equiv.Perm ι) (hσ : σ 1 = 1)
    (E : Finset G) (d : ℝ) (hd0 : 0 ≤ d) (hd : ∀ v ∈ E, ∀ w ∈ E, (defect σ v w : ℝ) ≤ d)
    (N : ℕ) (ω₁ ω₂ : List (Fin 4 × Fin 4 × MonoidAlgebra K G)) (hW : wordMat ω₁ = wordMat ω₂)
    (h1 : wordSupport ω₁ ⊆ E) (h2 : wordSupport ω₂ ⊆ E) (hc1 : wordCost ω₁ ≤ N)
    (hc2 : wordCost ω₂ ≤ N) :
    ((wordModel f σ ω₁ - wordModel f σ ω₂).rank : ℝ) ≤ 2 * N * d := by
  have h3 := rank_sub_le_sub_add (wordModel f σ ω₁) (blockModel f σ (wordMat ω₁))
    (wordModel f σ ω₂)
  rw [rank_sub_comm (blockModel f σ (wordMat ω₁)), hW] at h3
  have h4 := rank_wordModel_sub_le f σ hσ E d hd ω₁ h1
  have h5 := rank_wordModel_sub_le f σ hσ E d hd ω₂ h2
  have h6 : (wordCost ω₁ : ℝ) * d ≤ N * d :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc1) hd0
  have h7 : (wordCost ω₂ : ℝ) * d ≤ N * d :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc2) hd0
  have h3' := (Nat.cast_le (α := ℝ)).mpr h3
  push_cast at h3'
  rw [hW] at h4
  linarith

theorem rank_wordModel_sub_one_ge (f : K →+* k) (hf : Function.Injective f)
    (σ : G → Equiv.Perm ι) (hσ : σ 1 = 1) (E : Finset G) (d : ℝ) (hd0 : 0 ≤ d)
    (hd : ∀ v ∈ E, ∀ w ∈ E, (defect σ v w : ℝ) ≤ d)
    (hfx : ∀ v ∈ E, v ≠ 1 → (fixCount (σ v) : ℝ) ≤ d) (N : ℕ)
    (ω : List (Fin 4 × Fin 4 × MonoidAlgebra K G))
    (X : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G)) (hW : wordMat ω = X) (hX : X - 1 ≠ 0)
    (hE0 : wordSupport ω ⊆ E) (hE1 : entrySupport (X - 1) ⊆ E)
    (hE2 : ∀ v ∈ entrySupport (X - 1), ∀ w ∈ entrySupport (X - 1), w⁻¹ * v ∈ E)
    (hc : wordCost ω ≤ N) :
    (Fintype.card ι : ℝ) * (((entryCount (X - 1) : ℕ) : ℝ) ^ 2)⁻¹ - ((N : ℝ) + 2) * d ≤
      ((wordModel f σ ω - 1).rank : ℝ) := by
  have hlow := rank_blockModel_sub_one_ge f hf σ hσ E d hd0 hd hfx X hX hE1 hE2
  have h1 := rank_sub_le_sub_add (blockModel f σ X) (wordModel f σ ω) 1
  rw [rank_sub_comm (blockModel f σ X) (wordModel f σ ω)] at h1
  have h2 := rank_wordModel_sub_le f σ hσ E d hd ω hE0
  rw [hW] at h2
  have h3 : (wordCost ω : ℝ) * d ≤ N * d :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hd0
  have h1' := (Nat.cast_le (α := ℝ)).mpr h1
  push_cast at h1'
  linarith

end

section

variable {K : Type*} [CommRing K] {k : Type*} [Field k] {G : Type*} [Group G] [DecidableEq G]

def matrixOf (g : elementaryGroup (Fin 4) (MonoidAlgebra K G)) :
    Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G) :=
  ((g : GL (Fin 4) (MonoidAlgebra K G)) : Matrix (Fin 4) (Fin 4) (MonoidAlgebra K G))

omit [DecidableEq G] in
theorem matrixOf_mul (g h : elementaryGroup (Fin 4) (MonoidAlgebra K G)) :
    matrixOf (g * h) = matrixOf g * matrixOf h := rfl

omit [DecidableEq G] in
theorem matrixOf_one : matrixOf (1 : elementaryGroup (Fin 4) (MonoidAlgebra K G)) = 1 := rfl

omit [DecidableEq G] in
theorem matrixOf_sub_one_ne_zero {g : elementaryGroup (Fin 4) (MonoidAlgebra K G)} (hg : g ≠ 1) :
    matrixOf g - 1 ≠ 0 := by
  intro h
  apply hg
  apply Subtype.ext
  apply Units.ext
  rw [sub_eq_zero] at h
  exact h

theorem exists_word_eq (g : elementaryGroup (Fin 4) (MonoidAlgebra K G)) :
    ∃ ω : List (Fin 4 × Fin 4 × MonoidAlgebra K G), IsValidWord ω ∧
      wordMat ω = matrixOf g ∧ (g = 1 → ω = []) := by
  by_cases hg : g = 1
  · refine ⟨[], fun e he => by simp at he, ?_, fun _ => rfl⟩
    rw [hg, wordMat_nil, matrixOf_one]
  · obtain ⟨ω, h1, h2⟩ := exists_word g.2
    exact ⟨ω, h1, h2, fun h => absurd h hg⟩


theorem isLinearSofic_elementaryGroup (f : K →+* k) (hf : Function.Injective f)
    (hG : IsSofic G) : IsLinearSofic k (elementaryGroup (Fin 4) (MonoidAlgebra K G)) := by
  classical
  unfold IsLinearSofic
  choose ω hωv hωm hω1 using exists_word_eq (K := K) (G := G)
  refine ⟨fun g => (8 : ℝ)⁻¹ * (((entryCount (matrixOf g - 1) : ℕ) : ℝ) ^ 2)⁻¹, ?_, ?_⟩
  · intro g hg
    have h1 := one_le_entryCount (matrixOf_sub_one_ne_zero hg)
    have h2 : (0 : ℝ) < ((entryCount (matrixOf g - 1) : ℕ) : ℝ) := by exact_mod_cast h1
    positivity
  intro F ε hε
  set cB : elementaryGroup (Fin 4) (MonoidAlgebra K G) →
      elementaryGroup (Fin 4) (MonoidAlgebra K G) → ℕ :=
    fun g h => wordCost (ω (g * h)) + wordCost (ω g ++ ω h) with hcB
  set uA : elementaryGroup (Fin 4) (MonoidAlgebra K G) → Finset G :=
    fun g => wordSupport (ω g) ∪ entrySupport (matrixOf g - 1) ∪
      (entrySupport (matrixOf g - 1) ×ˢ entrySupport (matrixOf g - 1)).image
        (fun vw => vw.2⁻¹ * vw.1) with huA
  set uB : elementaryGroup (Fin 4) (MonoidAlgebra K G) →
      elementaryGroup (Fin 4) (MonoidAlgebra K G) → Finset G :=
    fun g h => wordSupport (ω (g * h)) ∪ wordSupport (ω g ++ ω h) with huB
  obtain ⟨N, hN⟩ : ∃ N : ℕ,
      N = ∑ g ∈ F, wordCost (ω g) + ∑ g ∈ F, ∑ h ∈ F, cB g h := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ∑ g ∈ F, entryCount (matrixOf g - 1) + 1 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Finset G,
      E = F.biUnion uA ∪ F.biUnion fun g => F.biUnion (uB g) := ⟨_, rfl⟩
  have hNg : ∀ g ∈ F, wordCost (ω g) ≤ N := by
    intro g hg
    have h1 : wordCost (ω g) ≤ ∑ g ∈ F, wordCost (ω g) :=
      Finset.single_le_sum (f := fun g => wordCost (ω g)) (fun _ _ => Nat.zero_le _) hg
    rw [hN]
    omega
  have hNgh : ∀ g ∈ F, ∀ h ∈ F, wordCost (ω (g * h)) ≤ N ∧ wordCost (ω g ++ ω h) ≤ N := by
    intro g hg h hh
    have h1 := Finset.single_le_sum (f := cB g) (fun _ _ => Nat.zero_le _) hh
    have h2 := Finset.single_le_sum (f := fun g => ∑ h ∈ F, cB g h)
      (fun _ _ => Nat.zero_le _) hg
    have h3 : cB g h = wordCost (ω (g * h)) + wordCost (ω g ++ ω h) := by rw [hcB]
    constructor <;> rw [hN] <;> omega
  have hTg : ∀ g ∈ F, entryCount (matrixOf g - 1) ≤ T := by
    intro g hg
    have h1 : entryCount (matrixOf g - 1) ≤ ∑ g ∈ F, entryCount (matrixOf g - 1) :=
      Finset.single_le_sum (f := fun g => entryCount (matrixOf g - 1)) (fun _ _ => Nat.zero_le _) hg
    rw [hT]
    omega
  have hEg : ∀ g ∈ F, uA g ⊆ E := fun g hg x hx => by
    rw [hE]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g, hg, hx⟩)
  have hEgh : ∀ g ∈ F, ∀ h ∈ F, uB g h ⊆ E := fun g hg h hh x hx => by
    rw [hE]
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_biUnion.mpr ⟨h, hh, hx⟩⟩)
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < T := by
      rw [hT]
      omega
    exact_mod_cast this
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ,
      ε' = min (ε / ((N : ℝ) + 1)) ((4 * (T : ℝ) ^ 2 * ((N : ℝ) + 2))⁻¹) := ⟨_, rfl⟩
  have hε'pos : 0 < ε' := by
    rw [hε']
    exact lt_min (by positivity) (by positivity)
  have hε'1 : ε' ≤ ε / ((N : ℝ) + 1) := by
    rw [hε']
    exact min_le_left _ _
  have hε'2 : ε' ≤ (4 * (T : ℝ) ^ 2 * ((N : ℝ) + 2))⁻¹ := by
    rw [hε']
    exact min_le_right _ _
  obtain ⟨m, σ, hm, hσ1, hdef, hfix⟩ := hG E ε' hε'pos
  have hd0 : 0 ≤ ε' * (m : ℝ) := by positivity
  have hunit : ∀ g, wordModel f σ (ω g) * wordModel f σ (negWord (ω g)) = 1 :=
    fun g => wordModel_mul_negWord f σ hσ1 _ (hωv g)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) k ≃ₐ[k]
      Matrix (Fin (4 * m)) (Fin (4 * m)) k,
      Φ = Matrix.reindexAlgEquiv k k finProdFinEquiv := ⟨_, rfl⟩
  have hrank : ∀ M : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) k, (Φ M).rank = M.rank := by
    intro M
    rw [hΦ, Matrix.coe_reindexAlgEquiv]
    exact Matrix.rank_reindex _ _ M
  have hNε : (N : ℝ) * ε' ≤ ε := by
    have h2 : ε' * ((N : ℝ) + 1) ≤ ε := by
      have := mul_le_mul_of_nonneg_right hε'1 hNpos.le
      rwa [div_mul_cancel₀ _ hNpos.ne'] at this
    nlinarith [hε'pos]
  refine ⟨4 * m, fun g => ⟨Φ (wordModel f σ (ω g)), Φ (wordModel f σ (negWord (ω g))),
    by rw [← map_mul, hunit g, map_one],
    by rw [← map_mul, mul_eq_one_comm.mp (hunit g), map_one]⟩,
    by omega, ?_, ?_, ?_⟩
  · apply Units.ext
    show Φ (wordModel f σ (ω 1)) = 1
    rw [hω1 1 rfl, wordModel_nil, map_one]
  · intro g hg h hh
    show (((Φ (wordModel f σ (ω (g * h))) - Φ (wordModel f σ (ω g)) *
      Φ (wordModel f σ (ω h))).rank : ℕ) : ℝ) ≤ ε * ((4 * m : ℕ) : ℝ)
    rw [← map_mul, ← map_sub, hrank, ← wordModel_append]
    have hW : wordMat (ω (g * h)) = wordMat (ω g ++ ω h) := by
      rw [wordMat_append, hωm, hωm, hωm, matrixOf_mul]
    have hsub := hEgh g hg h hh
    rw [huB] at hsub
    have hb := rank_wordModel_sub_wordModel_le f σ hσ1 E (ε' * m) hd0 hdef N (ω (g * h))
      (ω g ++ ω h) hW (fun x hx => hsub (Finset.mem_union_left _ hx))
      (fun x hx => hsub (Finset.mem_union_right _ hx)) (hNgh g hg h hh).1 (hNgh g hg h hh).2
    have h8 : (N : ℝ) * (ε' * m) ≤ ε * m := by
      have := mul_le_mul_of_nonneg_right hNε (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      linarith
    have hεm : 0 ≤ ε * (m : ℝ) := by positivity
    push_cast
    linarith
  · intro g hg hg1
    show (8 : ℝ)⁻¹ * (((entryCount (matrixOf g - 1) : ℕ) : ℝ) ^ 2)⁻¹ * ((4 * m : ℕ) : ℝ) ≤
      (((Φ (wordModel f σ (ω g)) - 1).rank : ℕ) : ℝ)
    rw [← map_one Φ, ← map_sub, hrank]
    have hsub := hEg g hg
    rw [huA] at hsub
    have hlow := rank_wordModel_sub_one_ge f hf σ hσ1 E (ε' * m) hd0 hdef hfix N (ω g)
      (matrixOf g) (hωm g) (matrixOf_sub_one_ne_zero hg1)
      (fun x hx => hsub (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
      (fun x hx => hsub (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
      (fun v hv w hw => hsub (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(v, w), Finset.mem_product.mpr ⟨hv, hw⟩, rfl⟩))) (hNg g hg)
    rw [Fintype.card_fin] at hlow
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((entryCount (matrixOf g - 1) : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← ha] at hlow ⊢
    have ha1 : (1 : ℝ) ≤ a := by
      rw [ha]
      exact_mod_cast one_le_entryCount (matrixOf_sub_one_ne_zero hg1)
    have haT : a ≤ (T : ℝ) := by
      rw [ha]
      exact_mod_cast hTg g hg
    have hapos : 0 < a := by linarith
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (a ^ 2)⁻¹ := ⟨_, rfl⟩
    rw [← hu] at hlow ⊢
    have hu0 : 0 ≤ u := by
      rw [hu]
      positivity
    have hε'3 : ((N : ℝ) + 2) * ε' ≤ 4⁻¹ * u := by
      have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
      have h2 : ((N : ℝ) + 2) * ε' ≤ (4 * (T : ℝ) ^ 2)⁻¹ := by
        have := mul_le_mul_of_nonneg_left hε'2 (by positivity : (0 : ℝ) ≤ (N : ℝ) + 2)
        rwa [mul_comm (4 * (T : ℝ) ^ 2) ((N : ℝ) + 2), mul_inv, ← mul_assoc,
          mul_inv_cancel₀ hN2, one_mul] at this
      have h3 : (4 * (T : ℝ) ^ 2)⁻¹ ≤ 4⁻¹ * u := by
        rw [hu, ← mul_inv]
        refine inv_anti₀ (by positivity) ?_
        have := pow_le_pow_left₀ hapos.le haT 2
        linarith
      linarith
    have hum : 0 ≤ u * m := by positivity
    have h4 : ((N : ℝ) + 2) * ε' * m ≤ 4⁻¹ * u * m :=
      mul_le_mul_of_nonneg_right hε'3 (Nat.cast_nonneg m)
    push_cast
    linarith

end

end

end B0062
