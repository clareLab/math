module

public import Mathlib.RingTheory.Nilpotent.Basic
public import B0134.Algebra.MonomialSpan
public import B0134.Linear.Commutant
public import B0134.Relations.InvariantSubspace

@[expose] public section

namespace B0134

open Module B0038 MvPolynomial

universe u

noncomputable section

variable {K : Type u} [Field K]

theorem card_filter_lt_le_choose (m : ℕ) :
    ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m => p.1 < p.2)).card ≤
      m.choose 2 := by
  classical
  have h := Finset.card_le_card_of_injOn
    (fun p : Fin m × Fin m => ({p.1, p.2} : Finset (Fin m)))
    (s := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m => p.1 < p.2))
    (t := Finset.powersetCard 2 Finset.univ) ?_ ?_
  · rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter] at hp
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp.2)⟩
  · intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
    have hpq' : ({p.1, p.2} : Finset (Fin m)) = {q.1, q.2} := hpq
    have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin m)) := by
      rw [← hpq']
      simp
    have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin m)) := by
      rw [← hpq']
      simp
    have h3 : q.1 ∈ ({p.1, p.2} : Finset (Fin m)) := by
      rw [hpq']
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2 h3
    have hp2 := hp.2
    have hq2 := hq.2
    rw [Fin.lt_def] at hp2 hq2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

variable {V : Type*} [AddCommGroup V] [Module K V]

theorem commutatorRankSum_le {m : ℕ} (X : Fin m → Module.End K V) (c : ℕ)
    (h : ∀ i l, i < l → rk (comm (X i) (X l)) ≤ c) : commutatorRankSum X ≤ m.choose 2 * c := by
  unfold commutatorRankSum
  have e := Finset.sum_finset_product
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin m × Fin m => p.1 < p.2) Finset.univ
    (fun i => Finset.Ioi i) (f := fun p => rk (comm (X p.1) (X p.2)))
    (fun p => by simp [Finset.mem_Ioi])
  rw [← e]
  calc _ ≤ ∑ _p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m => p.1 < p.2), c :=
        Finset.sum_le_sum fun p hp => h _ _ (Finset.mem_filter.1 hp).2
    _ = ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m => p.1 < p.2)).card * c := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ m.choose 2 * c := Nat.mul_le_mul_right _ (card_filter_lt_le_choose m)

theorem sum_apply_eq_degree {s : ℕ} (b : Fin s →₀ ℕ) : ∑ j, b j = b.degree :=
  (Finsupp.degree_eq_sum b).symm

theorem sum_id_eq_degree {s : ℕ} (b : Fin s →₀ ℕ) : (b.sum fun _ => id) = b.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ fun _ => rfl]
  rfl

def commutantDistanceBound (q s ν σ : ℕ) : ℕ := (q + 1) ^ 2 * (q * (ν + 2 * (s * q * σ)))

variable [FiniteDimensional K V] {s : ℕ}

theorem exists_commuting_approximation {m : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hCT : Statements.CommutingTuplesRankStable.{u} m ε δ) (A : Fin m → Module.End K V)
    (T : Fin s → Module.End K V) (I : Ideal (MvPolynomial (Fin s) K))
    [IsReduced (MvPolynomial (Fin s) K ⧸ I)] {Δ : Finset (Fin s →₀ ℕ)}
    (β : Basis Δ K (MvPolynomial (Fin s) K ⧸ I)) (h0 : (0 : Fin s →₀ ℕ) ∈ Δ)
    (ν σ : ℕ) (hAA : ∀ i l, rk (comm (A i) (A l)) ≤ ν)
    (hAT : ∀ i j, rk (comm (A i) (T j)) ≤ ν)
    (hD : ∀ j a, rk (relationDefect T I β j a) ≤ σ) :
    ∃ (A' : Fin m → Module.End K V) (T' : Fin s → Module.End K V),
      (∀ i l, A' i * A' l = A' l * A' i) ∧ (∀ i j, A' i * T' j = T' j * A' i) ∧
      (∀ j l, T' j * T' l = T' l * T' j) ∧
      (∀ i, (rk (A i - A' i) : ℝ) ≤ (commutantDistanceBound Δ.card s ν σ : ℝ) +
          ε * finrank K V + ((m.choose 2 * (ν + 4 * commutantDistanceBound Δ.card s ν σ) : ℕ) :
            ℝ) / δ ∧
        (IsUnit (A i) → IsUnit (A' i))) ∧
      (∀ j, rk (T j - T' j) ≤ s * Δ.card * σ ∧ (IsUnit (T j) → IsUnit (T' j))) ∧
      ((∀ j a, relationDefect T I β j a = 0) → T' = T) := by
  classical
  have : FiniteDimensional K (MvPolynomial (Fin s) K ⧸ I) := Module.Finite.of_basis β
  obtain ⟨ψ, hψT, hψU, hψE⟩ := exists_relation_extension (T := T) (I := I) (β := β) h0
  let y : Fin s → (MvPolynomial (Fin s) K ⧸ I) × K := fun j => (quotientVariable I j, 1)
  let T' : Fin s → Module.End K V := fun j => ψ (y j)
  have hTd : ∀ j, rk (T j - T' j) ≤ s * Δ.card * σ := by
    intro j
    refine (hψT j).trans ?_
    calc ∑ j', ∑ a : Δ, rk (relationDefect T I β j' a) ≤ ∑ _j' : Fin s, ∑ _a : Δ, σ :=
          Finset.sum_le_sum fun j' _ => Finset.sum_le_sum fun a _ => hD j' a
      _ = s * Δ.card * σ := by simp [mul_assoc]
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Subalgebra K ((MvPolynomial (Fin s) K ⧸ I) × K),
      A₀ = monomialSubalgebra (K := K) y := ⟨_, rfl⟩
  have : IsReduced A₀ := isReduced_of_injective A₀.val Subtype.val_injective
  have : IsArtinianRing A₀ := IsArtinianRing.of_finite K A₀
  let _ : Fintype (MaximalSpectrum A₀) := Fintype.ofFinite _
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : A₀ →ₐ[K] Module.End K V, ∀ a, ψ₀ a = ψ (a : _) :=
    ⟨ψ.comp A₀.val, fun _ => rfl⟩
  have hy : ∀ j, y j ∈ A₀ := fun j => hA₀ ▸ mem_monomialSubalgebra y j
  obtain ⟨Δ', -, hdeg, hind, hspan⟩ := exists_monomial_basis (K := K) y
  have hcardR : finrank K ((MvPolynomial (Fin s) K ⧸ I) × K) = Δ.card + 1 := by
    rw [Module.finrank_prod, Module.finrank_eq_card_basis β, Fintype.card_coe,
      Module.finrank_self]
  have hcard : Δ'.card ≤ Δ.card + 1 := hcardR ▸ card_le_of_linearIndependent y hind
  have hdeg' : ∀ b ∈ Δ', b.degree ≤ Δ.card := by
    intro b hb
    have h₁ := hdeg b hb
    have h₂ : finrank K ↥(monomialSpanAll (K := K) y) ≤ Δ.card + 1 :=
      hcardR ▸ Submodule.finrank_le _
    omega
  let B : Finset (Module.End K V) := Δ'.image fun b => orderedMonomial T' b
  have hBcard : B.card ≤ Δ.card + 1 := Finset.card_image_le.trans hcard
  have hψy : ∀ b, ψ (orderedMonomial y b) = orderedMonomial T' b := fun b =>
    map_orderedMonomial ψ y b
  have hB : ∀ a : A₀, ψ₀ a ∈ Submodule.span K (B : Set (Module.End K V)) := by
    intro a
    have ha : (a : (MvPolynomial (Fin s) K ⧸ I) × K) ∈
        Submodule.span K (Set.range fun b : Δ' => orderedMonomial y (b : Fin s →₀ ℕ)) := by
      rw [hspan]
      have h : (a : (MvPolynomial (Fin s) K ⧸ I) × K) ∈ monomialSubalgebra (K := K) y := by
        rw [← hA₀]
        exact a.2
      exact h
    have h₁ := Submodule.mem_map_of_mem (f := ψ.toLinearMap) ha
    rw [Submodule.map_span] at h₁
    rw [hψ₀]
    refine Submodule.span_mono ?_ h₁
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    rw [AlgHom.toLinearMap_apply, hψy]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ b.2)
  have hT'c : ∀ i j, rk (comm (A i) (T' j)) ≤ ν + 2 * (s * Δ.card * σ) := by
    intro i j
    have h₁ := rk_comm_le_of_sub (A i) (T j) (T' j)
    rw [rk_sub_comm (T' j) (T j)] at h₁
    have h₂ := hAT i j
    have h₃ := hTd j
    omega
  have hη : ∀ i, ∀ Y ∈ B, rk (comm (A i) Y) ≤ Δ.card * (ν + 2 * (s * Δ.card * σ)) := by
    intro i Y hY
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hY
    refine (rk_comm_orderedMonomial_le (A i) T' b).trans ?_
    calc ∑ j, b j * rk (comm (A i) (T' j)) ≤ ∑ j, b j * (ν + 2 * (s * Δ.card * σ)) :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hT'c i j)
      _ = b.degree * (ν + 2 * (s * Δ.card * σ)) := by
          rw [← Finset.sum_mul, sum_apply_eq_degree]
      _ ≤ Δ.card * (ν + 2 * (s * Δ.card * σ)) := Nat.mul_le_mul_right _ (hdeg' b hb)
  have hcodim : ∀ i, ∃ X : Module.End K V, (∀ a : A₀, X * ψ₀ a = ψ₀ a * X) ∧
      rk (A i - X) ≤ commutantDistanceBound Δ.card s ν σ ∧ (IsUnit (A i) → IsUnit X) := by
    intro i
    obtain ⟨X, hX, hXd, hXU⟩ := exists_commute_rk_sub_le (A := A₀) ψ₀ B hB (A i) _ (hη i)
    refine ⟨X, hX, hXd.trans ?_, hXU⟩
    calc B.card ^ 2 * (Δ.card * (ν + 2 * (s * Δ.card * σ))) ≤
          (Δ.card + 1) ^ 2 * (Δ.card * (ν + 2 * (s * Δ.card * σ))) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hBcard 2)
      _ = commutantDistanceBound Δ.card s ν σ := rfl
  choose A₁ hA₁c hA₁d hA₁u using hcodim
  obtain ⟨A', hA'c, hA'ψ, hA'b⟩ := exists_commuting_of_commute (A := A₀) ψ₀ hε hδ hCT A₁ hA₁c
  have hA'T : ∀ i j, A' i * T' j = T' j * A' i := by
    intro i j
    have h := hA'ψ i ⟨y j, hy j⟩
    rw [hψ₀] at h
    exact h
  refine ⟨A', T', hA'c, hA'T, fun j l => ?_,
    fun i => ⟨?_, fun hu => (hA'b i).2 (hA₁u i hu)⟩, fun j => ⟨hTd j, hψU j⟩,
    fun hd => funext (hψE hd)⟩
  · show ψ (y j) * ψ (y l) = ψ (y l) * ψ (y j)
    rw [← map_mul, ← map_mul, mul_comm]
  · have hsum : commutatorRankSum A₁ ≤
        m.choose 2 * (ν + 4 * commutantDistanceBound Δ.card s ν σ) :=
      commutatorRankSum_le A₁ _ fun i l _ => by
        have h₁ := rk_comm_le_of_sub_sub (A i) (A₁ i) (A l) (A₁ l)
        rw [rk_sub_comm (A₁ i), rk_sub_comm (A₁ l)] at h₁
        have h₂ := hAA i l
        have h₃ := hA₁d i
        have h₄ := hA₁d l
        omega
    have h₁ := rk_add_le (A i - A₁ i) (A₁ i - A' i)
    rw [sub_add_sub_cancel] at h₁
    have h₂ := (hA'b i).1
    have h₃ : ((commutatorRankSum A₁ : ℕ) : ℝ) / δ ≤
        ((m.choose 2 * (ν + 4 * commutantDistanceBound Δ.card s ν σ) : ℕ) : ℝ) / δ := by
      gcongr
    have h₄ : (rk (A i - A₁ i) : ℝ) ≤ commutantDistanceBound Δ.card s ν σ := by
      exact_mod_cast hA₁d i
    have h₅ : (rk (A i - A' i) : ℝ) ≤ rk (A i - A₁ i) + rk (A₁ i - A' i) := by
      exact_mod_cast h₁
    linarith

end

end B0134
