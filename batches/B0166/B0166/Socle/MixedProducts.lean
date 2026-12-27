module

public import B0166.Socle.Multiplication

@[expose] public section

noncomputable section

namespace B0166

open Polynomial Finset Module

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] (μ : BilinearProduct F A)
  (hμ : IsCommAssocProduct μ)

local notation "𝓤" => Unitization F (ProductRing μ hμ)
local notation "ι" => toUnitization μ hμ

def socleMap (j : ℕ) (v : A) : A →ₗ[F] A ⧸ LinearMap.ker μ :=
  (LinearMap.ker μ).mkQ ∘ₗ mulMap μ hμ (ι v ^ j) ∘ₗ LinearMap.id

theorem socleMap_eq_zero_iff (j : ℕ) (v x : A) :
    socleMap μ hμ j v x = 0 ↔ IsSoc μ hμ (ι v ^ j * ι x) := by
  rw [isSoc_mul_iff]
  simp [socleMap, Submodule.Quotient.mk_eq_zero]

theorem isLineFamily_socleMap (j : ℕ) : IsLineFamily (socleMap μ hμ j) :=
  isLineFamily_mulMap μ hμ (LinearMap.ker μ).mkQ LinearMap.id j

theorem exists_curve [FiniteDimensional F A] {j : ℕ} {u : A}
    (hu : u ∈ maxRankSet (socleMap μ hμ j)) (y x : A) (hx : IsSoc μ hμ (ι u ^ j * ι x)) :
    ∃ (N : ℕ) (c : ℕ → A), 0 < N ∧ c 0 = x ∧
      {t : F | ¬ IsSoc μ hμ (ι (u + t • y) ^ j * ι (∑ k ∈ range N, t ^ k • c k))}.Finite := by
  obtain ⟨L, K, hK, hL⟩ := isLineFamily_socleMap μ hμ j u y
  have h0 : socleMap μ hμ j u = L 0 := by
    have := hL 0
    rwa [zero_smul, add_zero, lineFamily_zero L hK] at this
  have hmax : ∀ t, finrank F (LinearMap.range (lineFamily L K t)) ≤
      finrank F (LinearMap.range (L 0)) := by
    intro t
    rw [← hL t, ← h0]
    exact hu _
  have hx0 : L 0 x = 0 := by
    rw [← h0, socleMap_eq_zero_iff]
    exact hx
  obtain ⟨N, c, hN, hc0, hfin⟩ := exists_lift L hK hmax x hx0
  refine ⟨N, c, hN, hc0, hfin.subset fun t ht => ?_⟩
  simp only [Set.mem_ofPred_eq] at ht ⊢
  rwa [← hL t, Ne, socleMap_eq_zero_iff]

theorem eval_line_curve (u y : A) (c : ℕ → A) (N p q : ℕ) (t : F) :
    ((affineLine μ hμ u y) ^ p * (polynomialCurve μ hμ c N) ^ q).eval (algebraMap F 𝓤 t) =
      ι (u + t • y) ^ p * ι (∑ k ∈ range N, t ^ k • c k) ^ q := by
  rw [eval_mul, eval_pow, eval_pow, eval_affineLine, eval_polynomialCurve]

theorem coeff_one_line_curve (u y : A) (c : ℕ → A) {N : ℕ} (hN : 0 < N) (p q : ℕ) :
    ((affineLine μ hμ u y) ^ p * (polynomialCurve μ hμ c N) ^ q).coeff 1 =
      ι u ^ p * ((q : 𝓤) * ι (c 0) ^ (q - 1) * ι (if 1 < N then c 1 else 0)) +
      (p : 𝓤) * ι u ^ (p - 1) * ι y * ι (c 0) ^ q := by
  rw [coeff_one_mul, coeff_zero_pow', coeff_one_pow, coeff_one_pow, coeff_zero_pow',
    coeff_affineLine_zero, coeff_affineLine_one, coeff_polynomialCurve, coeff_polynomialCurve,
    ite_eq_left hN]

theorem IsSoc.congr {r s : 𝓤} (h : IsSoc μ hμ r) (e : r = s) : IsSoc μ hμ s := e ▸ h

theorem isSoc_one [Infinite F] [FiniteDimensional F A] {j : ℕ} (hj : (j : F) ≠ 0) {u : A}
    (hu : u ∈ maxRankSet (socleMap μ hμ j)) {x w : A} (hx : IsSoc μ hμ (ι u ^ j * ι x))
    (hw : IsSoc μ hμ (ι u ^ j * ι w)) : IsSoc μ hμ (ι u ^ (j - 1) * ι x * ι w) := by
  intro z
  obtain ⟨N, c, hN, hc0, hbad⟩ := exists_curve μ hμ hu z x hx
  have hQ := isSoc_coeff μ hμ ((affineLine μ hμ u z) ^ j * (polynomialCurve μ hμ c N) ^ 1)
    hbad.infinite_compl (fun t ht => by
      rw [eval_line_curve, pow_one]
      by_contra h
      exact ht h) 1
  rw [coeff_one_line_curve μ hμ u z c hN, hc0] at hQ
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul, pow_one] at hQ
  have h1 := hQ w
  have h2 : ι u ^ j * ι (if 1 < N then c 1 else 0) * ι w = 0 := by
    have := hw (if 1 < N then c 1 else 0)
    calc _ = ι u ^ j * ι w * ι (if 1 < N then c 1 else 0) := by ring
      _ = 0 := this
  rw [add_mul, h2, zero_add] at h1
  have h3 : (j : 𝓤) * (ι u ^ (j - 1) * ι x * ι w * ι z) = 0 := by
    rw [← h1]
    ring
  rw [← map_natCast (algebraMap F 𝓤), ← Algebra.smul_def, smul_eq_zero] at h3
  exact h3.resolve_left hj

theorem isSoc_mixed [Infinite F] [FiniteDimensional F A] {j : ℕ}
    (hj : ∀ i : ℕ, 1 ≤ i → i ≤ j → (i : F) ≠ 0) (m : ℕ) (hm : m ≤ j) :
    ∀ u ∈ maxRankSet (socleMap μ hμ j), ∀ x w : A, IsSoc μ hμ (ι u ^ j * ι x) →
      IsSoc μ hμ (ι u ^ j * ι w) → IsSoc μ hμ (ι u ^ (j - m) * ι x ^ m * ι w) := by
  induction m with
  | zero =>
    intro u _ x w _ hw
    simpa using hw
  | succ m ih =>
    intro u hu x y hx hy
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simpa using isSoc_one μ hμ (hj j (by omega) le_rfl) hu hx hy
    have ih := ih (by omega)
    obtain ⟨N, c, hN, hc0, hbad⟩ := exists_curve μ hμ hu y x hx
    have hopen := lineOpen_maxRankSet (isLineFamily_socleMap μ hμ j) u hu y
    have hT := (hbad.union hopen).infinite_compl
    have hgood : ∀ t ∈ ({t : F | ¬ IsSoc μ hμ (ι (u + t • y) ^ j *
        ι (∑ k ∈ range N, t ^ k • c k))} ∪ {t : F | u + t • y ∉ maxRankSet (socleMap μ hμ j)})ᶜ,
        IsSoc μ hμ (ι (u + t • y) ^ j * ι (∑ k ∈ range N, t ^ k • c k)) ∧
          u + t • y ∈ maxRankSet (socleMap μ hμ j) := by
      intro t ht
      rw [Set.mem_compl_iff, Set.mem_union, not_or] at ht
      exact ⟨not_not.mp ht.1, not_not.mp ht.2⟩
    have hQ1 := isSoc_coeff μ hμ ((affineLine μ hμ u y) ^ j * (polynomialCurve μ hμ c N) ^ 1)
      hT (fun t ht => by
        rw [eval_line_curve, pow_one]
        exact (hgood t ht).1) 1
    have hQ2 := isSoc_coeff μ hμ
      ((affineLine μ hμ u y) ^ (j - m) * (polynomialCurve μ hμ c N) ^ (m + 1)) hT
      (fun t ht => by
        rw [eval_line_curve]
        have h := ih _ (hgood t ht).2 _ _ (hgood t ht).1 (hgood t ht).1
        exact h.congr μ hμ (by ring)) 1
    rw [coeff_one_line_curve μ hμ u y c hN, hc0] at hQ1 hQ2
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul, pow_one, Nat.add_sub_cancel]
      at hQ1 hQ2
    have hyx := isSoc_one μ hμ (hj j (by omega) le_rfl) hu hy hx
    have hx₁ : IsSoc μ hμ (ι u ^ j * ι (if 1 < N then c 1 else 0)) := by
      have := hQ1.sub (hyx.mul_left (j : 𝓤))
      exact this.congr μ hμ (by ring)
    have h4 := ih u hu x _ hx hx₁
    have h5 := hQ2.sub (h4.mul_left ((m + 1 : ℕ) : 𝓤))
    have h6 : IsSoc μ hμ (((j - m : ℕ) : 𝓤) * (ι u ^ (j - (m + 1)) * ι x ^ (m + 1) * ι y)) := by
      refine h5.congr μ hμ ?_
      rw [show j - m - 1 = j - (m + 1) by omega]
      ring
    exact IsSoc.of_natCast_mul (hj (j - m) (by omega) (by omega)) h6

end B0166
