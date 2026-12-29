module

public import B0182.Range.Torsion
public import B0182.Range.Uniform

@[expose] public section

namespace B0182

open MeasureTheory Statements

attribute [local instance] shiftAction

theorem abramovProperty_iff (Γ : Type) [AddCommGroup Γ] [Countable Γ] (k : ℕ) :
    AbramovProperty Γ k ↔ HasAbramovProperty Γ k := by
  constructor
  · intro h X _ _ μ hs
    exact h X μ hs.isCountablyGeneratedSystem
  · intro h X _ _ μ hs he ho
    exact isAbramov_of_isCountablyGeneratedSystem hs he ho fun ν =>
      h (Γ → ℕ → ℝ) ν

theorem abramovProperty_iff_primary :
    ∀ (Γ : Type) [AddCommGroup Γ] [Countable Γ], (∃ m : ℕ, 0 < m ∧ ∀ g : Γ, m • g = 0) →
      ∀ k : ℕ, AbramovProperty Γ k ↔ k ≤ 1 ∨
        ∀ p : ℕ, p.Prime → (primary Γ p).Infinite →
          ((p • ·) '' primary Γ p).Finite ∧ k ≤ p + 2 := by
  intro Γ _ _ hΓ k
  rw [abramovProperty_iff]
  by_cases hk : k ≤ 1
  · refine ⟨fun _ => Or.inl hk, fun _ X _ _ μ hs he ho => ?_⟩
    obtain ⟨m, hm, ht⟩ := hΓ
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨E, hfin, hE, hcover⟩ := exists_exhaustion_of_torsion ht
    let : ∀ n, Fintype (E n) := fun n => @Fintype.ofFinite _ (hfin n)
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact isAbramov_zero_of_isSystem hs he ho E hE hcover
    have ek : k = 1 := by omega
    subst k
    have := hs.isCountablyGeneratedSystem.countablyGenerated
    have := hs.isProbabilityMeasure
    have := hs.measurableConstVAdd
    have := hs.vaddInvariantMeasure
    exact isAbramov_one he ho E hE hcover
  rw [or_iff_right hk]
  exact abramovBoundedExponent Γ hΓ k (by omega)

theorem familyClassification : FamilyClassification := by
  intro m k _ ι G _ _ ht
  rw [uniformStrongInverse_iff]
  by_cases hk : k ≤ 1
  · refine ⟨fun _ => Or.inl hk, fun _ => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact strongInverse_zero
    have ek : k = 1 := by omega
    subst k
    exact strongInverse_one_of_torsion G ht
  rw [or_iff_right hk]
  exact strongInverseFamilies m k (by omega) G ht

theorem nonAbramovQuotients : NonAbramovQuotients := by
  intro p _ r k hk Γ _ ψ hψ
  exact nonAbramovFactors_pullback ψ hψ (nonAbramovFactors p r k hk)

theorem abramovClassification : AbramovClassification := by
  intro Γ _ _ hΓ k
  have h := abramovProperty_iff_primary Γ hΓ k
  refine ⟨h, fun ha hf => ?_, fun hn => h.2 ?_⟩
  · obtain ⟨X, Y, mX, mY, aX, aY, μ, ν, π, hs, -, he, ho, hx, -⟩ := hf
    exact hx (@ha X mX aX μ hs.isCountablyGeneratedSystem he ho)
  by_cases hk : k ≤ 1
  · exact Or.inl hk
  refine Or.inr fun p hp hinf => ?_
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨m, hm, ht⟩ := hΓ
  have hq (r : ℕ) (hr : (r = 1 ∧ p + 3 ≤ k) ∨ (2 ≤ r ∧ 2 ≤ k))
      (ψ : Γ →+ (ℕ →₀ ZMod (p ^ r))) (hψ : Function.Surjective ψ) : False := by
    obtain ⟨X, Y, mX, mY, aX, aY, μ, ν, π, sx, sy, ex, ox, nx, ey, ay, oy, hπ, hμ, he, -⟩ :=
      nonAbramovQuotients p r k hr Γ ψ hψ
    exact hn ⟨X, Y, mX, mY, aX, aY, μ, ν, π, sx, sy, ex, ox, nx, ey, ay, oy, hπ, hμ, he,
      fun _ hγ => False.elim hγ⟩
  constructor
  · by_contra hfin
    obtain ⟨ψ, hψ⟩ := exists_surjective_finsupp_zmod_prime_sq hm ht hfin
    exact hq 2 (Or.inr ⟨le_rfl, by omega⟩) ψ hψ
  · by_contra hlt
    have h₁ := hq 1 (Or.inl ⟨rfl, by omega⟩)
    rw [pow_one] at h₁
    obtain ⟨ψ, hψ⟩ := exists_surjective_finsupp_zmod_prime hm ht hinf
    exact h₁ ψ hψ

theorem surjective_zmod_pow {m q : ℕ} [NeZero q] (hd : q ∣ m) (n : ℕ) :
    ∃ π : (Fin n → ZMod m) →+ (Fin n → ZMod q), Function.Surjective π := by
  let π : (Fin n → ZMod m) →+ (Fin n → ZMod q) :=
    { toFun := fun x i => ZMod.castHom hd (ZMod q) (x i)
      map_zero' := by ext; simp
      map_add' := by
        intro x y
        funext i
        exact map_add (ZMod.castHom hd (ZMod q)) (x i) (y i) }
  refine ⟨π, fun y => ⟨fun i => ((y i).val : ZMod m), ?_⟩⟩
  funext i
  change ZMod.castHom hd (ZMod q) ((y i).val : ZMod m) = y i
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem admissible_of_strongInverse_pow (m k : ℕ) [NeZero m]
    (h : StrongInverse m k (fun n : ℕ => Fin n → ZMod m)) : IsAdmissibleOrder m k := by
  by_cases hk : k ≤ 1
  · exact Or.inl hk
  right
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp => ?_, fun p hp hpm => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hp2 := hp.two_le
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
    have hba : t + 2 + 1 ≤ 1 + p * (t + 2 - 1) := by
      rw [show t + 2 - 1 = t + 1 by omega]
      nlinarith
    exact not_strongInverse_of_surjective (q := p ^ 2) (e := 2) rfl (by norm_num) (by omega)
      le_rfl (by omega) (by omega) hba (B0057.PrimeSquare.admissible (t + 2) (by omega)) m
      (fun n : ℕ => Fin n → ZMod m)
      (fun n => ⟨n, surjective_zmod_pow (by rwa [sq]) n⟩) h
  · have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hp2 := hp.two_le
    by_contra hlt
    obtain ⟨t, rfl⟩ : ∃ t, k = p + 3 + t := ⟨k - (p + 3), by omega⟩
    have hba : p + 3 + t + 1 ≤ 2 + p * (p + 3 + t - p - 1) := by
      rw [show p + 3 + t - p - 1 = t + 2 by omega]
      nlinarith
    exact not_strongInverse_of_surjective (q := p) (e := 1) (pow_one p).symm le_rfl (by omega)
      (by norm_num) (by omega) (by omega) hba (B0057.PrimeField.admissible (p + 3 + t)
        (by omega)) m (fun n : ℕ => Fin n → ZMod m) (fun n => ⟨n, surjective_zmod_pow hpm n⟩) h

theorem torsionClassification : TorsionClassification := by
  intro m k _
  rw [abramovProperty_iff, uniformStrongInverse_iff, uniformStrongInverse_iff]
  have hA : HasAbramovProperty (ℕ →₀ ZMod m) k ↔ IsAdmissibleOrder m k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have ht (x : ℕ →₀ ZMod m) : m • x = 0 := by ext; simp
      refine ⟨fun _ => Or.inl (by decide), fun _ => ?_⟩
      exact (abramovProperty_iff _ _).1
        ((abramovProperty_iff_primary _ ⟨m, NeZero.pos m, ht⟩ 0).2 (Or.inl (by decide)))
    have he : k ≤ 1 ↔ k = 1 := by omega
    unfold IsAdmissibleOrder
    rw [he]
    exact abramovTorsion m k hk
  have hS : StrongInverse m k (fun G : TorsionGroup m => G.carrier) ↔ IsAdmissibleOrder m k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨fun _ => Or.inl (by decide), fun _ => strongInverse_zero⟩
    have he : k ≤ 1 ↔ k = 1 := by omega
    unfold IsAdmissibleOrder
    rw [he]
    exact strongInverseTorsion m k hk
  refine ⟨hA, hS, admissible_of_strongInverse_pow m k, fun h => ?_⟩
  exact strongInverse_comp (fun G : TorsionGroup m => G.carrier)
    (TorsionGroup.ofDvd (dvd_refl m)) (hS.2 h)

end B0182
