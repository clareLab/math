module

public import B0182.Range.Criteria
public import B0182.Necessity.Abramov
public import B0182.Necessity.Families
public import B0182.Necessity.PrimeField

@[expose] public section

namespace B0182

open MeasureTheory B0057

theorem Statements.IsSystem.isCountablyGeneratedSystem {X : Type*} [MeasurableSpace X]
    {Γ : Type*} [AddCommGroup Γ] [AddAction Γ X] {μ : Measure X}
    (h : Statements.IsSystem Γ μ) : Statements.IsCountablyGeneratedSystem Γ μ := by
  have := h.standardBorelSpace
  exact ⟨inferInstance, h.isProbabilityMeasure, h.measurableConstVAdd, h.vaddInvariantMeasure⟩

theorem nsmul_eq_zero_of_dvd {q m : ℕ} (h : q ∣ m) (n : ℕ) (g : Fin n → ZMod q) : m • g = 0 := by
  funext i
  rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff m q).mpr h, zero_mul]

def Statements.TorsionGroup.ofDvd {m q : ℕ} [NeZero q] (h : q ∣ m) (n : ℕ) :
    Statements.TorsionGroup m :=
  Statements.TorsionGroup.mk (Fin n → ZMod q) (nsmul_eq_zero_of_dvd h n)

theorem strongInverse_comp {m k : ℕ} [NeZero m] {ι ι' : Type*} (G : ι → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (σ : ι' → ι)
    (h : Statements.StrongInverse m k G) : Statements.StrongInverse m k (fun j => G (σ j)) :=
  fun η hη ε hε ha => (h η hη ε hε ha).imp fun _ hM j => hM (σ j)

theorem not_strongInverse_torsionGroup {p q e a b k : ℕ} [Fact p.Prime] [NeZero q]
    (hq : q = p ^ e) (he : 1 ≤ e) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : k + 1 ≤ p * a + b) (hba : k + 1 ≤ a + p * b) (A : AdmissibleFamily p q a b k)
    (m : ℕ) [NeZero m] (hqm : q ∣ m) :
    ¬ Statements.StrongInverse m k (fun G : Statements.TorsionGroup m => G.carrier) := fun h =>
  not_strongInverse_of_surjective hq he hk ha hb hab hba A m
    (fun n => (Statements.TorsionGroup.ofDvd hqm n).carrier)
    (fun n => ⟨n, AddMonoidHom.id _, Function.surjective_id⟩)
    (strongInverse_comp _ (Statements.TorsionGroup.ofDvd hqm) h)

theorem strongInverseTorsion_necessary (m k : ℕ) [NeZero m] (hk : 1 ≤ k)
    (h : Statements.StrongInverse m k (fun G : Statements.TorsionGroup m => G.carrier)) :
    k = 1 ∨ (Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → k ≤ p + 2) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · left
    omega
  right
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp => ?_, fun p hp hpm => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hp2 := hp.two_le
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
    have hba : t + 2 + 1 ≤ 1 + p * (t + 2 - 1) := by
      rw [show t + 2 - 1 = t + 1 by omega]
      nlinarith
    exact not_strongInverse_torsionGroup (q := p ^ 2) (e := 2) rfl (by norm_num) (by omega)
      le_rfl (by omega) (by omega) hba (PrimeSquare.admissible (t + 2) hk2) m
      (by rwa [sq]) h
  · have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hp2 := hp.two_le
    by_contra hlt
    obtain ⟨t, rfl⟩ : ∃ t, k = p + 3 + t := ⟨k - (p + 3), by omega⟩
    have hba : p + 3 + t + 1 ≤ 2 + p * (p + 3 + t - p - 1) := by
      rw [show p + 3 + t - p - 1 = t + 2 by omega]
      nlinarith
    exact not_strongInverse_torsionGroup (q := p) (e := 1) (pow_one p).symm le_rfl (by omega)
      (by norm_num) (by omega) (by omega) hba (PrimeField.admissible (p + 3 + t) (by omega)) m
      hpm h

theorem abramovTorsion_necessary (m k : ℕ) [NeZero m] (hk : 1 ≤ k)
    (hall : ∀ (X : Type) [MeasurableSpace X] [AddAction (ℕ →₀ ZMod m) X] (μ : Measure X),
      Statements.IsSystem (ℕ →₀ ZMod m) μ → Statements.IsErgodicAction (ℕ →₀ ZMod m) μ →
        Statements.IsOfOrderAtMost (ℕ →₀ ZMod m) μ k → Statements.IsAbramov (ℕ →₀ ZMod m) μ k) :
    k = 1 ∨ (Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → k ≤ p + 2) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · left
    omega
  right
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp => ?_, fun p hp hpm => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hdvd : p ^ 2 ∣ m := by rwa [sq]
    exact not_forall_isAbramov_of_surjective (p := p) (e := 2) (Or.inr ⟨le_rfl, hk2⟩)
      (surjective_mapRange_castHom (m := m) (n := p ^ 2) hdvd) hall
  · have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    by_contra hlt
    have hdvd : p ^ 1 ∣ m := by rwa [pow_one]
    have hpk : p + 3 ≤ k := by omega
    exact not_forall_isAbramov_of_surjective (p := p) (e := 1) (Or.inl ⟨rfl, hpk⟩)
      (surjective_mapRange_castHom (m := m) (n := p ^ 1) hdvd) hall

theorem abramovPrimeField_necessary (p : ℕ) [Fact p.Prime] (k : ℕ)
    (hall : ∀ (X : Type) [MeasurableSpace X] [AddAction (ℕ →₀ ZMod p) X] (μ : Measure X),
      Statements.IsCountablyGeneratedSystem (ℕ →₀ ZMod p) μ →
        Statements.IsErgodicAction (ℕ →₀ ZMod p) μ →
          Statements.IsOfOrderAtMost (ℕ →₀ ZMod p) μ k → Statements.IsAbramov (ℕ →₀ ZMod p) μ k) :
    k ≤ p + 2 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_contra hlt
  have hpk : p + 3 ≤ k := by omega
  exact not_forall_isAbramov_of_surjective (p := p) (e := 1) (Or.inl ⟨rfl, hpk⟩)
    (surjective_mapRange_castHom (m := p) (n := p ^ 1) (dvd_of_eq (pow_one p)))
    fun X mX aX μ hs => @hall X mX aX μ hs.isCountablyGeneratedSystem

end B0182
