module

public import B0198.Moment.Defs
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import B0198.RamifiedCharacters.Arithmetic.InertiaGenerator
public import B0198.RamifiedCharacters.Arithmetic.AbsolutePrimeConjugacy

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField
open scoped Pointwise

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem selTau_spec (p : PrimeIdeal F) (hp : (2 : 𝓞 F) ∉ p.asIdeal) :
    selTau L p ∈ (primeAbove L p).inertia Gal(L/F) ∧
      ∃ a : F, ∃ y : L, y ^ 2 = algebraMap F L a ∧ selTau L p y ≠ y := by
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) p
  obtain ⟨⟨τ, hτ⟩, -⟩ :=
    B0198.RamifiedCharacters.inertia_generator F L p (primeAbove L p) hp hP hl
  exact Classical.epsilon_spec (p := fun τ : Gal(L/F) =>
    τ ∈ (primeAbove L p).inertia Gal(L/F) ∧
      ∃ a : F, ∃ y : L, y ^ 2 = algebraMap F L a ∧ τ y ≠ y) ⟨τ.1, τ.2, hτ⟩

theorem selPhi_spec (p : PrimeIdeal F) :
    IsFrobenius L p (primeAbove L p) (selPhi L p) ∧ selPhi L p ∈ decomposition L (.inl p) := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) p
  obtain ⟨φ, hφ⟩ := B0198.RamifiedCharacters.absolute_frobenius F L p (primeAbove L p)
    over.1 over.2
  exact Classical.epsilon_spec (p := fun φ : Gal(L/F) => IsFrobenius L p (primeAbove L p) φ ∧
    φ ∈ decomposition L (.inl p))
    ⟨φ, hφ, B0198.RamifiedCharacters.frobenius_mem_stabilizer p _ over.1 over.2 φ hφ⟩

theorem inertia_conj_primeAbove (r : PrimeIdeal F) (P : Ideal (𝓞 L)) (hP : P.IsPrime)
    (hl : P.LiesOver r.asIdeal) (g : Gal(L/F)) (hg : g ∈ P.inertia Gal(L/F)) :
    ∃ k : Gal(L/F), ∃ g' ∈ (primeAbove L r).inertia Gal(L/F), g = k * g' * k⁻¹ := by
  obtain ⟨h1, h2⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) r
  obtain ⟨k, hk⟩ :=
    B0198.RamifiedCharacters.absolute_prime_conjugacy F L r _ P h1 h2 hP hl
  rw [← hk, Ideal.inertia_smul] at hg
  obtain ⟨g', hg', he⟩ := hg
  exact ⟨k, g', hg', by rw [← he]; rfl⟩

end B0198.Moment.Means
