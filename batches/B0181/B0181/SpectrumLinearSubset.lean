module

public import B0181.SplitSpectrum
public import B0181.Spectra.DistinctPowers
public import B0181.Spectra.Finite
public import B0178.Configuration.PrimeDivisors

@[expose] public section

open B0178

namespace B0181

open Polynomial in
theorem exists_pow_sub_self_eq {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} (hn : 1 < n)
    (a : K) : ∃ z : K, z ^ n - z = a := by
  have hd : (X : K[X]).degree < (X ^ n : K[X]).degree := by
    rw [degree_X, degree_X_pow]
    exact_mod_cast hn
  have hp : 0 < (X ^ n - X : K[X]).degree := by
    rw [degree_sub_eq_left_of_degree_lt hd, degree_X_pow]
    exact_mod_cast (show 0 < n by omega)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ n - X - C a)
    (by rw [degree_sub_C hp]; exact hp.ne')
  exact ⟨z, by simpa [Polynomial.IsRoot, sub_eq_zero] using hz⟩

namespace DifferenceSystem

open DifferencePolynomial

variable {m k : ℕ}

def translationEquations (N : ℕ) (E : List (DifferencePolynomial m k)) :
    List (DifferencePolynomial (m + 1) (k + 1)) :=
  add (add (apply 0 (var 0)) (neg (var 0))) (neg (const N)) ::
    E.map (fun f => mul (const N) (rename Fin.succ Fin.succ f))

theorem eval_translationEquations {K : Type} [Field K] (N : ℕ)
    (E : List (DifferencePolynomial m k)) (σ : Fin (k + 1) → K ≃+* K)
    (x : Fin (m + 1) → K) :
    (∀ f ∈ translationEquations N E, f.eval σ x = 0) ↔
      σ 0 (x 0) - x 0 = (N : K) ∧
        ∀ f ∈ E, (N : K) * f.eval (σ ∘ Fin.succ) (x ∘ Fin.succ) = 0 := by
  simp only [translationEquations, List.forall_mem_cons, List.forall_mem_map, eval,
    eval_rename, Int.cast_natCast, ← sub_eq_add_neg, sub_eq_zero]

theorem exists_solution_translation {p : ℕ} [Fact p.Prime] (N : ℕ)
    (E : List (DifferencePolynomial m k)) (hp : p ∈ (DifferenceSystem.mk m k E []).spectrum) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L p) (n : Fin (k + 1) → ℕ)
      (τ : Fin (k + 1) → L ≃+* L) (x : Fin (m + 1) → L),
      Function.Injective n ∧ (∀ j, 0 < n j) ∧ (∀ j z, τ j z = z ^ p ^ n j) ∧
        ∀ f ∈ translationEquations N E, f.eval τ x = 0 := by
  obtain ⟨L, _, _, _, n, τ, x, hn, hn', ht, hx⟩ := exists_algebraicClosure_solution E hp
  obtain ⟨b, hb⟩ := (Set.finite_range n).bddAbove
  have hlt (j : Fin k) : n j < b + 1 := Nat.lt_succ_of_le (hb (Set.mem_range_self j))
  have : PerfectField L := IsAlgClosed.perfectField _
  have : PerfectRing L p := PerfectField.toPerfectRing p
  let F := frobeniusEquiv L p
  let n' : Fin (k + 1) → ℕ := Fin.cons (b + 1) n
  let σ : Fin (k + 1) → L ≃+* L := Fin.cons (F ^ (b + 1)) τ
  obtain ⟨z, hz⟩ := exists_pow_sub_self_eq (Nat.one_lt_pow (Nat.succ_ne_zero b)
    (Fact.out : p.Prime).one_lt) (N : L)
  let y : Fin (m + 1) → L := Fin.cons z x
  refine ⟨L, inferInstance, inferInstance, inferInstance, n', σ, y, ?_, ?_, ?_, ?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · intro he
      exact ((hlt _).ne' he).elim
    · intro he
      exact ((hlt _).ne he).elim
    · exact fun he => congrArg Fin.succ (hn he)
  · intro i
    cases i using Fin.cases with
    | zero => exact Nat.succ_pos _
    | succ i => exact hn' i
  · intro j u
    cases j using Fin.cases with
    | zero =>
      change (F ^ (b + 1)) u = u ^ p ^ (b + 1)
      rw [RingAut.coe_pow]
      exact congrFun (pow_iterate p (b + 1)) u
    | succ j => exact ht j u
  · rw [eval_translationEquations]
    refine ⟨?_, fun f hf => ?_⟩
    · change (F ^ (b + 1)) z - z = (N : L)
      rw [RingAut.coe_pow, show ⇑F = (· ^ p) from rfl, pow_iterate]
      exact hz
    · change (N : L) * f.eval τ x = 0
      rw [hx f hf, mul_zero]

theorem realizes_translation {N : ℕ} (hN : N ≠ 0) (E : List (DifferencePolynomial m k))
    (hl : {p | p.Prime ∧ p ∣ N} ⊆ (DifferenceSystem.mk m k E []).spectrum) :
    Realizes (translationEquations N E) {p | p.Prime ∧ p ∣ N}
      (DifferenceSystem.mk m k E []).spectrum := by
  constructor
  · intro p _ hp
    let L := AlgebraicClosure (ZMod p)
    have : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective _
    have hz : (N : L) = 0 := (CharP.cast_eq_zero_iff L p N).mpr hp.2
    exact ⟨0, (eval_translationEquations _ _ _ _).mpr ⟨by simpa using hz.symm,
      fun _ _ => by rw [hz, zero_mul]⟩⟩
  · intro p hp
    have : Fact p.Prime := ⟨hp.1⟩
    exact ⟨hp.1, exists_solution_translation N E hp⟩
  · intro L _ x hx
    have H := ((eval_translationEquations _ _ _ _).mp hx).1
    have h₀ : (N : L) = 0 := by simpa using H.symm
    have hd := (CharP.cast_eq_zero_iff L (ringChar L) N).mp h₀
    refine ⟨?_, hd⟩
    rcases ringChar_mem_insert_zero_primes L with h | h
    · rw [h] at hd
      exact (hN (zero_dvd_iff.mp hd)).elim
    exact h
  · intro p hp L _ _ _ τ x hx
    have H := ((eval_translationEquations _ _ _ _).mp hx).2
    by_cases hz : (N : L) = 0
    · exact hl ⟨hp, (CharP.cast_eq_zero_iff L p N).mp hz⟩
    rw [mem_spectrum_mk]
    refine ⟨hp, L, inferInstance, inferInstance, inferInstance, τ ∘ Fin.succ, x ∘ Fin.succ,
      fun f hf => ?_, by simp⟩
    exact (mul_eq_zero.mp (H f hf)).resolve_left hz

end DifferenceSystem

theorem spectrumLinearSubset :
  ∀ (D : DifferenceSystem) (l : Set ℕ), l.Finite → l ⊆ D.spectrum →
    ∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧ IsSimpleRankThree M ∧
      HasCharacteristicSets M l D.spectrum D.spectrum D.spectrum := by
  intro D l hl hs
  have h : IsExistentialSpectrum D.spectrum := ⟨D, rfl⟩
  have hp := hs.trans h.subset_primes
  obtain ⟨N, hN, he⟩ := exists_prime_divisors hl hp
  obtain ⟨m, k, E, hE⟩ := h.exists_equations
  have H := DifferenceSystem.realizes_translation hN E (by rwa [he, hE])
  rw [he, hE] at H
  exact H.rankThree hl hp hs

end B0181
