module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace B0181

variable {ι J K : Type} [Field K]

def tripleEntry (x : ι → K) (u : ι × Fin 2 → K) (i : ι × Fin 3) : K :=
  ![u (i.1, 0), u (i.1, 1), x i.1 - u (i.1, 0) - u (i.1, 1)] i.2

theorem sum_tripleEntry (x : ι → K) (u : ι × Fin 2 → K) (i : ι) :
    ∑ j : Fin 3, tripleEntry x u (i, j) = x i := by
  simp [tripleEntry, Fin.sum_univ_succ]

theorem exists_tripleEntry_pair (x : ι → K) (i j : ι × Fin 3)
    (a b : K) (h : i = j → a = b) :
    ∃ u : ι × Fin 2 → K, tripleEntry x u i = a ∧ tripleEntry x u j = b := by
  classical
  have H (s t : Fin 3) (z : K) (h : s = t → a = b) :
      ∃ c d : K, ![c, d, z - c - d] s = a ∧ ![c, d, z - c - d] t = b := by
    fin_cases s <;> fin_cases t
    · exact ⟨a, 0, rfl, h rfl⟩
    · exact ⟨a, b, rfl, rfl⟩
    · exact ⟨a, z - a - b, rfl, by simp⟩
    · exact ⟨b, a, rfl, rfl⟩
    · exact ⟨0, a, rfl, h rfl⟩
    · exact ⟨z - b - a, a, rfl, by simp; ring⟩
    · exact ⟨b, z - b - a, by simp, rfl⟩
    · exact ⟨z - a - b, b, by simp; ring, rfl⟩
    · exact ⟨z - a, 0, by simp, by simp [h rfl]⟩
  obtain ⟨i, s⟩ := i
  obtain ⟨j, t⟩ := j
  by_cases he : i = j
  · subst j
    obtain ⟨c, d, hc, hd⟩ := H s t (x i) (fun hst => h (by rw [hst]))
    exact ⟨fun z => ![c, d] z.2, hc, hd⟩
  obtain ⟨c, d, hc, -⟩ := H s (s + 1) (x i) (by fin_cases s <;> simp)
  obtain ⟨e, f, -, hf⟩ := H (t + 1) t (x j) (by fin_cases t <;> simp)
  refine ⟨fun z => if z.1 = i then ![c, d] z.2 else ![e, f] z.2, ?_⟩
  simpa [tripleEntry, Ne.symm he] using And.intro hc hf

theorem pow_eq_pow_iff_forall [Infinite K] {m n : ℕ} (h : ∀ z : K, z ^ m = z ^ n) :
    m = n := by
  have he : (Polynomial.X : Polynomial K) ^ m = Polynomial.X ^ n :=
    Polynomial.funext fun z => by simpa using h z
  simpa using congrArg Polynomial.natDegree he

def triplePower (x : ι → K) (u : ι × Fin 2 → K) (n : J → ℕ) :
    Option ((ι × Fin 3) × J) → K
  | none => 1
  | some (i, j) => tripleEntry x u i ^ n j

theorem exists_triplePower_one_pair (x : ι → K) (n : J → ℕ)
    (a b : Option ((ι × Fin 3) × J)) :
    ∃ u, triplePower x u n a = 1 ∧ triplePower x u n b = 1 := by
  cases a with
  | none =>
    cases b with
    | none => exact ⟨0, rfl, rfl⟩
    | some b =>
      obtain ⟨u, h, -⟩ := exists_tripleEntry_pair x b.1 b.1 1 1 (fun _ => rfl)
      exact ⟨u, rfl, by simp [triplePower, h]⟩
  | some a =>
    obtain ⟨u, h, h'⟩ := exists_tripleEntry_pair x a.1 (b.getD a).1 1 1 (fun _ => rfl)
    refine ⟨u, by simp [triplePower, h], ?_⟩
    cases b with
    | none => rfl
    | some b =>
      change tripleEntry x u b.1 = 1 at h'
      simp [triplePower, h']

theorem triplePower_injective [Infinite K] (x : ι → K) {n : J → ℕ}
    (hn : Function.Injective n) (hp : ∀ j, 0 < n j)
    {a b : Option ((ι × Fin 3) × J)}
    (h : ∀ u, triplePower x u n a = triplePower x u n b) : a = b := by
  rcases a with _ | ⟨a, j⟩ <;> rcases b with _ | ⟨b, k⟩
  · rfl
  · obtain ⟨u, hu, -⟩ := exists_tripleEntry_pair x b b 0 0 (fun _ => rfl)
    simpa [triplePower, hu, (hp k).ne'] using h u
  · obtain ⟨u, hu, -⟩ := exists_tripleEntry_pair x a a 0 0 (fun _ => rfl)
    simpa [triplePower, hu, (hp j).ne'] using h u
  · by_cases he : a = b
    · subst b
      have hjk : n j = n k := by
        apply pow_eq_pow_iff_forall (K := K)
        intro z
        obtain ⟨u, hu, -⟩ := exists_tripleEntry_pair x a a z z (fun _ => rfl)
        simpa [triplePower, hu] using h u
      rw [hn hjk]
    · obtain ⟨u, hu, hv⟩ := exists_tripleEntry_pair x a b 0 1 (fun h => (he h).elim)
      have := h u
      simp [triplePower, hu, hv, (hp j).ne'] at this

end B0181
