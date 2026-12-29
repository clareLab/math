module

public import B0181.Configuration.TripleProducts
public import B0181.Configuration.LinearEquations

@[expose] public section

noncomputable section

open B0178

namespace B0181

abbrev TripleLabel (ι J : Type) := TripleProductIndex ι (Option J)

namespace TripleLabel

variable {ι J K : Type}

def first (i : ι × Fin 3) : TripleLabel ι J := (some (i, none), none)

def second (i : ι × Fin 3) : TripleLabel ι J := (none, some (i, ()))

def product (i j : ι × Fin 3) : TripleLabel ι J := (some (i, none), some (j, ()))

def image (i : ι × Fin 3) (j : J) : TripleLabel ι J := (some (i, some j), none)

def system (ι J : Type) :
    DifferenceGateSystem (TripleLabel ι J) Empty ((ι × Fin 3) × ι × Fin 3) J ((ι × Fin 3) × J) where
  one := (none, none)
  summand₁ := Empty.elim
  summand₂ := Empty.elim
  sum := Empty.elim
  factor₁ g := first g.1
  factor₂ g := second g.2
  product g := product g.1 g.2
  operator g := g.2
  argument g := first g.1
  value g := image g.1 g.2

theorem admissible (ι J : Type) : (system ι J).IsAdmissible := by
  refine ⟨fun g => ?_, fun g => ?_, ?_⟩
  · simp [system, first, second]
  · simp [system, first, image]
  · rintro ⟨i, j⟩ ⟨k, l⟩ he
    simpa [system, image] using he

instance [Nonempty ι] : Nonempty (system ι J).Nonunit := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨⟨first (i, 0), by simp [first, system]⟩⟩

variable [Field K]

def leftSum (v : TripleLabel ι J → K) (i : ι) := ∑ j : Fin 3, v (first (i, j))

def rightSum (v : TripleLabel ι J → K) (i : ι) := ∑ j : Fin 3, v (second (i, j))

def productSum (v : TripleLabel ι J → K) (i j : ι) :=
  ∑ a : Fin 3, ∑ b : Fin 3, v (product (i, a) (j, b))

def imageSum (v : TripleLabel ι J → K) (i : ι) (j : J) :=
  ∑ a : Fin 3, v (image (i, a) j)

theorem productSum_eq {v : TripleLabel ι J → K} {σ : J → K ≃+* K}
    (h : (system ι J).IsSolution σ v) (i j : ι) :
    productSum v i j = leftSum v i * rightSum v j := by
  rw [leftSum, rightSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => h.product ((i, a), (j, b))

theorem imageSum_eq {v : TripleLabel ι J → K} {σ : J → K ≃+* K}
    (h : (system ι J).IsSolution σ v) (i : ι) (j : J) :
    imageSum v i j = σ j (leftSum v i) := by
  rw [leftSum, map_sum]
  exact Finset.sum_congr rfl fun a _ => h.apply ((i, a), j)

theorem exists_tripleSolution [Finite ι] [Finite J] [Infinite K] {p : ℕ} [Fact p.Prime]
    [CharP K p] (x : ι → K) {n : J → ℕ} (hn : Function.Injective n) (hp : ∀ j, 0 < n j) :
    ∃ c : TripleLabel ι J → K, (system ι J).IsInjectiveSolution p n c ∧
      leftSum c = x ∧ rightSum c = x := by
  let d : Option J → ℕ := fun j => p ^ j.elim 0 n
  have hp' : 1 < p := (Fact.out : p.Prime).one_lt
  have hd : Function.Injective d := by
    intro i j h
    have he := (pow_right_strictMono₀ hp').injective h
    cases i <;> cases j <;> simp [Option.elim] at he ⊢
    · exact (hp _).ne he
    · exact (hp _).ne' he
    · exact hn he
  obtain ⟨u, v, hi, h₀⟩ := exists_injective_tripleProduct x hd
    (fun j => pow_pos (Nat.zero_lt_of_lt hp') _)
  let c := tripleProduct x d u v
  have h₁ (i : ι × Fin 3) : c (first i) = tripleEntry x u i := by
    simp [c, tripleProduct, first, triplePower, d, Option.elim]
  have h₂ (i : ι × Fin 3) : c (second i) = tripleEntry x v i := by
    simp [c, tripleProduct, second, triplePower]
  refine ⟨c, ⟨hi, h₀, ?_, fun g => g.elim, ?_, ?_, hn, hp⟩, ?_, ?_⟩
  · simp [c, system, tripleProduct, triplePower]
  · rintro ⟨i, j⟩
    change c (product i j) = c (first i) * c (second j)
    rw [h₁, h₂]
    simp [c, tripleProduct, product, triplePower, d, Option.elim]
  · rintro ⟨i, j⟩
    change c (image i j) = c (first i) ^ p ^ n j
    rw [h₁]
    simp [c, tripleProduct, image, triplePower, d, Option.elim]
  · funext i
    simp only [leftSum, h₁, sum_tripleEntry]
  · funext i
    simp only [rightSum, h₂, sum_tripleEntry]

end TripleLabel

end B0181
