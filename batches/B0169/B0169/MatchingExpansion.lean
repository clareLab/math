module

public import B0169.PairSubstitution

@[expose] public section

namespace B0169

open Module Finset

def matchingOf : Fin 10 → Fin 3 → Fin 15 :=
  ![![6, 3, 0], ![9, 4, 1], ![10, 7, 2], ![11, 8, 5], ![12, 5, 2], ![13, 8, 1], ![14, 7, 4],
    ![14, 11, 0], ![13, 10, 3], ![12, 9, 6]]

theorem matchingOf_spec : ∀ j k, matchingPoint (matchingOf j k) = pairComplement j k ∧
    ((matchingFirst (matchingOf j k) = j ∧
        pairFirst (matchingSecond (matchingOf j k)) = pairComplement j (pairFst k) ∧
        pairSecond (matchingSecond (matchingOf j k)) = pairComplement j (pairSnd k)) ∨
      (matchingFirst (matchingOf j k) ≠ j ∧ matchingSecond (matchingOf j k) = j ∧
        pairFirst (matchingFirst (matchingOf j k)) = pairComplement j (pairFst k) ∧
        pairSecond (matchingFirst (matchingOf j k)) = pairComplement j (pairSnd k))) := by
  decide

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {b : ℕ}

theorem matchingExpansion_add (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (y y' : Fin 15 → Fin b → Fin b → Dual F W) (h : Fin 5 → W) :
    matchingExpansion β (y + y') h = matchingExpansion β y h + matchingExpansion β y' h := by
  simp only [matchingExpansion, Pi.add_apply, LinearMap.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem matchingExpansion_sum {ι : Type*} (β : Fin b → W →ₗ[F] W →ₗ[F] F) (s : Finset ι)
    (y : ι → Fin 15 → Fin b → Fin b → Dual F W) (h : Fin 5 → W) :
    matchingExpansion β (∑ n ∈ s, y n) h = ∑ n ∈ s, matchingExpansion β (y n) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matchingExpansion]
  | insert n s hn ih => rw [Finset.sum_insert hn, Finset.sum_insert hn, matchingExpansion_add, ih]

def matchingSingle (x₀ : Fin 15) (f : Fin b → Fin b → Dual F W) :
    Fin 15 → Fin b → Fin b → Dual F W :=
  fun x a c => if x = x₀ then f a c else 0

theorem matchingExpansion_single (β : Fin b → W →ₗ[F] W →ₗ[F] F) (x₀ : Fin 15)
    (f : Fin b → Fin b → Dual F W) (h : Fin 5 → W) :
    matchingExpansion β (matchingSingle x₀ f) h = ∑ a, ∑ c,
      β a (h (pairFirst (matchingFirst x₀))) (h (pairSecond (matchingFirst x₀))) *
        β c (h (pairFirst (matchingSecond x₀))) (h (pairSecond (matchingSecond x₀))) *
          f a c (h (matchingPoint x₀)) := by
  unfold matchingExpansion
  rw [Finset.sum_eq_single x₀]
  · simp [matchingSingle]
  · intro x _ hx
    simp [matchingSingle, hx]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

theorem exists_matchingExpansion_eq (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F)
    (hG : ∀ j i, G j i ∈ LinearMap.range (pairSum β)) :
    ∃ y : Fin 15 → Fin b → Fin b → Dual F W,
      ∀ h, pairExpansion β G h = matchingExpansion β y h := by
  classical
  choose ℓ hℓ using hG
  let g : Fin 10 → Fin 3 → Fin b → Fin b → Dual F W := fun j k a c =>
    if matchingFirst (matchingOf j k) = j then ℓ j a k c else ℓ j c k a
  refine ⟨∑ j, ∑ k, matchingSingle (matchingOf j k) (g j k), fun h => ?_⟩
  simp only [matchingExpansion_sum, matchingExpansion_single]
  unfold pairExpansion
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← hℓ, pairSum_apply, Function.comp_apply, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨hP, ⟨hF, h1, h2⟩ | ⟨hF, hS, h1, h2⟩⟩ := matchingOf_spec j k
  · simp only [g, hP, hF, h1, h2, ite_true]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  · simp only [g, hP, hS, h1, h2, hF, ite_false]
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

def matchingIncidence (p : Fin 10 × Fin 3) : Fin 15 × Bool :=
  (matchingOf p.1 p.2, decide (matchingFirst (matchingOf p.1 p.2) = p.1))

theorem matchingIncidence_bijective : Function.Bijective matchingIncidence := by
  decide

theorem complementPosition_pairComplement : ∀ (j : Fin 10) (k : Fin 3),
    complementPosition j (pairComplement j k) = k := by
  decide

theorem sum_matchingIncidence {R : Type*} [AddCommMonoid R] (f : Fin 10 → Fin 3 → R)
    (Φ : Fin 15 → Bool → R)
    (hf : ∀ j k, f j k = Φ (matchingOf j k) (decide (matchingFirst (matchingOf j k) = j))) :
    ∑ j, ∑ k, f j k = ∑ x, (Φ x true + Φ x false) := by
  rw [← Fintype.sum_prod_type', Fintype.sum_bijective matchingIncidence
    matchingIncidence_bijective (fun p => f p.1 p.2) (fun q => Φ q.1 q.2) fun p => hf p.1 p.2,
    Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun x _ => Fintype.sum_bool _

def matchingOfCoefficients (ℓ : Fin 10 → Fin b → Fin 3 → Fin b → Dual F W) :
    Fin 15 → Fin b → Fin b → Dual F W :=
  fun x a c => ℓ (matchingFirst x) a (complementPosition (matchingFirst x) (matchingPoint x)) c +
    ℓ (matchingSecond x) c (complementPosition (matchingSecond x) (matchingPoint x)) a

theorem pairExpansion_pairSum (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (ℓ : Fin 10 → Fin b → Fin 3 → Fin b → Dual F W) (h : Fin 5 → W) :
    pairExpansion β (fun j i => pairSum β (ℓ j i)) h =
      matchingExpansion β (matchingOfCoefficients ℓ) h := by
  let Φ : Fin 15 → Bool → F := fun x t => bif t then
      ∑ a, ∑ c, β a (h (pairFirst (matchingFirst x))) (h (pairSecond (matchingFirst x))) *
        β c (h (pairFirst (matchingSecond x))) (h (pairSecond (matchingSecond x))) *
          ℓ (matchingFirst x) a (complementPosition (matchingFirst x) (matchingPoint x)) c
            (h (matchingPoint x))
    else ∑ a, ∑ c, β a (h (pairFirst (matchingFirst x))) (h (pairSecond (matchingFirst x))) *
        β c (h (pairFirst (matchingSecond x))) (h (pairSecond (matchingSecond x))) *
          ℓ (matchingSecond x) c (complementPosition (matchingSecond x) (matchingPoint x)) a
            (h (matchingPoint x))
  have hL : pairExpansion β (fun j i => pairSum β (ℓ j i)) h = ∑ x, (Φ x true + Φ x false) := by
    unfold pairExpansion
    simp only [pairSum_apply, Function.comp_apply, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans
      (sum_matchingIncidence _ Φ fun j k => ?_)
    obtain ⟨hP, ⟨hF, h1, h2⟩ | ⟨hF, hS, h1, h2⟩⟩ := matchingOf_spec j k
    · rw [decide_eq_true hF]
      simp only [Φ, Bool.cond_true, hF, hP, h1, h2, complementPosition_pairComplement]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · rw [decide_eq_false hF]
      simp only [Φ, Bool.cond_false, hS, hP, h1, h2, complementPosition_pairComplement]
      conv_lhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hR : matchingExpansion β (matchingOfCoefficients ℓ) h = ∑ x, (Φ x true + Φ x false) := by
    unfold matchingExpansion
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Φ, Bool.cond_true, Bool.cond_false, matchingOfCoefficients, LinearMap.add_apply,
      mul_add, Finset.sum_add_distrib]
  rw [hL, hR]

end B0169
