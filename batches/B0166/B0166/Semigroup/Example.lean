module

public import B0166.Semigroup.Expansion

@[expose] public section

noncomputable section

namespace B0166

open Finset

namespace WordSemigroup

open scoped Classical
variable {G : Type} [Fintype G] [DecidableEq G] {n : ℕ} (C : G → Finset (G → ℕ))

theorem semigroupPower_letter_top (hn : 2 ≤ n) (hdisj : ∀ x y α, α ∈ C x → α ∈ C y → x = y)
    (hpure : ∀ x, Pi.single x n ∈ C x) (g : G) :
    semigroupPower n (letter hn g : WordSemigroup G n (classIndex C)) = top g := by
  rw [semigroupPower_letter hn g (by omega), classOf_of_eq (wordDegree_single g n),
    classIndex_eq C hdisj (hpure g)]
  rfl

theorem injectivePowers_letters (hn : 2 ≤ n) (hdisj : ∀ x y α, α ∈ C x → α ∈ C y → x = y)
    (hpure : ∀ x, Pi.single x n ∈ C x) :
    InjectivePowers n ((univ.image (letter hn) : Finset (WordSemigroup G n (classIndex C))) :
      Set (WordSemigroup G n (classIndex C))) := by
  constructor
  · rintro _ hx _ hy hxy
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨g, rfl⟩ := hx
    obtain ⟨g', rfl⟩ := hy
    rw [semigroupPower_letter_top C hn hdisj hpure, semigroupPower_letter_top C hn hdisj hpure]
      at hxy
    rw [top.inj hxy]
  · rintro _ hx _
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨g, rfl⟩ := hx
    rw [semigroupPower_letter_top C hn hdisj hpure]
    simp [zero_def]

theorem sum_letters_image {K : Type*} [CommRing K] (hn : 2 ≤ n)
    (f : WordSemigroup G n (classIndex C) → ContractedSemigroupAlgebra K
      (WordSemigroup G n (classIndex C))) :
    ∑ x ∈ univ.image (letter hn), f x = ∑ g, f (letter hn g) :=
  sum_image fun _ _ _ _ h => letter_injective hn h

theorem letters_sum_ne_zero {F : Type*} [CommRing F] [Nontrivial F] (hn : 2 ≤ n) (c : G → F)
    (g : G) (hg : c g ≠ 0) :
    ∑ g, c g • contractedOf F (letter hn g : WordSemigroup G n (classIndex C)) ≠ 0 := by
  intro h
  have := congrArg (fun f => f ⟨letter hn g, letter_ne_zero hn g⟩) h
  simp only [Finsupp.coe_zero, Pi.zero_apply] at this
  rw [contracted_coeff_sum, sum_eq_single_of_mem g (by simp)] at this
  · exact hg this
  · intro g' hg' hne
    simp only [mem_filter] at hg'
    exact absurd (letter_injective hn hg'.2) hne

theorem contractedPow_letters_zero {K : Type*} [CommRing K] (hn : 2 ≤ n)
    (hdisj : ∀ x y α, α ∈ C x → α ∈ C y → x = y) (hdeg : ∀ x, ∀ α ∈ C x, wordDegree α = n)
    (c : G → K) (hsum : ∀ x, ∑ α ∈ C x, (Nat.multinomial univ α : K) * ∏ g, c g ^ α g = 0) :
    contractedPow n (∑ g, c g • contractedOf K (letter hn g :
      WordSemigroup G n (classIndex C))) = 0 := by
  rw [contractedPow_eq, power_letters_classes C hn hdisj hdeg c]
  simp [hsum]

theorem signedZeroPowerExample_of_classes [Nonempty G] (hn : 2 ≤ n) (sgn : G → ℤ)
    (hs : ∀ g, sgn g = 1 ∨ sgn g = -1) (hdisj : ∀ x y α, α ∈ C x → α ∈ C y → x = y)
    (hdeg : ∀ x, ∀ α ∈ C x, wordDegree α = n) (hpure : ∀ x, Pi.single x n ∈ C x)
    (hsum : ∀ x, ∑ α ∈ C x, (Nat.multinomial univ α : ℤ) * ∏ g, sgn g ^ α g = 0) :
    SignedZeroPowerExample n (Fintype.card G) := by
  classical
  let S := WordSemigroup G n (classIndex C)
  let X : Finset S := univ.image (letter hn)
  let ε : S → ℤ := fun s => if h : ∃ g, letter hn g = s then sgn h.choose else 0
  have hε : ∀ g, ε (letter hn g) = sgn g := by
    intro g
    have hex : ∃ g', letter hn g' = (letter hn g : S) := ⟨g, rfl⟩
    simp only [ε, dite_eq_left hex]
    rw [letter_injective hn hex.choose_spec]
  have hsigned : ∀ (K : Type) [CommRing K],
      signedSum K X ε = ∑ g, (sgn g : K) • contractedOf K (letter hn g : S) := by
    intro K _
    rw [signedSum, sum_letters_image (K := K) C hn]
    simp only [hε]
  have hzero : ∀ (K : Type) [CommRing K], contractedPow n (signedSum K X ε) = 0 := by
    intro K _
    rw [hsigned]
    refine contractedPow_letters_zero C hn hdisj hdeg _ fun x => ?_
    have := congrArg (Int.cast : ℤ → K) (hsum x)
    push_cast at this
    exact this
  refine ⟨S, inferInstance, inferInstance, inferInstance, productsVanish (by omega), X, ε,
    ?_, ?_, injectivePowers_letters C hn hdisj hpure, ?_, fun K _ _ => ⟨?_, hzero K⟩⟩
  · rw [card_image_of_injective _ (letter_injective hn), card_univ]
  · simp only [X, mem_image, mem_univ, true_and, not_exists]
    exact fun g h => letter_ne_zero hn g h
  · intro x hx
    simp only [X, mem_image, mem_univ, true_and] at hx
    obtain ⟨g, rfl⟩ := hx
    rw [hε]
    exact hs g
  · rw [hsigned]
    obtain ⟨g⟩ := ‹Nonempty G›
    exact letters_sum_ne_zero C hn _ g (by rcases hs g with h | h <;> simp [h])

end WordSemigroup

end B0166
