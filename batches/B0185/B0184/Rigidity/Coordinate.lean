module

public import B0184.Rigidity.Distance

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω γ A B V : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype V]

omit [Fintype A] [Fintype B] [Fintype V] in
theorem posterior_congr {μ : Ω → ℝ} {η η' σ : Type} (S : Ω → σ) {F : Ω → η} {G : Ω → η'}
    (ω : Ω) (h : ∀ i, F i = F ω ↔ G i = G ω) : posterior μ S F ω = posterior μ S G ω := by
  unfold posterior
  have e : given μ F (F ω) = given μ G (G ω) := by
    funext i
    rw [given_eq, given_eq, law_eq_of_iff μ (fun i => h i)]
    simp only [h i]
  rw [e]

section Single

variable {g : Ω → ℝ} {K : A × B → V → ℝ} (Z : Ω → A × B) (W : Ω → V)

omit [Fintype V] in
theorem outputOf_law (hm : ∀ z w, law g (fun ω => (Z ω, W ω)) (z, w) = law g Z z * K z w)
    (w : V) : outputOf K (law g Z) w = law g W w := by
  unfold outputOf
  rw [law_eq_sum_pair' g Z W w]
  exact sum_congr rfl fun z _ => (hm z w).symm

omit [Fintype A] [Fintype V] in
theorem rowOutput_law (hm : ∀ z w, law g (fun ω => (Z ω, W ω)) (z, w) = law g Z z * K z w)
    (x : A) (w : V) : rowOutput K (law g Z) x w = law g (fun ω => ((Z ω).1, W ω)) (x, w) := by
  unfold rowOutput
  rw [law_eq_sum_pair g (fun ω => ((Z ω).1, W ω)) (fun ω => (Z ω).2) (x, w)]
  refine sum_congr rfl fun y _ => ?_
  rw [← hm]
  exact law_eq_of_iff g fun ω => by simp only [Prod.ext_iff]; tauto

omit [Fintype B] [Fintype V] in
theorem colOutput_law (hm : ∀ z w, law g (fun ω => (Z ω, W ω)) (z, w) = law g Z z * K z w)
    (y : B) (w : V) : colOutput K (law g Z) y w = law g (fun ω => ((Z ω).2, W ω)) (y, w) := by
  unfold colOutput
  rw [law_eq_sum_pair g (fun ω => ((Z ω).2, W ω)) (fun ω => (Z ω).1) (y, w)]
  refine sum_congr rfl fun x _ => ?_
  rw [← hm]
  exact law_eq_of_iff g fun ω => by simp only [Prod.ext_iff]; tauto

omit [Fintype A] [Fintype V] in
theorem rowOf_law (x : A) : rowOf (law g Z) x = law g (fun ω => (Z ω).1) x := by
  unfold rowOf
  rw [law_eq_sum_pair g (fun ω => (Z ω).1) (fun ω => (Z ω).2) x]

omit [Fintype B] [Fintype V] in
theorem colOf_law (y : B) : colOf (law g Z) y = law g (fun ω => (Z ω).2) y := by
  unfold colOf
  rw [law_eq_sum_pair g (fun ω => (Z ω).2) (fun ω => (Z ω).1) y]
  exact sum_congr rfl fun x _ => law_eq_of_iff g fun ω => by simp only [Prod.ext_iff]; tauto

theorem side_factor {α : Type} [Fintype α] (hg : IsLaw g) (X : Ω → α) (s : α → V → ℝ) :
    ∑ x, ∑ w, |law g (fun ω => (X ω, W ω)) (x, w) - law g X x * s x w| =
      ∑ ω, g ω * ∑ w, |posterior g W X ω w - s (X ω) w| := by
  have hx : ∀ x, ∑ w, |law g (fun ω => (X ω, W ω)) (x, w) - law g X x * s x w| =
      law g X x * ∑ w, |law (given g X x) W w - s x w| := by
    intro x
    rcases (law_nonneg hg.1 X x).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      refine sum_eq_zero fun w _ => ?_
      have : law g (fun ω => (X ω, W ω)) (x, w) = 0 :=
        le_antisymm (h0 ▸ law_le_law hg.1 fun ω e => (Prod.mk.inj e).1) (law_nonneg hg.1 _ _)
      rw [this]
      simp
    · rw [mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [law_given, show law g (fun ω => (X ω, W ω)) (x, w) - law g X x * s x w =
        law g X x * (law g (fun i => (X i, W i)) (x, w) / law g X x - s x w) by
          field_simp, abs_mul, abs_of_pos h0]
  rw [sum_congr rfl fun x _ => hx x]
  rw [show (∑ ω, g ω * ∑ w, |posterior g W X ω w - s (X ω) w|) =
    ∑ ω, g ω * (fun x => ∑ w, |law (given g X x) W w - s x w|) (X ω) from rfl,
    sum_mul_comp hg.1 X (fun x => ∑ w, |law (given g X x) W w - s x w|)]
  exact (sum_subset (subset_univ _) fun x _ hx => by
    rw [law_eq_zero_of_notMem hg.1 hx, zero_mul]).symm

theorem rowError_law (hg : IsLaw g)
    (hm : ∀ z w, law g (fun ω => (Z ω, W ω)) (z, w) = law g Z z * K z w) (s : A → V → ℝ) :
    rowError K s (law g Z) =
      ∑ ω, g ω * ∑ w, |posterior g W (fun ω => (Z ω).1) ω w - s (Z ω).1 w| := by
  unfold rowError
  simp only [rowOutput_law Z W hm, rowOf_law Z]
  exact side_factor W hg (fun ω => (Z ω).1) s

theorem colError_law (hg : IsLaw g)
    (hm : ∀ z w, law g (fun ω => (Z ω, W ω)) (z, w) = law g Z z * K z w) (t : B → V → ℝ) :
    colError K t (law g Z) =
      ∑ ω, g ω * ∑ w, |posterior g W (fun ω => (Z ω).2) ω w - t (Z ω).2 w| := by
  unfold colError
  simp only [colOutput_law Z W hm, colOf_law Z]
  exact side_factor W hg (fun ω => (Z ω).2) t

theorem label_law (hg : IsLaw g)
    (hm : ∀ z w, law g (fun ω => (Z ω, W ω)) (z, w) = law g Z z * K z w)
    (L : A × B → V → ℝ) :
    ∑ z, law g Z z * ∑ w, |outputOf K (law g Z) w - L z w| =
      ∑ ω, g ω * ∑ w, |law g W w - L (Z ω) w| := by
  simp only [outputOf_law Z W hm]
  rw [sum_mul_comp hg.1 Z (fun z => ∑ w, |law g W w - L z w|)]
  exact (sum_subset (subset_univ _) fun z _ hz => by
    rw [law_eq_zero_of_notMem hg.1 hz, zero_mul]).symm

theorem productError_law (hg : IsLaw g)
    (hm : ∀ z w, law g (fun ω => (Z ω, W ω)) (z, w) = law g Z z * K z w) :
    productError K (law g Z) ≤ ∑ ω, g ω * (2 * tv (posterior g Z W ω)
      (prodWeight (posterior g (fun ω => (Z ω).1) W ω) (posterior g (fun ω => (Z ω).2) W ω))) := by
  unfold productError
  simp only [rowOutput_law Z W hm, colOutput_law Z W hm, outputOf_law Z W hm, ← hm]
  rw [sum_comm]
  let H : V → ℝ := fun w => 2 * tv (law (given g W w) Z)
    (prodWeight (law (given g W w) fun ω => (Z ω).1) (law (given g W w) fun ω => (Z ω).2))
  have hw : ∀ w, ∑ z : A × B, |law g (fun ω => (Z ω, W ω)) (z, w) * law g W w -
      law g (fun ω => ((Z ω).1, W ω)) (z.1, w) * law g (fun ω => ((Z ω).2, W ω)) (z.2, w)| ≤
      law g W w * H w := by
    intro w
    rcases (law_nonneg hg.1 W w).eq_or_lt with h0 | h0
    · have hz : ∀ z : A × B, |law g (fun ω => (Z ω, W ω)) (z, w) * law g W w -
          law g (fun ω => ((Z ω).1, W ω)) (z.1, w) *
            law g (fun ω => ((Z ω).2, W ω)) (z.2, w)| = 0 := by
        intro z
        have a1 : law g (fun ω => ((Z ω).1, W ω)) (z.1, w) = 0 :=
          le_antisymm ((law_le_law hg.1 fun ω e => (Prod.mk.inj e).2).trans h0.symm.le)
            (law_nonneg hg.1 _ _)
        rw [a1, ← h0]
        simp
      rw [sum_congr rfl fun z _ => hz z, sum_const_zero, ← h0, zero_mul]
    · have e1 : ∀ z, law g (fun ω => (Z ω, W ω)) (z, w) = law g W w * law (given g W w) Z z := by
        intro z
        rw [law_given]
        field_simp
        exact law_eq_of_iff g fun ω => by simp only [Prod.mk.injEq]; tauto
      have e2 : ∀ x, law g (fun ω => ((Z ω).1, W ω)) (x, w) =
          law g W w * law (given g W w) (fun ω => (Z ω).1) x := by
        intro x
        rw [law_given]
        field_simp
        exact law_eq_of_iff g fun ω => by simp only [Prod.mk.injEq]; tauto
      have e3 : ∀ y, law g (fun ω => ((Z ω).2, W ω)) (y, w) =
          law g W w * law (given g W w) (fun ω => (Z ω).2) y := by
        intro y
        rw [law_given]
        field_simp
        exact law_eq_of_iff g fun ω => by simp only [Prod.mk.injEq]; tauto
      have hl := law_le_one hg W w
      calc ∑ z : A × B, |law g (fun ω => (Z ω, W ω)) (z, w) * law g W w -
            law g (fun ω => ((Z ω).1, W ω)) (z.1, w) *
              law g (fun ω => ((Z ω).2, W ω)) (z.2, w)|
          = ∑ z : A × B, law g W w * (law g W w * |law (given g W w) Z z -
              law (given g W w) (fun ω => (Z ω).1) z.1 *
                law (given g W w) (fun ω => (Z ω).2) z.2|) := by
            refine sum_congr rfl fun z _ => ?_
            rw [e1, e2, e3]
            have hx : ∀ a b c d : ℝ, 0 < a →
                |a * b * a - a * c * (a * d)| = a * (a * |b - c * d|) := by
              intro a b c d ha
              rw [show a * b * a - a * c * (a * d) = a * (a * (b - c * d)) by ring, abs_mul,
                abs_mul, abs_of_pos ha]
            exact hx _ _ _ _ h0
        _ ≤ ∑ z : A × B, law g W w * |law (given g W w) Z z -
              law (given g W w) (fun ω => (Z ω).1) z.1 *
                law (given g W w) (fun ω => (Z ω).2) z.2| :=
            sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_left (abs_nonneg _) hl) h0.le
        _ = law g W w * H w := by
            rw [← mul_sum]
            simp only [H, tv, prodWeight]
            ring
  refine (sum_le_sum fun w _ => hw w).trans (le_of_eq ?_)
  rw [show (∑ ω, g ω * (2 * tv (posterior g Z W ω)
      (prodWeight (posterior g (fun ω => (Z ω).1) W ω) (posterior g (fun ω => (Z ω).2) W ω)))) =
    ∑ ω, g ω * H (W ω) from rfl, sum_mul_comp hg.1 W H]
  exact (sum_subset (subset_univ _) fun w _ hw => by
    rw [law_eq_zero_of_notMem hg.1 hw, zero_mul]).symm

end Single

section Average

variable {ν : Ω → ℝ} {K : A × B → V → ℝ} (U : Ω → γ) (Z : Ω → A × B) (W : Ω → V)

omit [Fintype A] [Fintype B] [Fintype V] in
theorem markov_given
    (hM : ∀ u z w, law ν (fun ω => (U ω, Z ω, W ω)) (u, z, w) =
      law ν (fun ω => (U ω, Z ω)) (u, z) * K z w) (u : γ) (z : A × B) (w : V) :
    law (given ν U u) (fun ω => (Z ω, W ω)) (z, w) = law (given ν U u) Z z * K z w := by
  rw [law_given, law_given, hM]
  ring

theorem mean_label (hν : IsLaw ν)
    (hM : ∀ u z w, law ν (fun ω => (U ω, Z ω, W ω)) (u, z, w) =
      law ν (fun ω => (U ω, Z ω)) (u, z) * K z w) (L : A × B → V → ℝ) :
    ∑ ω, ν ω * ∑ z, posterior ν Z U ω z * ∑ w, |outputOf K (posterior ν Z U ω) w - L z w| =
      ∑ ω, ν ω * ∑ w, |posterior ν W U ω w - L (Z ω) w| := by
  have step : ∀ ω, ν ω * ∑ z, posterior ν Z U ω z *
      ∑ w, |outputOf K (posterior ν Z U ω) w - L z w| =
      ν ω * ∑ ω', given ν U (U ω) ω' * ∑ w, |posterior ν W U ω' w - L (Z ω') w| := by
    intro ω
    rcases (hν.1 ω).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    have hg := isLaw_given hν (law_pos hν.1 U h0)
    congr 1
    rw [show posterior ν Z U ω = law (given ν U (U ω)) Z from rfl,
      label_law Z W hg (markov_given U Z W hM (U ω)) L]
    refine sum_congr rfl fun ω' _ => ?_
    rcases (hg.1 ω').eq_or_lt with g0 | g0
    · rw [← g0, zero_mul, zero_mul]
    obtain ⟨-, e⟩ := given_support hν U g0
    rw [show posterior ν W U ω' = law (given ν U (U ω')) W from rfl, e]
  rw [sum_congr rfl fun ω _ => step ω, sum_given_tower hν.1 U]

end Average

end B0184
