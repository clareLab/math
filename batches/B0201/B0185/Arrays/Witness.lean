module

public import B0185.Arrays.Labels

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real

variable {A B : Type} [Fintype A] [Fintype B]

theorem productDistance_le_add {Q R : Table A B} (hQ : IsLaw Q) (hR : IsLaw R) :
    productDistance Q ≤ productDistance R + 3 * tv Q R := by
  unfold productDistance
  have t1 := tv_triangle Q R (prodWeight (law Q Prod.fst) (law Q Prod.snd))
  have t2 := tv_triangle R (prodWeight (law R Prod.fst) (law R Prod.snd))
    (prodWeight (law Q Prod.fst) (law Q Prod.snd))
  have t3 := tv_prodWeight (p := law R Prod.fst) (q := law R Prod.snd) (p' := law Q Prod.fst)
    (q' := law Q Prod.snd) (isLaw_law hQ _) (isLaw_law hR _)
  have t4 := tv_fst R Q
  have t5 := tv_snd R Q
  have t6 := tv_comm Q R
  linarith

theorem sum_law_mul {Ω L : Type} [Fintype Ω] [Fintype L] {ν : Ω → ℝ} (hν : ∀ ω, 0 ≤ ν ω)
    (F : Ω → L) (φ : L → ℝ) : ∑ f, law ν F f * φ f = ∑ ω, ν ω * φ (F ω) := by
  rw [sum_mul_comp hν F φ]
  exact (sum_subset (subset_univ _) fun f _ hf => by
    rw [law_eq_zero_of_notMem hν hf, zero_mul]).symm

section Mixture

variable {Ω L N : Type} [Fintype Ω] [Fintype L] [Fintype N] {ν : Ω → ℝ}

omit [Fintype A] [Fintype B] [Fintype L] in
theorem posterior_mixture (hν : IsLaw ν) (Z : Ω → A × B) (F : Ω → L) (G : Ω → N)
    {κ : L → N → A × B → ℝ}
    (hκ : ∀ f g, 0 < law ν (fun ω => (F ω, G ω)) (f, g) →
      κ f g = law (given ν (fun ω => (F ω, G ω)) (f, g)) Z)
    {f : L} (hf : 0 < law ν F f) (z : A × B) :
    law (given ν F f) Z z = ∑ g, law (given ν F f) G g * κ f g z := by
  rw [law_eq_sum_pair' (given ν F f) G Z z]
  refine sum_congr rfl fun g _ => ?_
  have hg := isLaw_given hν hf
  rcases (law_nonneg hg.1 G g).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact le_antisymm (h0 ▸ law_le_law hg.1 fun ω e => (Prod.mk.inj e).1)
      (law_nonneg hg.1 _ _)
  · have hpos : 0 < law ν (fun ω => (F ω, G ω)) (f, g) := by
      rw [law_given] at h0
      exact (div_pos_iff_of_pos_right hf).mp h0
    rw [hκ f g hpos, ← given_given hν.1 F G hf, law_given (given ν F f) G g Z z]
    field_simp

omit [Fintype L] in
theorem mixture_tv (hν : IsLaw ν) (Z : Ω → A × B) (F : Ω → L) (G : Ω → N)
    {κ : L → N → A × B → ℝ} (hκl : ∀ f g, IsLaw (κ f g))
    (hκ : ∀ f g, 0 < law ν (fun ω => (F ω, G ω)) (f, g) →
      κ f g = law (given ν (fun ω => (F ω, G ω)) (f, g)) Z)
    {f : L} (hf : 0 < law ν F f) (γ : N → ℝ) :
    tv (fun z => ∑ g, γ g * κ f g z) (law (given ν F f) Z) ≤ tv γ (law (given ν F f) G) := by
  unfold tv
  have e : ∀ z, (∑ g, γ g * κ f g z) - law (given ν F f) Z z =
      ∑ g, (γ g - law (given ν F f) G g) * κ f g z := by
    intro z
    rw [posterior_mixture hν Z F G hκ hf z, ← sum_sub_distrib]
    exact sum_congr rfl fun g _ => by ring
  have h1 : ∑ z, |(∑ g, γ g * κ f g z) - law (given ν F f) Z z| ≤
      ∑ g, |γ g - law (given ν F f) G g| := by
    simp only [e]
    calc ∑ z, |∑ g, (γ g - law (given ν F f) G g) * κ f g z|
        ≤ ∑ z, ∑ g, |γ g - law (given ν F f) G g| * κ f g z :=
          sum_le_sum fun z _ => (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl
            fun g _ => by rw [abs_mul, abs_of_nonneg ((hκl f g).1 z)]))
      _ = ∑ g, |γ g - law (given ν F f) G g| := by
          rw [sum_comm]
          exact sum_congr rfl fun g _ => by rw [← mul_sum, (hκl f g).2, mul_one]
  linarith

theorem mixture_productDistance (hν : IsLaw ν) (Z : Ω → A × B) (F : Ω → L) (G : Ω → N)
    {κ : L → N → A × B → ℝ} (hκl : ∀ f g, IsLaw (κ f g))
    (hκ : ∀ f g, 0 < law ν (fun ω => (F ω, G ω)) (f, g) →
      κ f g = law (given ν (fun ω => (F ω, G ω)) (f, g)) Z) :
    ∑ f, law ν F f * productDistance (fun z => ∑ g, law ν G g * κ f g z) ≤
      √(condMutualInfo ν (fun ω => (Z ω).1) (fun ω => (Z ω).2) F / 2) +
        3 * √(mutualInfo ν G F / 2) := by
  have hγ := isLaw_law hν G
  have hpt : ∀ f, law ν F f * productDistance (fun z => ∑ g, law ν G g * κ f g z) ≤
      law ν F f * productDistance (law (given ν F f) Z) +
        3 * (law ν F f * tv (law ν G) (law (given ν F f) G)) := by
    intro f
    rcases (law_nonneg hν.1 F f).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    have hg := isLaw_given hν h0
    have hQ : IsLaw (fun z => ∑ g, law ν G g * κ f g z) := by
      refine ⟨fun z => sum_nonneg fun g _ => mul_nonneg (hγ.1 g) ((hκl f g).1 z), ?_⟩
      rw [sum_comm]
      simp only [← mul_sum, (hκl _ _).2, mul_one]
      exact hγ.2
    have h1 := productDistance_le_add hQ (isLaw_law hg Z)
    have h2 := mixture_tv hν Z F G hκl hκ h0 (law ν G)
    nlinarith
  refine (sum_le_sum fun f _ => hpt f).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_law_mul hν.1 F (fun f => productDistance
    (law (given ν F f) Z)), sum_law_mul hν.1 F (fun f => tv (law ν G) (law (given ν F f) G))]
  have p1 := mean_le_sqrt hν (conditional_tv_le_product hν (fun ω => (Z ω).1)
    (fun ω => (Z ω).2) F)
  have p2 := mean_le_sqrt hν (posterior_tv hν G F)
  have e1 : ∀ ω, productDistance (law (given ν F (F ω)) Z) =
      tv (posterior ν (fun ω => ((Z ω).1, (Z ω).2)) F ω)
        (prodWeight (posterior ν (fun ω => (Z ω).1) F ω) (posterior ν (fun ω => (Z ω).2) F ω)) := by
    intro ω
    unfold productDistance posterior
    congr 2
    · funext x
      exact (law_comp_fintype _ Z Prod.fst x).symm
    · funext y
      exact (law_comp_fintype _ Z Prod.snd y).symm
  have e2 : ∀ ω, tv (law ν G) (law (given ν F (F ω)) G) = tv (posterior ν G F ω) (law ν G) :=
    fun ω => tv_comm _ _
  simp only [e1, e2]
  linarith

end Mixture
section Lines

variable {k : ℕ}

omit [Fintype A] [Fintype B] in
theorem prod_four {a b c d : Fin k} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (F : Fin k → ℝ)
    (hF : ∀ t, t ≠ a → t ≠ b → t ≠ c → t ≠ d → F t = 1) :
    ∏ t, F t = F a * F b * F c * F d := by
  rw [← prod_subset (subset_univ ({a, b, c, d} : Finset (Fin k))) fun t _ ht => by
    simp only [mem_insert, mem_singleton, not_or] at ht
    exact hF t ht.1 ht.2.1 ht.2.2.1 ht.2.2.2]
  rw [prod_insert (by simp [hab, hac, had]), prod_insert (by simp [hbc, hbd]),
    prod_insert (by simp [hcd]), prod_singleton]
  ring

def fourSelector (a b c d : Fin k) (h₁ h₂ h₃ h₄ : A × B → ℝ) (t : Fin k) : A × B → ℝ :=
  if t = a then h₁ else if t = b then h₂ else if t = c then h₃ else if t = d then h₄ else
    fun _ => 1

theorem iid_four {q : A × B → ℝ} (hq : ∑ z, q z = 1) {a b c d : Fin k} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h₁ h₂ h₃ h₄ : A × B → ℝ) :
    ∑ u : Fin k → A × B, (∏ t, q (u t)) * (h₁ (u a) * h₂ (u b) * h₃ (u c) * h₄ (u d)) =
      (∑ z, q z * h₁ z) * (∑ z, q z * h₂ z) * (∑ z, q z * h₃ z) * (∑ z, q z * h₄ z) := by
  have e1 : ∀ u : Fin k → A × B, h₁ (u a) * h₂ (u b) * h₃ (u c) * h₄ (u d) =
      ∏ t, fourSelector a b c d h₁ h₂ h₃ h₄ t (u t) := by
    intro u
    rw [prod_four hab hac had hbc hbd hcd _ fun t ha hb hc hd => by
      simp [fourSelector, ha, hb, hc, hd]]
    simp [fourSelector, Ne.symm hab, Ne.symm hac, Ne.symm had,
      Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
  simp only [e1, iid_prod]
  rw [prod_four hab hac had hbc hbd hcd _ fun t ha hb hc hd => by
    simp [fourSelector, ha, hb, hc, hd, hq]]
  simp [fourSelector, Ne.symm hab, Ne.symm hac, Ne.symm had,
    Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]

theorem sum_mul_indic_fst (q : A × B → ℝ) (x : A) :
    ∑ z, q z * indic (z.1 = x) = law q Prod.fst x := by
  rw [law, prob_eq_sum_indic]

theorem sum_mul_indic_snd (q : A × B → ℝ) (y : B) :
    ∑ z, q z * indic (z.2 = y) = law q Prod.snd y := by
  rw [law, prob_eq_sum_indic]

def lineValue (v : Fin k → A × B) (x : A) (y : B) (a b c d : Fin k) : ℝ :=
  indic (v a = (x, y) ∧ v b = (x, y)) -
    2 * indic (v a = (x, y) ∧ (v b).1 = x ∧ (v c).2 = y) +
      indic ((v a).1 = x ∧ (v b).1 = x ∧ (v c).2 = y ∧ (v d).2 = y)

theorem iid_lineValue {q : A × B → ℝ} (hq : ∑ z, q z = 1) {a b c d : Fin k} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (x : A) (y : B) :
    ∑ u : Fin k → A × B, (∏ t, q (u t)) * lineValue u x y a b c d =
      (q (x, y) - law q Prod.fst x * law q Prod.snd y) ^ 2 := by
  have e : ∀ u : Fin k → A × B, lineValue u x y a b c d =
      indic (u a = (x, y)) * indic (u b = (x, y)) -
        2 * (indic (u a = (x, y)) * indic ((u b).1 = x) * indic ((u c).2 = y)) +
        indic ((u a).1 = x) * indic ((u b).1 = x) * indic ((u c).2 = y) *
          indic ((u d).2 = y) := by
    intro u
    unfold lineValue
    simp only [indic_and, and_assoc]
  have e2 : ∀ u : Fin k → A × B, (∏ t, q (u t)) * (2 * (indic (u a = (x, y)) *
      indic ((u b).1 = x) * indic ((u c).2 = y))) =
      2 * ((∏ t, q (u t)) * (indic (u a = (x, y)) * indic ((u b).1 = x) *
        indic ((u c).2 = y))) := fun u => by ring
  simp only [e, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, e2, ← mul_sum]
  have i1 := iid_four hq hab hac had hbc hbd hcd (fun w => indic (w = (x, y)))
    (fun w => indic (w = (x, y))) (fun _ => 1) (fun _ => 1)
  have i2 := iid_four hq hab hac had hbc hbd hcd (fun w => indic (w = (x, y)))
    (fun w => indic (w.1 = x)) (fun w => indic (w.2 = y)) (fun _ => 1)
  have i3 := iid_four hq hab hac had hbc hbd hcd (fun w => indic (w.1 = x))
    (fun w => indic (w.1 = x)) (fun w => indic (w.2 = y)) (fun w => indic (w.2 = y))
  simp only [mul_one, sum_mul_indic_eq, sum_mul_indic_fst, sum_mul_indic_snd, hq] at i1 i2 i3
  rw [i1, i2, i3]
  ring

end Lines

end B0185
