module

public import B0184.Rigidity.Source

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

section Determinism

variable {Ω α β : Type} [Fintype Ω] [Fintype α] {μ : Ω → ℝ}

theorem entropy_ge_single {q : α → ℝ} (hq : IsLaw q) (a : α) : negMulLog (q a) ≤ entropy q id := by
  have hle : ∀ x, q x ≤ 1 := fun x => by
    rw [← hq.2]
    exact single_le_sum (fun i _ => hq.1 i) (mem_univ x)
  unfold entropy
  simp only [image_id, law_id]
  exact single_le_sum (f := fun x => negMulLog (q x)) (fun x _ => negMulLog_nonneg (hq.1 x) (hle x))
    (mem_univ a)

theorem isFnOf_of_condEntropy_eq_zero (hμ : IsLaw μ) (f : Ω → α) (g : Ω → β)
    (h : condEntropy μ f g = 0) {ω ω' : Ω} (hω : 0 < μ ω) (hω' : 0 < μ ω') (e : g ω = g ω') :
    f ω = f ω' := by
  by_contra hne
  rw [condEntropy_mean hμ] at h
  have hterm : ∀ i, 0 ≤ μ i * entropy (posterior μ f g i) id := by
    intro i
    rcases (hμ.1 i).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · exact mul_nonneg h0.le (entropy_nonneg (posterior_law hμ f g h0) id)
  have hz := (sum_eq_zero_iff_of_nonneg fun i _ => hterm i).mp h ω (mem_univ ω)
  have he : entropy (posterior μ f g ω) id = 0 := by
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact absurd h0 hω.ne'
    · exact h0
  have hq := posterior_law hμ f g hω
  have hg := isLaw_given hμ (law_pos hμ.1 g hω)
  have p1 : given μ g (g ω) ω ≤ posterior μ f g ω (f ω) :=
    single_le_sum (f := given μ g (g ω)) (fun i _ => hg.1 i) (by simp)
  have p2 : given μ g (g ω) ω' ≤ posterior μ f g ω (f ω') :=
    single_le_sum (f := given μ g (g ω)) (fun i _ => hg.1 i) (by simp)
  have g1 : 0 < given μ g (g ω) ω := by
    simp only [given_eq, ↓reduceIte]
    exact div_pos hω (law_pos hμ.1 g hω)
  have g2 : 0 < given μ g (g ω) ω' := by
    simp only [given_eq, e, ↓reduceIte]
    exact div_pos hω' (law_pos hμ.1 g hω')
  have hsum : posterior μ f g ω (f ω) + posterior μ f g ω (f ω') ≤ 1 := by
    rw [← hq.2, ← sum_pair hne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hq.1 i
  have hlt : posterior μ f g ω (f ω) < 1 := by linarith
  have hpos : 0 < negMulLog (posterior μ f g ω (f ω)) := by
    rw [negMulLog]
    have := mul_log_neg (lt_of_lt_of_le g1 p1) hlt
    linarith
  have := entropy_ge_single hq (f ω)
  linarith

end Determinism

section Labels

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V]
variable (P : Table A B) (L : A × B → V → ℝ) (z₀ : A × B)

def labelOf (v : V → ℝ) : A × B := if h : ∃ z, L z = v then Classical.choose h else z₀

def label (z : A × B) : A × B := labelOf L z₀ (L z)

theorem label_spec (z : A × B) : L (label L z₀ z) = L z := by
  unfold label labelOf
  split_ifs with hh
  · exact Classical.choose_spec hh
  · exact absurd ⟨z, rfl⟩ hh

theorem label_eq_iff (z z' : A × B) : label L z₀ z = label L z₀ z' ↔ L z = L z' := by
  constructor
  · intro h
    rw [← label_spec L z₀ z, h]
    exact label_spec L z₀ z'
  · intro h
    unfold label
    rw [h]

def nearest (q : V → ℝ) : A × B :=
  if h : (univ.filter fun z => 0 < P z).Nonempty then
    Classical.choose (exists_min_image _ (fun z => ∑ w, |q w - L z w|) h)
  else z₀

theorem nearest_spec (q : V → ℝ) {z : A × B} (hz : 0 < P z) :
    0 < P (nearest P L z₀ q) ∧
      ∑ w, |q w - L (nearest P L z₀ q) w| ≤ ∑ w, |q w - L z w| := by
  have hne : (univ.filter fun z => 0 < P z).Nonempty := ⟨z, by simp [hz]⟩
  have hs := Classical.choose_spec (exists_min_image _ (fun z => ∑ w, |q w - L z w|) hne)
  unfold nearest
  split_ifs
  refine ⟨by simpa using hs.1, hs.2 z (by simp [hz])⟩

theorem decode_error {sep : ℝ}
    (hsep : ∀ z z', 0 < P z → 0 < P z' → L z ≠ L z' → sep ≤ ∑ w, |L z w - L z' w|)
    (q : V → ℝ) {z : A × B} (hz : 0 < P z)
    (hne : label L z₀ (nearest P L z₀ q) ≠ label L z₀ z) :
    sep / 2 ≤ ∑ w, |q w - L z w| := by
  obtain ⟨h1, h2⟩ := nearest_spec P L z₀ q hz
  have hL : L (nearest P L z₀ q) ≠ L z := fun e => hne ((label_eq_iff L z₀ _ _).mpr e)
  have hs := hsep _ _ h1 hz hL
  have ht : ∑ w, |L (nearest P L z₀ q) w - L z w| ≤
      ∑ w, |q w - L (nearest P L z₀ q) w| + ∑ w, |q w - L z w| := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    rw [abs_sub_comm (q w)]
    exact abs_sub_le _ _ _
  linarith

end Labels

section Fano

variable {Ω γ A B V : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype V]
variable {ν : Ω → ℝ} (P : Table A B) (L : A × B → V → ℝ) (z₀ : A × B)

theorem label_condEntropy (hν : IsLaw ν) (U : Ω → γ) (Z : Ω → A × B) (W : Ω → V) {sep : ℝ}
    (hsep0 : 0 < sep)
    (hsep : ∀ z z', 0 < P z → 0 < P z' → L z ≠ L z' → sep ≤ ∑ w, |L z w - L z' w|)
    (hZ : ∀ ω, 0 < ν ω → 0 < P (Z ω)) :
    condEntropy ν (fun ω => label L z₀ (Z ω)) U ≤
      entropyModulus (Fintype.card (A × B))
        (2 / sep * ∑ ω, ν ω * ∑ w, |posterior ν W U ω w - L (Z ω) w|) := by
  let Y : Ω → A × B := fun ω => label L z₀ (nearest P L z₀ (posterior ν W U ω))
  have hr : IsFnOf ν Y U := by
    intro i k _ _ e
    simp only [Y, posterior, e]
  refine (condEntropy_mono hν _ hr).trans ?_
  have herr : errorProbability ν (fun ω => label L z₀ (Z ω)) Y ≤
      2 / sep * ∑ ω, ν ω * ∑ w, |posterior ν W U ω w - L (Z ω) w| := by
    unfold errorProbability prob
    rw [mul_sum]
    refine le_trans (sum_le_sum (g := fun ω => 2 / sep * (ν ω *
      ∑ w, |posterior ν W U ω w - L (Z ω) w|)) fun ω hω => ?_) ?_
    · simp only [mem_filter, mem_univ, true_and] at hω
      rcases (hν.1 ω).eq_or_lt with h0 | h0
      · rw [← h0]
        simp
      have hd := decode_error P L z₀ hsep (posterior ν W U ω) (hZ ω h0) (Ne.symm hω)
      rw [← mul_assoc, mul_comm (2 / sep), mul_assoc]
      have : 1 ≤ 2 / sep * ∑ w, |posterior ν W U ω w - L (Z ω) w| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsep0]
        linarith
      nlinarith
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ =>
        mul_nonneg (div_nonneg zero_le_two hsep0.le)
          (mul_nonneg (hν.1 ω) (sum_nonneg fun _ _ => abs_nonneg _))
  exact error_bound hν _ Y le_rfl herr

end Fano

end B0184
