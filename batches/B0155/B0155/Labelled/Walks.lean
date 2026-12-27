module

public import B0155.Labelled.Cost
public import B0155.Chain.IndependentWalks

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

variable {n : ℕ}

theorem worstCaseDistance_eq_of_bijective {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S']
    [DecidableEq S'] {A : Matrix S S ℝ} {B : Matrix S' S' ℝ} {φ : S' → S}
    (h : ∀ g : S → ℝ, B *ᵥ (g ∘ φ) = (A *ᵥ g) ∘ φ) (hφ : Function.Bijective φ) (t : ℝ) :
    worstCaseDistance A t = worstCaseDistance B t := by
  set e := Equiv.ofBijective φ hφ
  have hc : ∀ y, (univ.filter fun z => φ z = y).card = 1 := fun y =>
    Finset.card_eq_one.2 ⟨e.symm y, by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hz
        rw [← hz]
        exact (e.symm_apply_apply z).symm
      · rintro rfl
        exact e.apply_symm_apply y⟩
  have h' : ∀ g : S' → ℝ, A *ᵥ (g ∘ e.symm) = (B *ᵥ g) ∘ e.symm := by
    intro g
    have := h (g ∘ e.symm)
    have e1 : g ∘ e.symm ∘ φ = g := funext fun z => by
      simp only [Function.comp_apply]
      exact congrArg g (e.symm_apply_apply z)
    rw [Function.comp_assoc, e1] at this
    funext y
    have := congrFun this (e.symm y)
    simp only [Function.comp_apply] at this ⊢
    rw [this]
    exact congrArg _ (e.apply_symm_apply y).symm
  have hc' : ∀ y, (univ.filter fun z => e.symm z = y).card = 1 := fun y =>
    Finset.card_eq_one.2 ⟨e y, by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hz
        rw [← hz]
        exact (e.apply_symm_apply z).symm
      · rintro rfl
        exact e.symm_apply_apply y⟩
  exact le_antisymm (worstCaseDistance_le_of_intertwining h hφ.2 hc t)
    (worstCaseDistance_le_of_intertwining h' e.symm.surjective hc' t)

theorem mixingTime_eq_of_bijective {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S']
    [DecidableEq S'] {A : Matrix S S ℝ} {B : Matrix S' S' ℝ} {φ : S' → S}
    (h : ∀ g : S → ℝ, B *ᵥ (g ∘ φ) = (A *ᵥ g) ∘ φ) (hφ : Function.Bijective φ) (ε : ℝ) :
    mixingTime A ε = mixingTime B ε := by
  unfold mixingTime
  simp only [worstCaseDistance_eq_of_bijective h hφ]

theorem sum_lt_swap_eq {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsEdgeRates w) (G : Fin n → ℝ)
    (u : Fin n) :
    ∑ a, ∑ b, (if a < b then w a b * (G u - G (Equiv.swap a b u)) else 0) =
      ∑ z, w u z * (G u - G z) := by
  rw [sum_lt_eq_half (fun a b => w a b * (G u - G (Equiv.swap a b u))) (fun a b => by
    rw [hw.1.apply a b, Equiv.swap_comm]) fun a => by simp]
  have e : ∀ a b, w a b * (G u - G (Equiv.swap a b u)) =
      (if a = u then w u b * (G u - G b) else 0) + (if b = u then w a u * (G u - G a) else 0) := by
    intro a b
    by_cases ha : a = u
    · subst ha
      by_cases hb : b = a
      · subst hb
        simp
      · simp [hb, Equiv.swap_apply_left]
    · by_cases hb : b = u
      · subst hb
        simp [ha, Equiv.swap_apply_right]
      · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)]
  simp only [e, Finset.sum_add_distrib]
  have h1 : ∑ a, ∑ b, (if a = u then w u b * (G u - G b) else 0) =
      ∑ z, w u z * (G u - G z) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_ite_eq']; simp
  have h2 : ∑ a, ∑ b, (if b = u then w a u * (G u - G a) else 0) =
      ∑ z, w u z * (G u - G z) :=
    Finset.sum_congr rfl fun a _ => by rw [Finset.sum_ite_eq']; simp [hw.1.apply u a]
  rw [h1, h2]
  ring

def firstLabel (hn : 0 < n) (x : Fin n ↪ Fin n) : Fin 1 → Fin n := fun _ => x ⟨0, hn⟩

theorem generator_interchange_comp_firstLabel {w : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n)
    (hw : IsEdgeRates w) (g : (Fin 1 → Fin n) → ℝ) :
    generator (interchangeRates n w) *ᵥ (g ∘ firstLabel hn) =
      (generator (independentWalksRates 1 w) *ᵥ g) ∘ firstLabel hn := by
  funext x
  simp only [Function.comp_apply, generator_interchangeRates_mulVec,
    generator_independentWalksRates_mulVec, Fin.sum_univ_one]
  have e1 : ∀ a b, firstLabel hn (x.trans (Equiv.swap a b).toEmbedding) =
      fun _ => Equiv.swap a b (x ⟨0, hn⟩) := fun a b => rfl
  have e2 : ∀ z, Function.update (firstLabel hn x) 0 z = fun _ => z := fun z => by
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  simp only [e1, e2]
  exact sum_lt_swap_eq hw (fun v => g fun _ => v) (x ⟨0, hn⟩)

theorem bijective_firstLabel_two : Function.Bijective (firstLabel (n := 2) (by norm_num)) := by
  have hinj : Function.Injective (firstLabel (n := 2) (by norm_num)) := by
    intro x y h
    have h0 : x 0 = y 0 := congrFun h 0
    have h1 : x 1 = y 1 := by
      have hx : x 1 ≠ x 0 := fun h' => absurd (x.injective h') (by decide)
      have hy : y 1 ≠ y 0 := fun h' => absurd (y.injective h') (by decide)
      rw [← h0] at hy
      have key : ∀ u v t : Fin 2, u ≠ t → v ≠ t → u = v := by decide
      exact key _ _ _ hx hy
    exact Function.Embedding.ext fun i => by
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with h | h <;> subst h <;> assumption
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  simp [Fintype.card_embedding_eq]

theorem mixingTime_interchange_two (w : Matrix (Fin 2) (Fin 2) ℝ) (hw : IsEdgeRates w)
    (ε : ℝ) :
    mixingTime (generator (interchangeRates 2 w)) ε =
      mixingTime (generator (independentWalksRates 1 w)) ε :=
  (mixingTime_eq_of_bijective (generator_interchange_comp_firstLabel (by norm_num) hw)
    bijective_firstLabel_two ε).symm

theorem card_compl_eq_one (hn : 1 ≤ n) (A : {A : Finset (Fin n) // A.card = n - 1}) :
    (A.1ᶜ).card = 1 := by
  rw [Finset.card_compl, A.2, Fintype.card_fin]
  omega

def vacancy (hn : 1 ≤ n) (A : {A : Finset (Fin n) // A.card = n - 1}) : Fin n :=
  Classical.choose (Finset.card_eq_one.1 (card_compl_eq_one hn A))

theorem compl_eq_vacancy (hn : 1 ≤ n) (A : {A : Finset (Fin n) // A.card = n - 1}) :
    A.1ᶜ = {vacancy hn A} :=
  Classical.choose_spec (Finset.card_eq_one.1 (card_compl_eq_one hn A))

theorem eq_erase_vacancy (hn : 1 ≤ n) (A : {A : Finset (Fin n) // A.card = n - 1}) :
    A.1 = univ.erase (vacancy hn A) := by
  rw [← Finset.compl_singleton, ← compl_eq_vacancy hn A, compl_compl]

theorem vacancy_eq (hn : 1 ≤ n) (A : {A : Finset (Fin n) // A.card = n - 1}) {u : Fin n}
    (h : A.1 = univ.erase u) : vacancy hn A = u := by
  have h1 := compl_eq_vacancy hn A
  rw [h, ← Finset.compl_singleton, compl_compl] at h1
  exact (Finset.singleton_inj.1 h1).symm

theorem bijective_vacancy (hn : 1 ≤ n) :
    Function.Bijective fun A : {A : Finset (Fin n) // A.card = n - 1} =>
      (fun _ => vacancy hn A : Fin 1 → Fin n) := by
  constructor
  · intro A B h
    have h0 : vacancy hn A = vacancy hn B := congrFun h 0
    exact Subtype.ext ((eq_erase_vacancy hn A).trans (h0 ▸ (eq_erase_vacancy hn B).symm))
  · intro g
    refine ⟨⟨univ.erase (g 0), by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]⟩, ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    exact vacancy_eq hn _ rfl

theorem generator_exclusion_comp_vacancy {w : Matrix (Fin n) (Fin n) ℝ} (hn : 1 ≤ n)
    (hw : IsEdgeRates w) (g : (Fin 1 → Fin n) → ℝ) :
    generator (exclusionRates (n - 1) w) *ᵥ (g ∘ fun A => fun _ => vacancy hn A) =
      (generator (independentWalksRates 1 w) *ᵥ g) ∘ fun A => fun _ => vacancy hn A := by
  funext A
  simp only [Function.comp_apply, generator_exclusionRates_mulVec,
    generator_independentWalksRates_mulVec, Fin.sum_univ_one]
  have e1 : ∀ a b, vacancy hn ⟨A.1.map (Equiv.swap a b).toEmbedding, by simp [A.2]⟩ =
      Equiv.swap a b (vacancy hn A) := by
    intro a b
    refine vacancy_eq hn _ ?_
    show A.1.map (Equiv.swap a b).toEmbedding = _
    rw [eq_erase_vacancy hn A, Finset.map_erase, Finset.map_univ_equiv]
    rfl
  have e2 : ∀ z, Function.update (fun _ => vacancy hn A : Fin 1 → Fin n) 0 z = fun _ => z :=
    fun z => by
      funext i
      rw [Subsingleton.elim i 0, Function.update_self]
  simp only [e1, e2]
  exact sum_lt_swap_eq hw (fun v => g fun _ => v) (vacancy hn A)

theorem mixingTime_exclusion_vacancy {w : Matrix (Fin n) (Fin n) ℝ} (hn : 1 ≤ n)
    (hw : IsEdgeRates w) (ε : ℝ) :
    mixingTime (generator (exclusionRates (n - 1) w)) ε =
      mixingTime (generator (independentWalksRates 1 w)) ε :=
  (mixingTime_eq_of_bijective (generator_exclusion_comp_vacancy hn hw) (bijective_vacancy hn)
    ε).symm

variable {w : Matrix (Fin n) (Fin n) ℝ}

theorem exists_walk_le (hw : IsEdgeRates w) (hc : IsConnectedEdgeRates w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, 0 ≤ t ∧ worstCaseDistance (generator w) t ≤ δ := by
  obtain ⟨t, ht, h⟩ := exists_independentWalks_le hw hc 1 hδ
  exact ⟨t, ht, by rwa [worstCaseDistance_one_walker] at h⟩

theorem worstCaseDistance_walk_mixingTime_le (hw : IsEdgeRates w) (hc : IsConnectedEdgeRates w)
    {δ : ℝ} (hδ : 0 < δ) : worstCaseDistance (generator w) (mixingTime (generator w) δ) ≤ δ :=
  worstCaseDistance_mixingTime_le (isReversibleRates_of_isEdgeRates hw) hδ.le
    (exists_walk_le hw hc hδ)

theorem mixingTime_walk_antitone (hw : IsEdgeRates w) (hc : IsConnectedEdgeRates w) {δ δ' : ℝ}
    (hδ : 0 < δ) (h : δ ≤ δ') : mixingTime (generator w) δ' ≤ mixingTime (generator w) δ :=
  mixingTime_le_mixingTime_of_le (fun _ _ hd => hd.trans h) (exists_walk_le hw hc hδ)

theorem half_exp_le_worstCaseDistance (hn : 2 ≤ n) (hw : IsEdgeRates w)
    (hc : IsConnectedEdgeRates w) (t : ℝ) :
    Real.exp (-(spectralGap w * t)) / 2 ≤ worstCaseDistance (generator w) t := by
  obtain ⟨-, φ, hφ, hL⟩ := spectralGap_mem hw hn hc
  have hγ := spectralGap_pos hw hn hc
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_max_image univ (fun a => |φ a|) ⟨⟨0, by omega⟩, mem_univ _⟩
  have hM : φ a₀ ≠ 0 := by
    intro h0
    apply hφ
    funext a
    have := ha₀ a (mem_univ a)
    rw [h0, abs_zero] at this
    exact abs_nonpos_iff.1 this
  have hsum : ∑ b, φ b = 0 := by
    have hs := sum_mulVec_mul_of_isSymm (generator_isSymm (isReversibleRates_of_isEdgeRates hw).1)
      φ fun _ => 1
    rw [hL, show generator w *ᵥ (fun _ => (1 : ℝ)) = 0 from generator_mulVec_one w] at hs
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, ← Finset.mul_sum] at hs
    exact (mul_eq_zero.1 hs).resolve_left hγ.ne'
  have hP := congrFun (transitionMatrix_mulVec hL t) a₀
  simp only [Pi.smul_apply, smul_eq_mul] at hP
  have hH : ∀ b, |φ b / φ a₀| ≤ 1 := fun b => by
    rw [abs_div, div_le_one (abs_pos.2 hM)]
    exact ha₀ b (mem_univ b)
  have h1 := totalVariation_ge_of_abs_le_one (transitionMatrix (generator w) t a₀)
    (fun _ => 1 / (Fintype.card (Fin n) : ℝ)) (fun b => φ b / φ a₀) hH
  have e : ∑ b, (transitionMatrix (generator w) t a₀ b - 1 / (Fintype.card (Fin n) : ℝ)) *
      (φ b / φ a₀) = Real.exp (-(spectralGap w * t)) := by
    have e1 : ∀ b, (transitionMatrix (generator w) t a₀ b - 1 / (Fintype.card (Fin n) : ℝ)) *
        (φ b / φ a₀) = (transitionMatrix (generator w) t a₀ b * φ b -
          1 / (Fintype.card (Fin n) : ℝ) * φ b) / φ a₀ := fun b => by ring
    simp only [e1, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero,
      sub_zero]
    rw [show ∑ b, transitionMatrix (generator w) t a₀ b * φ b =
      (transitionMatrix (generator w) t *ᵥ φ) a₀ from rfl, hP, mul_div_assoc, div_self hM,
      mul_one, neg_mul]
  rw [e] at h1
  exact h1.trans (totalVariation_le_worstCaseDistance _ t a₀)

theorem log_le_spectralGap_mul_mixingTime (hn : 2 ≤ n) (hw : IsEdgeRates w)
    (hc : IsConnectedEdgeRates w) {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    Real.log (1 / δ) ≤ 2 * (spectralGap w * mixingTime (generator w) δ) := by
  set T := mixingTime (generator w) δ
  have hT := worstCaseDistance_walk_mixingTime_le hw hc hδ
  have hlow := half_exp_le_worstCaseDistance hn hw hc T
  have h1 : Real.exp (-(spectralGap w * T)) ≤ 2 * δ := by linarith
  have h2 : -(spectralGap w * T) ≤ Real.log (2 * δ) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    exact h1
  have h3 : Real.log (2 * δ) = Real.log 2 - Real.log (1 / δ) := by
    rw [Real.log_mul (by norm_num) hδ.ne', one_div, Real.log_inv]
    ring
  have h4 : 2 * Real.log 2 ≤ Real.log (1 / δ) := by
    rw [← Real.log_rpow (by norm_num)]
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ hδ]
    norm_num
    linarith
  linarith

theorem mixingTime_walk_half_le (hw : IsEdgeRates w) (hc : IsConnectedEdgeRates w) {δ : ℝ}
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    mixingTime (generator w) (δ / 2) ≤ 3 * mixingTime (generator w) δ := by
  set T := mixingTime (generator w) δ
  have hT0 : 0 ≤ T := mixingTime_nonneg _ _
  have hrev := isReversibleRates_of_isEdgeRates hw
  have hT := worstCaseDistance_walk_mixingTime_le hw hc hδ
  set D := pairDistance (generator w)
  have hD1 : D T ≤ 2 * δ := (pairDistance_le_two_mul hrev T).trans (by linarith)
  have hD0 : 0 ≤ D T := pairDistance_nonneg _ _
  have hD2 : D (2 * T) ≤ D T * D T := by
    rw [two_mul]
    exact pairDistance_add hrev hT0 hT0
  have hD3 : D (3 * T) ≤ D T * D (2 * T) := by
    rw [show 3 * T = T + 2 * T by ring]
    exact pairDistance_add hrev hT0 (by linarith)
  have hD3' : D (3 * T) ≤ (2 * δ) ^ 3 := by
    have h22 : D (2 * T) ≤ (2 * δ) ^ 2 := by nlinarith
    have h20 : 0 ≤ D (2 * T) := pairDistance_nonneg _ _
    calc D (3 * T) ≤ D T * D (2 * T) := hD3
      _ ≤ (2 * δ) * (2 * δ) ^ 2 := mul_le_mul hD1 h22 h20 (by positivity)
      _ = (2 * δ) ^ 3 := by ring
  have hδ2 : δ ^ 2 ≤ 1 / 16 := by nlinarith
  have h8 : (2 * δ) ^ 3 ≤ δ / 2 := by
    calc (2 * δ) ^ 3 = 8 * δ * δ ^ 2 := by ring
      _ ≤ 8 * δ * (1 / 16) := mul_le_mul_of_nonneg_left hδ2 (by positivity)
      _ = δ / 2 := by ring
  exact mixingTime_le (by linarith)
    ((worstCaseDistance_le_pairDistance hrev _).trans (hD3'.trans h8))

theorem mixingTime_walk_seven (hn : 3 ≤ n) (hw : IsEdgeRates w) (hc : IsConnectedEdgeRates w)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    mixingTime (generator w) (1 / (4 * n)) ≤ 7 * mixingTime (generator w) (ε / n) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set T := mixingTime (generator w) (ε / n)
  have hT0 : 0 ≤ T := mixingTime_nonneg _ _
  have hrev := isReversibleRates_of_isEdgeRates hw
  have hT := worstCaseDistance_walk_mixingTime_le hw hc (div_pos hε hn0)
  set D := pairDistance (generator w)
  have hd : worstCaseDistance (generator w) T ≤ 1 / n :=
    hT.trans (div_le_div_of_nonneg_right hε1.le hn0.le)
  have hD1 : D T ≤ 2 / n := by
    have := pairDistance_le_two_mul hrev T
    rw [show (2 : ℝ) / n = 2 * (1 / n) by ring]
    linarith
  have hD0 : 0 ≤ D T := pairDistance_nonneg _ _
  have hpow : ∀ m : ℕ, D ((m + 1 : ℕ) * T) ≤ D T ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show (((m + 1 + 1 : ℕ) : ℝ) * T) = T + ((m + 1 : ℕ) : ℝ) * T by push_cast; ring,
        pow_succ']
      exact (pairDistance_add hrev hT0 (by positivity)).trans
        (mul_le_mul_of_nonneg_left ih hD0)
  have h7 : D (7 * T) ≤ (2 / n) ^ 7 := by
    have := hpow 6
    norm_num at this
    exact this.trans (pow_le_pow_left₀ hD0 hD1 7)
  have h6 : (729 : ℝ) ≤ (n : ℝ) ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num) hnR 6
    norm_num at this
    linarith
  have hfin : (2 / (n : ℝ)) ^ 7 ≤ 1 / (4 * n) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h6]
  exact mixingTime_le (by linarith)
    ((worstCaseDistance_le_pairDistance hrev _).trans (h7.trans hfin))

theorem log_term_le (hn : 2 ≤ n) (hw : IsEdgeRates w) (hc : IsConnectedEdgeRates w) {k : ℕ}
    (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    53290 / spectralGap w * Real.log (k / ε) ≤ 106580 * mixingTime (generator w) (ε / k) := by
  have hγ := spectralGap_pos hw hn hc
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ : 0 < ε / k := by positivity
  have hδ4 : ε / k ≤ 1 / 4 := (div_le_self hε.le hkR).trans hε4
  have h := log_le_spectralGap_mul_mixingTime hn hw hc hδ hδ4
  rw [one_div_div] at h
  have e : 53290 / spectralGap w * (2 * (spectralGap w * mixingTime (generator w) (ε / k))) =
      106580 * mixingTime (generator w) (ε / k) := by
    field_simp
    ring
  rw [← e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem full_label_versus_walks (hT : RandomTranspositionTraceBound) :
    ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n → IsEdgeRates w → IsConnectedEdgeRates w →
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
        mixingTime (generator (interchangeRates n w)) ε ≤
          106580 * mixingTime (generator (independentWalksRates 1 w)) (ε / n) ∧
        mixingTime (generator (interchangeRates n w)) ε ≤
          639480 * mixingTime (generator (independentWalksRates n w)) ε ∧
        mixingTime (generator (interchangeRates (n - 1) w)) ε ≤
          106682 * mixingTime (generator (independentWalksRates 1 w)) (ε / (n - 1 : ℕ)) ∧
        mixingTime (generator (interchangeRates (n - 1) w)) ε ≤
          640092 * mixingTime (generator (independentWalksRates (n - 1) w)) ε) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        mixingTime (generator (interchangeRates n w)) ε ≤
          746060 * mixingTime (generator (independentWalksRates 1 w)) (ε / n) := by
  intro n w hn hw hc
  have hγ := spectralGap_pos hw hn hc
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hfull : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      mixingTime (generator (interchangeRates n w)) ε ≤
        106580 * mixingTime (generator (independentWalksRates 1 w)) (ε / n) := by
    intro ε hε hε4
    have h := labelled_cost hT n w hn hw hc n (by omega) le_rfl ε hε hε4
    rw [mixingTime_exclusion_full w (by positivity), zero_add] at h
    rw [mixingTime_one_walker]
    exact h.trans (log_term_le hn hw hc (by omega) hε hε4)
  refine ⟨fun ε hε hε4 => ?_, fun ε hε hε1 => ?_⟩
  · have h1 := hfull ε hε hε4
    have hE := one_walker_versus_many n w hn hw hc n (by omega) ε hε hε4
    have hE' := one_walker_versus_many n w hn hw hc (n - 1) (by omega) ε hε hε4
    have h3 : mixingTime (generator (interchangeRates (n - 1) w)) ε ≤
        106682 * mixingTime (generator (independentWalksRates 1 w)) (ε / (n - 1 : ℕ)) := by
      have h := labelled_cost hT n w hn hw hc (n - 1) (by omega) (by omega) ε hε hε4
      rw [mixingTime_exclusion_vacancy (by omega) hw, mixingTime_one_walker] at h
      rw [mixingTime_one_walker]
      have hm : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
      set δ := ε / ((n - 1 : ℕ) : ℝ)
      have hδ : 0 < δ := by positivity
      have hδ4 : δ ≤ 1 / 4 := (div_le_self hε.le hm).trans hε4
      have ha : mixingTime (generator w) (ε / 2) ≤ mixingTime (generator w) (δ / 2) :=
        mixingTime_walk_antitone hw hc (by positivity)
          (div_le_div_of_nonneg_right (div_le_self hε.le hm) (by norm_num))
      have hb := mixingTime_walk_half_le hw hc hδ hδ4
      have hl := log_term_le hn hw hc (k := n - 1) (by omega) hε hε4
      have h0 : 0 ≤ mixingTime (generator w) δ := mixingTime_nonneg _ _
      linarith
    refine ⟨h1, ?_, h3, ?_⟩
    · have h0 : 0 ≤ mixingTime (generator (independentWalksRates n w)) ε := mixingTime_nonneg _ _
      linarith
    · have h0 : 0 ≤ mixingTime (generator (independentWalksRates (n - 1) w)) ε :=
        mixingTime_nonneg _ _
      linarith
  · have h0 : 0 ≤ mixingTime (generator (independentWalksRates 1 w)) (ε / n) :=
      mixingTime_nonneg _ _
    by_cases hε4 : ε ≤ 1 / 4
    · have := hfull ε hε hε4
      linarith
    push Not at hε4
    by_cases hn2 : n = 2
    · subst hn2
      rw [mixingTime_interchange_two w hw, mixingTime_one_walker, mixingTime_one_walker]
      rw [mixingTime_one_walker] at h0
      have := mixingTime_walk_antitone hw hc (δ := ε / ((2 : ℕ) : ℝ)) (δ' := ε) (by positivity)
        (div_le_self hε.le (by norm_num))
      linarith
    · have hn3 : 3 ≤ n := by omega
      have hex : ∃ t, 0 ≤ t ∧ worstCaseDistance (generator (interchangeRates n w)) t ≤ 1 / 4 := by
        have hlog : 0 ≤ Real.log (n / (1 / 4)) :=
          Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
        refine ⟨0 + 53290 / spectralGap w * Real.log (n / (1 / 4)), by positivity, ?_⟩
        exact worstCaseDistance_interchange_le_of_exclusion hT hn hw hc (k := n) (by omega)
          le_rfl (by norm_num) le_rfl le_rfl
          (by rw [worstCaseDistance_exclusion_full]; norm_num)
      have ha : mixingTime (generator (interchangeRates n w)) ε ≤
          mixingTime (generator (interchangeRates n w)) (1 / 4) :=
        mixingTime_le_mixingTime_of_le (fun _ _ hd => hd.trans hε4.le) hex
      have hb := hfull (1 / 4) (by norm_num) le_rfl
      have hc7 := mixingTime_walk_seven hn3 hw hc hε hε1
      rw [mixingTime_one_walker] at hb h0 ⊢
      rw [show (1 : ℝ) / 4 / n = 1 / (4 * n) by field_simp] at hb
      linarith

theorem labelled_versus_walks_of_exclusion_bound (hT : RandomTranspositionTraceBound) :
    (∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n → IsEdgeRates w → IsConnectedEdgeRates w →
      ∀ k : ℕ, 1 ≤ k → k < n → ∀ ε : ℝ, 0 < ε → ε < 1 →
        mixingTime (generator (exclusionRates k w)) ε ≤
          34 * mixingTime (generator (independentWalksRates 1 w)) (ε / (min k (n - k) : ℕ))) →
    ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n → IsEdgeRates w → IsConnectedEdgeRates w →
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
        mixingTime (generator (interchangeRates k w)) ε ≤
          106682 * mixingTime (generator (independentWalksRates 1 w)) (ε / k) ∧
        mixingTime (generator (interchangeRates k w)) ε ≤
          640092 * mixingTime (generator (independentWalksRates k w)) ε := by
  intro hZ n w hn hw hc k hk hkn ε hε hε4
  have hγ := spectralGap_pos hw hn hc
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 := labelled_cost hT n w hn hw hc k hk hkn ε hε hε4
  have hδ : 0 < ε / k := by positivity
  have hδ4 : ε / k ≤ 1 / 4 := (div_le_self hε.le hkR).trans hε4
  have ht0 : 0 ≤ mixingTime (generator w) (ε / k) := mixingTime_nonneg _ _
  have hEX : mixingTime (generator (exclusionRates k w)) (ε / 2) ≤
      102 * mixingTime (generator w) (ε / k) := by
    by_cases hkn' : k = n
    · subst hkn'
      rw [mixingTime_exclusion_full w (by positivity)]
      linarith
    · have hlt : k < n := lt_of_le_of_ne hkn hkn'
      have hz := hZ n w hn hw hc k hk hlt (ε / 2) (by positivity) (by linarith)
      rw [mixingTime_one_walker] at hz
      have hm1 : 1 ≤ min k (n - k) := le_min hk (by omega)
      have hmR : (1 : ℝ) ≤ ((min k (n - k) : ℕ) : ℝ) := by exact_mod_cast hm1
      have hmk : ((min k (n - k) : ℕ) : ℝ) ≤ k := by exact_mod_cast min_le_left k (n - k)
      have ha : mixingTime (generator w) (ε / 2 / ((min k (n - k) : ℕ) : ℝ)) ≤
          mixingTime (generator w) (ε / k / 2) := by
        refine mixingTime_walk_antitone hw hc (by positivity) ?_
        rw [div_div, div_div]
        exact div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
      have hb := mixingTime_walk_half_le hw hc hδ hδ4
      linarith
  have hl := log_term_le hn hw hc hk hε hε4
  have h1 : mixingTime (generator (interchangeRates k w)) ε ≤
      106682 * mixingTime (generator (independentWalksRates 1 w)) (ε / k) := by
    rw [mixingTime_one_walker]
    linarith
  refine ⟨h1, ?_⟩
  have hE := one_walker_versus_many n w hn hw hc k hk ε hε hε4
  have h0' : 0 ≤ mixingTime (generator (independentWalksRates k w)) ε := mixingTime_nonneg _ _
  linarith

theorem mixingTime_interchange_le_full (hT : RandomTranspositionTraceBound) {n : ℕ}
    {w : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n) (hw : IsEdgeRates w)
    (hc : IsConnectedEdgeRates w) {k : ℕ} (hkn : k ≤ n) {ε : ℝ} (hε : 0 < ε) :
    mixingTime (generator (interchangeRates k w)) ε ≤
      mixingTime (generator (interchangeRates n w)) ε := by
  have hγ := spectralGap_pos hw hn hc
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set δ := min ε (1 / 4)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hlog : 0 ≤ Real.log (n / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  refine mixingTime_le_mixingTime (isReversibleRates_interchangeRates hw.2.2) hε.le
    (fun t _ => worstCaseDistance_interchange_le hkn w t) ?_
  refine ⟨0 + 53290 / spectralGap w * Real.log (n / δ), by positivity, ?_⟩
  exact (worstCaseDistance_interchange_le_of_exclusion hT hn hw hc (k := n) (by omega) le_rfl
    hδ hδ4 le_rfl (by rw [worstCaseDistance_exclusion_full]; positivity)).trans (min_le_left _ _)

theorem labelled_versus_walks (hT : RandomTranspositionTraceBound) :
    ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n → IsEdgeRates w → IsConnectedEdgeRates w →
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
        (∀ k : ℕ, k ≤ n → mixingTime (generator (interchangeRates k w)) ε ≤
          106580 * mixingTime (generator (independentWalksRates 1 w)) (ε / n)) ∧
        mixingTime (generator (interchangeRates n w)) ε ≤
          639480 * mixingTime (generator (independentWalksRates n w)) ε ∧
        mixingTime (generator (interchangeRates (n - 1) w)) ε ≤
          106682 * mixingTime (generator (independentWalksRates 1 w)) (ε / (n - 1 : ℕ)) ∧
        mixingTime (generator (interchangeRates (n - 1) w)) ε ≤
          640092 * mixingTime (generator (independentWalksRates (n - 1) w)) ε) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℕ, k ≤ n →
        mixingTime (generator (interchangeRates k w)) ε ≤
          746060 * mixingTime (generator (independentWalksRates 1 w)) (ε / n) := by
  intro n w hn hw hc
  obtain ⟨h1, h2⟩ := full_label_versus_walks hT n w hn hw hc
  refine ⟨fun ε hε hε4 => ?_, fun ε hε hε1 k hkn =>
    (mixingTime_interchange_le_full hT hn hw hc hkn hε).trans (h2 ε hε hε1)⟩
  obtain ⟨a, b, c, d⟩ := h1 ε hε hε4
  exact ⟨fun k hkn => (mixingTime_interchange_le_full hT hn hw hc hkn hε).trans a, b, c, d⟩

end

end B0155
