module

public import B0201.Meeting
public import B0184.Cost.Component

@[expose] public section

noncomputable section

namespace B0201

open B0184 Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

def copyIndex (P : Table A B) (z : A × A × B) : Finset (A × B) := component P (z.1, z.2.2)

theorem copyIndex_eq_second {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) {z : A × A × B}
    (hz : 0 < Q z) : copyIndex P z = component P (z.2.1, z.2.2) :=
  component_eq (.single ⟨hz.trans_le (le_first hQ z), hz.trans_le (le_second hQ z), Or.inr rfl⟩)

theorem copyIndex_isFnOf_first {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) :
    IsFnOf Q (copyIndex P) (fun z => z.1) := fun i k hi hk e =>
  component_eq (.single ⟨hi.trans_le (le_first hQ i), hk.trans_le (le_first hQ k), Or.inl e⟩)

theorem copyIndex_isFnOf_second {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) :
    IsFnOf Q (copyIndex P) (fun z => z.2.1) := fun i k hi hk e => by
  rw [copyIndex_eq_second hQ hi, copyIndex_eq_second hQ hk]
  exact component_eq (.single ⟨hi.trans_le (le_second hQ i), hk.trans_le (le_second hQ k),
    Or.inl e⟩)

theorem law_given_component (hP : IsLaw P) (r : Extension P) {j : Finset (A × B)}
    (hj : j ∈ components P) :
    law (given r.μ (fun i => component P (r.X i, r.Y i)) j) (fun i => (r.X i, r.Y i)) =
      componentLaw P j := by
  funext x
  rw [law_given, r.law_source (fun w => (component P w, w)) (j, x),
    r.law_source (component P) j, component_given hP hj, ← law_id (given P (component P) j) x,
    law_given]
  rfl

theorem law_copyIndex {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) (j : Finset (A × B)) :
    law Q (copyIndex P) j = law P (component P) j :=
  hQ.firstExtension.law_source (component P) j

theorem supportImage_copyIndex {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) (hP : IsLaw P) :
    supportImage Q (copyIndex P) = components P := by
  ext j
  rw [mem_supportImage_iff hQ.1.1, law_copyIndex hQ, components_eq,
    mem_supportImage_iff hP.1]

theorem given_copyIndex_eq {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) (j : Finset (A × B)) :
    given Q (copyIndex P) j = given Q (fun z => component P (z.2.1, z.2.2)) j := by
  funext z
  rw [given_eq, given_eq, law_congr_support hQ.1.1 (G := fun z => component P (z.2.1, z.2.2))
    (fun w hw => copyIndex_eq_second hQ hw) j]
  rcases (hQ.1.1 z).eq_or_lt with h | h
  · simp [← h]
  · rw [copyIndex_eq_second hQ h]

theorem isCopyCoupling_given (hP : IsLaw P) {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q)
    {j : Finset (A × B)} (hj : j ∈ components P) :
    IsCopyCoupling (componentLaw P j) (given Q (copyIndex P) j) := by
  have hpos : 0 < law Q (copyIndex P) j := by
    rw [law_copyIndex hQ]
    exact law_pos_of_mem hP.1 (components_eq P ▸ hj)
  refine ⟨isLaw_given hQ.1 hpos, law_given_component hP hQ.firstExtension hj, ?_⟩
  rw [given_copyIndex_eq hQ]
  exact law_given_component hP hQ.secondExtension hj

theorem copyInfo_eq_components (hP : IsLaw P) {Q : A × A × B → ℝ} (hQ : IsCopyCoupling P Q) :
    copyInfo Q = componentEntropy P +
      ∑ j ∈ components P, componentWeight P j * copyInfo (given Q (copyIndex P) j) := by
  unfold copyInfo
  rw [(copyIndex_isFnOf_first hQ).mutualInfo_eq hQ.1 (copyIndex_isFnOf_second hQ),
    supportImage_copyIndex hQ hP]
  have he : entropy Q (copyIndex P) = componentEntropy P :=
    hQ.firstExtension.entropy_source hP (component P)
  rw [he]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [law_copyIndex hQ, ← component_weight hP hj]

theorem rowCopyBound_components_ge (hP : IsLaw P) :
    componentEntropy P + ∑ j ∈ components P, componentWeight P j *
      rowCopyBound (componentLaw P j) ≤ rowCopyBound P := by
  refine le_rowCopyBound hP fun Q hQ => ?_
  rw [copyInfo_eq_components hP hQ]
  have hs : ∑ j ∈ components P, componentWeight P j * rowCopyBound (componentLaw P j) ≤
      ∑ j ∈ components P, componentWeight P j * copyInfo (given Q (copyIndex P) j) :=
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (rowCopyBound_le (isCopyCoupling_given hP hQ hj)) (component_pos hP hj).le
  linarith

theorem law_sum_mul {Ω S ι : Type} [Fintype Ω] (s : Finset ι) (c : ι → ℝ) (R : ι → Ω → ℝ)
    (f : Ω → S) (x : S) :
    law (fun ω => ∑ j ∈ s, c j * R j ω) f x = ∑ j ∈ s, c j * law (R j) f x := by
  simp only [law_def]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm

theorem sum_componentWeight_mul (hP : IsLaw P) (x : A × B) :
    ∑ j ∈ components P, componentWeight P j * componentLaw P j x = P x := by
  have e : ∀ j ∈ components P, componentWeight P j * componentLaw P j x =
      if component P x = j then P x else 0 := by
    intro j hj
    have hw := component_pos hP hj
    rcases (hP.1 x).eq_or_lt with h | h
    · simp [componentLaw, condLaw, ← h]
    · rw [componentLaw, condLaw]
      by_cases hx : component P x = j
      · rw [ite_eq_left ((component_mem hj h).2 hx), ite_eq_left hx]
        have hw' : prob P (· ∈ j) ≠ 0 := hw.ne'
        unfold componentWeight
        field_simp
      · rw [ite_eq_right (fun h' => hx ((component_mem hj h).1 h')), ite_eq_right hx, mul_zero]
  rw [sum_congr rfl e, sum_ite_eq]
  split_ifs with hx
  · rfl
  · rcases (hP.1 x).eq_or_lt with h | h
    · exact h
    · exact absurd (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ x, h⟩)) hx

theorem rowCopyBound_components_le (hP : IsLaw P) :
    rowCopyBound P ≤ componentEntropy P + ∑ j ∈ components P, componentWeight P j *
      rowCopyBound (componentLaw P j) := by
  have hex : ∀ j : Finset (A × B), ∃ R : A × A × B → ℝ, j ∈ components P →
      IsCopyCoupling (componentLaw P j) R ∧ copyInfo R = rowCopyBound (componentLaw P j) := by
    intro j
    by_cases hj : j ∈ components P
    · obtain ⟨R, hR, eR⟩ := exists_copyCoupling_eq (component_isLaw hP hj)
      exact ⟨R, fun _ => ⟨hR, eR⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose R hR using hex
  set Q : A × A × B → ℝ := fun z => ∑ j ∈ components P, componentWeight P j * R j z with hQdef
  have hRn : ∀ j ∈ components P, ∀ z, 0 ≤ R j z := fun j hj z => (hR j hj).1.1.1 z
  have hsupp : ∀ j ∈ components P, ∀ z, 0 < R j z → copyIndex P z = j := by
    intro j hj z hz
    have h1 : 0 < componentLaw P j (z.1, z.2.2) := hz.trans_le (le_first (hR j hj).1 z)
    rw [componentLaw, condLaw] at h1
    by_cases hm : (z.1, z.2.2) ∈ j
    · rw [ite_eq_left hm] at h1
      have hp : 0 < P (z.1, z.2.2) := (div_pos_iff_of_pos_right (component_pos hP hj)).1 h1
      exact (component_mem hj hp).1 hm
    · rw [ite_eq_right hm] at h1
      exact absurd h1 (lt_irrefl 0)
  have hQn : ∀ z, 0 ≤ Q z := fun z =>
    sum_nonneg fun j hj => mul_nonneg (component_pos hP hj).le (hRn j hj z)
  have m₁ : law Q (fun z => (z.1, z.2.2)) = P := by
    funext x
    rw [hQdef, law_sum_mul, ← sum_componentWeight_mul hP x]
    exact sum_congr rfl fun j hj => by rw [(hR j hj).1.2.1]
  have m₂ : law Q (fun z => (z.2.1, z.2.2)) = P := by
    funext x
    rw [hQdef, law_sum_mul, ← sum_componentWeight_mul hP x]
    exact sum_congr rfl fun j hj => by rw [(hR j hj).1.2.2]
  have hQ : IsCopyCoupling P Q := by
    refine ⟨⟨hQn, ?_⟩, m₁, m₂⟩
    have h := law_sum Q (fun z => (z.1, z.2.2))
    rw [m₁, hP.2] at h
    exact h.symm
  have hgiven : ∀ j ∈ components P, given Q (copyIndex P) j = R j := by
    intro j hj
    have hw := component_pos hP hj
    funext z
    rw [given_eq, law_copyIndex hQ, ← component_weight hP hj]
    by_cases hz : copyIndex P z = j
    · rw [ite_eq_left hz]
      have : Q z = componentWeight P j * R j z := by
        refine sum_eq_single_of_mem j hj fun k hk hkj => ?_
        rcases (hRn k hk z).eq_or_lt with h | h
        · rw [← h, mul_zero]
        · exact absurd (hz.symm.trans (hsupp k hk z h)) (Ne.symm hkj)
      rw [this, mul_div_cancel_left₀ _ hw.ne']
    · rw [ite_eq_right hz]
      rcases (hRn j hj z).eq_or_lt with h | h
      · exact h
      · exact absurd (hsupp j hj z h) hz
  refine (rowCopyBound_le hQ).trans (le_of_eq ?_)
  rw [copyInfo_eq_components hP hQ]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [hgiven j hj, (hR j hj).2]

theorem rowCopyBound_components (hP : IsLaw P) :
    rowCopyBound P = componentEntropy P + ∑ j ∈ components P, componentWeight P j *
      rowCopyBound (componentLaw P j) :=
  le_antisymm (rowCopyBound_components_le hP) (rowCopyBound_components_ge hP)

theorem componentEntropy_le_rowCopyBound (hP : IsLaw P) :
    componentEntropy P ≤ rowCopyBound P := by
  rw [rowCopyBound_components hP]
  refine le_add_of_nonneg_right (sum_nonneg fun j hj => ?_)
  exact mul_nonneg (component_pos hP hj).le (rowCopyBound_nonneg (component_isLaw hP hj))

theorem explicit_copy_bounds :
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    0 ≤ missProb P ∧ missProb P < 1 ∧
    -log (1 - missProb P) ≤ meetBound P ∧ meetBound P ≤ rowCopyBound P ∧
    2 * M P - hY P ≤ rowCopyBound P ∧ 2 * M P - hX P ≤ colCopyBound P ∧
    rowCopyBound P = componentEntropy P +
      ∑ j ∈ components P, componentWeight P j * rowCopyBound (componentLaw P j) ∧
    componentEntropy P ≤ rowCopyBound P := fun _ hP =>
  ⟨missProb_nonneg hP, missProb_lt_one hP, neg_log_le_meetBound hP, meetBound_le_rowCopyBound hP,
    entropy_bound_le_rowCopyBound hP, entropy_bound_le_colCopyBound hP,
    rowCopyBound_components hP, componentEntropy_le_rowCopyBound hP⟩

end B0201
