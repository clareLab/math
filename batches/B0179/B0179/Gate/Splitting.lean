module

public import B0179.Gate.Summand

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula

universe u

variable {U : Type u} [Ring U] {ν : Type} [Fintype ν] [DecidableEq ν]

namespace PPFormula

open B0177.PPFormula

def range (A : Matrix ν ν U) : PPFormula U ν := map A (top ν)

theorem mem_range_sol {M : Type*} [AddCommGroup M] [Module U M] (A : Matrix ν ν U)
    (x : ν → M) : x ∈ (range A).sol M ↔ ∃ z, smulVec A z = x := by
  rw [range, mem_map_sol]
  exact ⟨fun ⟨z, _, hz⟩ => ⟨z, hz⟩, fun ⟨z, hz⟩ => ⟨z, mem_top_sol z, hz⟩⟩

end PPFormula

theorem exists_factor {κ : Type} [Fintype κ] (A : Matrix ν κ U) (B : Matrix ν ν U)
    (h : ∀ x : ν → U, ∃ z : κ → U, smulVec A z = smulVec B x) : ∃ Z, A * Z = B := by
  choose z hz using fun j : ν => h (Pi.single j 1)
  refine ⟨Matrix.of fun l j => z j l, ?_⟩
  ext k j
  have := congrFun (hz j) k
  rw [smulVec_single_one, smulVec_apply] at this
  simpa [Matrix.mul_apply] using this

theorem exists_idempotent_formula (h : IsVonNeumannRegular U) (φ : PPFormula U ν) :
    ∃ f : Matrix ν ν U, f * f = f ∧ ∀ (M : Type*) [AddCommGroup M] [Module U M] (x : ν → M),
      x ∈ φ.sol M ↔ ∃ z, smulVec f z = x := by
  obtain ⟨f, hf, hφ⟩ := PPFormula.exists_idempotent h φ
  exact ⟨f, hf, fun M _ _ x => by rw [hφ M]; rfl⟩

theorem mul_eq_of_formula {e f : Matrix ν ν U} (he : e * e = e) (φ : PPFormula U ν)
    (hf : ∀ x : ν → U, x ∈ φ.sol U ↔ ∃ z, smulVec f z = x)
    (hφ : ∀ x : ν → U, x ∈ φ.sol U → ∃ z, smulVec e z = x) : e * f = f :=
  mul_eq_of_range_subset he fun x => hφ _ ((hf _).2 ⟨x, rfl⟩)

end B0179

namespace B0179

open B0177

open Matrix PPFormula

universe u

variable {U : Type u} [Ring U] {ν : Type} [Fintype ν] [DecidableEq ν]

theorem direct_sum_unique {d₁ q₂ q₃ s i j : Matrix ν ν U} (hs : s * s = s)
    (hq₂ : q₂ * q₂ = q₂) (hq₃ : q₃ * q₃ = q₃) (hq₂i : q₂ * i = 0) (hq₃j : q₃ * j = 0)
    (hS : ∀ a b c : ν → U, ∃ z, smulVec s z = smulVec d₁ a + smulVec q₂ b + smulVec q₃ c)
    (hI : ∀ a b : ν → U, smulVec d₁ a + smulVec q₂ b = 0 → ∃ z, smulVec i z = smulVec q₂ b)
    (hJ : ∀ a b c : ν → U, smulVec d₁ a + smulVec q₂ b + smulVec q₃ c = 0 →
      ∃ z, smulVec j z = smulVec q₃ c)
    (a b c w : ν → U)
    (h : smulVec d₁ a + smulVec q₂ b + smulVec q₃ c + smulVec (1 - s) w = 0) :
    smulVec d₁ a = 0 ∧ smulVec q₂ b = 0 ∧ smulVec q₃ c = 0 ∧ smulVec (1 - s) w = 0 := by
  have hsw : smulVec s (smulVec (1 - s) w) = 0 := by
    rw [← mul_smulVec, Matrix.mul_sub, Matrix.mul_one, hs, sub_self, zero_smulVec]
  obtain ⟨z, hz⟩ := hS a b c
  have habc : smulVec d₁ a + smulVec q₂ b + smulVec q₃ c = 0 := by
    have := congrArg (smulVec s) h
    rw [smulVec_add, hsw, add_zero, smulVec_zero, ← hz, smulVec_idempotent hs] at this
    rw [← hz, this]
  have hw : smulVec (1 - s) w = 0 := by rw [habc, zero_add] at h; exact h
  have hc : smulVec q₃ c = 0 := by
    obtain ⟨y, hy⟩ := hJ a b c habc
    rw [← smulVec_idempotent hq₃ c, ← hy, ← mul_smulVec, hq₃j, zero_smulVec]
  rw [hc, add_zero] at habc
  have hb : smulVec q₂ b = 0 := by
    obtain ⟨y, hy⟩ := hI a b habc
    rw [← smulVec_idempotent hq₂ b, ← hy, ← mul_smulVec, hq₂i, zero_smulVec]
  rw [hb, add_zero] at habc
  exact ⟨habc, hb, hc, hw⟩

omit [DecidableEq ν] in
theorem smulVec_sub' (A : Matrix ν ν U) (x y : ν → U) :
    smulVec A (x - y) = smulVec A x - smulVec A y := by
  rw [sub_eq_add_neg, smulVec_add, smulVec_neg, ← sub_eq_add_neg]

theorem exists_splitting (hU : IsVonNeumannRegular U) (r : SylvesterRank U)
    {d₁ d₂ d₃ : Matrix ν ν U} (h₁ : d₁ * d₁ = d₁) (h₂ : d₂ * d₂ = d₂) (h₃ : d₃ * d₃ = d₃) :
    ∃ p : Fin 4 → Matrix ν ν U, ∑ k, p k = 1 ∧
      (∀ k l, p k * p l = if k = l then p k else 0) ∧
      d₁ * p 0 = p 0 ∧ p 0 * d₁ = d₁ ∧ d₂ * p 1 = p 1 ∧ d₃ * p 2 = p 2 ∧
      r.rankOn (p 1) = r.rankOn d₂ - ((range d₁).inf (range d₂)).dim r ∧
      r.rankOn (p 2) = r.rankOn d₃ - (((range d₁).sup (range d₂)).inf (range d₃)).dim r ∧
      r.rankOn (p 3) = Fintype.card ν - (((range d₁).sup (range d₂)).sup (range d₃)).dim r := by
  obtain ⟨i, hi, hiφ⟩ := exists_idempotent_formula hU ((range d₁).inf (range d₂))
  obtain ⟨j, hj, hjφ⟩ :=
    exists_idempotent_formula hU (((range d₁).sup (range d₂)).inf (range d₃))
  obtain ⟨s, hs, hsφ⟩ :=
    exists_idempotent_formula hU (((range d₁).sup (range d₂)).sup (range d₃))
  have hd₁i : d₁ * i = i := mul_eq_of_formula h₁ _ (hiφ U) fun x hx =>
    (mem_range_sol d₁ x).1 ((mem_inf_sol _ _ x).1 hx).1
  have hd₂i : d₂ * i = i := mul_eq_of_formula h₂ _ (hiφ U) fun x hx =>
    (mem_range_sol d₂ x).1 ((mem_inf_sol _ _ x).1 hx).2
  have hd₃j : d₃ * j = j := mul_eq_of_formula h₃ _ (hjφ U) fun x hx =>
    (mem_range_sol d₃ x).1 ((mem_inf_sol _ _ x).1 hx).2
  obtain ⟨q₂, hq₂def⟩ : ∃ q, q = d₂ - i * d₂ := ⟨_, rfl⟩
  obtain ⟨q₃, hq₃def⟩ : ∃ q, q = d₃ - j * d₃ := ⟨_, rfl⟩
  have hq₂ : q₂ * q₂ = q₂ := hq₂def ▸ complement_idempotent h₂ hi hd₂i
  have hq₃ : q₃ * q₃ = q₃ := hq₃def ▸ complement_idempotent h₃ hj hd₃j
  have hq₂i : q₂ * i = 0 := hq₂def ▸ complement_mul_left hi hd₂i
  have hq₃j : q₃ * j = 0 := hq₃def ▸ complement_mul_left hj hd₃j
  have hd₂q₂ : d₂ * q₂ = q₂ := by rw [hq₂def, Matrix.mul_sub, h₂, ← Matrix.mul_assoc, hd₂i]
  have hd₃q₃ : d₃ * q₃ = q₃ := by rw [hq₃def, Matrix.mul_sub, h₃, ← Matrix.mul_assoc, hd₃j]
  have he₂ (b : ν → U) : smulVec d₂ (smulVec q₂ b) = smulVec q₂ b := by
    rw [← mul_smulVec, hd₂q₂]
  have he₃ (c : ν → U) : smulVec d₃ (smulVec q₃ c) = smulVec q₃ c := by
    rw [← mul_smulVec, hd₃q₃]
  have hq₂v (b : ν → U) : smulVec q₂ b = smulVec d₂ b - smulVec i (smulVec d₂ b) := by
    rw [hq₂def, sub_matrix_smulVec, mul_smulVec]
  have hq₃v (c : ν → U) : smulVec q₃ c = smulVec d₃ c - smulVec j (smulVec d₃ c) := by
    rw [hq₃def, sub_matrix_smulVec, mul_smulVec]
  have hsum₁₂ (a b : ν → U) :
      smulVec d₁ a + smulVec d₂ b ∈ ((range d₁).sup (range d₂)).sol U :=
    (mem_sup_sol _ _ _).2
      ⟨_, (mem_range_sol _ _).2 ⟨a, rfl⟩, _, (mem_range_sol _ _).2 ⟨b, rfl⟩, rfl⟩
  have hS : ∀ a b c : ν → U, ∃ z,
      smulVec s z = smulVec d₁ a + smulVec q₂ b + smulVec q₃ c := by
    intro a b c
    refine (hsφ U _).1 ((mem_sup_sol _ _ _).2 ⟨smulVec d₁ a + smulVec q₂ b, ?_, smulVec q₃ c,
      (mem_range_sol _ _).2 ⟨_, he₃ c⟩, rfl⟩)
    rw [← he₂ b]
    exact hsum₁₂ a _
  have hI : ∀ a b : ν → U, smulVec d₁ a + smulVec q₂ b = 0 →
      ∃ z, smulVec i z = smulVec q₂ b := by
    intro a b hab
    refine (hiφ U _).1 ((mem_inf_sol _ _ _).2
      ⟨(mem_range_sol _ _).2 ⟨-a, ?_⟩, (mem_range_sol _ _).2 ⟨_, he₂ b⟩⟩)
    rw [smulVec_neg]
    exact (eq_neg_of_add_eq_zero_right hab).symm
  have hJ : ∀ a b c : ν → U, smulVec d₁ a + smulVec q₂ b + smulVec q₃ c = 0 →
      ∃ z, smulVec j z = smulVec q₃ c := by
    intro a b c habc
    refine (hjφ U _).1 ((mem_inf_sol _ _ _).2 ⟨?_, (mem_range_sol _ _).2 ⟨_, he₃ c⟩⟩)
    have e : smulVec q₃ c = smulVec d₁ (-a) + smulVec d₂ (-smulVec q₂ b) := by
      rw [smulVec_neg, smulVec_neg, he₂, eq_neg_of_add_eq_zero_right habc, neg_add]
    rw [e]
    exact hsum₁₂ _ _
  have hdec : ∀ x : ν → U, ∃ a b c,
      smulVec s x = smulVec d₁ a + smulVec q₂ b + smulVec q₃ c := by
    intro x
    obtain ⟨u, hu, v, hv, huv⟩ := (mem_sup_sol _ _ _).1 ((hsφ U _).2 ⟨x, rfl⟩)
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := (mem_sup_sol _ _ _).1 hu
    obtain ⟨a₀, rfl⟩ := (mem_range_sol _ _).1 hu₁
    obtain ⟨b₀, rfl⟩ := (mem_range_sol _ _).1 hu₂
    obtain ⟨c₀, rfl⟩ := (mem_range_sol _ _).1 hv
    obtain ⟨u', hu', v', hv', huv'⟩ := (mem_sup_sol _ _ _).1
      ((mem_inf_sol _ _ _).1 ((hjφ U _).2 ⟨smulVec d₃ c₀, rfl⟩)).1
    obtain ⟨a₁, rfl⟩ := (mem_range_sol _ _).1 hu'
    obtain ⟨b₁, rfl⟩ := (mem_range_sol _ _).1 hv'
    refine ⟨a₀ + a₁ + smulVec i (smulVec d₂ (b₀ + b₁)), b₀ + b₁, c₀, ?_⟩
    have e₁ : smulVec d₁ (smulVec i (smulVec d₂ (b₀ + b₁))) =
        smulVec i (smulVec d₂ (b₀ + b₁)) := by rw [← mul_smulVec, hd₁i]
    rw [← huv, smulVec_add d₁ (a₀ + a₁), smulVec_add d₁ a₀ a₁, e₁, hq₂v, hq₃v, ← huv',
      smulVec_add d₂ b₀ b₁]
    abel
  obtain ⟨Z, hZ⟩ := exists_factor (fromCols (fromCols d₁ q₂) q₃) s fun x => by
    obtain ⟨a, b, c, h⟩ := hdec x
    exact ⟨Sum.elim (Sum.elim a b) c, by rw [fromCols_smulVec, fromCols_smulVec, h]⟩
  rw [← Matrix.fromRows_toRows Z, ← Matrix.fromRows_toRows Z.toRows₁,
    Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows] at hZ
  obtain ⟨A, B, C, hZ⟩ : ∃ A B C, d₁ * A + q₂ * B + q₃ * C = s := ⟨_, _, _, hZ⟩
  have hone : d₁ * A + q₂ * B + q₃ * C + (1 - s) = 1 := by rw [hZ, add_sub_cancel]
  have hcoord (a b c w : ν → U) :
      smulVec (d₁ * A) (smulVec d₁ a + smulVec q₂ b + smulVec q₃ c + smulVec (1 - s) w) =
          smulVec d₁ a ∧
        smulVec (q₂ * B) (smulVec d₁ a + smulVec q₂ b + smulVec q₃ c + smulVec (1 - s) w) =
          smulVec q₂ b ∧
        smulVec (q₃ * C) (smulVec d₁ a + smulVec q₂ b + smulVec q₃ c + smulVec (1 - s) w) =
          smulVec q₃ c ∧
        smulVec (1 - s) (smulVec d₁ a + smulVec q₂ b + smulVec q₃ c + smulVec (1 - s) w) =
          smulVec (1 - s) w := by
    set y := smulVec d₁ a + smulVec q₂ b + smulVec q₃ c + smulVec (1 - s) w with hy
    have hy' : smulVec d₁ (smulVec A y) + smulVec q₂ (smulVec B y) +
        smulVec q₃ (smulVec C y) + smulVec (1 - s) y = y := by
      rw [← mul_smulVec, ← mul_smulVec, ← mul_smulVec, ← add_smulVec, ← add_smulVec,
        ← add_smulVec, hone, one_smulVec]
    obtain ⟨e₀, e₁, e₂, e₃⟩ := direct_sum_unique hs hq₂ hq₃ hq₂i hq₃j hS hI hJ
      (a - smulVec A y) (b - smulVec B y) (c - smulVec C y) (w - y) (by
        rw [smulVec_sub', smulVec_sub', smulVec_sub', smulVec_sub']
        have : smulVec d₁ a - smulVec d₁ (smulVec A y) + (smulVec q₂ b - smulVec q₂ (smulVec B y))
            + (smulVec q₃ c - smulVec q₃ (smulVec C y)) + (smulVec (1 - s) w - smulVec (1 - s) y)
            = y - (smulVec d₁ (smulVec A y) + smulVec q₂ (smulVec B y) +
              smulVec q₃ (smulVec C y) + smulVec (1 - s) y) := by rw [hy]; abel
        rw [this, hy', sub_self])
    rw [smulVec_sub', sub_eq_zero] at e₀ e₁ e₂ e₃
    rw [mul_smulVec, mul_smulVec, mul_smulVec]
    exact ⟨e₀.symm, e₁.symm, e₂.symm, e₃.symm⟩
  have z₀ (x : ν → U) : smulVec d₁ (smulVec A (smulVec d₁ x)) = smulVec d₁ x ∧
      smulVec q₂ (smulVec B (smulVec d₁ x)) = 0 ∧ smulVec q₃ (smulVec C (smulVec d₁ x)) = 0 ∧
      smulVec (1 - s) (smulVec d₁ x) = 0 := by
    have := hcoord x 0 0 0
    simp only [smulVec_zero, add_zero, mul_smulVec] at this
    exact this
  have z₁ (x : ν → U) : smulVec d₁ (smulVec A (smulVec q₂ x)) = 0 ∧
      smulVec q₂ (smulVec B (smulVec q₂ x)) = smulVec q₂ x ∧
      smulVec q₃ (smulVec C (smulVec q₂ x)) = 0 ∧ smulVec (1 - s) (smulVec q₂ x) = 0 := by
    have := hcoord 0 x 0 0
    simp only [smulVec_zero, add_zero, zero_add, mul_smulVec] at this
    exact this
  have z₂ (x : ν → U) : smulVec d₁ (smulVec A (smulVec q₃ x)) = 0 ∧
      smulVec q₂ (smulVec B (smulVec q₃ x)) = 0 ∧
      smulVec q₃ (smulVec C (smulVec q₃ x)) = smulVec q₃ x ∧
      smulVec (1 - s) (smulVec q₃ x) = 0 := by
    have := hcoord 0 0 x 0
    simp only [smulVec_zero, add_zero, zero_add, mul_smulVec] at this
    exact this
  have z₃ (x : ν → U) : smulVec d₁ (smulVec A (smulVec (1 - s) x)) = 0 ∧
      smulVec q₂ (smulVec B (smulVec (1 - s) x)) = 0 ∧
      smulVec q₃ (smulVec C (smulVec (1 - s) x)) = 0 ∧
      smulVec (1 - s) (smulVec (1 - s) x) = smulVec (1 - s) x := by
    have := hcoord 0 0 0 x
    simp only [smulVec_zero, zero_add, mul_smulVec] at this
    exact this
  have hq₂B : q₂ = q₂ * B * q₂ :=
    matrix_eq_of_smulVec _ _ fun x => by rw [mul_smulVec, mul_smulVec, (z₁ x).2.1]
  have hq₃C : q₃ = q₃ * C * q₃ :=
    matrix_eq_of_smulVec _ _ fun x => by rw [mul_smulVec, mul_smulVec, (z₂ x).2.2.1]
  have hi' := dim_eq_rankOn_idempotent r _ i fun M _ _ => Set.ext (hiφ M)
  have hj' := dim_eq_rankOn_idempotent r _ j fun M _ _ => Set.ext (hjφ M)
  have hs' := dim_eq_rankOn_idempotent r _ s fun M _ _ => Set.ext (hsφ M)
  have hc₂ := rankOn_complement r h₂ hi hd₂i
  have hc₃ := rankOn_complement r h₃ hj hd₃j
  rw [← hq₂def] at hc₂
  rw [← hq₃def] at hc₃
  let p : Fin 4 → Matrix ν ν U := ![d₁ * A, q₂ * B, q₃ * C, 1 - s]
  refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_four]
    exact hone
  · intro k l
    refine matrix_eq_of_smulVec _ _ fun x => ?_
    fin_cases k <;> fin_cases l <;> simp [p, mul_smulVec, zero_smulVec, z₀, z₁, z₂, z₃]
  · change d₁ * (d₁ * A) = d₁ * A
    rw [← Matrix.mul_assoc, h₁]
  · change d₁ * A * d₁ = d₁
    exact matrix_eq_of_smulVec _ _ fun x => by rw [mul_smulVec, mul_smulVec, (z₀ x).1]
  · change d₂ * (q₂ * B) = q₂ * B
    rw [← Matrix.mul_assoc, hd₂q₂]
  · change d₃ * (q₃ * C) = q₃ * C
    rw [← Matrix.mul_assoc, hd₃q₃]
  · change r.rankOn (q₂ * B) = _
    have hge : r.rankOn q₂ ≤ r.rankOn (q₂ * B) := by
      calc r.rankOn q₂ = r.rankOn (q₂ * B * q₂) := by rw [← hq₂B]
        _ ≤ r.rankOn (q₂ * B) := r.rankOn_mul_le_left _ _
    linarith [r.rankOn_mul_le_left q₂ B]
  · change r.rankOn (q₃ * C) = _
    have hge : r.rankOn q₃ ≤ r.rankOn (q₃ * C) := by
      calc r.rankOn q₃ = r.rankOn (q₃ * C * q₃) := by rw [← hq₃C]
        _ ≤ r.rankOn (q₃ * C) := r.rankOn_mul_le_left _ _
    linarith [r.rankOn_mul_le_left q₃ C]
  · change r.rankOn (1 - s) = _
    have h1s : (1 - s) * (1 - s) = 1 - s := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hs, sub_self, sub_zero]
    have hs1 : s * (1 - s) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hs, sub_self]
    have h1s' : (1 - s) * s = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hs, sub_self]
    have ha := rankOn_add_of_orthogonal r hs h1s hs1 h1s'
    rw [add_sub_cancel, r.rankOn_one] at ha
    linarith

end B0179
