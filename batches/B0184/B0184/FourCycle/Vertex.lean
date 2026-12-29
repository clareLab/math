module

public import B0184.Extraction.Zero
public import Mathlib.Topology.Order.Lattice

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

theorem small_of_zero_set {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f h : X → ℝ} (hf : Continuous f) (hh : Continuous h)
    (hz : ∀ x ∈ K, f x ≤ 0 → h x ≤ 0) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ x ∈ K, f x < ε → h x < η := by
  by_cases hE : (K ∩ {x | η ≤ h x}).Nonempty
  · have hc : IsCompact (K ∩ {x | η ≤ h x}) :=
      hK.inter_right (isClosed_le continuous_const hh)
    obtain ⟨x₀, hx₀, hmin⟩ := hc.exists_isMinOn hE hf.continuousOn
    have hη₀ : η ≤ h x₀ := hx₀.2
    have hpos : 0 < f x₀ := by
      by_contra hn
      linarith [hz x₀ hx₀.1 (not_lt.mp hn)]
    refine ⟨f x₀, hpos, fun x hx hfx => ?_⟩
    by_contra hn
    linarith [isMinOn_iff.mp hmin x ⟨hx, not_lt.mp hn⟩]
  · refine ⟨1, one_pos, fun x hx _ => ?_⟩
    by_contra hn
    exact hE ⟨x, hx, not_lt.mp hn⟩

variable {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B]

theorem M_law {ν : Ω → ℝ} (hν : IsLaw ν) (X : Ω → A) (Y : Ω → B) :
    M (law ν (fun i => (X i, Y i))) = mutualInfo ν X Y := by
  have hq := isLaw_law hν (fun i => (X i, Y i))
  unfold M mutualInfo
  rw [entropy_eq_of_law_eq hq.1 hν.1 Prod.fst X
      (fun x => (law_comp_fintype ν (fun i => (X i, Y i)) Prod.fst x).symm),
    entropy_eq_of_law_eq hq.1 hν.1 Prod.snd Y
      (fun y => (law_comp_fintype ν (fun i => (X i, Y i)) Prod.snd y).symm),
    entropy_eq_of_law_eq hq.1 hν.1 (fun z : A × B => (z.1, z.2)) (fun i => (X i, Y i))
      (fun w => congrFun (law_pair_self _) w)]

theorem sq_sum_abs {ι : Type} [Fintype ι] (a : ι → ℝ) : ∑ i, a i ^ 2 ≤ (∑ i, |a i|) ^ 2 := by
  rw [sq (∑ i, |a i|), sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => abs_nonneg (a j)) (mem_univ i))
    (abs_nonneg _)

theorem productDefect_le_M {Q : Table A B} (hQ : IsLaw Q) : productDefect Q ≤ 2 * M Q := by
  have hp := tv_le_product hQ
  have h := sq_sum_abs (fun z : A × B => Q z - law Q Prod.fst z.1 * law Q Prod.snd z.2)
  have ht : ∑ z : A × B, |Q z - law Q Prod.fst z.1 * law Q Prod.snd z.2| =
      2 * tv Q (prodWeight (law Q Prod.fst) (law Q Prod.snd)) := by
    unfold tv prodWeight
    ring
  unfold productDefect
  rw [ht] at h
  nlinarith

theorem productDefect_nonneg (Q : Table A B) : 0 ≤ productDefect Q :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_productDefect : Continuous (productDefect (A := A) (B := B)) := by
  unfold productDefect law prob
  fun_prop

def InVertex (z : A × B) : A ⊕ B → Prop
  | .inl x => z.1 = x
  | .inr y => z.2 = y

def outMass (Q : Table A B) (v : A ⊕ B) : ℝ := prob Q (fun z => ¬ InVertex z v)

theorem continuous_outMass (v : A ⊕ B) : Continuous (fun Q : Table A B => outMass Q v) := by
  unfold outMass prob
  fun_prop

theorem outMass_le_one {Q : Table A B} (hQ : IsLaw Q) (v : A ⊕ B) : outMass Q v ≤ 1 := by
  rw [← hQ.2]
  exact sum_le_univ_sum_of_nonneg hQ.1

theorem outMass_nonneg {Q : Table A B} (hQ : IsLaw Q) (v : A ⊕ B) : 0 ≤ outMass Q v :=
  sum_nonneg fun z _ => hQ.1 z

theorem prob_add_prob_not (Q : Table A B) (s : A × B → Prop) :
    prob Q s + prob Q (fun z => ¬ s z) = ∑ z, Q z := by
  unfold prob
  convert sum_filter_add_sum_filter_not univ s Q

def supportedLaws (P : Table A B) : Set (Table A B) :=
  {Q | IsLaw Q} ∩ {Q | ∀ z, P z = 0 → Q z = 0}

theorem isCompact_supportedLaws (P : Table A B) : IsCompact (supportedLaws P) := by
  have h : {Q : Table A B | ∀ z, P z = 0 → Q z = 0} = ⋂ z, ⋂ (_ : P z = 0), {Q | Q z = 0} := by
    ext Q
    simp
  unfold supportedLaws
  rw [h]
  exact (isCompact_laws (A × B)).inter_right (isClosed_iInter fun z =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply z) continuous_const)

theorem posterior_supported {P : Table A B} (r : Extension P) (F : r.Ω → ℕ) {i : r.Ω}
    (hi : 0 < r.μ i) : posterior r.μ (fun i => (r.X i, r.Y i)) F i ∈ supportedLaws P := by
  refine ⟨posterior_law r.isLaw _ F hi, fun z hz => ?_⟩
  by_contra hn
  have hpos := posterior_support r.isLaw _ F i z
    (lt_of_le_of_ne (law_nonneg (isLaw_given r.isLaw (law_pos r.isLaw.1 F hi)).1 _ _)
      (Ne.symm hn))
  rw [r.marginal, hz] at hpos
  exact lt_irrefl _ hpos

theorem average_productDefect {P : Table A B} (r : Extension P) (F : r.Ω → ℕ) :
    ∑ i, r.μ i * productDefect (posterior r.μ (fun i => (r.X i, r.Y i)) F i) ≤
      2 * condMutualInfo r.μ r.X r.Y F := by
  rw [← info_expected r.isLaw F r.X r.Y, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (r.isLaw.1 i).eq_or_lt with h | h
  · simp [← h]
  have hg := isLaw_given r.isLaw (law_pos r.isLaw.1 F h)
  have hd := productDefect_le_M (posterior_law r.isLaw (fun i => (r.X i, r.Y i)) F h)
  have he : M (posterior r.μ (fun i => (r.X i, r.Y i)) F i) =
      mutualInfo (given r.μ F (F i)) r.X r.Y := M_law hg r.X r.Y
  rw [he] at hd
  nlinarith

variable [Nonempty B]

def vertexError (Q : Table A B) : ℝ := univ.inf' univ_nonempty (outMass Q)

theorem continuous_vertexError : Continuous (vertexError (A := A) (B := B)) :=
  Continuous.finset_inf'_apply univ_nonempty fun v _ => continuous_outMass v

theorem vertexError_le (Q : Table A B) (v : A ⊕ B) : vertexError Q ≤ outMass Q v :=
  inf'_le _ (mem_univ v)

theorem exists_vertex (Q : Table A B) : ∃ v, vertexError Q = outMass Q v := by
  obtain ⟨v, -, hv⟩ := exists_mem_eq_inf' (univ_nonempty (α := A ⊕ B)) (outMass Q)
  exact ⟨v, hv⟩

omit [Fintype A] [Fintype B] [Nonempty B] in
theorem exists_other {ι : Type} [Fintype ι] {p : ι → ℝ} (hp : IsLaw p) (i : ι) (h : p i ≠ 1) :
    ∃ j, j ≠ i ∧ 0 < p j := by
  by_contra hn
  simp only [not_exists, not_and, not_lt] at hn
  have hs : ∑ j, p j = p i := sum_eq_single i (fun j _ hj => le_antisymm (hn j hj) (hp.1 j))
    (fun hi => absurd (mem_univ i) hi)
  exact h (hs.symm.trans hp.2)

theorem vertexError_nonpos {P Q : Table A B} (hP : ∀ z, 0 ≤ P z) (hQ : IsLaw Q)
    (hS : ∀ z, P z = 0 → Q z = 0) (hc : NoFourCycle P) (hd : productDefect Q ≤ 0) :
    vertexError Q ≤ 0 := by
  have hz := (sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg _)).mp
    (le_antisymm hd (productDefect_nonneg Q))
  have hprod : ∀ z : A × B, Q z = law Q Prod.fst z.1 * law Q Prod.snd z.2 := fun z =>
    sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (hz z (mem_univ z)))
  have hp := isLaw_law hQ Prod.fst
  have hq := isLaw_law hQ Prod.snd
  have hS' : ∀ z, 0 < Q z → 0 < P z := fun z hz' =>
    lt_of_le_of_ne (hP z) (fun h0 => by rw [hS z h0.symm] at hz'; exact lt_irrefl _ hz')
  by_cases hx : ∃ x, law Q Prod.fst x = 1
  · obtain ⟨x, hx⟩ := hx
    refine (vertexError_le Q (Sum.inl x)).trans (le_of_eq ?_)
    have h := prob_add_prob_not Q (fun z => InVertex z (Sum.inl x))
    rw [hQ.2] at h
    have e : prob Q (fun z => InVertex z (Sum.inl x)) = law Q Prod.fst x := by
      rw [law_def]
      unfold prob
      exact sum_congr (filter_congr fun z _ => Iff.rfl) fun _ _ => rfl
    unfold outMass
    linarith
  by_cases hy : ∃ y, law Q Prod.snd y = 1
  · obtain ⟨y, hy⟩ := hy
    refine (vertexError_le Q (Sum.inr y)).trans (le_of_eq ?_)
    have h := prob_add_prob_not Q (fun z => InVertex z (Sum.inr y))
    rw [hQ.2] at h
    have e : prob Q (fun z => InVertex z (Sum.inr y)) = law Q Prod.snd y := by
      rw [law_def]
      unfold prob
      exact sum_congr (filter_congr fun z _ => Iff.rfl) fun _ _ => rfl
    unfold outMass
    linarith
  exfalso
  simp only [not_exists] at hx hy
  obtain ⟨x, hx0⟩ := exists_pos_of_isLaw hp
  obtain ⟨x', hx', hx1⟩ := exists_other hp x (hx x)
  obtain ⟨y, hy0⟩ := exists_pos_of_isLaw hq
  obtain ⟨y', hy', hy1⟩ := exists_other hq y (hy y)
  refine hc x x' y y' (Ne.symm hx') (Ne.symm hy') ⟨?_, ?_, ?_, ?_⟩ <;>
    refine hS' _ ?_ <;> rw [hprod] <;> exact mul_pos (by assumption) (by assumption)

theorem vertexError_bound {P : Table A B} (hP : IsLaw P) (hc : NoFourCycle P) {η : ℝ}
    (hη : 0 < η) : ∃ ε > 0, ∀ Q ∈ supportedLaws P, vertexError Q ≤ η + productDefect Q / ε := by
  obtain ⟨ε, hε, h⟩ := small_of_zero_set (isCompact_supportedLaws P) continuous_productDefect
    continuous_vertexError (fun Q hQ hd => vertexError_nonpos hP.1 hQ.1 hQ.2 hc hd) hη
  refine ⟨ε, hε, fun Q hQ => ?_⟩
  by_cases hd : productDefect Q < ε
  · linarith [h Q hQ hd, div_nonneg (productDefect_nonneg Q) hε.le]
  · have h1 : 1 ≤ productDefect Q / ε := by rw [le_div_iff₀ hε]; linarith
    obtain ⟨v, hv⟩ := exists_vertex Q
    have := outMass_le_one hQ.1 v
    linarith

theorem average_vertexError {P : Table A B} (hP : IsLaw P) (hc : NoFourCycle P) {η : ℝ}
    (hη : 0 < η) : ∃ ε > 0, ∀ (r : Extension P) (F : r.Ω → ℕ),
      ∑ i, r.μ i * vertexError (posterior r.μ (fun i => (r.X i, r.Y i)) F i) ≤
        η + 2 * condMutualInfo r.μ r.X r.Y F / ε := by
  obtain ⟨ε, hε, h⟩ := vertexError_bound hP hc hη
  refine ⟨ε, hε, fun r F => ?_⟩
  have hs : ∀ i, r.μ i * vertexError (posterior r.μ (fun i => (r.X i, r.Y i)) F i) ≤
      r.μ i * η + r.μ i * productDefect (posterior r.μ (fun i => (r.X i, r.Y i)) F i) / ε := by
    intro i
    rcases (r.isLaw.1 i).eq_or_lt with hz | hz
    · simp [← hz]
    have := h _ (posterior_supported r F hz)
    rw [mul_div_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left this hz.le
  have hsum := sum_le_sum (s := univ) fun i _ => hs i
  rw [sum_add_distrib, ← sum_mul, r.isLaw.2, one_mul, ← sum_div] at hsum
  have ha := average_productDefect r F
  have hb : (∑ i, r.μ i * productDefect (posterior r.μ (fun i => (r.X i, r.Y i)) F i)) / ε ≤
      2 * condMutualInfo r.μ r.X r.Y F / ε := div_le_div_of_nonneg_right ha hε.le
  linarith

end B0184
