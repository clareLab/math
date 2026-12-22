module

public import B0016.Channel
public import B0016.Variance
public import B0016.QueryFormula.Lift
public import B0016.Field.Bin
public import B0016.Main.Params

@[expose] public section

namespace B0016

open B0016.Statements

theorem fracOf_congr {α : Type} [Fintype α] {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ a, p a ↔ q a) : fracOf p = fracOf q := by
  unfold fracOf
  rw [Finset.filter_congr fun a _ => h a]

theorem le_avgOf {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (m : ℝ)
    (h : ∀ a, m ≤ f a) : m ≤ avgOf f := by
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  unfold avgOf
  rw [le_div_iff₀ hα]
  calc m * Fintype.card α = ∑ _a : α, m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ a, f a := Finset.sum_le_sum fun a _ => h a

noncomputable def infoK (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (π : ℕ → Bool) : (Fin n → GF (deg s)) → GF (deg s) → ℝ :=
  fun z j => info A s n G pins z π j

theorem tagK_eq {d n : ℕ} [Fact (1 ≤ d)] (z : Fin n → GF d) (x : Fin n → Bool) :
    tagK z x = tag z x := by
  rw [tag_eq]
  unfold tagK
  refine Finset.sum_congr rfl fun l _ => ?_
  cases x l <;> simp [bitK]

theorem score_eq_scoreK (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    [Fact (1 ≤ deg s)] (A₀ A₁ : Fin n → GF (deg s)) (π : ℕ → Bool) (i : Fin n)
    (u v : GF (deg s)) (b : Bool) :
    score A s n G pins A₀ A₁ π i u v b = scoreK (infoK A s n G pins π) A₀ A₁ i u v b := by
  unfold score scoreK
  rfl

theorem gapK_infoK (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    [Fact (1 ≤ deg s)] (π : ℕ → Bool) (x : Fin n → Bool) (i : Fin n)
    (w : (Fin n → GF (deg s)) × (Fin n → GF (deg s))) :
    gapK (infoK A s n G pins π) x i w =
      score A s n G pins w.1 w.2 π i (tag w.1 x) (tag w.2 x) (x i) -
        score A s n G pins w.1 w.2 π i (tag w.1 x) (tag w.2 x) (!x i) := by
  have h : ∀ b, scoreK (infoK A s n G pins π) w.1 w.2 i (tagK w.1 x) (tagK w.2 x) b =
      score A s n G pins w.1 w.2 π i (tag w.1 x) (tag w.2 x) b := by
    intro b
    refine (score_eq_scoreK A s n G pins w.1 w.2 π i (tagK w.1 x) (tagK w.2 x) b).symm.trans ?_
    exact congrArg₂ (fun u v => score A s n G pins w.1 w.2 π i u v b) (tagK_eq w.1 x)
      (tagK_eq w.2 x)
  exact congrArg₂ (· - ·) (h (x i)) (h (!x i))

theorem eta_mul_ge {η N n : ℝ} (hη : 0 < η) (hN : 0 < N) (hn : 1 ≤ n)
    (h : n * (8 / ((η / (1 + η)) ^ 2 * ((1 + η) * N))) ≤ 1 / 1000) : 8000 ≤ η * N := by
  have h1η : (0 : ℝ) < 1 + η := by linarith
  have hP : 0 < (η / (1 + η)) ^ 2 * ((1 + η) * N) := by positivity
  have h8 : 8 / ((η / (1 + η)) ^ 2 * ((1 + η) * N)) ≤ 1 / 1000 :=
    le_trans (le_mul_of_one_le_left (div_nonneg (by norm_num) hP.le) hn) h
  rw [div_le_iff₀ hP] at h8
  have he : (η / (1 + η)) ^ 2 * ((1 + η) * N) = η * (η * N) / (1 + η) := by
    field_simp
  rw [he] at h8
  have key : 8000 ≤ η * (η * N) / (1 + η) := by linarith
  rw [le_div_iff₀ h1η] at key
  have h10 : η * 8000 ≤ η * (η * N) := by nlinarith
  exact le_of_mul_le_mul_left h10 hη

theorem gap_frac_core {A : Approximator} {β : ℕ → ℝ} {s n : ℕ} {G : CNF} {pins : List ℕ}
    {π : ℕ → Bool} {x : Fin n → Bool} {c η : ℝ}
    (hs : 2 ≤ s) (hG : Exact3 n G) (hn : 3 ≤ n) (hp : ∀ p ∈ pins, p < n)
    (hu : UniquePinned n G pins π x) (hA : Approximates A β) (hc : 0 < c)
    (hβ : 1 / 2 + c / √(qfVars s n G.length : ℝ) ≤ β (qfVars s n G.length))
    (hη : 0 < η)
    (hU : ∀ β' : ℝ, 1 / 2 + c / √(qfVars s n G.length : ℝ) ≤ β' →
      (1 + η) * (qfVars s n G.length : ℝ) ≤
        (((2 ^ deg s : ℕ) : ℝ) - 1) * (2 / Real.log 2) * (β' - 1 / 2) ^ 2)
    (hT : ∀ U : ℝ, (1 + η) * (qfVars s n G.length : ℝ) ≤ U →
      (n : ℝ) * (8 / ((η / (1 + η)) ^ 2 * U)) ≤ 1 / 1000) :
    fracOf (fun w : (Fin n → Bits (deg s)) × (Fin n → Bits (deg s)) =>
      ∃ i, score A s n G pins w.1 w.2 π i (tag w.1 x) (tag w.2 x) (x i) -
        score A s n G pins w.1 w.2 π i (tag w.1 x) (tag w.2 x) (!x i) ≤ 2) ≤ 1 / 1000 := by
  have : Fact (1 ≤ deg s) := ⟨by unfold deg; omega⟩
  have : Nonempty (Fin n → GF (deg s)) := ⟨fun _ => 0⟩
  have hodd := qfVars_odd s n G.length
  have hL : ∀ (z : Fin n → Bits (deg s)) j, IsDistr (answerJoint A s n G pins z π j) := by
    intro z j
    rw [answerJoint_eq]
    exact (IsDistr.chanDistr fun P => isDistr_outProb _ _ _).coordJoint j
  have h0 : ∀ z j, 0 ≤ infoK A s n G pins π z j := fun z j => mi_nonneg (hL z j)
  have h1 : ∀ z j, infoK A s n G pins π z j ≤ 1 := fun z j => mi_le_one (hL z j)
  have hNpos : (0 : ℝ) < (qfVars s n G.length : ℝ) := by
    exact_mod_cast (show 0 < qfVars s n G.length by omega)
  have hM : ∀ z, ∑ j, infoK A s n G pins π z j ≤ (qfVars s n G.length : ℝ) :=
    fun z => sum_info_le A s n G pins z π
  have hspec : LiftSpec s n G pins := liftSpec (by omega) hG hn hp
  have hβ2 : 1 / 2 ≤ β (qfVars s n G.length) := by
    have := div_nonneg hc.le (Real.sqrt_nonneg (qfVars s n G.length : ℝ))
    linarith
  have hmu : ∀ z : Fin n → GF (deg s),
      (2 / Real.log 2) * (β (qfVars s n G.length) - 1 / 2) ^ 2 ≤
        infoK A s n G pins π z (tagK z x) := by
    intro z
    rw [tagK_eq]
    exact mu_ge hA hspec (fun P => qf_exact3 hs hG hn hp z π P) hodd hu hβ2
  have hgap : (1 + η) * (qfVars s n G.length : ℝ) ≤ uK (infoK A s n G pins π) x := by
    refine (hU _ hβ).trans ?_
    unfold uK
    rw [card_GF, mul_assoc]
    have hq : (1 : ℝ) ≤ ((2 ^ deg s : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    exact mul_le_mul_of_nonneg_left (le_avgOf _ _ hmu) (by linarith)
  have hηN : 2 * 2 ≤ η * (qfVars s n G.length : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have := eta_mul_ge hη hNpos hn1 (hT _ le_rfl)
    linarith
  have hk := gap_frac_le (infoK A s n G pins π) h0 h1 x hη hNpos hM hgap hηN
  refine le_trans (le_of_eq ?_) (hk.trans (hT _ hgap))
  show fracOf (fun w : (Fin n → GF (deg s)) × (Fin n → GF (deg s)) =>
      ∃ i, score A s n G pins w.1 w.2 π i (tag w.1 x) (tag w.2 x) (x i) -
        score A s n G pins w.1 w.2 π i (tag w.1 x) (tag w.2 x) (!x i) ≤ 2) = _
  exact fracOf_congr fun w =>
    exists_congr fun i => iff_of_eq (congrArg (· ≤ 2) (gapK_infoK A s n G pins π x i w).symm)

theorem gap_frac (c : ℝ) (hc : √(Real.log 2) < c) (N₀ : ℕ) :
    ∃ s₀ : ℕ, 2 ≤ s₀ ∧ ∀ s₁ n m : ℕ, s₀ ≤ s₁ →
      N₀ ≤ qfVars (sOf s₁ n m) n m ∧
      ∀ (A : Approximator) (β : ℕ → ℝ) (G : CNF) (pins : List ℕ) (π : ℕ → Bool)
        (x : Fin n → Bool), G.length = m → Exact3 n G → 3 ≤ n → (∀ p ∈ pins, p < n) →
        UniquePinned n G pins π x → Approximates A β →
        1 / 2 + c / √(qfVars (sOf s₁ n m) n m : ℝ) ≤ β (qfVars (sOf s₁ n m) n m) →
        fracOf (fun w : (Fin n → Bits (deg (sOf s₁ n m))) × (Fin n → Bits (deg (sOf s₁ n m))) =>
          ∃ i, score A (sOf s₁ n m) n G pins w.1 w.2 π i (tag w.1 x) (tag w.2 x) (x i) -
            score A (sOf s₁ n m) n G pins w.1 w.2 π i (tag w.1 x) (tag w.2 x) (!x i) ≤ 2) ≤
          1 / 1000 := by
  obtain ⟨s₀, η, hη, h⟩ := queryFormula_thresholds_sOf c hc N₀
  have hc0 : 0 < c := lt_of_le_of_lt (Real.sqrt_nonneg _) hc
  refine ⟨max s₀ 2, le_max_right _ _, fun s₁ n m hs => ?_⟩
  obtain ⟨hN, hU, hT⟩ := h s₁ n m (le_trans (le_max_left _ _) hs)
  refine ⟨hN, fun A β G pins π x hm hG hn hp hu hA hβ => ?_⟩
  subst hm
  have hs2 : 2 ≤ sOf s₁ n G.length :=
    le_trans (le_trans (le_max_right _ _) hs) (le_sOf s₁ n G.length)
  exact gap_frac_core hs2 hG hn hp hu hA hc0 hβ hη hU hT

end B0016
