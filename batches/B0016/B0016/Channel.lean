module

public import B0016.Defs.QueryFormula
public import B0016.Info.Bias

@[expose] public section

namespace B0016

open B0016.Statements

def flipWord {N : ℕ} (u : Fin N → Bool) (b : Bool) : Fin N → Bool := fun k => u k ^^ b

def nearSide {N : ℕ} (u y : Fin N → Bool) : Bool := decide (N / 2 < hammingDist y u)

noncomputable def qfChan (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (z : Fin n → Bits (deg s)) (π : ℕ → Bool) :
    (Bits (deg s) → Bool) → (Fin (qfVars s n G.length) → Bool) → ℝ :=
  fun P => outProb A (qfVars s n G.length) (qf s n G pins z π P)

theorem sum_outProb_ite (A : Approximator) (N : ℕ) (H : CNF) (q : (Fin N → Bool) → Prop)
    [DecidablePred q] :
    ∑ y, (if q y then outProb A N H y else 0) =
      ((Finset.univ.filter (fun c : Fin (coinLen A N H) → Bool =>
        q (A.out N H (List.ofFn c)))).card : ℝ) / 2 ^ coinLen A N H := by
  rw [← Finset.sum_filter]
  simp only [outProb]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c => A.out N H (List.ofFn c))
    (t := Finset.univ.filter q)
    (by intro c hc; simpa using hc)]
  push_cast
  refine Finset.sum_congr rfl fun y hy => ?_
  congr 2
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  constructor
  · intro h
    exact ⟨h ▸ hy, h⟩
  · exact fun h => h.2

theorem hitProb_eq_sum (A : Approximator) (N : ℕ) (H : CNF) (w : Fin N → Bool) :
    hitProb A N H w = ∑ y, if hammingDist y w ≤ N / 2 then outProb A N H y else 0 := by
  rw [sum_outProb_ite]
  rfl

theorem isDistr_outProb (A : Approximator) (N : ℕ) (H : CNF) : IsDistr (outProb A N H) := by
  refine ⟨fun y => div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _), ?_⟩
  have e := sum_outProb_ite A N H (fun _ => True)
  simp only [ite_true] at e
  rw [e, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  exact div_self (pow_ne_zero _ two_ne_zero)

theorem hammingDist_add_not {N : ℕ} (y v : Fin N → Bool) :
    hammingDist y v + hammingDist y (fun k => !v k) = N := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun i => y i ≠ v i)
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine Eq.trans ?_ h
  unfold hammingDist
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  generalize y i = a
  generalize v i = b
  cases a <;> cases b <;> decide

theorem nearSide_eq_iff {N : ℕ} (hodd : N % 2 = 1) (u y : Fin N → Bool) (b : Bool) :
    b = nearSide u y ↔ hammingDist y (flipWord u b) ≤ N / 2 := by
  have hc := hammingDist_add_not y u
  cases b
  · have e : flipWord u false = u := by
      funext k
      simp [flipWord]
    rw [e, eq_comm, nearSide, decide_eq_false_iff_not, not_lt]
  · have e : flipWord u true = fun k => !u k := by
      funext k
      simp [flipWord]
    rw [e, eq_comm, nearSide, decide_eq_true_iff]
    omega

theorem replyJoint_eq (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (z : Fin n → Bits (deg s)) (π : ℕ → Bool) (j : Bits (deg s)) :
    replyJoint A s n G pins z π j = coordJoint (chanDistr (qfChan A s n G pins z π)) j := by
  funext p
  have hc : (Fintype.card (Bits (deg s) → Bool) : ℝ) = 2 ^ (2 ^ deg s) := by simp
  simp only [replyJoint, coordJoint, chanDistr, qfChan, uniform]
  rw [Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ => ?_
  split_ifs
  · rw [hc]
    ring
  · simp

theorem isDistr_qfChan (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (z : Fin n → Bits (deg s)) (π : ℕ → Bool) (P : Bits (deg s) → Bool) :
    IsDistr (qfChan A s n G pins z π P) :=
  isDistr_outProb _ _ _

theorem sum_info_le (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (z : Fin n → Bits (deg s)) (π : ℕ → Bool) :
    ∑ j, info A s n G pins z π j ≤ qfVars s n G.length := by
  have hW := isDistr_qfChan A s n G pins z π
  simp only [info, replyJoint_eq]
  refine (sum_mi_le_entropy hW).trans ?_
  refine (entropy_le_logb_card (IsDistr.chanDistr hW).marg₂).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

theorem uniqueSolution_qf {s n : ℕ} {G : CNF} {pins : List ℕ} {z : Fin n → Bits (deg s)}
    {π : ℕ → Bool} {x : Fin n → Bool} (hspec : LiftSpec s n G pins)
    (hu : UniquePinned n G pins π x) (P : Bits (deg s) → Bool) :
    UniqueSolution (qfVars s n G.length) (qf s n G pins z π P)
      (flipWord (qfWord s n G pins z x) (P (tag z x))) := by
  refine ⟨(hspec z π P _).2 ⟨x, hu.1, hu.2.1, rfl⟩, fun y hy => ?_⟩
  obtain ⟨x', h1, h2, hy'⟩ := (hspec z π P y).1 hy
  obtain rfl := hu.2.2 x' h1 h2
  rw [hy']
  rfl

theorem success_ge {A : Approximator} {β : ℕ → ℝ} {s n : ℕ} {G : CNF} {pins : List ℕ}
    {z : Fin n → Bits (deg s)} {π : ℕ → Bool} {x : Fin n → Bool}
    (hA : Approximates A β) (hspec : LiftSpec s n G pins)
    (hE : ∀ P, Exact3 (qfVars s n G.length) (qf s n G pins z π P))
    (hodd : qfVars s n G.length % 2 = 1) (hu : UniquePinned n G pins π x) :
    β (qfVars s n G.length) ≤
      ∑ y, replyJoint A s n G pins z π (tag z x)
        (nearSide (qfWord s n G pins z x) y, y) := by
  have hhit : ∀ P, β (qfVars s n G.length) ≤ hitProb A (qfVars s n G.length)
      (qf s n G pins z π P) (flipWord (qfWord s n G pins z x) (P (tag z x))) :=
    fun P => hA _ _ _ (hE P) hodd (uniqueSolution_qf hspec hu P)
  simp only [replyJoint]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hK : (0 : ℝ) < 2 ^ (2 ^ deg s) := by positivity
  rw [le_div_iff₀ hK]
  have hcard : (Finset.univ : Finset (Bits (deg s) → Bool)).card = 2 ^ (2 ^ deg s) := by
    simp
  calc β (qfVars s n G.length) * 2 ^ (2 ^ deg s)
      = ∑ _P : Bits (deg s) → Bool, β (qfVars s n G.length) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ∑ P, hitProb A (qfVars s n G.length) (qf s n G pins z π P)
          (flipWord (qfWord s n G pins z x) (P (tag z x))) :=
        Finset.sum_le_sum fun P _ => hhit P
    _ = _ := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [hitProb_eq_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        exact if_congr (nearSide_eq_iff hodd _ y (P (tag z x))).symm rfl rfl

theorem mu_ge {A : Approximator} {β : ℕ → ℝ} {s n : ℕ} {G : CNF} {pins : List ℕ}
    {z : Fin n → Bits (deg s)} {π : ℕ → Bool} {x : Fin n → Bool}
    (hA : Approximates A β) (hspec : LiftSpec s n G pins)
    (hE : ∀ P, Exact3 (qfVars s n G.length) (qf s n G pins z π P))
    (hodd : qfVars s n G.length % 2 = 1) (hu : UniquePinned n G pins π x)
    (hβ : 1 / 2 ≤ β (qfVars s n G.length)) :
    (2 / Real.log 2) * (β (qfVars s n G.length) - 1 / 2) ^ 2 ≤
      info A s n G pins z π (tag z x) := by
  have hW := isDistr_qfChan A s n G pins z π
  have hS := success_ge hA hspec hE hodd hu
  rw [replyJoint_eq] at hS
  have hmi := bit_mi_ge_sq ((IsDistr.chanDistr hW).coordJoint (tag z x))
    (marg₁_coordJoint_chanDistr hW (tag z x)) (nearSide (qfWord s n G pins z x))
  rw [info, replyJoint_eq]
  refine le_trans ?_ hmi
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_two log_two_pos'.le)
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

end B0016
