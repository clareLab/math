module

public import B0053.Balance

@[expose] public section

namespace B0094
open B0053

variable {t N : ℕ} {G : CycleUnion N}

def literalMoment (m : BaseVar t N → ℤ) (l : BaseVar t N × Bool) : ℤ :=
  if l.2 then m l.1 else 1 - m l.1

theorem literalMoment_neg (m : BaseVar t N → ℤ) (l : BaseVar t N × Bool) :
    literalMoment m (neg l) = 1 - literalMoment m l := by
  obtain ⟨c, b⟩ := l
  cases b <;> simp [literalMoment, neg]

structure TableMoments (G : CycleUnion N) (i : Fin t) (j : Fin N) (m : BaseVar t N → ℤ) :
    Prop where
  unit : ∀ v l, Constraint.clause [l] ∈ tableConstraints G (i, j, v) → literalMoment m l = 1
  equal : ∀ v p a, Constraint.equal p a ∈ tableConstraints G (i, j, v) →
    literalMoment m p = literalMoment m a
  sum : ∀ v p a b, Constraint.sum p a b ∈ tableConstraints G (i, j, v) →
    literalMoment m p = literalMoment m a + literalMoment m b
  flagZero : ∀ v σ, σ ∈ flagZeroRows G (i, j, v) → m (.select (i, j, v) σ) = 0

variable {i : Fin t} {j : Fin N} {m : BaseVar t N → ℤ}

theorem TableMoments.chain_eq (hm : TableMoments G i j m) (v : Fin N)
    (tag : Option (FlowVar t N × ℕ)) (l : List (FlowVar t N → ℕ)) :
    ∀ p : BaseVar t N × Bool, (∀ C ∈ chain (i, j, v) tag p l, C ∈ tableConstraints G (i, j, v)) →
      literalMoment m p = (l.map fun σ => m (.select (i, j, v) σ)).sum := by
  induction l with
  | nil =>
    intro p hp
    have e := hm.unit v (neg p) (hp _ (by simp [chain]))
    rw [literalMoment_neg] at e
    simp only [List.map_nil, List.sum_nil]
    omega
  | cons σ l ih =>
    match l, ih with
    | [], _ =>
      intro p hp
      have hC : Constraint.equal p (.select (i, j, v) σ, true) ∈ tableConstraints G (i, j, v) :=
        hp _ (by simp [chain])
      rw [hm.equal v _ _ hC]
      simp [literalMoment]
    | [σ'], _ =>
      intro p hp
      have hC : Constraint.sum p (.select (i, j, v) σ, true) (.select (i, j, v) σ', true) ∈
          tableConstraints G (i, j, v) := hp _ (by simp [chain])
      rw [hm.sum v _ _ _ hC]
      simp [literalMoment]
    | σ' :: σ'' :: l, ih =>
      intro p hp
      have hC : Constraint.sum p (.select (i, j, v) σ, true)
          (.node (i, j, v) tag (σ' :: σ'' :: l), true) ∈ tableConstraints G (i, j, v) :=
        hp _ (by simp only [chain, List.mem_cons, true_or])
      have hrest : ∀ C ∈ chain (i, j, v) tag (.node (i, j, v) tag (σ' :: σ'' :: l), true)
          (σ' :: σ'' :: l), C ∈ tableConstraints G (i, j, v) := fun C hC' => hp C (by
            simp only [chain, List.mem_cons] at hC' ⊢
            exact Or.inr hC')
      rw [hm.sum v _ _ _ hC, ih _ hrest]
      simp [literalMoment]

theorem valueChain_mem_tableConstraints {τ : Table t N} {x : FlowVar t N}
    (hx : x ∈ tableScope G τ) {c : ℕ} (hc : c < domainSize x) :
    ∀ C ∈ chain τ (some (x, c)) (valueLit x c) ((rowList G τ).filter fun σ => σ x = c),
      C ∈ tableConstraints G τ := by
  intro C hC
  unfold tableConstraints
  refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
  exact List.mem_flatMap.2 ⟨x, Finset.mem_toList.2 hx,
    List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, hC⟩⟩

theorem TableMoments.total (hm : TableMoments G i j m) (v : Fin N) :
    ∑ σ ∈ rows G (i, j, v), m (.select (i, j, v) σ) = 1 := by
  have hroot : Constraint.clause [(BaseVar.node (i, j, v) none (rowList G (i, j, v)), true)] ∈
      tableConstraints G (i, j, v) := by
    unfold tableConstraints
    exact List.mem_cons_self
  have h1 := hm.unit v _ hroot
  have h2 := hm.chain_eq v none (rowList G (i, j, v))
    (.node (i, j, v) none (rowList G (i, j, v)), true) (fun C hC => by
      unfold tableConstraints
      exact List.mem_cons_of_mem _ (List.mem_append_left _ hC))
  rw [h1, rowList, Finset.sum_map_toList] at h2
  exact h2.symm

theorem TableMoments.value (hm : TableMoments G i j m) (v : Fin N) {x : FlowVar t N}
    (hx : x ∈ tableScope G (i, j, v)) {c : ℕ} (hc : c < domainSize x) :
    literalMoment m (valueLit x c) =
      ∑ σ ∈ rows G (i, j, v), if σ x = c then m (.select (i, j, v) σ) else 0 := by
  rw [hm.chain_eq v _ _ _ (valueChain_mem_tableConstraints hx hc), sum_filter_map, rowList,
    Finset.sum_map_toList]
  simp

theorem TableMoments.code (hm : TableMoments G i j m) (v : Fin N) {x : FlowVar t N}
    (hx : x ∈ tableScope G (i, j, v)) (R : Type*) [CommRing R] :
    ∑ σ ∈ rows G (i, j, v), (m (.select (i, j, v) σ) : R) * ((σ x : ℕ) : R) =
      ∑ c ∈ Finset.range (domainSize x), (c : R) * (literalMoment m (valueLit x c) : R) := by
  have e : ∀ c ∈ Finset.range (domainSize x), (c : R) * (literalMoment m (valueLit x c) : R) =
      ∑ σ ∈ rows G (i, j, v), if σ x = c then (c : R) * (m (.select (i, j, v) σ) : R)
        else 0 := by
    intro c hc
    rw [hm.value v hx (Finset.mem_range.1 hc), Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (row_lt hσ hx)), mul_comm]

noncomputable def weightedFlow (m : BaseVar t N → ℤ) (i : Fin t) (j : Fin N)
    (e : Fin (2 * N)) : ZMod (modulus i.val) :=
  ∑ c ∈ Finset.range (modulus i.val),
    (c : ZMod (modulus i.val)) * (m (.value i j e c) : ZMod (modulus i.val))

theorem TableMoments.divergence_eq (hm : TableMoments G i j m) (v : Fin N) :
    divergence G (weightedFlow m i j) v =
      if v = root G then 1 - (m (.flag i.succ j) : ZMod (modulus i.val)) else 0 := by
  have hrow : ∀ σ ∈ rows G (i, j, v),
      (m (.select (i, j, v) σ) : ZMod (modulus i.val)) *
          divergence G (fun e => ((σ (.edge i j e) : ℕ) : ZMod (modulus i.val))) v =
        (m (.select (i, j, v) σ) : ZMod (modulus i.val)) *
          (if v = root G then 1 - ((σ (.flag i.succ j) : ℕ) : ZMod (modulus i.val)) else 0) := by
    intro σ hσ
    by_cases h0 : σ (.flag i.castSucc v) = 0
    · rw [hm.flagZero v σ (mem_flagZeroRows.2 ⟨hσ, h0⟩)]
      simp
    · rw [row_divergence hσ h0]
  calc divergence G (weightedFlow m i j) v
      = divergence G (fun e => ∑ σ ∈ rows G (i, j, v),
          (m (.select (i, j, v) σ) : ZMod (modulus i.val)) *
            ((σ (.edge i j e) : ℕ) : ZMod (modulus i.val))) v := by
        refine divergence_congr G _ _ v fun e he => ?_
        have hx : FlowVar.edge i j e ∈ tableScope G (i, j, v) := by
          simp [tableScope, incident, he]
        exact (hm.code v hx (ZMod (modulus i.val))).symm
    _ = ∑ σ ∈ rows G (i, j, v), (m (.select (i, j, v) σ) : ZMod (modulus i.val)) *
          divergence G (fun e => ((σ (.edge i j e) : ℕ) : ZMod (modulus i.val))) v :=
        (divergence_sum G _ _ _ v).symm
    _ = ∑ σ ∈ rows G (i, j, v), (m (.select (i, j, v) σ) : ZMod (modulus i.val)) *
          (if v = root G then 1 - ((σ (.flag i.succ j) : ℕ) : ZMod (modulus i.val)) else 0) :=
        Finset.sum_congr rfl hrow
    _ = if v = root G then 1 - (m (.flag i.succ j) : ZMod (modulus i.val)) else 0 := by
        by_cases hv : v = root G
        · have hout : FlowVar.flag i.succ j ∈ tableScope G (i, j, v) := by
            simp [tableScope, hv]
          simp only [ite_eq_left hv, mul_sub, mul_one, Finset.sum_sub_distrib]
          rw [hm.code v hout (ZMod (modulus i.val)), ← Int.cast_sum, hm.total v]
          simp [domainSize, Finset.sum_range_succ, valueLit, literalMoment]
        · simp [hv]

theorem TableMoments.flag_eq_one (hm : TableMoments G i j m) :
    (m (.flag i.succ j) : ZMod (modulus i.val)) = 1 := by
  have htot := sum_divergence G (weightedFlow m i j)
  rw [Finset.sum_congr rfl fun v _ => hm.divergence_eq v, Finset.sum_ite_eq'] at htot
  simp only [Finset.mem_univ, ite_true] at htot
  exact (sub_eq_zero.1 htot).symm

end B0094
