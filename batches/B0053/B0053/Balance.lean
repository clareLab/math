module

public import B0053.Moments
public import B0053.Encoding.Lift

@[expose] public section

namespace B0053

theorem sum_filter_map {α M : Type*} [AddCommMonoid M] (L : List α) (q : α → Bool)
    (g : α → M) : ((L.filter q).map g).sum = (L.map fun a => if q a then g a else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : q a <;> simp [h, ih]

variable {N : ℕ}

theorem divergence_congr {R : Type*} [AddCommGroup R] (G : CycleUnion N)
    (x x' : Fin (2 * N) → R) (v : Fin N)
    (h : ∀ e, edgeSrc e = v ∨ edgeDst G e = v → x e = x' e) :
    divergence G x v = divergence G x' v := by
  unfold divergence
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : edgeSrc e = v
  · rw [h e (Or.inl h1)]
  · by_cases h2 : edgeDst G e = v
    · rw [h e (Or.inr h2)]
    · simp [h1, h2]

theorem divergence_sum {R : Type*} [CommRing R] (G : CycleUnion N) {ι : Type*} (s : Finset ι)
    (w : ι → R) (x : ι → Fin (2 * N) → R) (v : Fin N) :
    ∑ σ ∈ s, w σ * divergence G (x σ) v = divergence G (fun e => ∑ σ ∈ s, w σ * x σ e) v := by
  unfold divergence
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : edgeSrc e = v <;> by_cases h2 : edgeDst G e = v
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem sum_divergence {R : Type*} [AddCommGroup R] (G : CycleUnion N) (x : Fin (2 * N) → R) :
    ∑ v, divergence G x v = 0 := by
  unfold divergence
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [Finset.sum_sub_distrib]
  simp

variable {t : ℕ} {G : CycleUnion N} {S : Family (numVars t G)} {ρ : System (numVars t G)}

theorem chain_moment (hw : IntegerSolution S ρ) (τ : Table t N) (tag : Option (FlowVar t N × ℕ))
    (l : List (FlowVar t N → ℕ)) :
    ∀ p : BaseVar t N × Bool, (∀ C ∈ chain τ tag p l, C.clauses ∈ blocks t G) →
      litMoment ρ p = (l.map fun σ => baseMoment ρ (.select τ σ)).sum := by
  induction l with
  | nil =>
    intro p hp
    have hC : (Constraint.clause [neg p]).clauses ∈ blocks t G := hp _ (by simp [chain])
    have e := litMoment_unit hw hC
    rw [litMoment_neg] at e
    simp only [List.map_nil, List.sum_nil]
    omega
  | cons σ l ih =>
    match l, ih with
    | [], _ =>
      intro p hp
      have hC : (Constraint.equal p (.select τ σ, true)).clauses ∈ blocks t G :=
        hp _ (by simp [chain])
      rw [litMoment_equal hw hC]
      simp [litMoment]
    | [σ'], _ =>
      intro p hp
      have hC : (Constraint.sum p (.select τ σ, true) (.select τ σ', true)).clauses ∈
          blocks t G := hp _ (by simp [chain])
      rw [litMoment_sum hw hC]
      simp [litMoment]
    | σ' :: σ'' :: l, ih =>
      intro p hp
      have hC : (Constraint.sum p (.select τ σ, true)
          (.node τ tag (σ' :: σ'' :: l), true)).clauses ∈ blocks t G :=
        hp _ (by simp only [chain, List.mem_cons, true_or])
      have hrest : ∀ C ∈ chain τ tag (.node τ tag (σ' :: σ'' :: l), true) (σ' :: σ'' :: l),
          C.clauses ∈ blocks t G := fun C hC' => hp C (by
            simp only [chain, List.mem_cons] at hC' ⊢
            exact Or.inr hC')
      rw [litMoment_sum hw hC, ih _ hrest]
      simp [litMoment]

theorem value_chain_mem {τ : Table t N} {x : FlowVar t N} (hx : x ∈ tableScope G τ) {c : ℕ}
    (hc : c < domainSize x) :
    ∀ C ∈ chain τ (some (x, c)) (valueLit x c) ((rowList G τ).filter fun σ => σ x = c),
      C.clauses ∈ blocks t G := by
  intro C hC
  apply table_mem_blocks (τ := τ)
  unfold tableConstraints
  refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
  exact List.mem_flatMap.2 ⟨x, Finset.mem_toList.2 hx,
    List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, hC⟩⟩

theorem total_moment (hw : IntegerSolution S ρ) (τ : Table t N) :
    ∑ σ ∈ rows G τ, baseMoment ρ (.select τ σ) = 1 := by
  have hroot : (Constraint.clause [(BaseVar.node τ none (rowList G τ), true)]).clauses ∈
      blocks t G := table_mem_blocks (τ := τ) (by simp [tableConstraints])
  have h1 : litMoment ρ (.node τ none (rowList G τ), true) = 1 := litMoment_unit hw hroot
  have h2 := chain_moment hw τ none (rowList G τ) (.node τ none (rowList G τ), true)
    (fun C hC => table_mem_blocks (τ := τ) (by
      unfold tableConstraints
      exact List.mem_cons_of_mem _ (List.mem_append_left _ hC)))
  rw [h1, rowList, Finset.sum_map_toList] at h2
  exact h2.symm

theorem value_moment (hw : IntegerSolution S ρ) (τ : Table t N)
    {x : FlowVar t N} (hx : x ∈ tableScope G τ) {c : ℕ} (hc : c < domainSize x) :
    litMoment ρ (valueLit x c) =
      ∑ σ ∈ rows G τ, if σ x = c then baseMoment ρ (.select τ σ) else 0 := by
  rw [chain_moment hw τ _ _ _ (value_chain_mem hx hc), sum_filter_map, rowList,
    Finset.sum_map_toList]
  simp

theorem moment_select_flagZero (hw : IntegerSolution S ρ) {i : Fin t} {j v : Fin N}
    (hg : i.val = 0 ∨ ∀ x : Copy t G, x.2.1 = .flag i.castSucc v →
      Forces S (varIndex t G (.inl x)) true) {σ : FlowVar t N → ℕ}
    (hσ : σ ∈ rows G (i, j, v)) (h0 : σ (.flag i.castSucc v) = 0) :
    baseMoment ρ (.select (i, j, v) σ) = 0 := by
  have hid : σ ∈ flagZeroRows G (i, j, v) := mem_flagZeroRows.2 ⟨hσ, h0⟩
  rcases hg with hi | hf
  · have e := litMoment_unit hw (selectorUnit_mem_blocks hid hi)
    simp only [litMoment] at e
    simp at e
    omega
  · exact moment_selector hw (selectorClause_mem_blocks hid) hf

theorem code_moment (hw : IntegerSolution S ρ) (τ : Table t N)
    {x : FlowVar t N} (hx : x ∈ tableScope G τ) (R : Type*) [CommRing R] :
    ∑ σ ∈ rows G τ, (baseMoment ρ (.select τ σ) : R) * ((σ x : ℕ) : R) =
      ∑ c ∈ Finset.range (domainSize x), (c : R) * (litMoment ρ (valueLit x c) : R) := by
  have e : ∀ c ∈ Finset.range (domainSize x), (c : R) * (litMoment ρ (valueLit x c) : R) =
      ∑ σ ∈ rows G τ, if σ x = c then (c : R) * (baseMoment ρ (.select τ σ) : R) else 0 := by
    intro c hc
    rw [value_moment hw τ hx (Finset.mem_range.1 hc), Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (row_lt hσ hx)), mul_comm]

theorem row_divergence {i : Fin t} {j v : Fin N} {σ : FlowVar t N → ℕ}
    (hσ : σ ∈ rows G (i, j, v)) (hin : σ (.flag i.castSucc v) ≠ 0) :
    divergence G (fun e => ((σ (.edge i j e) : ℕ) : ZMod (modulus i.val))) v =
      if v = root G then 1 - ((σ (.flag i.succ j) : ℕ) : ZMod (modulus i.val)) else 0 := by
  obtain ⟨a, ha, rfl⟩ := mem_rows.1 hσ
  have hgin : FlowVar.flag i.castSucc v ∈ tableScope G (i, j, v) := Finset.mem_insert_self _ _
  have hg : flagValue a i.castSucc v = true := by
    simp only [rowCode, ite_eq_left hgin] at hin
    by_contra hne
    apply hin
    have e : flagValue a i.castSucc v = false := by simpa using hne
    show Bool.toNat (flagValue a i.castSucc v) = 0
    rw [e]
    rfl
  have hd : divergence G (flow a i j) v =
      if v = root G then (if flagValue a i.succ j = true then 0 else 1) else 0 := ha hg
  rw [divergence_congr G _ (flow a i j) v]
  · rw [hd]
    by_cases hv : v = root G
    · have hout : FlowVar.flag i.succ j ∈ tableScope G (i, j, v) := by
        simp [tableScope, hv]
      simp only [ite_eq_left hv, rowCode, ite_eq_left hout]
      show _ = 1 - ((Bool.toNat (flagValue a i.succ j) : ℕ) : ZMod (modulus i.val))
      cases flagValue a i.succ j <;> simp
    · simp only [ite_eq_right hv]
  · intro e he
    have hmem : FlowVar.edge i j e ∈ tableScope G (i, j, v) := by
      simp [tableScope, incident, he]
    simp only [rowCode, ite_eq_left hmem]
    exact ZMod.natCast_zmod_val (n := modulus i.val) (a (.edge i j e))

noncomputable def meanFlow (ρ : System (numVars t G)) (i : Fin t) (j : Fin N)
    (e : Fin (2 * N)) : ZMod (modulus i.val) :=
  ∑ c ∈ Finset.range (modulus i.val),
    (c : ZMod (modulus i.val)) * (baseMoment ρ (.value i j e c) : ZMod (modulus i.val))

theorem table_balance (hw : IntegerSolution S ρ) (i : Fin t) (j v : Fin N)
    (hg : i.val = 0 ∨ ∀ x : Copy t G, x.2.1 = .flag i.castSucc v →
      Forces S (varIndex t G (.inl x)) true) :
    divergence G (meanFlow ρ i j) v =
      if v = root G then 1 - (baseMoment ρ (.flag i.succ j) : ZMod (modulus i.val)) else 0 := by
  have hrow : ∀ σ ∈ rows G (i, j, v),
      (baseMoment ρ (.select (i, j, v) σ) : ZMod (modulus i.val)) *
          divergence G (fun e => ((σ (.edge i j e) : ℕ) : ZMod (modulus i.val))) v =
        (baseMoment ρ (.select (i, j, v) σ) : ZMod (modulus i.val)) *
          (if v = root G then 1 - ((σ (.flag i.succ j) : ℕ) : ZMod (modulus i.val)) else 0) := by
    intro σ hσ
    by_cases h0 : σ (.flag i.castSucc v) = 0
    · rw [moment_select_flagZero hw hg hσ h0]
      simp
    · rw [row_divergence hσ h0]
  calc divergence G (meanFlow ρ i j) v
      = divergence G (fun e => ∑ σ ∈ rows G (i, j, v),
          (baseMoment ρ (.select (i, j, v) σ) : ZMod (modulus i.val)) *
            ((σ (.edge i j e) : ℕ) : ZMod (modulus i.val))) v := by
        refine divergence_congr G _ _ v fun e he => ?_
        have hx : FlowVar.edge i j e ∈ tableScope G (i, j, v) := by
          simp [tableScope, incident, he]
        exact (code_moment hw (i, j, v) hx (ZMod (modulus i.val))).symm
    _ = ∑ σ ∈ rows G (i, j, v), (baseMoment ρ (.select (i, j, v) σ) : ZMod (modulus i.val)) *
          divergence G (fun e => ((σ (.edge i j e) : ℕ) : ZMod (modulus i.val))) v :=
        (divergence_sum G _ _ _ v).symm
    _ = ∑ σ ∈ rows G (i, j, v), (baseMoment ρ (.select (i, j, v) σ) : ZMod (modulus i.val)) *
          (if v = root G then 1 - ((σ (.flag i.succ j) : ℕ) : ZMod (modulus i.val)) else 0) :=
        Finset.sum_congr rfl hrow
    _ = if v = root G then 1 - (baseMoment ρ (.flag i.succ j) : ZMod (modulus i.val))
          else 0 := by
        by_cases hv : v = root G
        · have hout : FlowVar.flag i.succ j ∈ tableScope G (i, j, v) := by
            simp [tableScope, hv]
          simp only [ite_eq_left hv, mul_sub, mul_one, Finset.sum_sub_distrib]
          rw [code_moment hw (i, j, v) hout (ZMod (modulus i.val)), ← Int.cast_sum,
            total_moment hw (i, j, v)]
          simp [domainSize, Finset.sum_range_succ, valueLit, litMoment]
        · simp [hv]

theorem balance (hw : IntegerSolution S ρ) (i : Fin t)
    (hg : i.val = 0 ∨ ∀ v (x : Copy t G), x.2.1 = .flag i.castSucc v →
      Forces S (varIndex t G (.inl x)) true) (j : Fin N) :
    (baseMoment ρ (.flag i.succ j) : ZMod (modulus i.val)) = 1 := by
  have htot := sum_divergence G (meanFlow ρ i j)
  have hg' : ∀ v, i.val = 0 ∨ ∀ x : Copy t G, x.2.1 = .flag i.castSucc v →
      Forces S (varIndex t G (.inl x)) true := fun v =>
    hg.imp id fun h => h v
  rw [Finset.sum_congr rfl fun v _ => table_balance hw i j v (hg' v),
    Finset.sum_ite_eq'] at htot
  simp only [Finset.mem_univ, ite_true] at htot
  exact (sub_eq_zero.1 htot).symm

end B0053
