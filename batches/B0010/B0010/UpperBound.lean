module

public import B0010.Upper.Local
public import B0010.Agree

@[expose] public section

namespace B0010

namespace Upper

open B0010.Statements B0010.Encoding

theorem sum_filter_map {α M : Type*} [AddCommMonoid M] (L : List α) (q : α → Bool)
    (g : α → M) : ((L.filter q).map g).sum = (L.map fun a => if q a then g a else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : q a <;> simp [h, ih]

variable {N : ℕ}

theorem divergence_congr {R : Type*} [AddCommGroup R] (G : TwoCycle N)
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

theorem divergence_sum {R : Type*} [CommRing R] (G : TwoCycle N) {ι : Type*} (s : Finset ι)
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

theorem sum_divergence {R : Type*} [AddCommGroup R] (G : TwoCycle N) (x : Fin (2 * N) → R) :
    ∑ v, divergence G x v = 0 := by
  unfold divergence
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [Finset.sum_sub_distrib]
  simp

variable {t : ℕ} {G : TwoCycle N}

theorem mem_rows {τ : Table t N} {σ : NativeVar t N → ℕ} :
    σ ∈ rows G τ ↔ ∃ a, TableHolds G τ a ∧ rowCode G τ a = σ := by
  classical
  unfold rows
  simp

theorem row_lt {τ : Table t N} {σ : NativeVar t N → ℕ} (hσ : σ ∈ rows G τ)
    {x : NativeVar t N} (hx : x ∈ tableScope G τ) : σ x < domainSize x := by
  obtain ⟨a, -, rfl⟩ := mem_rows.1 hσ
  simp only [rowCode, ite_eq_left hx]
  exact code_lt x (a x)

def litMoment {n : ℕ} (ρ : System n) (y : Core t N → Fin n) (l : Core t N × Bool) : ℤ :=
  if l.2 then moment ρ (y l.1) else 1 - moment ρ (y l.1)

structure Witness {n : ℕ} (k : ℕ) (T : Family n) (ρ : System n) : Prop where
  supported : Supported T ρ
  compatible : Compatible k ρ
  normalized : Normalized ρ

theorem litMoment_eq_sum {n k : ℕ} {ρ : System n} (hc : Compatible k ρ) (hn : Normalized ρ)
    {W : Finset (Fin n)} (hW : W.card ≤ k) (y : Core t N → Fin n) (c : Core t N) (b : Bool)
    (hl : y c ∈ W) :
    litMoment ρ y (c, b) = ∑ s : Partial W, ρ W s * bitValue ℤ (decide (valueAt s (y c) = b)) := by
  have hm := mass_eq_one hc hn hW
  unfold mass at hm
  cases b
  · have e : ∀ s : Partial W, ρ W s * bitValue ℤ (decide (valueAt s (y c) = false)) =
        ρ W s - ρ W s * bitValue ℤ (valueAt s (y c)) := by
      intro s
      cases valueAt s (y c) <;> simp [bitValue]
    show 1 - moment ρ (y c) = _
    rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, hm, moment_eq_sum hc hW hl]
  · have e : ∀ s : Partial W, ρ W s * bitValue ℤ (decide (valueAt s (y c) = true)) =
        ρ W s * bitValue ℤ (valueAt s (y c)) := by
      intro s
      cases valueAt s (y c) <;> simp
    show moment ρ (y c) = _
    rw [Finset.sum_congr rfl fun s _ => e s, moment_eq_sum hc hW hl]

theorem litMoment_neg {n : ℕ} (ρ : System n) (y : Core t N → Fin n) (c : Core t N) (b : Bool) :
    litMoment ρ y (c, !b) = 1 - litMoment ρ y (c, b) := by
  cases b <;> simp [litMoment]

variable {k : ℕ} {R T : Family (numVars t G)} {y : Core t N → Fin (numVars t G)}
  {ρ : System (numVars t G)}

structure Frame (k : ℕ) (R T : Family (numVars t G)) (y : Core t N → Fin (numVars t G)) :
    Prop where
  base : Setting k R y
  sub : Subfamily T R
  consistent : Consistent 3 T

theorem Frame.of_setting (h : Setting k T y) : Frame k T T y where
  base := h
  sub := fun _ _ hs => hs
  consistent := ⟨h.consistent.1, fun U s hs hU x =>
    h.consistent.2 U s hs (by have := h.four; omega) x⟩

theorem Frame.forced_imp (h : Frame k R T y) {a p : Core t N × Bool}
    (hcl : [neg a, p] ∈ coreClauses t G) (hp : Forced T y p.1 (!p.2)) :
    Forced T y a.1 (!a.2) := by
  intro U f hf ha
  have h0 : Holds T {y a.1} f :=
    holds_restrict h.consistent (Finset.singleton_subset_iff.2 ha) hf
  obtain ⟨g, hg, hgf⟩ := holds_extend h.consistent h0
    (by rw [Finset.card_singleton]; omega) (y p.1)
  have e := clause_two h.base hcl (h.sub _ _ hg) (by simp [neg]) (Finset.mem_insert_self _ _)
  have ep := hp _ _ hg (Finset.mem_insert_self _ _)
  rw [← hgf _ (Finset.mem_singleton_self _)]
  simp only [neg] at e
  rcases e with e | e
  · exact e
  · rw [ep] at e
    simp at e

theorem holds_support (hw : Witness k T ρ) {W : Finset (Fin (numVars t G))} {s : Partial W}
    (hs : ρ W s ≠ 0) : Holds T W (valueAt s) :=
  holds_of_mem (hw.supported W s hs)

theorem litMoment_forced (hw : Witness 3 T ρ) {c : Core t N} {b : Bool}
    (hf : Forced T y c b) : litMoment ρ y (c, b) = 1 := by
  have hW : ({y c} : Finset (Fin (numVars t G))).card ≤ 3 := by
    rw [Finset.card_singleton]
    omega
  have hm := mass_eq_one hw.compatible hw.normalized hW
  unfold mass at hm
  rw [litMoment_eq_sum hw.compatible hw.normalized hW y c b (Finset.mem_singleton_self _), ← hm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : ρ {y c} s = 0
  · rw [hs, zero_mul]
  · have e := hf _ _ (holds_support hw hs) (Finset.mem_singleton_self _)
    simp [e, bitValue]

theorem litMoment_add (h : Frame k R T y) (hw : Witness 3 T ρ) {p a b : Core t N × Bool}
    (hC : Constraint.sum p a b ∈ coreConstraints t G) :
    litMoment ρ y p = litMoment ρ y a + litMoment ρ y b := by
  obtain ⟨cp, bp⟩ := p
  obtain ⟨ca, ba⟩ := a
  obtain ⟨cb, bb⟩ := b
  have hW : ({y cp, y ca, y cb} : Finset (Fin (numVars t G))).card ≤ 3 :=
    Finset.card_le_three
  rw [litMoment_eq_sum hw.compatible hw.normalized hW y cp bp (by simp),
    litMoment_eq_sum hw.compatible hw.normalized hW y ca ba (by simp),
    litMoment_eq_sum hw.compatible hw.normalized hW y cb bb (by simp), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : ρ _ s = 0
  · simp [hs]
  · rw [sum_bits h.base hC (h.sub _ _ (holds_support hw hs)) (by simp) (by simp) (by simp),
      mul_add]

theorem litMoment_equal (h : Frame k R T y) (hw : Witness 3 T ρ) {p a : Core t N × Bool}
    (hC : Constraint.equal p a ∈ coreConstraints t G) : litMoment ρ y p = litMoment ρ y a := by
  obtain ⟨cp, bp⟩ := p
  obtain ⟨ca, ba⟩ := a
  have hW : ({y cp, y ca} : Finset (Fin (numVars t G))).card ≤ 3 :=
    Finset.card_le_two.trans (by omega)
  rw [litMoment_eq_sum hw.compatible hw.normalized hW y cp bp (by simp),
    litMoment_eq_sum hw.compatible hw.normalized hW y ca ba (by simp)]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : ρ _ s = 0
  · simp [hs]
  · rw [equal_bits h.base hC (h.sub _ _ (holds_support hw hs)) (by simp) (by simp)]

theorem chain_moment (h : Frame k R T y) (hw : Witness 3 T ρ) (τ : Table t N)
    (tree : Option (NativeVar t N × ℕ)) (l : List (NativeVar t N → ℕ)) :
    ∀ p : Core t N × Bool, (∀ C ∈ chain τ tree p l, C ∈ coreConstraints t G) →
      litMoment ρ y p = (l.map fun σ => moment ρ (y (.select τ σ))).sum := by
  induction l with
  | nil =>
    intro p hp
    have hC : Constraint.clause [neg p] ∈ coreConstraints t G := hp _ (by simp [chain])
    obtain ⟨c, b⟩ := p
    have e : litMoment ρ y (c, !b) = 1 := litMoment_forced hw (forced_mono h.sub
      (forced_unit h.base (clause_mem hC [(c, !b)] (by simp [Constraint.clauses, neg]))))
    rw [litMoment_neg] at e
    simp only [List.map_nil, List.sum_nil]
    omega
  | cons σ l ih =>
    match l, ih with
    | [], _ =>
      intro p hp
      have hC : Constraint.equal p (.select τ σ, true) ∈ coreConstraints t G :=
        hp _ (by simp [chain])
      rw [litMoment_equal h hw hC]
      simp [litMoment]
    | [σ'], _ =>
      intro p hp
      have hC : Constraint.sum p (.select τ σ, true) (.select τ σ', true) ∈
          coreConstraints t G := hp _ (by simp [chain])
      rw [litMoment_add h hw hC]
      simp [litMoment]
    | σ' :: σ'' :: l, ih =>
      intro p hp
      have hC : Constraint.sum p (.select τ σ, true) (.node τ tree (σ' :: σ'' :: l), true) ∈
          coreConstraints t G := hp _ (by simp only [chain, List.mem_cons, true_or])
      have hrest : ∀ C ∈ chain τ tree (.node τ tree (σ' :: σ'' :: l), true) (σ' :: σ'' :: l),
          C ∈ coreConstraints t G := fun C hC' => hp C (by
            simp only [chain, List.mem_cons] at hC' ⊢
            exact Or.inr hC')
      rw [litMoment_add h hw hC, ih _ hrest]
      simp [litMoment]

theorem chain_forced (h : Frame k R T y) (τ : Table t N)
    (tree : Option (NativeVar t N × ℕ)) (l : List (NativeVar t N → ℕ)) :
    ∀ p : Core t N × Bool, (∀ C ∈ chain τ tree p l, C ∈ coreConstraints t G) →
      Forced T y p.1 (!p.2) → ∀ σ ∈ l, Forced T y (.select τ σ) false := by
  induction l with
  | nil =>
    intro p _ _ σ0 hσ0
    simp at hσ0
  | cons σ l ih =>
    match l, ih with
    | [], _ =>
      intro p hp hf σ0 hσ0
      have hC : Constraint.equal p (.select τ σ, true) ∈ coreConstraints t G :=
        hp _ (by simp [chain])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ0
      rw [hσ0]
      exact h.forced_imp (a := (.select τ σ, true))
        (clause_mem hC _ (by simp [Constraint.clauses])) hf
    | [σ'], _ =>
      intro p hp hf σ0 hσ0
      have hC : Constraint.sum p (.select τ σ, true) (.select τ σ', true) ∈
          coreConstraints t G := hp _ (by simp [chain])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ0
      rcases hσ0 with e | e
      · rw [e]
        exact h.forced_imp (a := (.select τ σ, true))
          (clause_mem hC _ (by simp [Constraint.clauses])) hf
      · rw [e]
        exact h.forced_imp (a := (.select τ σ', true))
          (clause_mem hC _ (by simp [Constraint.clauses])) hf
    | σ' :: σ'' :: l, ih =>
      intro p hp hf σ0 hσ0
      have hC : Constraint.sum p (.select τ σ, true) (.node τ tree (σ' :: σ'' :: l), true) ∈
          coreConstraints t G := hp _ (by simp only [chain, List.mem_cons, true_or])
      have hrest : ∀ C ∈ chain τ tree (.node τ tree (σ' :: σ'' :: l), true) (σ' :: σ'' :: l),
          C ∈ coreConstraints t G := fun C hC' => hp C (by
            simp only [chain, List.mem_cons] at hC' ⊢
            exact Or.inr hC')
      rcases List.mem_cons.1 hσ0 with e | hσ0
      · rw [e]
        exact h.forced_imp (a := (.select τ σ, true))
          (clause_mem hC _ (by simp [Constraint.clauses])) hf
      · have hn : Forced T y (.node τ tree (σ' :: σ'' :: l)) false :=
          h.forced_imp (a := (.node τ tree (σ' :: σ'' :: l), true))
            (clause_mem hC _ (by simp [Constraint.clauses])) hf
        exact ih _ hrest hn σ0 hσ0

theorem table_mem {τ : Table t N} {C : Constraint (Core t N)}
    (hC : C ∈ tableConstraints G τ) : C ∈ coreConstraints t G := by
  unfold coreConstraints
  refine List.mem_append.2 (Or.inr ?_)
  exact List.mem_flatMap.2 ⟨τ.1, List.mem_finRange _, List.mem_flatMap.2 ⟨τ.2.1,
    List.mem_finRange _, List.mem_flatMap.2 ⟨τ.2.2, List.mem_finRange _, hC⟩⟩⟩

theorem value_chain_mem {τ : Table t N} {x : NativeVar t N} (hx : x ∈ tableScope G τ) {c : ℕ}
    (hc : c < domainSize x) :
    ∀ C ∈ chain τ (some (x, c)) (valueLit x c) ((rowList G τ).filter fun σ => σ x = c),
      C ∈ coreConstraints t G := by
  intro C hC
  apply table_mem (τ := τ)
  unfold tableConstraints
  refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
  exact List.mem_flatMap.2 ⟨x, Finset.mem_toList.2 hx,
    List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, hC⟩⟩

theorem total_moment (h : Frame k R T y) (hw : Witness 3 T ρ) (τ : Table t N) :
    ∑ σ ∈ rows G τ, moment ρ (y (.select τ σ)) = 1 := by
  have hroot : Constraint.clause [(Core.node τ none (rowList G τ), true)] ∈
      coreConstraints t G := table_mem (τ := τ) (by simp [tableConstraints])
  have h1 : litMoment ρ y (.node τ none (rowList G τ), true) = 1 :=
    litMoment_forced hw (forced_mono h.sub
      (forced_unit h.base (clause_mem hroot _ (by simp [Constraint.clauses]))))
  have h2 := chain_moment h hw τ none (rowList G τ) (.node τ none (rowList G τ), true)
    (fun C hC => table_mem (τ := τ) (by
      unfold tableConstraints
      exact List.mem_cons_of_mem _ (List.mem_append_left _ hC)))
  rw [h1, rowList, Finset.sum_map_toList] at h2
  exact h2.symm

theorem value_moment (h : Frame k R T y) (hw : Witness 3 T ρ) (τ : Table t N)
    {x : NativeVar t N} (hx : x ∈ tableScope G τ) {c : ℕ} (hc : c < domainSize x) :
    litMoment ρ y (valueLit x c) =
      ∑ σ ∈ rows G τ, if σ x = c then moment ρ (y (.select τ σ)) else 0 := by
  rw [chain_moment h hw τ _ _ _ (value_chain_mem hx hc), sum_filter_map, rowList,
    Finset.sum_map_toList]
  simp

theorem idle_rows (h : Frame k R T y) (hw : Witness 3 T ρ) (τ : Table t N)
    (hg : Forced T y (.flag τ.1.castSucc τ.2.2) true) {σ : NativeVar t N → ℕ}
    (hσ : σ ∈ rows G τ) (h0 : σ (.flag τ.1.castSucc τ.2.2) = 0) :
    moment ρ (y (.select τ σ)) = 0 := by
  have hx : NativeVar.flag τ.1.castSucc τ.2.2 ∈ tableScope G τ := Finset.mem_insert_self _ _
  have hd : 0 < domainSize (NativeVar.flag τ.1.castSucc τ.2.2 : NativeVar t N) := by
    simp [domainSize]
  have hf := chain_forced h τ _ _ _ (value_chain_mem hx hd) (by simpa [valueLit] using hg) σ
    (List.mem_filter.2 ⟨Finset.mem_toList.2 hσ, by simpa using h0⟩)
  have e := litMoment_forced hw hf
  simp [litMoment] at e
  omega

theorem code_moment (h : Frame k R T y) (hw : Witness 3 T ρ) (τ : Table t N)
    {x : NativeVar t N} (hx : x ∈ tableScope G τ) (R : Type*) [CommRing R] :
    ∑ σ ∈ rows G τ, (moment ρ (y (.select τ σ)) : R) * ((σ x : ℕ) : R) =
      ∑ c ∈ Finset.range (domainSize x), (c : R) * (litMoment ρ y (valueLit x c) : R) := by
  have e : ∀ c ∈ Finset.range (domainSize x), (c : R) * (litMoment ρ y (valueLit x c) : R) =
      ∑ σ ∈ rows G τ, if σ x = c then (c : R) * (moment ρ (y (.select τ σ)) : R) else 0 := by
    intro c hc
    rw [value_moment h hw τ hx (Finset.mem_range.1 hc), Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (row_lt hσ hx)), mul_comm]

theorem row_divergence {i : Fin t} {j v : Fin N} {σ : NativeVar t N → ℕ}
    (hσ : σ ∈ rows G (i, j, v)) (hin : σ (.flag i.castSucc v) ≠ 0) :
    divergence G (fun e => ((σ (.edge i j e) : ℕ) : ZMod (modulus i.val))) v =
      if v = root G then 1 - ((σ (.flag i.succ j) : ℕ) : ZMod (modulus i.val)) else 0 := by
  obtain ⟨a, ha, rfl⟩ := mem_rows.1 hσ
  have hgin : NativeVar.flag i.castSucc v ∈ tableScope G (i, j, v) := Finset.mem_insert_self _ _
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
    · have hout : NativeVar.flag i.succ j ∈ tableScope G (i, j, v) := by
        simp [tableScope, hv]
      simp only [ite_eq_left hv, rowCode, ite_eq_left hout]
      show _ = 1 - ((Bool.toNat (flagValue a i.succ j) : ℕ) : ZMod (modulus i.val))
      cases flagValue a i.succ j <;> simp
    · simp only [ite_eq_right hv]
  · intro e he
    have hmem : NativeVar.edge i j e ∈ tableScope G (i, j, v) := by
      simp [tableScope, incident, he]
    simp only [rowCode, ite_eq_left hmem]
    exact ZMod.natCast_zmod_val (n := modulus i.val) (a (.edge i j e))

noncomputable def meanFlow (ρ : System (numVars t G)) (y : Core t N → Fin (numVars t G)) (i : Fin t)
    (j : Fin N) (e : Fin (2 * N)) : ZMod (modulus i.val) :=
  ∑ c ∈ Finset.range (modulus i.val),
    (c : ZMod (modulus i.val)) * (moment ρ (y (.value i j e c)) : ZMod (modulus i.val))

theorem table_balance (h : Frame k R T y) (hw : Witness 3 T ρ) (i : Fin t) (j v : Fin N)
    (hg : Forced T y (.flag i.castSucc v) true) :
    divergence G (meanFlow ρ y i j) v =
      if v = root G then 1 - (moment ρ (y (.flag i.succ j)) : ZMod (modulus i.val)) else 0 := by
  have hrow : ∀ σ ∈ rows G (i, j, v),
      (moment ρ (y (.select (i, j, v) σ)) : ZMod (modulus i.val)) *
          divergence G (fun e => ((σ (.edge i j e) : ℕ) : ZMod (modulus i.val))) v =
        (moment ρ (y (.select (i, j, v) σ)) : ZMod (modulus i.val)) *
          (if v = root G then 1 - ((σ (.flag i.succ j) : ℕ) : ZMod (modulus i.val)) else 0) := by
    intro σ hσ
    by_cases h0 : σ (.flag i.castSucc v) = 0
    · rw [idle_rows h hw (i, j, v) hg hσ h0]
      simp
    · rw [row_divergence hσ h0]
  calc divergence G (meanFlow ρ y i j) v
      = divergence G (fun e => ∑ σ ∈ rows G (i, j, v),
          (moment ρ (y (.select (i, j, v) σ)) : ZMod (modulus i.val)) *
            ((σ (.edge i j e) : ℕ) : ZMod (modulus i.val))) v := by
        refine divergence_congr G _ _ v fun e he => ?_
        have hx : NativeVar.edge i j e ∈ tableScope G (i, j, v) := by
          simp [tableScope, incident, he]
        exact (code_moment h hw (i, j, v) hx (ZMod (modulus i.val))).symm
    _ = ∑ σ ∈ rows G (i, j, v), (moment ρ (y (.select (i, j, v) σ)) : ZMod (modulus i.val)) *
          divergence G (fun e => ((σ (.edge i j e) : ℕ) : ZMod (modulus i.val))) v :=
        (divergence_sum G _ _ _ v).symm
    _ = ∑ σ ∈ rows G (i, j, v), (moment ρ (y (.select (i, j, v) σ)) : ZMod (modulus i.val)) *
          (if v = root G then 1 - ((σ (.flag i.succ j) : ℕ) : ZMod (modulus i.val)) else 0) :=
        Finset.sum_congr rfl hrow
    _ = if v = root G then 1 - (moment ρ (y (.flag i.succ j)) : ZMod (modulus i.val)) else 0 := by
        by_cases hv : v = root G
        · have hout : NativeVar.flag i.succ j ∈ tableScope G (i, j, v) := by
            simp [tableScope, hv]
          simp only [ite_eq_left hv, mul_sub, mul_one, Finset.sum_sub_distrib]
          rw [code_moment h hw (i, j, v) hout (ZMod (modulus i.val)), ← Int.cast_sum,
            total_moment h hw (i, j, v)]
          simp [domainSize, Finset.sum_range_succ, valueLit, litMoment]
        · simp [hv]

theorem balance_false (h : Frame k R T y) (hw : Witness 3 T ρ) (i : Fin t)
    (hg : ∀ v, Forced T y (.flag i.castSucc v) true) (j : Fin N)
    (hM : moment ρ (y (.flag i.succ j)) = 0) : False := by
  have htot := sum_divergence G (meanFlow ρ y i j)
  rw [Finset.sum_congr rfl fun v _ => table_balance h hw i j v (hg v),
    Finset.sum_ite_eq'] at htot
  simp [hM] at htot

theorem layer_step (h : Setting k T y) (i : Fin t)
    (hg : ∀ v, Forced T y (.flag i.castSucc v) true) (j : Fin N) :
    ¬ IntegerExtendable k T {y (.flag i.succ j)} fun _ => false := by
  intro he
  obtain ⟨ρ, hs, hp, hc⟩ := exists_compatible_of_integerExtendable he
  have hn : Normalized ρ :=
    normalized_of_pin hc hp (by rw [Finset.card_singleton]; have := h.four; omega)
  have hw : Witness 3 T ρ := ⟨hs, hc.mono (by have := h.four; omega), hn⟩
  have hM : moment ρ (y (.flag i.succ j)) = 0 := by
    unfold moment
    rw [Finset.sum_eq_single
      (fun _ => false : Partial ({y (.flag i.succ j)} : Finset (Fin (numVars t G))))]
    · rw [hp]
      simp [bitValue, valueAt]
    · intro s _ hs'
      rw [hp, ite_eq_right hs', zero_mul]
    · simp
  exact balance_false (Frame.of_setting h) hw i hg j hM

theorem setting_rounds (hk : 4 ≤ k) (hy : RepMap t G y) (r : ℕ) :
    Setting k (rounds (formula t G) k r) y :=
  ⟨rounds_sub_localHom _ k r, rounds_consistent _ k r, hk, hy⟩

theorem first_unit_mem (v : Fin N) : [(Core.flag (0 : Fin (t + 1)) v, true)] ∈ coreClauses t G := by
  refine clause_mem (C := .clause [(.flag 0 v, true)]) ?_ _ (by simp [Constraint.clauses])
  unfold coreConstraints unitConstraints
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2
    (Or.inl (List.mem_map.2 ⟨v, List.mem_finRange v, rfl⟩))))))

theorem last_unit_mem : [(Core.flag (Fin.last t) (root G), false)] ∈ coreClauses t G := by
  refine clause_mem (C := .clause [(.flag (Fin.last t) (root G), false)]) ?_ _
    (by simp [Constraint.clauses])
  unfold coreConstraints unitConstraints
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2
    (Or.inr (List.mem_singleton.2 rfl))))))

theorem flags_forced (hk : 4 ≤ k) (hy : RepMap t G y) :
    ∀ r, r ≤ t → ∀ ℓ : Fin (t + 1), ℓ.val ≤ r → ∀ v,
      Forced (rounds (formula t G) k r) y (.flag ℓ v) true := by
  intro r
  induction r with
  | zero =>
    intro _ ℓ hℓ v
    have e : ℓ = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst e
    exact forced_unit (setting_rounds hk hy 0) (first_unit_mem v)
  | succ r ih =>
    intro hr ℓ hℓ v
    rcases Nat.lt_or_ge ℓ.val (r + 1) with hlt | hge
    · exact forced_mono (rounds_antitone _ k r) (ih (by omega) ℓ (by omega) v)
    · have hr' : r < t := by omega
      have hi : ℓ = (⟨r, hr'⟩ : Fin t).succ := Fin.ext (by simp; omega)
      subst hi
      intro U f hf hU
      by_contra hne
      have hfalse : f (y (.flag (⟨r, hr'⟩ : Fin t).succ v)) = false := by simpa using hne
      have h1 := holds_restrict (rounds_consistent _ k (r + 1))
        (Finset.singleton_subset_iff.2 hU) hf
      have h2 : consistencyClosure k (integerFilter k (rounds (formula t G) k r))
          {y (.flag (⟨r, hr'⟩ : Fin t).succ v)} (fun x => f x.1) := by
        rw [← rounds_succ]
        exact h1
      have h3 := closure_sub k _ _ _ h2
      have e : (fun x : {x // x ∈ ({y (.flag (⟨r, hr'⟩ : Fin t).succ v)} : Finset _)} =>
          f x.1) = fun _ => false := by
        funext x
        rw [Finset.mem_singleton.1 x.2]
        exact hfalse
      rw [e] at h3
      exact layer_step (setting_rounds hk hy r) ⟨r, hr'⟩
        (fun w => ih (by omega) _ (by simp) w) v h3.2

theorem rejectsWithin_formula (hk : 4 ≤ k) : RejectsWithin (formula t G) k t := by
  obtain ⟨w0, -⟩ := exists_rep (last_unit_mem (t := t) (G := G)) (List.mem_singleton_self _)
  obtain ⟨y, hy⟩ := exists_repMap w0
  intro U s hs
  have hset := setting_rounds hk hy t
  have htrue := flags_forced hk hy t le_rfl (Fin.last t) le_rfl (root G)
  have hfalse : Forced (rounds (formula t G) k t) y (.flag (Fin.last t) (root G)) false :=
    forced_unit hset last_unit_mem
  have h0 := holds_restrict hset.consistent (Finset.empty_subset U) (holds_of_mem hs)
  obtain ⟨g, hg, -⟩ := holds_extend hset.consistent h0 (by rw [Finset.card_empty]; omega)
    (y (.flag (Fin.last t) (root G)))
  have e1 := htrue _ _ hg (Finset.mem_insert_self _ _)
  have e2 := hfalse _ _ hg (Finset.mem_insert_self _ _)
  rw [e1] at e2
  exact Bool.noConfusion e2

theorem unsatisfiable_formula : Unsatisfiable (formula t G) :=
  unsatisfiable_of_rejectsWithin (rejectsWithin_formula (k := 4) le_rfl)

end Upper

end B0010
