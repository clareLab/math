module

public import B0014.Monotone
public import B0014.Counting

@[expose] public section

namespace B0014

open Finset Filter Topology Statements

variable {n m : ℕ}

theorem refutes_chain {Rep : BoolFun n → Prop} (ax : Fin m → BoolFun n) (N K : ℕ)
    (u v : ℕ → BoolFun n) (hK : 0 < K) (hlast : v (K - 1) = 1)
    (hu : ∀ j < N, (∃ i, u j = ax i) ∨ (Rep (u j) ∧ ∃ i, ∀ x, ax i x = 0 → u j x = 0))
    (hv0 : Rep (v 0) ∧ ∃ j < N, ∀ x, u j x = 0 → v 0 x = 0)
    (hv : ∀ k, k + 1 < K → Rep (v (k + 1)) ∧
      ∃ j < N, ∀ x, v k x = 0 → u j x = 0 → v (k + 1) x = 0) :
    Refutes ax 2 0 Rep := by
  let a : ℕ → BoolFun n := fun i => if h : i < m then ax ⟨i, h⟩ else 0
  let g : ℕ → BoolFun n := fun l =>
    if l < m then a l else if l < m + N then u (l - m) else v (l - m - N)
  have hg1 : ∀ i (h : i < m), g i = ax ⟨i, h⟩ := by
    intro i h
    simp [g, a, h]
  have hg2 : ∀ j, g (m + j) = if m + j < m + N then u j else v (j - N) := by
    intro j
    have h1 : ¬ (m + j < m) := by omega
    have h2 : m + j - m = j := by omega
    simp only [g, h1, h2, ↓reduceIte]
  have hgu : ∀ j < N, g (m + j) = u j := by
    intro j hj
    rw [hg2, ite_eq_left (by omega)]
  have hgv : ∀ k, g (m + N + k) = v k := by
    intro k
    rw [Nat.add_assoc, hg2, ite_eq_right (by omega)]
    congr 1
    omega
  refine ⟨m + N + K - 1, fun l => g l.val, ?_, fun l => ?_⟩
  · show g (m + N + K - 1) = 1
    have h1 : m + N + K - 1 = m + N + (K - 1) := by omega
    rw [h1, hgv, hlast]
  · show (∃ i, g l = ax i) ∨ (Rep (g l) ∧ ∃ (P : Finset (Fin (m + N + K - 1 + 1)))
      (Q : Finset (Fin m)), P.card ≤ 2 ∧ Q.card ≤ 0 ∧ (∀ p ∈ P, p < l) ∧
        ∀ x, (∀ p ∈ P, g p x = 0) → (∀ q ∈ Q, ax q x = 0) → g l x = 0)
    have hlt := l.isLt
    by_cases hl1 : (l : ℕ) < m
    · exact Or.inl ⟨⟨l, hl1⟩, hg1 l hl1⟩
    by_cases hl2 : (l : ℕ) < m + N
    · obtain ⟨j, hj⟩ : ∃ j, (l : ℕ) = m + j := ⟨l - m, by omega⟩
      have hjN : j < N := by omega
      have hgl : g l = u j := by
        rw [hj]
        exact hgu j hjN
      rcases hu j hjN with ⟨i, hi⟩ | ⟨hR, i, hi⟩
      · exact Or.inl ⟨i, hgl.trans hi⟩
      · refine Or.inr ⟨hgl ▸ hR, {⟨i, by omega⟩}, ∅, (card_singleton _).trans_le one_le_two,
          by simp, ?_, ?_⟩
        · intro p hp
          rw [mem_singleton] at hp
          subst hp
          show (i : ℕ) < l
          omega
        · intro x hx _
          rw [hgl]
          refine hi x ?_
          have h1 := hx ⟨i, by omega⟩ (mem_singleton_self _)
          rwa [hg1 i i.isLt] at h1
    · obtain ⟨k, hk⟩ : ∃ k, (l : ℕ) = m + N + k := ⟨l - m - N, by omega⟩
      have hkK : k < K := by omega
      have hgl : g l = v k := by
        rw [hk]
        exact hgv k
      rcases k with _ | k
      · obtain ⟨hR, j, hjN, hj⟩ := hv0
        refine Or.inr ⟨hgl ▸ hR, {⟨m + j, by omega⟩}, ∅,
          (card_singleton _).trans_le one_le_two, by simp, ?_, ?_⟩
        · intro p hp
          rw [mem_singleton] at hp
          subst hp
          show m + j < l
          omega
        · intro x hx _
          rw [hgl]
          refine hj x ?_
          have h1 := hx ⟨m + j, by omega⟩ (mem_singleton_self _)
          rwa [hgu j hjN] at h1
      · obtain ⟨hR, j, hjN, hj⟩ := hv k hkK
        refine Or.inr ⟨hgl ▸ hR, {⟨m + N + k, by omega⟩, ⟨m + j, by omega⟩}, ∅, card_le_two,
          by simp, ?_, ?_⟩
        · intro p hp
          rw [mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl
          · show m + N + k < l
            omega
          · show m + j < l
            omega
        · intro x hx _
          rw [hgl]
          have h1 := hx ⟨m + N + k, by omega⟩ (mem_insert_self _ _)
          have h2 := hx ⟨m + j, by omega⟩ (mem_insert_of_mem (mem_singleton_self _))
          rw [hgv] at h1
          rw [hgu j hjN] at h2
          exact hj x h1 h2

def pointInd (p : Point n) : BoolFun n := ∏ i, clauseAxiom {i} p

theorem pointInd_apply (p x : Point n) : pointInd p x = if x = p then 1 else 0 := by
  rw [pointInd, Finset.prod_apply]
  by_cases h : x = p
  · subst h
    rw [ite_eq_left rfl]
    refine prod_eq_one fun i _ => ?_
    simp [clauseAxiom]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ p i := by
      by_contra hc
      exact h (funext fun i => not_not.1 fun hi => hc ⟨i, hi⟩)
    refine prod_eq_zero (mem_univ i) ?_
    simp [clauseAxiom, hi]

theorem pointInd_injective : Function.Injective (pointInd : Point n → BoolFun n) := by
  intro p q h
  have h1 := congrFun h p
  rw [pointInd_apply, pointInd_apply, ite_eq_left rfl] at h1
  by_contra hpq
  rw [ite_eq_right hpq] at h1
  exact one_ne_zero h1

theorem isProduct_pointInd (p : Point n) : IsProduct 1 (pointInd p) := by
  refine ⟨(univ : Finset (Fin n)).toList.map fun i => clauseAxiom {i} p, ?_, ?_⟩
  · intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hg
    exact (degree_clauseAxiom {i} p).trans_eq (card_singleton i)
  · exact (prod_map_toList _ _).symm

theorem scalarSpan_pointInd (f : BoolFun n) :
    ScalarSpan ((univ : Finset (Point n)).image pointInd) f := by
  refine ⟨fun T => ∑ x, T x * f x, ?_⟩
  rw [sum_image fun p _ q _ h => pointInd_injective h]
  funext x
  rw [Finset.sum_apply]
  simp [pointInd_apply]

theorem refutes_points (ax : Fin m → BoolFun n) (hU : Unsatisfiable ax) :
    Refutes ax 2 0 (ScalarSpan ((univ : Finset (Point n)).image pointInd)) := by
  let e := Fintype.equivFin (Point n)
  let N := Fintype.card (Point n)
  let u : ℕ → BoolFun n := fun j => if h : j < N then pointInd (e.symm ⟨j, h⟩) else 0
  let v : ℕ → BoolFun n := fun k x => if (e x : ℕ) ≤ k then 1 else 0
  have hN : 0 < N := Fintype.card_pos
  have hux : ∀ j (hj : j < N) x, u j x = 0 → (e x : ℕ) ≠ j := by
    intro j hj x hx hex
    have h1 : x = e.symm ⟨j, hj⟩ := by
      rw [Equiv.eq_symm_apply]
      exact Fin.ext hex
    simp only [u, hj, ↓reduceDIte, pointInd_apply, ← h1, ↓reduceIte] at hx
    exact one_ne_zero hx
  have hv : ∀ k x, v k x = 0 → k < (e x : ℕ) := by
    intro k x hx
    by_contra hc
    simp only [v, ite_eq_left (show (e x : ℕ) ≤ k by omega)] at hx
    exact one_ne_zero hx
  have hv' : ∀ k x, k < (e x : ℕ) → v k x = 0 := by
    intro k x hx
    exact ite_eq_right (by omega)
  refine refutes_chain ax N N u v hN ?_ ?_ ⟨scalarSpan_pointInd _, 0, hN, ?_⟩ ?_
  · funext x
    exact ite_eq_left (by have := (e x).isLt; omega)
  · intro j hj
    refine Or.inr ⟨scalarSpan_pointInd _, ?_⟩
    obtain ⟨i, hi⟩ := hU (e.symm ⟨j, hj⟩)
    refine ⟨i, fun x hx => ?_⟩
    simp only [u, hj, ↓reduceDIte, pointInd_apply]
    refine ite_eq_right fun hxe => hi ?_
    rw [← hxe]
    exact hx
  · intro x hx
    exact hv' 0 x (Nat.pos_of_ne_zero (hux 0 hN x hx))
  · intro k hk
    refine ⟨scalarSpan_pointInd _, k + 1, hk, fun x hx1 hx2 => hv' _ x ?_⟩
    have h1 := hv k x hx1
    have h2 := hux (k + 1) hk x hx2
    omega

theorem linearFactorsComplete : LinearFactorsComplete := by
  intro n b m S σ hU
  refine ⟨(univ : Finset (Point n)).image pointInd, ⟨?_, refutes_points _ hU⟩, ?_⟩
  · intro T hT
    obtain ⟨p, _, rfl⟩ := mem_image.1 hT
    exact isProduct_pointInd p
  · calc productCount ((univ : Finset (Point n)).image pointInd)
        ≤ ((univ : Finset (Point n)).image pointInd).card := card_filter_le _ _
      _ ≤ (univ : Finset (Point n)).card := card_image_le
      _ = 2 ^ n := by simp

def axN (ax : Fin m → BoolFun n) (i : ℕ) : BoolFun n := if h : i < m then ax ⟨i, h⟩ else 0

theorem axN_of_lt (ax : Fin m → BoolFun n) {i : ℕ} (h : i < m) : axN ax i = ax ⟨i, h⟩ := by
  simp [axN, h]

theorem degree_axN {d : ℕ} (ax : Fin m → BoolFun n) (hd : ∀ i, degree (ax i) ≤ d) (i : ℕ) :
    degree (axN ax i) ≤ d := by
  unfold axN
  split_ifs
  · exact hd _
  · rw [degree_zero]
    exact Nat.zero_le d

def prefixProd (ax : Fin m → BoolFun n) (k : ℕ) : BoolFun n :=
  ∏ i ∈ range (k + 1), (1 + axN ax i)

theorem prefixProd_apply (ax : Fin m → BoolFun n) (k : ℕ) (x : Point n) :
    prefixProd ax k x = ∏ i ∈ range (k + 1), (1 + axN ax i x) := by
  rw [prefixProd, Finset.prod_apply]
  rfl

theorem isProduct_prefixProd {d : ℕ} (ax : Fin m → BoolFun n) (hd : ∀ i, degree (ax i) ≤ d)
    (k : ℕ) : IsProduct d (prefixProd ax k) := by
  refine ⟨(range (k + 1)).toList.map fun i => 1 + axN ax i, ?_, (prod_map_toList _ _).symm⟩
  intro g hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hg
  have h1 : degree (1 : BoolFun n) = 0 := degree_const 1
  refine (degree_add_le _ _).trans (max_le ?_ (degree_axN ax hd i))
  rw [h1]
  exact Nat.zero_le d

theorem scalarSpan_add {products : Finset (BoolFun n)} {f g : BoolFun n}
    (hf : ScalarSpan products f) (hg : ScalarSpan products g) : ScalarSpan products (f + g) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨c', hc'⟩ := hg
  refine ⟨c + c', ?_⟩
  rw [hc, hc', ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [Pi.add_apply, add_smul]

theorem scalarSpan_of_mem {products : Finset (BoolFun n)} {T : BoolFun n} (hT : T ∈ products) :
    ScalarSpan products T := by
  refine ⟨fun T' => if T' = T then 1 else 0, ?_⟩
  simp [ite_smul, hT]

theorem refutes_prefix (ax : Fin m → BoolFun n) (hU : Unsatisfiable ax) (hm : 0 < m) :
    Refutes ax 2 0 (ScalarSpan (insert 1 ((range m).image (prefixProd ax)))) := by
  have hRep : ∀ k < m, ScalarSpan (insert 1 ((range m).image (prefixProd ax)))
      (1 + prefixProd ax k) := fun k hk =>
    scalarSpan_add (scalarSpan_of_mem (mem_insert_self _ _))
      (scalarSpan_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_range.2 hk))))
  refine refutes_chain ax m m (axN ax) (fun k => 1 + prefixProd ax k) hm ?_ ?_
    ⟨hRep 0 hm, 0, hm, ?_⟩ ?_
  · funext x
    obtain ⟨i, hi⟩ := hU x
    have h1 : prefixProd ax (m - 1) x = 0 := by
      rw [prefixProd_apply]
      refine prod_eq_zero (i := (i : ℕ)) (mem_range.2 (by omega)) ?_
      rw [axN_of_lt ax i.isLt, zmod_two_eq_one_of_ne_zero _ hi]
      decide
    show 1 + prefixProd ax (m - 1) x = 1
    rw [h1, add_zero]
  · intro j hj
    exact Or.inl ⟨⟨j, hj⟩, axN_of_lt ax hj⟩
  · intro x hx
    show 1 + prefixProd ax 0 x = 0
    rw [prefixProd_apply, prod_range_one, hx]
    decide
  · intro k hk
    refine ⟨hRep (k + 1) hk, k + 1, hk, fun x hx1 hx2 => ?_⟩
    have h1 : prefixProd ax k x = 1 := zmod_two_eq_one_of_one_add _ hx1
    show 1 + prefixProd ax (k + 1) x = 0
    rw [prefixProd_apply, prod_range_succ, ← prefixProd_apply, h1, hx2]
    decide

theorem prefix_refutation (ax : Fin m → BoolFun n) (hU : Unsatisfiable ax) (d : ℕ)
    (hd : ∀ i, degree (ax i) ≤ d) :
    ∃ products : Finset (BoolFun n),
      ScalarSpanRefutation ax d products ∧ productCount products ≤ m := by
  have hm : 0 < m := by
    rcases m with _ | m
    · obtain ⟨i, _⟩ := hU fun _ => false
      exact i.elim0
    · exact Nat.succ_pos m
  refine ⟨insert 1 ((range m).image (prefixProd ax)), ⟨?_, refutes_prefix ax hU hm⟩, ?_⟩
  · intro T hT
    rcases mem_insert.1 hT with rfl | hT
    · exact ⟨[], by simp, by simp⟩
    · obtain ⟨k, _, rfl⟩ := mem_image.1 hT
      exact isProduct_prefixProd ax hd k
  · have hz : prefixProd ax (m - 1) = 0 := by
      funext x
      obtain ⟨i, hi⟩ := hU x
      rw [prefixProd_apply]
      refine prod_eq_zero (i := (i : ℕ)) (mem_range.2 (by omega)) ?_
      rw [axN_of_lt ax i.isLt, zmod_two_eq_one_of_ne_zero _ hi]
      decide
    have hsub : (insert 1 ((range m).image (prefixProd ax))).filter (fun T => T ≠ 0) ⊆
        insert 1 ((range (m - 1)).image (prefixProd ax)) := by
      intro T hT
      rw [mem_filter, mem_insert] at hT
      obtain ⟨hT | hT, hT0⟩ := hT
      · rw [hT]
        exact mem_insert_self _ _
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 hT
        have hk' : k ≠ m - 1 := by
          rintro rfl
          exact hT0 hz
        exact mem_insert_of_mem (mem_image_of_mem _ (mem_range.2 (by rw [mem_range] at hk; omega)))
    calc productCount (insert 1 ((range m).image (prefixProd ax)))
        ≤ (insert 1 ((range (m - 1)).image (prefixProd ax))).card := card_le_card hsub
      _ ≤ ((range (m - 1)).image (prefixProd ax)).card + 1 := card_insert_le _ _
      _ ≤ (range (m - 1)).card + 1 := Nat.add_le_add_right card_image_le 1
      _ = m := by rw [card_range]; omega

theorem widthFactorsShort : WidthFactorsShort := by
  intro n b m S σ hU
  exact prefix_refutation (axioms S σ) hU b fun i => (degree_clauseAxiom _ _).trans_eq (S i).2

theorem card_agree (s : Finset (Fin n)) (x : Point n) :
    (univ.filter fun w : Point n => ∀ v ∈ s, x v = w v).card = 2 ^ (n - s.card) := by
  have h : (univ.filter fun w : Point n => ∀ v ∈ s, x v = w v) =
      Fintype.piFinset fun v => if v ∈ s then {x v} else univ := by
    ext w
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hw v
      by_cases hv : v ∈ s
      · rw [ite_eq_left hv]
        exact mem_singleton.2 (hw v hv).symm
      · rw [ite_eq_right hv]
        exact mem_univ _
    · intro hw v hv
      have h1 := hw v
      rw [ite_eq_left hv] at h1
      exact (mem_singleton.1 h1).symm
  have h2 : (univ.filter fun v : Fin n => v ∉ s).card = n - s.card := by
    have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun v => v ∈ s)
    have h4 : (univ.filter fun v : Fin n => v ∈ s) = s := by
      ext v
      simp
    rw [h4, card_univ, Fintype.card_fin] at h3
    omega
  have h5 : ∀ v, (if v ∈ s then ({x v} : Finset Bool) else univ).card =
      if v ∈ s then 1 else 2 := by
    intro v
    split_ifs <;> simp
  rw [h, Fintype.card_piFinset, prod_congr rfl fun v _ => h5 v, prod_ite, prod_const_one,
    prod_const, one_mul, h2]

theorem card_avoid (s : Finset (Fin n)) (hs : s.card ≤ n) (x : Point n) :
    ((univ.filter fun w : Point n => ¬ ∀ v ∈ s, x v = w v).card : ℝ) =
      2 ^ n * (1 - 1 / 2 ^ s.card) := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Point n)))
    (fun w => ∀ v ∈ s, x v = w v)
  rw [card_agree, card_univ] at h1
  have h2 : Fintype.card (Point n) = 2 ^ (n - s.card) * 2 ^ s.card := by
    rw [← pow_add, Nat.sub_add_cancel hs]
    simp
  rw [h2] at h1
  have h3 : ((2 ^ (n - s.card) : ℕ) : ℝ) + (univ.filter fun w : Point n =>
      ¬ ∀ v ∈ s, x v = w v).card = 2 ^ (n - s.card) * 2 ^ s.card := by
    exact_mod_cast h1
  have h4 : (2 : ℝ) ^ n = 2 ^ (n - s.card) * 2 ^ s.card := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  have h5 : (0 : ℝ) < 2 ^ s.card := by positivity
  rw [h4, mul_sub, mul_one, mul_assoc, mul_one_div_cancel h5.ne', mul_one]
  push_cast at h3
  linarith

theorem card_sat_point {b : ℕ} (hb : b ≤ n) (x : Point n) :
    ((univ.filter fun p : Scopes n b m × Signing n m => ∀ i, axioms p.1 p.2 i x = 0).card : ℝ) =
      Fintype.card (Scopes n b m) * (2 ^ n * (1 - 1 / 2 ^ b)) ^ m := by
  have h1 : ∀ S : Scopes n b m, (univ.filter fun σ : Signing n m => ∀ i, axioms S σ i x = 0) =
      Fintype.piFinset fun i => univ.filter fun w : Point n => ¬ ∀ v ∈ (S i).1, x v = w v := by
    intro S
    ext σ
    simp [Fintype.mem_piFinset, axioms, clauseAxiom]
  have h2 : ∀ S : Scopes n b m,
      ((univ.filter fun σ : Signing n m => ∀ i, axioms S σ i x = 0).card : ℝ) =
        (2 ^ n * (1 - 1 / 2 ^ b)) ^ m := by
    intro S
    rw [h1, Fintype.card_piFinset, Nat.cast_prod]
    have h3 : ∀ i, (((univ.filter fun w : Point n => ¬ ∀ v ∈ (S i).1, x v = w v).card : ℕ) : ℝ)
        = 2 ^ n * (1 - 1 / 2 ^ b) := by
      intro i
      rw [card_avoid (S i).1 ((S i).2.trans_le hb) x, (S i).2]
    rw [prod_congr rfl fun i _ => h3 i, prod_const, card_univ, Fintype.card_fin]
  rw [card_filter, Fintype.sum_prod_type, Nat.cast_sum]
  have h4 : ∀ S : Scopes n b m, ((∑ σ : Signing n m,
      if ∀ i, axioms (S, σ).1 (S, σ).2 i x = 0 then 1 else 0 : ℕ) : ℝ) =
        (2 ^ n * (1 - 1 / 2 ^ b)) ^ m := by
    intro S
    rw [← h2 S, card_filter]
  rw [sum_congr rfl fun S _ => h4 S, sum_const, card_univ, nsmul_eq_mul]

theorem card_satisfiable_le {b : ℕ} (hb : b ≤ n) :
    (Nat.card {p : Scopes n b m × Signing n m // ¬ Unsatisfiable (axioms p.1 p.2)} : ℝ) ≤
      2 ^ n * (1 - 1 / 2 ^ b) ^ m * Nat.card (Scopes n b m × Signing n m) := by
  classical
  rw [natCard_subtype_eq]
  have hsub : (univ.filter fun p : Scopes n b m × Signing n m =>
      ¬ Unsatisfiable (axioms p.1 p.2)) ⊆ univ.biUnion fun x : Point n =>
        univ.filter fun p : Scopes n b m × Signing n m => ∀ i, axioms p.1 p.2 i x = 0 := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨x, hx⟩ : ∃ x, ∀ i, axioms p.1 p.2 i x = 0 := by
      by_contra hc
      exact hp.2 fun y => not_forall.1 fun hy => hc ⟨y, hy⟩
    exact mem_biUnion.2 ⟨x, mem_univ _, mem_filter.2 ⟨mem_univ _, hx⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 : ((univ.filter fun p : Scopes n b m × Signing n m =>
      ¬ Unsatisfiable (axioms p.1 p.2)).card : ℝ) ≤ ∑ x : Point n,
        ((univ.filter fun p : Scopes n b m × Signing n m =>
          ∀ i, axioms p.1 p.2 i x = 0).card : ℝ) := by
    exact_mod_cast h1
  rw [sum_congr rfl fun x _ => card_sat_point hb x, sum_const, card_univ, nsmul_eq_mul] at h2
  refine h2.trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_prod]
  have h3 : Fintype.card (Signing n m) = (2 ^ n) ^ m := by simp
  have h4 : Fintype.card (Point n) = 2 ^ n := by simp
  rw [h3, h4, mul_pow]
  push_cast
  ring

theorem randomUnsatisfiable : RandomUnsatisfiable := by
  intro b _ α hα
  set q : ℝ := 1 - 1 / 2 ^ b with hq
  have hq0 : 0 < q := by
    have h1 : (1 : ℝ) < 2 ^ b := one_lt_pow₀ one_lt_two (by omega)
    rw [hq, sub_pos, div_lt_one (by positivity)]
    exact h1
  have hq1 : q < 1 := by
    rw [hq, sub_lt_self_iff]
    positivity
  have hlq : Real.log q < 0 := Real.log_neg hq0 hq1
  set κ : ℝ := Real.log 2 + α * Real.log q with hκdef
  have hκ : κ < 0 := by
    have h1 := (div_lt_iff₀ (neg_pos.2 hlq)).1 hα
    rw [hκdef]
    linarith
  refine withHighProb_of_bad (fun n => Real.exp (-Real.log q) * Real.exp (κ * n)) ?_ ?_
  · have h1 : Tendsto (fun n : ℕ => κ * (n : ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hκ
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (Real.exp (-Real.log q))
    rw [mul_zero] at h2
    exact h2
  · filter_upwards [eventually_ge_atTop b] with n hn
    refine (card_satisfiable_le hn).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h1 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
    have h2 : q ^ clauseCount α n = Real.exp (clauseCount α n * Real.log q) := by
      rw [Real.exp_nat_mul, Real.exp_log hq0]
    have h3 : α * n < clauseCount α n + 1 := Nat.lt_floor_add_one _
    rw [h1, h2, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hκdef]
    nlinarith [mul_pos (sub_pos.2 h3) (neg_pos.2 hlq)]

end B0014
