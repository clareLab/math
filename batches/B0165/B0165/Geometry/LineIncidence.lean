module

public import B0165.Geometry.BinaryForms
public import B0165.Information.Uniform

@[expose] public section

namespace B0165

open Finset

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

def lineParameter (l : Option K × K) (p : K × K) : K :=
  match l.1 with
  | none => p.2
  | some _ => p.1

omit [Fintype K] [DecidableEq K] [CharP K 2] in
theorem lineParameter_linePoint (l : Option K × K) (t : K) :
    lineParameter l (linePoint l t) = t := by
  rcases l with ⟨_ | a, c⟩ <;> rfl

omit [Fintype K] [DecidableEq K] [CharP K 2] in
theorem linePoint_injective (l : Option K × K) : Function.Injective (linePoint l) := by
  intro t t' h
  have := congrArg (lineParameter l) h
  rwa [lineParameter_linePoint, lineParameter_linePoint] at this

def OnLine (p : K × K) (l : Option K × K) : Prop := linePoint l (lineParameter l p) = p

omit [Fintype K] [DecidableEq K] [CharP K 2] in
theorem onLine_iff (p : K × K) (l : Option K × K) : OnLine p l ↔ ∃ t, linePoint l t = p := by
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨t, rfl⟩
    unfold OnLine
    rw [lineParameter_linePoint]

omit [Fintype K] [DecidableEq K] [CharP K 2] in
theorem onLine_none (p : K × K) (c : K) : OnLine p (none, c) ↔ p.1 = c := by
  unfold OnLine linePoint lineParameter
  simp only [Prod.ext_iff]
  constructor
  · exact fun h => h.1.symm
  · exact fun h => ⟨h.symm, trivial⟩

omit [Fintype K] [DecidableEq K] [CharP K 2] in
theorem onLine_some (p : K × K) (a c : K) : OnLine p (some a, c) ↔ p.2 = a * p.1 + c := by
  unfold OnLine linePoint lineParameter
  simp only [Prod.ext_iff]
  constructor
  · exact fun h => h.2.symm
  · exact fun h => ⟨trivial, h.symm⟩

omit [Fintype K] [DecidableEq K] [CharP K 2] in
theorem linePoint_onLine (l : Option K × K) (t : K) : OnLine (linePoint l t) l :=
  (onLine_iff _ _).2 ⟨t, rfl⟩

omit [Fintype K] [DecidableEq K] [CharP K 2] in
theorem lineIncidence_iff (p : K × K) (r : LineHyperplane K) :
    lineIncidence p r ↔ OnLine p r.1 ∧ r.2.1.1 (lineParameter r.1 p) = r.2.2 := by
  constructor
  · rintro ⟨t, rfl, hi⟩
    exact ⟨linePoint_onLine _ _, by rw [lineParameter_linePoint]; exact hi⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, h2⟩

omit [Fintype K] [DecidableEq K] [CharP K 2] in
theorem onLine_unique {p p' : K × K} (h : p ≠ p') {l l' : Option K × K} (h1 : OnLine p l)
    (h2 : OnLine p' l) (h3 : OnLine p l') (h4 : OnLine p' l') : l = l' := by
  rcases l with ⟨_ | a, c⟩ <;> rcases l' with ⟨_ | a', c'⟩
  · rw [onLine_none] at h1 h3
    rw [← h1, ← h3]
  · exfalso
    rw [onLine_none] at h1 h2
    rw [onLine_some] at h3 h4
    exact h (Prod.ext (h1.trans h2.symm) (by rw [h3, h4, h1, h2]))
  · exfalso
    rw [onLine_none] at h3 h4
    rw [onLine_some] at h1 h2
    exact h (Prod.ext (h3.trans h4.symm) (by rw [h1, h2, h3, h4]))
  · rw [onLine_some] at h1 h2 h3 h4
    by_cases hx : p.1 = p'.1
    · exact absurd (Prod.ext hx (by rw [h1, h2, hx])) h
    · have hd : p.1 - p'.1 ≠ 0 := sub_ne_zero.2 hx
      have ha : a = a' := by
        have e : (a - a') * (p.1 - p'.1) = 0 := by linear_combination h3 - h4 - h1 + h2
        rcases mul_eq_zero.1 e with e1 | e1
        · exact sub_eq_zero.1 e1
        · exact absurd e1 hd
      subst ha
      have hc : c = c' := by linear_combination h3 - h1
      rw [hc]

omit [Fintype K] [DecidableEq K] [CharP K 2] in
theorem exists_onLine (p p' : K × K) : ∃ l, OnLine p l ∧ OnLine p' l := by
  by_cases hx : p.1 = p'.1
  · exact ⟨(none, p.1), (onLine_none _ _).2 rfl, (onLine_none _ _).2 hx.symm⟩
  · have hd : p'.1 - p.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    refine ⟨(some ((p'.2 - p.2) / (p'.1 - p.1)), p.2 - (p'.2 - p.2) / (p'.1 - p.1) * p.1),
      (onLine_some _ _ _).2 (by ring), (onLine_some _ _ _).2 ?_⟩
    field_simp
    ring

def lineThrough (p : K × K) : Option K → Option K × K
  | none => (none, p.1)
  | some a => (some a, p.2 - a * p.1)

open Classical in
omit [DecidableEq K] [CharP K 2] in
theorem card_lines_through (p : K × K) :
    (univ.filter (OnLine p)).card = Fintype.card K + 1 := by
  rw [← Fintype.card_option]
  rw [← card_univ]
  refine card_nbij' (fun l => l.1) (lineThrough p) ?_ ?_ ?_ ?_
  · intro _ _
    simp
  · intro o _
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rcases o with _ | a
    · exact (onLine_none _ _).2 rfl
    · exact (onLine_some _ _ _).2 (by ring)
  · intro l hl
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hl
    rcases l with ⟨_ | a, c⟩
    · rw [onLine_none] at hl
      simp [lineThrough, hl]
    · rw [onLine_some] at hl
      simp only [lineThrough, Prod.mk.injEq, true_and]
      rw [hl]
      ring
  · intro o _
    rcases o with _ | a <;> rfl

omit [Fintype K] [DecidableEq K] in
theorem add_ne_zero_of_ne {t t' : K} (h : t ≠ t') : t + t' ≠ 0 := by
  intro h0
  apply h
  rw [← add_add_cancel_char_two t t', h0, zero_add]

open Classical in
theorem degree_point (p : K × K) :
    (univ.filter (lineIncidence p)).card = Fintype.card K ^ 2 - 1 := by
  have h : (univ.filter (lineIncidence p)).card =
      ((univ.filter (OnLine p)) ×ˢ (univ : Finset {φ : K → ZMod 2 // IsBinaryForm φ})).card := by
    refine card_nbij' (fun r => (r.1, r.2.1)) (fun q => (q.1, q.2, q.2.1 (lineParameter q.1 p)))
      ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr
      simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
        coe_univ, Set.mem_univ, and_true]
      exact ((lineIncidence_iff _ _).1 hr).1
    · intro q hq
      simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
        coe_univ, Set.mem_univ, and_true] at hq
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact (lineIncidence_iff _ _).2 ⟨hq, rfl⟩
    · intro r hr
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr
      have := ((lineIncidence_iff _ _).1 hr).2
      rcases r with ⟨l, φ, i⟩
      simp only at this ⊢
      rw [this]
    · intro q _
      rfl
  rw [h, card_product, card_lines_through, card_univ, card_binaryForms]
  have hQ : 1 ≤ Fintype.card K := Fintype.card_pos
  zify [hQ, Nat.one_le_pow 2 _ hQ]
  ring

open Classical in
omit [DecidableEq K] in
theorem degree_hyperplane (r : LineHyperplane K) :
    (univ.filter fun p => lineIncidence p r).card = Fintype.card K / 2 := by
  rw [← card_fiber_binaryForm r.2.1 r.2.2]
  refine card_nbij' (fun p => lineParameter r.1 p) (fun t => linePoint r.1 t) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    exact ((lineIncidence_iff _ _).1 hp).2
  · intro t ht
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    exact ⟨t, rfl, ht⟩
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    exact ((lineIncidence_iff _ _).1 hp).1
  · intro t _
    exact lineParameter_linePoint _ _

theorem isBiregular_lineIncidence :
    IsBiregular (lineIncidence (K := K)) (Fintype.card K ^ 2 - 1) (Fintype.card K / 2) :=
  ⟨degree_point, degree_hyperplane⟩

open Classical in
theorem codegree_points {p p' : K × K} (h : p ≠ p') :
    (univ.filter fun r => lineIncidence p r ∧ lineIncidence p' r).card =
      Fintype.card K / 2 - 1 := by
  obtain ⟨l₀, h₀, h₀'⟩ := exists_onLine p p'
  have htt : lineParameter l₀ p ≠ lineParameter l₀ p' := by
    intro he
    apply h
    rw [← h₀, ← h₀', he]
  rw [← card_binaryForms_vanishing (add_ne_zero_of_ne htt)]
  refine card_nbij' (fun r => r.2.1) (fun φ => (l₀, φ, φ.1 (lineParameter l₀ p))) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
    obtain ⟨h1, h2⟩ := (lineIncidence_iff _ _).1 hr.1
    obtain ⟨h3, h4⟩ := (lineIncidence_iff _ _).1 hr.2
    have hl : r.1 = l₀ := onLine_unique h h1 h3 h₀ h₀'
    rw [hl] at h2 h4
    rw [r.2.1.2.1, h2, h4, zmod_two_add_self]
  · intro φ hφ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hφ ⊢
    refine ⟨(lineIncidence_iff _ _).2 ⟨h₀, rfl⟩, (lineIncidence_iff _ _).2 ⟨h₀', ?_⟩⟩
    simp only
    rw [φ.2.1] at hφ
    have := congrArg (· + φ.1 (lineParameter l₀ p')) hφ
    simp only [add_assoc, zmod_two_add_self, add_zero, zero_add] at this
    exact this.symm
  · intro r hr
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr
    obtain ⟨h1, h2⟩ := (lineIncidence_iff _ _).1 hr.1
    obtain ⟨h3, _⟩ := (lineIncidence_iff _ _).1 hr.2
    have hl : r.1 = l₀ := onLine_unique h h1 h3 h₀ h₀'
    rcases r with ⟨l, φ, i⟩
    simp only at hl h2 ⊢
    subst hl
    rw [h2]
  · intro φ _
    rfl

open Classical in
theorem card_edges_on_line (l : Option K × K) :
    (univ.filter fun q : (K × K) × LineHyperplane K =>
      lineIncidence q.1 q.2 ∧ q.2.1 = l).card = (Fintype.card K - 1) * Fintype.card K := by
  have h : (univ.filter fun q : (K × K) × LineHyperplane K =>
      lineIncidence q.1 q.2 ∧ q.2.1 = l).card =
      ((univ : Finset {φ : K → ZMod 2 // IsBinaryForm φ}) ×ˢ (univ : Finset K)).card := by
    refine card_nbij' (fun q => (q.2.2.1, lineParameter l q.1))
      (fun u => (linePoint l u.2, (l, u.1, u.1.1 u.2))) ?_ ?_ ?_ ?_
    · intro _ _
      simp
    · intro u _
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨⟨u.2, rfl, rfl⟩, trivial⟩
    · intro q hq
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq
      obtain ⟨h1, h2⟩ := (lineIncidence_iff _ _).1 hq.1
      rcases q with ⟨x, ⟨l', φ, i⟩⟩
      simp only at hq h1 h2 ⊢
      obtain rfl := hq.2
      rw [h1, h2]
    · intro u _
      simp only [lineParameter_linePoint]
  rw [h, card_product, card_univ, card_univ, card_binaryForms]

open Classical in
theorem card_edges_point_line {x : K × K} {l : Option K × K} (hx : OnLine x l) :
    (univ.filter fun q : (K × K) × LineHyperplane K =>
      lineIncidence q.1 q.2 ∧ (q.1, q.2.1) = (x, l)).card = Fintype.card K - 1 := by
  rw [← card_binaryForms, ← card_univ]
  refine card_nbij' (fun q => q.2.2.1) (fun φ => (x, (l, φ, φ.1 (lineParameter l x)))) ?_ ?_ ?_ ?_
  · intro _ _
    simp
  · intro φ _
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨(lineIncidence_iff _ _).2 ⟨hx, rfl⟩, trivial⟩
  · intro q hq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq] at hq
    obtain ⟨h1, h2⟩ := (lineIncidence_iff _ _).1 hq.1
    rcases q with ⟨x', ⟨l', φ, i⟩⟩
    simp only at hq h1 h2 ⊢
    obtain ⟨rfl, rfl⟩ := hq.2
    rw [h2]
  · intro φ _
    rfl

omit [Field K] [DecidableEq K] [CharP K 2] in
theorem card_points : Fintype.card (K × K) = Fintype.card K ^ 2 := by
  rw [Fintype.card_prod, sq]

theorem card_lineHyperplane :
    Fintype.card (LineHyperplane K) =
      (Fintype.card K + 1) * Fintype.card K * ((Fintype.card K - 1) * 2) := by
  simp only [Fintype.card_prod, Fintype.card_option, card_binaryForms, ZMod.card]

end

end B0165
