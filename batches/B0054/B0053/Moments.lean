module

public import B0053.Encoding.Formula
public import B0053.Pullback
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0053

variable {t N : ℕ} {G : CycleUnion N}

noncomputable def blockScope (q : Fin (blocks t G).length) : Finset (Fin (numVars t G)) :=
  (Finset.univ : Finset {c // c ∈ blockVars (block t G q)}).image
    fun c => varIndex t G (.inl ⟨q, c⟩)

theorem card_blockScope_le (q : Fin (blocks t G).length) : (blockScope q).card ≤ 3 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_coe]
  exact (blocks_bounded (block_mem q)).card_le

theorem copy_mem_blockScope {q : Fin (blocks t G).length} {c : BaseVar t N}
    (h : c ∈ blockVars (block t G q)) : varIndex t G (.inl ⟨q, c, h⟩) ∈ blockScope q :=
  Finset.mem_image.2 ⟨⟨c, h⟩, Finset.mem_univ _, rfl⟩

noncomputable def blockValue {q : Fin (blocks t G).length} (w : Partial (blockScope q))
    (c : BaseVar t N) : Bool := by
  classical
  exact if h : c ∈ blockVars (block t G q) then valueAt w (varIndex t G (.inl ⟨q, c, h⟩))
    else false

theorem blockValue_eq {q : Fin (blocks t G).length} (w : Partial (blockScope q))
    {c : BaseVar t N} (h : c ∈ blockVars (block t G q)) :
    blockValue w c = valueAt w (varIndex t G (.inl ⟨q, c, h⟩)) := by
  unfold blockValue
  simp [h]

theorem block_sat {q : Fin (blocks t G).length} {w : Partial (blockScope q)}
    (hw : PartialSatisfies (formula t G) (blockScope q) w) :
    ∀ cl ∈ block t G q, ∃ l ∈ cl, blockValue w l.1 = l.2 := by
  intro cl hcl
  have hcov : ∀ l ∈ (cl.filterMap (copyLiteral q)).map (fun l => (varIndex t G l.1, l.2)),
      l.1 ∈ blockScope q := by
    intro l hl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    obtain ⟨l0, -, h, rfl⟩ := mem_filterMap_copy.1 hy
    exact copy_mem_blockScope h
  obtain ⟨l, hl, hs⟩ := hw _ (blockClause_mem hcl) hcov
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
  obtain ⟨l0, hl0, h, rfl⟩ := mem_filterMap_copy.1 hy
  refine ⟨l0, hl0, ?_⟩
  rw [blockValue_eq w h, valueAt_mem _ (copy_mem_blockScope h)]
  exact hs

theorem sat_two {n : ℕ} {F : CNF n} {W : Finset (Fin n)} {w : Partial W}
    (hw : PartialSatisfies F W w) {a b : Fin n × Bool} (hc : [a, b] ∈ F) (ha : a.1 ∈ W)
    (hb : b.1 ∈ W) : valueAt w a.1 = a.2 ∨ valueAt w b.1 = b.2 := by
  have hcov : ∀ l ∈ [a, b], l.1 ∈ W := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    exacts [ha, hb]
  obtain ⟨l, hl, h⟩ := hw _ hc hcov
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · left
    rw [valueAt_mem _ ha]
    exact h
  · right
    rw [valueAt_mem _ hb]
    exact h

structure IntegerSolution (S : Family (numVars t G)) (ρ : System (numVars t G)) : Prop where
  sat : ∀ U s, S U s → PartialSatisfies (formula t G) U s
  supported : Supported S ρ
  compatible : Compatible 3 ρ
  normalized : Normalized ρ

variable {S : Family (numVars t G)} {ρ : System (numVars t G)}

theorem moment_congr (hw : IntegerSolution S ρ) {W : Finset (Fin (numVars t G))} (hW : W.card ≤ 3)
    {x y : Fin (numVars t G)} (hx : x ∈ W) (hy : y ∈ W)
    (h : ∀ w : Partial W, PartialSatisfies (formula t G) W w → valueAt w x = valueAt w y) :
    moment ρ x = moment ρ y := by
  rw [moment_eq_sum hw.compatible hW hx, moment_eq_sum hw.compatible hW hy]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h0 : ρ W w = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [h w (hw.sat W w (hw.supported W w h0))]

theorem moment_equivalenceClauses (hw : IntegerSolution S ρ) (x : Copy t G) :
    moment ρ (varIndex t G (previous x)) = moment ρ (varIndex t G (.inl x)) ∧
      moment ρ (varIndex t G (.inl x)) = moment ρ (varIndex t G (.inr (.inl x))) := by
  let W : Finset (Fin (numVars t G)) := {varIndex t G (previous x), varIndex t G (.inl x),
    varIndex t G (.inr (.inl x))}
  have hW : W.card ≤ 3 := Finset.card_le_three
  have hP : varIndex t G (previous x) ∈ W := by simp [W]
  have hX : varIndex t G (.inl x) ∈ W := by simp [W]
  have hA : varIndex t G (.inr (.inl x)) ∈ W := by simp [W]
  have key : ∀ w : Partial W, PartialSatisfies (formula t G) W w →
      valueAt w (varIndex t G (previous x)) = valueAt w (varIndex t G (.inl x)) ∧
        valueAt w (varIndex t G (.inl x)) = valueAt w (varIndex t G (.inr (.inl x))) := by
    intro w hs
    have h1 := sat_two hs (equivalenceClause_mem x (cl := [(previous x, false), (.inl x, true)])
      (by simp [equivalenceClauses])) hP hX
    have h2 := sat_two hs (equivalenceClause_mem x (cl := [(.inl x, false), (.inr (.inl x), true)])
      (by simp [equivalenceClauses])) hX hA
    have h3 := sat_two hs (equivalenceClause_mem x
      (cl := [(.inr (.inl x), false), (previous x, true)]) (by simp [equivalenceClauses])) hA hP
    revert h1 h2 h3
    cases valueAt w (varIndex t G (previous x)) <;> cases valueAt w (varIndex t G (.inl x)) <;>
      cases valueAt w (varIndex t G (.inr (.inl x))) <;> simp
  exact ⟨moment_congr hw hW hP hX fun w hs => (key w hs).1,
    moment_congr hw hW hX hA fun w hs => (key w hs).2⟩

noncomputable def baseMoment (ρ : System (numVars t G)) (c : BaseVar t N) : ℤ := by
  classical
  exact if h : c ∈ allVars t G then moment ρ (varIndex t G (.inr (.inr ⟨c, h⟩))) else 0

theorem copy_moment (hw : IntegerSolution S ρ) :
    ∀ (m : ℕ) (x : Copy t G), x.1.val = m →
      moment ρ (varIndex t G (.inl x)) = baseMoment ρ x.2.1 ∧
        moment ρ (varIndex t G (.inr (.inl x))) = baseMoment ρ x.2.1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx
    obtain ⟨h1, h2⟩ := moment_equivalenceClauses hw x
    have hp : moment ρ (varIndex t G (previous x)) = baseMoment ρ x.2.1 := by
      by_cases hb : (before x).Nonempty
      · rw [previous_eq_inl hb]
        have hlt := (mem_before.1 ((before x).max'_mem hb)).1
        exact (ih _ (by rw [← hx]; exact hlt) ⟨(before x).max' hb, x.2.1,
          (mem_before.1 ((before x).max'_mem hb)).2⟩ rfl).2
      · rw [previous_eq_inr hb]
        unfold baseMoment
        simp [mem_allVars x]
    exact ⟨h1.symm.trans hp, h2.symm.trans (h1.symm.trans hp)⟩

theorem moment_copy (hw : IntegerSolution S ρ) (x : Copy t G) :
    moment ρ (varIndex t G (.inl x)) = baseMoment ρ x.2.1 :=
  (copy_moment hw _ x rfl).1

noncomputable def litMoment (ρ : System (numVars t G)) (l : BaseVar t N × Bool) : ℤ :=
  if l.2 then baseMoment ρ l.1 else 1 - baseMoment ρ l.1

theorem litMoment_block (hw : IntegerSolution S ρ) {q : Fin (blocks t G).length} {c : BaseVar t N}
    (h : c ∈ blockVars (block t G q)) (b : Bool) :
    litMoment ρ (c, b) = ∑ w : Partial (blockScope q),
      ρ (blockScope q) w * bitValue ℤ (decide (blockValue w c = b)) := by
  have hW := card_blockScope_le q
  have hx := copy_mem_blockScope h
  have hm := mass_eq_one hw.compatible hw.normalized hW
  have hc : baseMoment ρ c = ∑ w : Partial (blockScope q),
      ρ (blockScope q) w * bitValue ℤ (blockValue w c) := by
    rw [← moment_copy hw ⟨q, c, h⟩, moment_eq_sum hw.compatible hW hx]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [blockValue_eq w h]
  unfold mass at hm
  cases b
  · have e : ∀ w : Partial (blockScope q), ρ (blockScope q) w *
        bitValue ℤ (decide (blockValue w c = false)) =
        ρ (blockScope q) w - ρ (blockScope q) w * bitValue ℤ (blockValue w c) := by
      intro w
      cases blockValue w c <;> simp [bitValue]
    show 1 - baseMoment ρ c = _
    rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_sub_distrib, hm, hc]
  · have e : ∀ w : Partial (blockScope q), ρ (blockScope q) w *
        bitValue ℤ (decide (blockValue w c = true)) =
        ρ (blockScope q) w * bitValue ℤ (blockValue w c) := by
      intro w
      cases blockValue w c <;> simp
    show baseMoment ρ c = _
    rw [Finset.sum_congr rfl fun w _ => e w, hc]

theorem litMoment_neg (ρ : System (numVars t G)) (l : BaseVar t N × Bool) :
    litMoment ρ (neg l) = 1 - litMoment ρ l := by
  obtain ⟨c, b⟩ := l
  cases b <;> simp [litMoment, neg]

theorem block_identity (hw : IntegerSolution S ρ) {K : Block t N} (hK : K ∈ blocks t G)
    (L : List (ℤ × (BaseVar t N × Bool))) (d : ℤ) (hL : ∀ x ∈ L, ∃ cl ∈ K, x.2 ∈ cl)
    (hsat : ∀ f : BaseVar t N → Bool, (∀ cl ∈ K, ∃ l ∈ cl, f l.1 = l.2) →
      (L.map fun x => x.1 * bitValue ℤ (decide (f x.2.1 = x.2.2))).sum = d) :
    (L.map fun x => x.1 * litMoment ρ x.2).sum = d := by
  obtain ⟨q, rfl⟩ := exists_block hK
  have hv : ∀ x ∈ L, x.2.1 ∈ blockVars (block t G q) := by
    intro x hx
    obtain ⟨cl, hcl, hm⟩ := hL x hx
    exact mem_blockVars_of_mem hcl hm
  have e1 : (L.map fun x => x.1 * litMoment ρ x.2) = L.map fun x => x.1 *
      ∑ w : Partial (blockScope q),
        ρ (blockScope q) w * bitValue ℤ (decide (blockValue w x.2.1 = x.2.2)) := by
    refine List.map_congr_left fun x hx => ?_
    rw [← litMoment_block hw (hv x hx)]
  rw [e1]
  have e2 : ∀ L' : List (ℤ × (BaseVar t N × Bool)), (L'.map fun x => x.1 *
      ∑ w : Partial (blockScope q),
        ρ (blockScope q) w * bitValue ℤ (decide (blockValue w x.2.1 = x.2.2))).sum =
      ∑ w : Partial (blockScope q), ρ (blockScope q) w *
        (L'.map fun x => x.1 * bitValue ℤ (decide (blockValue w x.2.1 = x.2.2))).sum := by
    intro L'
    induction L' with
    | nil => simp
    | cons x L' ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
  rw [e2]
  have hm := mass_eq_one hw.compatible hw.normalized (card_blockScope_le q)
  unfold mass at hm
  calc ∑ w : Partial (blockScope q), ρ (blockScope q) w *
        (L.map fun x => x.1 * bitValue ℤ (decide (blockValue w x.2.1 = x.2.2))).sum
      = ∑ w : Partial (blockScope q), ρ (blockScope q) w * d := by
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h0 : ρ (blockScope q) w = 0
        · rw [h0, zero_mul, zero_mul]
        · rw [hsat _ (block_sat (hw.sat _ _ (hw.supported _ _ h0)))]
    _ = d := by rw [← Finset.sum_mul, hm, one_mul]

theorem bits_sum (vp sp va sa vb sb : Bool) (h1 : va = !sa ∨ vp = sp) (h2 : vb = !sb ∨ vp = sp)
    (h3 : va = !sa ∨ vb = !sb) (h4 : vp = !sp ∨ va = sa ∨ vb = sb) :
    bitValue ℤ (decide (vp = sp)) =
      bitValue ℤ (decide (va = sa)) + bitValue ℤ (decide (vb = sb)) := by
  revert h1 h2 h3 h4
  cases vp <;> cases sp <;> cases va <;> cases sa <;> cases vb <;> cases sb <;> simp [bitValue]

theorem bits_equal (vp sp va sa : Bool) (h1 : va = !sa ∨ vp = sp) (h2 : vp = !sp ∨ va = sa) :
    bitValue ℤ (decide (vp = sp)) = bitValue ℤ (decide (va = sa)) := by
  revert h1 h2
  cases vp <;> cases sp <;> cases va <;> cases sa <;> simp [bitValue]

theorem litMoment_unit (hw : IntegerSolution S ρ) {l : BaseVar t N × Bool}
    (hK : [[l]] ∈ blocks t G) : litMoment ρ l = 1 := by
  have h := block_identity hw hK [(1, l)] 1 (by simp) (fun f hf => by
    obtain ⟨l', hl', h⟩ := hf [l] (List.mem_singleton_self _)
    simp only [List.mem_singleton] at hl'
    subst hl'
    simp [h, bitValue])
  simpa using h

theorem litMoment_sum (hw : IntegerSolution S ρ) {p a b : BaseVar t N × Bool}
    (hK : (Constraint.sum p a b).clauses ∈ blocks t G) :
    litMoment ρ p = litMoment ρ a + litMoment ρ b := by
  have h := block_identity hw hK [(1, p), (-1, a), (-1, b)] 0
    (by simp [Constraint.clauses]) (fun f hf => by
      have c1 := hf _ (by simp [Constraint.clauses] : [neg a, p] ∈ (Constraint.sum p a b).clauses)
      have c2 := hf _ (by simp [Constraint.clauses] : [neg b, p] ∈ (Constraint.sum p a b).clauses)
      have c3 := hf _ (by simp [Constraint.clauses] :
        [neg a, neg b] ∈ (Constraint.sum p a b).clauses)
      have c4 := hf _ (by simp [Constraint.clauses] :
        [neg p, a, b] ∈ (Constraint.sum p a b).clauses)
      simp only [neg, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left] at c1 c2 c3 c4
      have := bits_sum (f p.1) p.2 (f a.1) a.2 (f b.1) b.2 c1 c2 c3 c4
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      linarith)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  linarith

theorem litMoment_equal (hw : IntegerSolution S ρ) {p a : BaseVar t N × Bool}
    (hK : (Constraint.equal p a).clauses ∈ blocks t G) : litMoment ρ p = litMoment ρ a := by
  have h := block_identity hw hK [(1, p), (-1, a)] 0
    (by simp [Constraint.clauses]) (fun f hf => by
      have c1 := hf _ (by simp [Constraint.clauses] : [neg a, p] ∈ (Constraint.equal p a).clauses)
      have c2 := hf _ (by simp [Constraint.clauses] : [neg p, a] ∈ (Constraint.equal p a).clauses)
      simp only [neg, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left] at c1 c2
      have := bits_equal (f p.1) p.2 (f a.1) a.2 c1 c2
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      linarith)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  linarith

theorem moment_selector (hw : IntegerSolution S ρ) {s f : BaseVar t N}
    (hK : [[(s, false), (f, false)]] ∈ blocks t G)
    (hf : ∀ x : Copy t G, x.2.1 = f → Forces S (varIndex t G (.inl x)) true) :
    baseMoment ρ s = 0 := by
  obtain ⟨q, hq⟩ := exists_block hK
  have hs : s ∈ blockVars (block t G q) := by
    rw [hq]
    exact mem_blockVars.2 ⟨_, List.mem_singleton_self _, _, List.mem_cons_self, rfl⟩
  have hfv : f ∈ blockVars (block t G q) := by
    rw [hq]
    exact mem_blockVars.2 ⟨_, List.mem_singleton_self _, (f, false), by simp, rfl⟩
  have e := litMoment_block hw hs true
  have e' : litMoment ρ (s, true) = baseMoment ρ s := rfl
  rw [← e', e]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases h0 : ρ (blockScope q) w = 0
  · rw [h0, zero_mul]
  · have hS := hw.supported _ _ h0
    have hsat := block_sat (hw.sat _ _ hS) [(s, false), (f, false)] (by rw [hq]; simp)
    have htrue : blockValue w f = true := by
      rw [blockValue_eq w hfv, valueAt_mem _ (copy_mem_blockScope hfv)]
      exact hf ⟨q, f, hfv⟩ rfl _ _ hS _
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, htrue] at hsat
    have hs0 : blockValue w s = false := by simpa using hsat
    simp [hs0, bitValue]

end B0053
