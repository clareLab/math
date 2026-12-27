module

public import B0152.Gluing.Height

@[expose] public section

namespace B0152

open B0073 Finset

namespace GluingData

variable {G : GluingData} {height : ∀ i, (G.layer i).V → ℕ} {L g Δ₀ : ℕ}

def IsPartialInjective (τ : G.Stage) : Prop :=
  ∀ i m m' y, τ i m = some y → τ i m' = some y → m = m'

def demandEdgeOf : G.Edge → G.Edge
  | .inr ⟨i, _, x, d, _⟩ => .inl ⟨i, x, .inr d⟩
  | s => s

def attachmentBit : G.Edge → Bool
  | .inr ⟨_, _, _, _, b⟩ => b
  | .inl _ => false

def attachmentEdge (τ : G.Stage) (i : G.I) (m : Fin G.sessions) (b : Bool) : Option G.Edge :=
  (τ i m).map fun y => .inr ⟨i, m, y.1, y.2, b⟩

namespace Admissible

variable (hA : G.Admissible height L g Δ₀)
include hA

open Classical in
theorem card_baseSource_le (z : G.Vertex) :
    (univ.filter fun m => baseSource m = z).card ≤ Δ₀ := by
  by_cases hz : z = .inl ()
  · refine le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun m _ hm => ?_)))
      (Nat.zero_le _)
    rw [hz] at hm
    exact hA.src_ne_hub _ _ (copy_eq_hub_iff.1 hm)
  · refine le_trans (card_le_card_of_injOn (fun m => (.inl ⟨G.base, (G.baseDemand m).1,
      .inr (G.baseDemand m).2⟩ : G.Edge)) (fun m hm => ?_) (fun m _ m' _ h => ?_))
      (hA.card_layerEdge_le z hz)
    · have hm' := (mem_filter.1 (mem_coe.1 hm)).2
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, rfl, Or.inl hm'⟩)
    · simp only [Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, Sum.inr.injEq,
        true_and] at h
      exact hA.base_injective (Prod.ext h.1 h.2)

open Classical in
theorem card_baseTarget_le (z : G.Vertex) :
    (univ.filter fun m => baseTarget m = z).card ≤ Δ₀ := by
  by_cases hz : z = .inl ()
  · refine le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun m _ hm => ?_)))
      (Nat.zero_le _)
    rw [hz] at hm
    exact hA.snk_ne_hub _ _ (copy_eq_hub_iff.1 hm)
  · refine le_trans (card_le_card_of_injOn (fun m => (.inl ⟨G.base, (G.baseDemand m).1,
      .inr (G.baseDemand m).2⟩ : G.Edge)) (fun m hm => ?_) (fun m _ m' _ h => ?_))
      (hA.card_layerEdge_le z hz)
    · have hm' := (mem_filter.1 (mem_coe.1 hm)).2
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, rfl, Or.inr hm'⟩)
    · simp only [Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, Sum.inr.injEq,
        true_and] at h
      exact hA.base_injective (Prod.ext h.1 h.2)

open Classical in
theorem card_attachment_layer_le {τ : G.Stage} (hτ : IsPartialInjective τ) (z : G.Vertex)
    (hz : z ≠ .inl ()) :
    (univ.filter fun s : G.Edge => s ∈ present τ ∧ s.isRight ∧ (edgeEnds s).2 = z).card ≤
      2 * Δ₀ := by
  calc _ ≤ ((univ.filter fun s : G.Edge => s.isLeft ∧
          ((edgeEnds s).1 = z ∨ (edgeEnds s).2 = z)) ×ˢ (univ : Finset Bool)).card := by
        refine card_le_card_of_injOn (fun s => (demandEdgeOf s, attachmentBit s))
          (fun s hs => ?_) (fun s hs s' hs' h => ?_)
        · obtain ⟨-, hr, he⟩ := (mem_filter.1 (mem_coe.1 hs)).2
          rcases s with ⟨i, x, a⟩ | ⟨i, m, x, d, b⟩
          · simp at hr
          · refine mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, ?_⟩, mem_univ _⟩)
            cases b
            · exact Or.inr he
            · exact Or.inl he
        · obtain ⟨hp, hr, -⟩ := (mem_filter.1 (mem_coe.1 hs)).2
          obtain ⟨hp', hr', -⟩ := (mem_filter.1 (mem_coe.1 hs')).2
          rcases s with ⟨i, x, a⟩ | ⟨i, m, x, d, b⟩
          · simp at hr
          rcases s' with ⟨i', x', a'⟩ | ⟨i', m', x', d', b'⟩
          · simp at hr'
          simp only [demandEdgeOf, attachmentBit, Prod.mk.injEq, Sum.inl.injEq,
            Sigma.mk.inj_iff] at h
          obtain ⟨⟨rfl, h⟩, rfl⟩ := h
          simp only [heq_eq_eq, Prod.mk.injEq, Sum.inr.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have : m = m' := hτ i m m' (x, d) hp hp'
          subst this
          rfl
    _ = _ := by rw [card_product, card_univ, Fintype.card_bool]
    _ ≤ 2 * Δ₀ := by
        have := hA.card_layerEdge_le z hz
        omega

open Classical in
theorem card_attachment_base_le (τ : G.Stage) (z : G.Vertex) :
    (univ.filter fun s : G.Edge => s ∈ present τ ∧ s.isRight ∧ (edgeEnds s).1 = z).card ≤
      2 * (Δ₀ * Fintype.card G.I) := by
  have hsub : (univ.filter fun s : G.Edge => s ∈ present τ ∧ s.isRight ∧ (edgeEnds s).1 = z) ⊆
      ((univ.filter fun m => baseSource m = z) ×ˢ (univ : Finset G.I)).biUnion
        (fun p => (attachmentEdge τ p.2 p.1 true).toFinset) ∪
      ((univ.filter fun m => baseTarget m = z) ×ˢ (univ : Finset G.I)).biUnion
        (fun p => (attachmentEdge τ p.2 p.1 false).toFinset) := by
    intro s hs
    obtain ⟨hp, hr, he⟩ := (mem_filter.1 hs).2
    rcases s with ⟨i, x, a⟩ | ⟨i, m, x, d, b⟩
    · simp at hr
    · have hp' : τ i m = some (x, d) := hp
      cases b
      · refine mem_union_right _ (mem_biUnion.2 ⟨(m, i), mem_product.2
          ⟨mem_filter.2 ⟨mem_univ _, he⟩, mem_univ _⟩, ?_⟩)
        simp [attachmentEdge, hp']
      · refine mem_union_left _ (mem_biUnion.2 ⟨(m, i), mem_product.2
          ⟨mem_filter.2 ⟨mem_univ _, he⟩, mem_univ _⟩, ?_⟩)
        simp [attachmentEdge, hp']
  have hcard : ∀ (F : Finset (Fin G.sessions)) (b : Bool),
      ((F ×ˢ (univ : Finset G.I)).biUnion
        (fun p => (attachmentEdge τ p.2 p.1 b).toFinset)).card ≤ F.card * Fintype.card G.I := by
    intro F b
    refine card_biUnion_le.trans ?_
    calc _ ≤ ∑ _p ∈ F ×ˢ (univ : Finset G.I), 1 := sum_le_sum fun p _ => by
            cases attachmentEdge τ p.2 p.1 b <;> simp
      _ = _ := by simp [card_product]
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ (univ.filter fun m => baseSource m = z).card * Fintype.card G.I +
        (univ.filter fun m => baseTarget m = z).card * Fintype.card G.I :=
        add_le_add (hcard _ _) (hcard _ _)
    _ ≤ Δ₀ * Fintype.card G.I + Δ₀ * Fintype.card G.I :=
        add_le_add (Nat.mul_le_mul_right _ (hA.card_baseSource_le z))
          (Nat.mul_le_mul_right _ (hA.card_baseTarget_le z))
    _ = _ := by ring

open Classical in
theorem card_neighborSet_hubFree_le {τ : G.Stage} (hτ : IsPartialInjective τ) (z : G.Vertex) :
    (neighborSet edgeEnds (hubFree τ) z).card ≤ Δ₀ * (2 * Fintype.card G.I + 3) := by
  by_cases hz : z = .inl ()
  · refine (card_neighborSet_le edgeEnds (hubFree τ) z ∅ fun a ha he => ?_).trans (by simp)
    exfalso
    obtain ⟨-, h1, h2⟩ := ha
    rcases he with he | he
    · exact h1 (he.trans hz)
    · exact h2 (he.trans hz)
  · refine (card_neighborSet_le edgeEnds (hubFree τ) z
      ((univ.filter fun s : G.Edge => s.isLeft ∧ ((edgeEnds s).1 = z ∨ (edgeEnds s).2 = z)) ∪
        (univ.filter fun s : G.Edge => s ∈ present τ ∧ s.isRight ∧ (edgeEnds s).2 = z) ∪
        (univ.filter fun s : G.Edge => s ∈ present τ ∧ s.isRight ∧ (edgeEnds s).1 = z))
      fun s hs he => ?_).trans ?_
    · obtain ⟨hp, -, -⟩ := hs
      simp only [mem_union, mem_filter, mem_univ, true_and]
      rcases s with ⟨i, x, a⟩ | s'
      · exact Or.inl (Or.inl ⟨rfl, he⟩)
      · rcases he with he | he
        · exact Or.inr ⟨hp, rfl, he⟩
        · exact Or.inl (Or.inr ⟨hp, rfl, he⟩)
    calc _ ≤ _ := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ Δ₀ + 2 * Δ₀ + 2 * (Δ₀ * Fintype.card G.I) :=
          add_le_add (add_le_add (hA.card_layerEdge_le z hz) (hA.card_attachment_layer_le hτ z hz))
            (hA.card_attachment_base_le τ z)
      _ = _ := by ring

open Classical in
theorem card_copy_mem_le (i : G.I) (f : (G.layer i).S → (G.layer i).V)
    (hf : ∀ d, f d ≠ G.hub i)
    (hedge : ∀ x d, (edgeEnds (.inl ⟨i, x, .inr d⟩ : G.Edge)).1 = copy i x (f d) ∨
      (edgeEnds (.inl ⟨i, x, .inr d⟩ : G.Edge)).2 = copy i x (f d))
    (Y : Finset G.Vertex) :
    (univ.filter fun y : Fin (G.copies i) × (G.layer i).S => copy i y.1 (f y.2) ∈ Y).card ≤
      Y.card * Δ₀ := by
  have hsub : (univ.filter fun y : Fin (G.copies i) × (G.layer i).S => copy i y.1 (f y.2) ∈ Y) ⊆
      Y.biUnion fun z => univ.filter fun y : Fin (G.copies i) × (G.layer i).S =>
        copy i y.1 (f y.2) = z := by
    intro y hy
    exact mem_biUnion.2 ⟨_, (mem_filter.1 hy).2, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  have hfib : ∀ z, (univ.filter fun y : Fin (G.copies i) × (G.layer i).S =>
      copy i y.1 (f y.2) = z).card ≤ Δ₀ := by
    intro z
    by_cases hz : z = .inl ()
    · refine le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun y _ hy => ?_)))
        (Nat.zero_le _)
      rw [hz] at hy
      exact hf _ (copy_eq_hub_iff.1 hy)
    · refine le_trans (card_le_card_of_injOn (fun y => (.inl ⟨i, y.1, .inr y.2⟩ : G.Edge))
        (fun y hy => ?_) (fun y _ y' _ h => ?_)) (hA.card_layerEdge_le z hz)
      · have hy' := (mem_filter.1 (mem_coe.1 hy)).2
        refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, rfl, ?_⟩)
        rcases hedge y.1 y.2 with h | h
        · exact Or.inl (h.trans hy')
        · exact Or.inr (h.trans hy')
      · simp only [Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, Sum.inr.injEq,
          true_and] at h
        exact Prod.ext h.1 h.2
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _z ∈ Y, Δ₀ := sum_le_sum fun z _ => hfib z
    _ = _ := by rw [sum_const, smul_eq_mul]

omit hA in
theorem ball_mono {τ : G.Stage} {x : G.Vertex} {r r' : ℕ} (h : r ≤ r') :
    ball edgeEnds (hubFree τ) x r ⊆ ball edgeEnds (hubFree τ) x r' := by
  intro y hy
  obtain ⟨s, hs, hm, hl⟩ := mem_ball.1 hy
  exact mem_ball.2 ⟨s, hs, hm, hl.trans h⟩

open Classical in
theorem exists_extension {τ : G.Stage} (hcyc : CycleBound edgeEnds (present τ) g)
    (hτ : IsPartialInjective τ) {i : G.I} (hi : i ≠ G.base) {m : Fin G.sessions}
    (hm : τ i m = none)
    (hroom : 3 * Δ₀ * (Δ₀ * (2 * Fintype.card G.I + 3) + 1) ^ (g - 2) + G.sessions ≤
      G.copies i * Fintype.card (G.layer i).S) :
    ∃ y : Fin (G.copies i) × (G.layer i).S, (∀ m', τ i m' ≠ some y) ∧
      CycleBound edgeEnds (present (Function.update τ i (Function.update (τ i) m (some y)))) g := by
  set Δ := Δ₀ * (2 * Fintype.card G.I + 3) with hΔ
  set a : G.Vertex := baseSource m
  set b : G.Vertex := baseTarget m
  set Ba := ball edgeEnds (hubFree τ) a (g - 2)
  set Bb := ball edgeEnds (hubFree τ) b (g - 2)
  have hball : ∀ x, (ball edgeEnds (hubFree τ) x (g - 2)).card ≤ (Δ + 1) ^ (g - 2) :=
    fun x => card_ball_le (fun z => hA.card_neighborSet_hubFree_le hτ z) x (g - 2)
  set Bad := univ.filter fun y : Fin (G.copies i) × (G.layer i).S =>
    copy i y.1 ((G.layer i).src y.2) ∈ Ba ∪ Bb ∨ copy i y.1 ((G.layer i).snk y.2) ∈ Bb with hBad
  set Cand := univ.filter fun y : Fin (G.copies i) × (G.layer i).S => ∀ m', τ i m' ≠ some y
    with hCand
  have hBa : Ba.card ≤ (Δ + 1) ^ (g - 2) := hball a
  have hBb : Bb.card ≤ (Δ + 1) ^ (g - 2) := hball b
  have hbad : Bad.card ≤ 3 * Δ₀ * (Δ + 1) ^ (g - 2) := by
    have h1 := hA.card_copy_mem_le i (G.layer i).src (hA.src_ne_hub i) (fun _ _ => Or.inl rfl)
      (Ba ∪ Bb)
    have h2 := hA.card_copy_mem_le i (G.layer i).snk (hA.snk_ne_hub i) (fun _ _ => Or.inr rfl) Bb
    have h3 : (Ba ∪ Bb).card ≤ 2 * (Δ + 1) ^ (g - 2) :=
      (card_union_le _ _).trans (by omega)
    have h4 := Nat.mul_le_mul_right Δ₀ h3
    have h5 := Nat.mul_le_mul_right Δ₀ hBb
    have hsub : Bad ⊆ (univ.filter fun y : Fin (G.copies i) × (G.layer i).S =>
        copy i y.1 ((G.layer i).src y.2) ∈ Ba ∪ Bb) ∪
        (univ.filter fun y : Fin (G.copies i) × (G.layer i).S =>
          copy i y.1 ((G.layer i).snk y.2) ∈ Bb) := by
      intro y hy
      rw [hBad] at hy
      simp only [mem_union, mem_filter, mem_univ, true_and] at hy ⊢
      exact hy
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    calc _ ≤ (Ba ∪ Bb).card * Δ₀ + Bb.card * Δ₀ := add_le_add h1 h2
      _ ≤ 2 * (Δ + 1) ^ (g - 2) * Δ₀ + (Δ + 1) ^ (g - 2) * Δ₀ := add_le_add h4 h5
      _ = _ := by ring
  have hcand : G.copies i * Fintype.card (G.layer i).S < Cand.card + G.sessions := by
    have hc : (univ.filter fun y : Fin (G.copies i) × (G.layer i).S => ¬∀ m', τ i m' ≠ some y) ⊆
        (univ.erase m).biUnion fun m' => (τ i m').toFinset := by
      intro y hy
      have hy' := (mem_filter.1 hy).2
      push Not at hy'
      obtain ⟨m', hm'⟩ := hy'
      refine mem_biUnion.2 ⟨m', mem_erase.2 ⟨fun e => ?_, mem_univ _⟩, ?_⟩
      · rw [e, hm] at hm'
        simp at hm'
      · simp [hm']
    have hc2 : ((univ.erase m).biUnion fun m' => (τ i m').toFinset).card < G.sessions := by
      refine card_biUnion_le.trans_lt ?_
      calc _ ≤ ∑ _m' ∈ univ.erase m, 1 := sum_le_sum fun m' _ => by
              cases τ i m' <;> simp
        _ < G.sessions := by
            rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ _), card_univ,
              Fintype.card_fin]
            have := m.isLt
            omega
    have hsplit : Cand.card + (univ.filter fun y : Fin (G.copies i) × (G.layer i).S =>
        ¬∀ m', τ i m' ≠ some y).card = G.copies i * Fintype.card (G.layer i).S := by
      rw [hCand, card_filter_add_card_filter_not, card_univ, Fintype.card_prod, Fintype.card_fin]
    have := card_le_card hc
    omega
  obtain ⟨y, hyc, hyb⟩ : ∃ y ∈ Cand, y ∉ Bad := exists_mem_notMem_of_card_lt_card (by omega)
  have hy : ∀ m', τ i m' ≠ some y := (mem_filter.1 hyc).2
  have hyb' : ¬(copy i y.1 ((G.layer i).src y.2) ∈ Ba ∪ Bb ∨
      copy i y.1 ((G.layer i).snk y.2) ∈ Bb) := fun h => hyb (mem_filter.2 ⟨mem_univ _, h⟩)
  set u := copy i y.1 ((G.layer i).src y.2)
  set w := copy i y.1 ((G.layer i).snk y.2)
  have hg := hA.three_le
  have hg2 := hA.le_two_mul
  have ha0 : vertexHeight height L a = 0 := hA.vertexHeight_baseSource m
  have hb0 : vertexHeight height L b = 0 := hA.vertexHeight_baseTarget m
  have hu0 : vertexHeight height L u = 0 := by rw [hA.vertexHeight_copy, hA.height_src]
  have hw0 : vertexHeight height L w = 0 := by rw [hA.vertexHeight_copy, hA.height_snk]
  have e1 : g - 1 = g - 2 + 1 := by omega
  have h₁ : WalkBound edgeEnds (present τ) a u (g - 1) := by
    by_contra h
    rw [e1] at h
    exact hyb' (Or.inl (mem_union_left _ (hA.mem_ball_hubFree h ha0 hu0 (by omega))))
  have h₂ : WalkBound edgeEnds (present τ) b w (g - 1) := by
    by_contra h
    rw [e1] at h
    exact hyb' (Or.inr (hA.mem_ball_hubFree h hb0 hw0 (by omega)))
  have h₃ : WalkBound edgeEnds (present τ) b u (g - 2) := by
    by_contra h
    rw [show g - 2 = g - 3 + 1 by omega] at h
    exact hyb' (Or.inl (mem_union_right _
      (ball_mono (by omega) (hA.mem_ball_hubFree h hb0 hu0 (by omega)))))
  have hη : (.inl ⟨i, y.1, .inr y.2⟩ : G.Edge) ∈ present τ := fun m' => hy m'
  have hab : a ≠ b := fun h => hA.src_ne_snk _ _ (copy_injective _ _ h)
  have hwa : w ≠ a := fun h => hi (eq_of_copy_eq (hA.snk_ne_hub _ _) h)
  have hre := hcyc.reroute (α := .inr ⟨i, m, y.1, y.2, true⟩) (β := .inr ⟨i, m, y.1, y.2, false⟩)
    hη (Or.inl rfl) rfl rfl hab hwa h₁ h₂ h₃
  refine ⟨y, hy, hre.mono fun s hs => ?_⟩
  have hs' : IsPresent (Function.update τ i (Function.update (τ i) m (some y))) s := hs
  rcases s with ⟨j, x, e | d⟩ | ⟨j, m', x, d, bb⟩
  · refine Or.inr (Or.inr ⟨trivial, fun he => ?_⟩)
    simp only [Set.mem_singleton_iff, Sum.inl.injEq, Sigma.mk.inj_iff] at he
    obtain ⟨rfl, he⟩ := he
    simp at he
  · refine Or.inr (Or.inr ⟨fun m'' he => ?_, fun he => ?_⟩)
    · by_cases hj : j = i
      · subst hj
        by_cases hm' : m'' = m
        · subst hm'
          rw [hm] at he
          simp at he
        · apply hs' m''
          rw [Function.update_self, Function.update_of_ne hm']
          exact he
      · apply hs' m''
        rw [Function.update_of_ne hj]
        exact he
    · simp only [Set.mem_singleton_iff, Sum.inl.injEq, Sigma.mk.inj_iff] at he
      obtain ⟨rfl, he⟩ := he
      simp only [heq_eq_eq, Prod.mk.injEq, Sum.inr.injEq] at he
      apply hs' m
      rw [Function.update_self, Function.update_self, he.1, he.2]
  · by_cases hjm : j = i ∧ m' = m
    · obtain ⟨rfl, rfl⟩ := hjm
      have h' : some y = some (x, d) := by
        have := hs'
        simp only [IsPresent, Function.update_self] at this
        exact this
      have hyx : y = (x, d) := Option.some_injective _ h'
      subst hyx
      cases bb
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hτs : τ j m' = some (x, d) := by
        have := hs'
        simp only [IsPresent] at this
        by_cases hj : j = i
        · subst hj
          have hm' : m' ≠ m := fun e => hjm ⟨rfl, e⟩
          rw [Function.update_self, Function.update_of_ne hm'] at this
          exact this
        · rw [Function.update_of_ne hj] at this
          exact this
      exact Or.inr (Or.inr ⟨hτs, by simp⟩)

theorem exists_assignment
    (hroom : ∀ i, i ≠ G.base → 3 * Δ₀ * (Δ₀ * (2 * Fintype.card G.I + 3) + 1) ^ (g - 2) +
      G.sessions ≤ G.copies i * Fintype.card (G.layer i).S) :
    ∃ σ : G.Assignment, CycleBound edgeEnds (present (finalStage σ)) g ∧
      ∀ i, Function.Injective (σ i) := by
  have key : ∀ l : List ({i // i ≠ G.base} × Fin G.sessions), l.Nodup → ∃ τ : G.Stage,
      CycleBound edgeEnds (present τ) g ∧ IsPartialInjective τ ∧ (∀ m, τ G.base m = none) ∧
      ∀ (i : {i // i ≠ G.base}) m, (τ i.1 m).isSome ↔ (i, m) ∈ l := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨emptyStage, cycleBound_emptyStage hA.girth, fun _ _ _ _ h => ?_, fun _ => rfl,
        fun _ _ => ?_⟩
      · simp [emptyStage] at h
      · simp [emptyStage]
    | cons p l ih =>
      obtain ⟨hp, hl'⟩ := List.nodup_cons.1 hl
      obtain ⟨τ, hc, hinj, hsp, hdom⟩ := ih hl'
      obtain ⟨⟨i, hi⟩, m⟩ := p
      have hm : τ i m = none :=
        Option.not_isSome_iff_eq_none.1 fun h => hp ((hdom ⟨i, hi⟩ m).1 h)
      obtain ⟨y, hy, hc'⟩ := hA.exists_extension hc hinj hi hm (hroom i hi)
      refine ⟨Function.update τ i (Function.update (τ i) m (some y)), hc', ?_, ?_, ?_⟩
      · intro j m₁ m₂ y' h₁ h₂
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self] at h₁ h₂
          by_cases e₁ : m₁ = m <;> by_cases e₂ : m₂ = m
          · rw [e₁, e₂]
          · subst e₁
            rw [Function.update_self] at h₁
            rw [Function.update_of_ne e₂, ← h₁] at h₂
            exact absurd h₂ (hy m₂)
          · subst e₂
            rw [Function.update_self] at h₂
            rw [Function.update_of_ne e₁, ← h₂] at h₁
            exact absurd h₁ (hy m₁)
          · rw [Function.update_of_ne e₁] at h₁
            rw [Function.update_of_ne e₂] at h₂
            exact hinj j m₁ m₂ y' h₁ h₂
        · rw [Function.update_of_ne hj] at h₁ h₂
          exact hinj j m₁ m₂ y' h₁ h₂
      · intro m'
        rw [Function.update_of_ne (Ne.symm hi)]
        exact hsp m'
      · rintro ⟨j, hj⟩ m'
        rw [List.mem_cons]
        by_cases hji : j = i
        · subst hji
          by_cases hm' : m' = m
          · subst hm'
            simp [Function.update_self]
          · rw [Function.update_self, Function.update_of_ne hm',
              (hdom ⟨j, hj⟩ m' : (τ j m').isSome ↔ _)]
            simp [hm']
        · rw [Function.update_of_ne hji, (hdom ⟨j, hj⟩ m' : (τ j m').isSome ↔ _)]
          simp [hji]
  obtain ⟨τ, hc, hinj, hsp, hdom⟩ := key (univ : Finset _).toList (nodup_toList _)
  have hsome : ∀ (i : {i // i ≠ G.base}) m, (τ i.1 m).isSome :=
    fun i m => (hdom i m).2 (mem_toList.2 (mem_univ _))
  let σ : G.Assignment := fun i m => (τ i.1 m).get (hsome i m)
  have hστ : finalStage σ = τ := by
    funext j m
    unfold finalStage
    by_cases hj : j = G.base
    · rw [dite_eq_left hj, hj, hsp]
    · rw [dite_eq_right hj]
      exact Option.some_get _
  refine ⟨σ, by rw [hστ]; exact hc, fun i m m' h =>
    hinj i.1 m m' (σ i m) (Option.eq_some_of_isSome _) ?_⟩
  rw [h]
  exact Option.eq_some_of_isSome _

end Admissible

end GluingData

end B0152
