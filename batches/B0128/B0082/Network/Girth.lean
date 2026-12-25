module

public import B0082.Network.Construction

@[expose] public section

namespace B0082

open B0073 B0073.Network

open Matrix

variable {F : Type} [Field F] {m : ℕ} [Fact (1 < m)] {h : ℕ}

noncomputable def tannerAugmentedEnds : TannerEdge F m h ⊕ KernelElement F m h →
    TannerVertex F m h × TannerVertex F m h :=
  Sum.elim tannerEnds fun δ => (sourceOf δ, sinkOf δ)

theorem tannerNetwork_augmentedEnds [Fintype F] :
    (tannerNetwork F m h).augmentedEnds = tannerAugmentedEnds := by
  funext a
  rcases a with e | δ <;> rfl

def augmentedElement : TannerEdge F m h ⊕ KernelElement F m h → CongruenceElement F m :=
  Sum.elim edgeElement fun δ => δ.1

def IsLeafVertex : TannerVertex F m h → Prop
  | .inl _ => False
  | .inr (.inl _) => False
  | .inr (.inr _) => True

instance (v : TannerVertex F m h) : Decidable (IsLeafVertex v) := by
  rcases v with r | c | δ | δ <;> unfold IsLeafVertex <;> infer_instance

def Incident (a : TannerEdge F m h ⊕ KernelElement F m h) (v : TannerVertex F m h) : Prop :=
  (tannerAugmentedEnds a).1 = v ∨ (tannerAugmentedEnds a).2 = v

theorem augmentedEnds_ne (a : TannerEdge F m h ⊕ KernelElement F m h) :
    (tannerAugmentedEnds a).1 ≠ (tannerAugmentedEnds a).2 := by
  rcases a with (g | δ | δ) | δ <;>
    simp [tannerAugmentedEnds, tannerEnds, rowOf, columnOf, sourceOf, sinkOf]

theorem incident_row_vertex {a : TannerEdge F m h ⊕ KernelElement F m h} {r : RowVertex F m h}
    (ha : Incident a (.inl r)) :
    (tannerAugmentedEnds a).1 = .inl r ∧ QuotientGroup.mk (augmentedElement a) = r := by
  rcases a with e | δ
  · exact incident_row ha
  · rcases ha with ha | ha <;> simp [tannerAugmentedEnds, sourceOf, sinkOf] at ha

theorem incident_column_vertex {a : TannerEdge F m h ⊕ KernelElement F m h} {c : ColumnVertex F m}
    (ha : Incident a (.inr (.inl c))) :
    (tannerAugmentedEnds a).2 = .inr (.inl c) ∧ QuotientGroup.mk (augmentedElement a) = c := by
  rcases a with e | δ
  · exact incident_column ha
  · rcases ha with ha | ha <;> simp [tannerAugmentedEnds, sourceOf, sinkOf] at ha

theorem incident_source_vertex {a : TannerEdge F m h ⊕ KernelElement F m h}
    {δ : KernelElement F m h} (ha : Incident a (sourceOf δ)) :
    (a = .inl (.inr (.inl δ)) ∧ (tannerAugmentedEnds a).2 = sourceOf δ) ∨
      (a = .inr δ ∧ (tannerAugmentedEnds a).1 = sourceOf δ) := by
  rcases a with e | δ'
  · left
    exact ⟨congrArg Sum.inl (incident_source ha), by rw [incident_source ha]; rfl⟩
  · right
    rcases ha with ha | ha <;> simp_all [tannerAugmentedEnds, sourceOf, sinkOf]

theorem incident_sink_vertex {a : TannerEdge F m h ⊕ KernelElement F m h}
    {δ : KernelElement F m h} (ha : Incident a (sinkOf δ)) :
    (a = .inl (.inr (.inr δ)) ∧ (tannerAugmentedEnds a).1 = sinkOf δ) ∨
      (a = .inr δ ∧ (tannerAugmentedEnds a).2 = sinkOf δ) := by
  rcases a with e | δ'
  · left
    exact ⟨congrArg Sum.inl (incident_sink ha), by rw [incident_sink ha]; rfl⟩
  · right
    rcases ha with ha | ha <;> simp_all [tannerAugmentedEnds, sourceOf, sinkOf]

theorem augmentedElement_injective_row {a a' : TannerEdge F m h ⊕ KernelElement F m h}
    {r : RowVertex F m h} (ha : Incident a (.inl r)) (ha' : Incident a' (.inl r))
    (hp : augmentedElement a = augmentedElement a') : a = a' := by
  have h1 := (incident_row_vertex ha).1
  have h2 := (incident_row_vertex ha').1
  rcases a with e | δ <;> rcases a' with e' | δ'
  · exact congrArg Sum.inl (edgeElement_injective_row h1 h2 hp)
  all_goals simp [tannerAugmentedEnds, sourceOf] at h1 h2

theorem augmentedElement_injective_column {a a' : TannerEdge F m h ⊕ KernelElement F m h}
    {c : ColumnVertex F m} (ha : Incident a (.inr (.inl c))) (ha' : Incident a' (.inr (.inl c)))
    (hp : augmentedElement a = augmentedElement a') : a = a' := by
  have h1 := (incident_column_vertex ha).1
  have h2 := (incident_column_vertex ha').1
  rcases a with e | δ <;> rcases a' with e' | δ'
  · exact congrArg Sum.inl (edgeElement_injective_column h1 h2 hp)
  all_goals simp [tannerAugmentedEnds, sinkOf] at h1 h2

theorem leaf_ends {a : TannerEdge F m h ⊕ KernelElement F m h}
    (h1 : IsLeafVertex (tannerAugmentedEnds a).1) (h2 : IsLeafVertex (tannerAugmentedEnds a).2) :
    ∃ δ, a = .inr δ := by
  rcases a with (g | δ | δ) | δ
  all_goals first
    | exact ⟨δ, rfl⟩
    | simp [tannerAugmentedEnds, tannerEnds, rowOf, columnOf, sourceOf, sinkOf,
        IsLeafVertex] at h1 h2

theorem session_eq_of_incident {δ δ' : KernelElement F m h} {x : TannerVertex F m h}
    (hx : IsLeafVertex x) (h1 : Incident (.inr δ) x) (h2 : Incident (.inr δ') x) : δ = δ' := by
  rcases x with r | c | ε | ε
  · exact hx.elim
  · exact hx.elim
  · rcases incident_source_vertex (δ := ε) h1 with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases incident_source_vertex (δ := ε) h2 with ⟨h', _⟩ | ⟨h', _⟩ <;>
      simp_all
  · rcases incident_sink_vertex (δ := ε) h1 with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases incident_sink_vertex (δ := ε) h2 with ⟨h', _⟩ | ⟨h', _⟩ <;>
      simp_all

theorem step_forward {a a' : TannerEdge F m h ⊕ KernelElement F m h} {w : TannerVertex F m h}
    (hne : a ≠ a') (ha : Incident a w) (ha' : Incident a' w) :
    (tannerAugmentedEnds a').1 = w ↔ (IsLeafVertex w ↔ (tannerAugmentedEnds a).2 = w) := by
  rcases w with r | c | δ | δ
  · have h1 := (incident_row_vertex ha).1
    have h2 := (incident_row_vertex ha').1
    have h3 : (tannerAugmentedEnds a).2 ≠ .inl r := h1 ▸ (augmentedEnds_ne a).symm
    simp only [IsLeafVertex, h2, h3]
  · have h1 := (incident_column_vertex ha).1
    have h2 := (incident_column_vertex ha').1
    have h3 : (tannerAugmentedEnds a').1 ≠ .inr (.inl c) := h2 ▸ augmentedEnds_ne a'
    simp only [IsLeafVertex, h1, h3, false_iff]
    exact fun h => h trivial
  · rcases incident_source_vertex ha with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;>
      rcases incident_source_vertex ha' with ⟨e2, f2⟩ | ⟨e2, f2⟩
    · exact absurd (e1.trans e2.symm) hne
    · simp only [IsLeafVertex, f1, f2, sourceOf]
    · have g1 : (tannerAugmentedEnds a).2 ≠ sourceOf δ := f1 ▸ (augmentedEnds_ne a).symm
      have g2 : (tannerAugmentedEnds a').1 ≠ sourceOf δ := f2 ▸ augmentedEnds_ne a'
      simp only [IsLeafVertex, sourceOf] at g1 g2 ⊢
      simp [g1, g2]
    · exact absurd (e1.trans e2.symm) hne
  · rcases incident_sink_vertex ha with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;>
      rcases incident_sink_vertex ha' with ⟨e2, f2⟩ | ⟨e2, f2⟩
    · exact absurd (e1.trans e2.symm) hne
    · have g1 : (tannerAugmentedEnds a).2 ≠ sinkOf δ := f1 ▸ (augmentedEnds_ne a).symm
      have g2 : (tannerAugmentedEnds a').1 ≠ sinkOf δ := f2 ▸ augmentedEnds_ne a'
      simp only [IsLeafVertex, sinkOf] at g1 g2 ⊢
      simp [g1, g2]
    · simp only [IsLeafVertex, f1, f2, sinkOf]
    · exact absurd (e1.trans e2.symm) hne

theorem exists_step (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    {a a' : TannerEdge F m h ⊕ KernelElement F m h} {w : TannerVertex F m h}
    (hne : a ≠ a') (ha : Incident a w) (ha' : Incident a' w) :
    ∃ (τ : Bool) (coef : F),
      elementMatrix ((augmentedElement a)⁻¹ * augmentedElement a') =
        (Truncated.mk F m).mapMatrix (factor τ coef) ∧
      (coef ≠ 0 ↔ ¬IsLeafVertex w) ∧
      (¬IsLeafVertex w → (τ = true ↔ ¬(tannerAugmentedEnds a).2 = w)) := by
  rcases w with r | c | δ | δ
  · obtain ⟨h1, p1⟩ := incident_row_vertex ha
    obtain ⟨_, p2⟩ := incident_row_vertex ha'
    have hmem : (augmentedElement a)⁻¹ * augmentedElement a' ∈ rowSubgroup F m h :=
      QuotientGroup.eq.1 (p1.trans p2.symm)
    obtain ⟨t, ht⟩ := (mem_rowSubgroup hfrob hh).1 hmem
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [unipotentRow_zero hh] at ht
      exact hne (augmentedElement_injective_row ha ha' (inv_mul_eq_one.1 ht.symm))
    refine ⟨true, t ^ h, ?_, ?_, fun _ => ?_⟩
    · rw [← ht]
      exact upperAt_eq_map h t
    · simp only [IsLeafVertex, not_false_eq_true, iff_true]
      exact pow_ne_zero _ ht0
    · have h3 : (tannerAugmentedEnds a).2 ≠ .inl r := h1 ▸ (augmentedEnds_ne a).symm
      simp [h3]
  · obtain ⟨h1, p1⟩ := incident_column_vertex ha
    obtain ⟨_, p2⟩ := incident_column_vertex ha'
    have hmem : (augmentedElement a)⁻¹ * augmentedElement a' ∈ columnSubgroup F m :=
      QuotientGroup.eq.1 (p1.trans p2.symm)
    obtain ⟨t, ht⟩ := mem_columnSubgroup.1 hmem
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [unipotentColumn_zero] at ht
      exact hne (augmentedElement_injective_column ha ha' (inv_mul_eq_one.1 ht.symm))
    refine ⟨false, t, ?_, ?_, fun _ => ?_⟩
    · rw [← ht]
      exact lowerAt_eq_map t
    · simp only [IsLeafVertex, not_false_eq_true, iff_true]
      exact ht0
    · simp [h1]
  all_goals
    refine ⟨true, 0, ?_, by simp [IsLeafVertex], fun hl => absurd trivial hl⟩
    rw [factor_zero, map_one]
  · have hp : augmentedElement a = augmentedElement a' := by
      rcases incident_source_vertex ha with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
        rcases incident_source_vertex ha' with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
        simp [e1, e2, augmentedElement, edgeElement]
    rw [hp, inv_mul_cancel]
    rfl
  · have hp : augmentedElement a = augmentedElement a' := by
      rcases incident_sink_vertex ha with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
        rcases incident_sink_vertex ha' with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
        simp [e1, e2, augmentedElement, edgeElement]
    rw [hp, inv_mul_cancel]
    rfl

theorem fin_ne_add_one {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) : i ≠ i + 1 := by
  intro hi
  have h1 : (1 : Fin (n + 1)) = 0 := by
    have := congrArg (fun x => x - i) hi
    simpa using this.symm
  rw [Fin.one_eq_zero_iff] at h1
  omega

open Fin.NatCast in
theorem cycle_length_ge (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    {n : ℕ} (c : Fin (n + 1) → TannerEdge F m h ⊕ KernelElement F m h)
    (v : Fin (n + 1) → TannerVertex F m h) (hc : IsCycle tannerAugmentedEnds c v) :
    m ≤ n + 1 := by
  classical
  obtain ⟨hcinj, hvinj, hends⟩ := hc
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have h01 : (0 : Fin 1) + 1 = 0 := Subsingleton.elim _ _
    rcases hends 0 with he | he <;>
      exact augmentedEnds_ne (c 0) (by rw [he, h01])
  set idx : ℕ → Fin (n + 1) := fun k => (k : Fin (n + 1)) with hidx
  have hsucc : ∀ k, idx (k + 1) = idx k + 1 := fun k => by simp [hidx]
  set w : ℕ → TannerVertex F m h := fun k => v (idx (k + 1)) with hw
  have hne : ∀ k, c (idx k) ≠ c (idx (k + 1)) := fun k heq => by
    have := hcinj heq
    rw [hsucc] at this
    exact fin_ne_add_one hn _ this
  have hvne : ∀ k, w k ≠ w (k + 1) := fun k heq => by
    have := hvinj heq
    rw [hsucc (k + 1)] at this
    exact fin_ne_add_one hn _ this
  have hwk : ∀ k, w k = v (idx k + 1) := fun k => by simp only [hw, hsucc]
  have hwk' : ∀ k, w k = v (idx (k + 1)) := fun k => rfl
  have hinc1 : ∀ k, Incident (c (idx k)) (w k) := fun k => by
    rcases hends (idx k) with he | he
    · right
      rw [he]
      exact (hwk k).symm
    · left
      rw [he]
      exact (hwk k).symm
  have hinc2 : ∀ k, Incident (c (idx (k + 1))) (w k) := fun k => by
    rcases hends (idx (k + 1)) with he | he
    · left
      rw [he]
    · right
      rw [he]
  set fwd : ℕ → Prop := fun k => (tannerAugmentedEnds (c (idx k))).2 = w k
  have hfirst : ∀ k, (tannerAugmentedEnds (c (idx (k + 1)))).1 = w k ↔ fwd (k + 1) := by
    intro k
    show _ ↔ (tannerAugmentedEnds (c (idx (k + 1)))).2 = w (k + 1)
    rw [hwk' k, hwk (k + 1)]
    rcases hends (idx (k + 1)) with he | he
    · rw [he]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [he]
      constructor
      · intro h1
        exact absurd (hvinj h1) (fun h2 => fin_ne_add_one hn _ h2.symm)
      · intro h1
        exact absurd (hvinj h1) (fin_ne_add_one hn _)
  have hrec : ∀ k, fwd (k + 1) ↔ (IsLeafVertex (w k) ↔ fwd k) := fun k =>
    (hfirst k).symm.trans (step_forward (hne k) (hinc1 k) (hinc2 k))
  have hstep : ∀ k, ∃ (τ : Bool) (coef : F),
      elementMatrix ((augmentedElement (c (idx k)))⁻¹ * augmentedElement (c (idx (k + 1)))) =
        (Truncated.mk F m).mapMatrix (factor τ coef) ∧
      (coef ≠ 0 ↔ ¬IsLeafVertex (w k)) ∧ (¬IsLeafVertex (w k) → (τ = true ↔ ¬fwd k)) :=
    fun k => exists_step hfrob hh (hne k) (hinc1 k) (hinc2 k)
  choose τ coef hmat hcoef hτ using hstep
  have hprod : ∀ k, (Truncated.mk F m).mapMatrix (partialProduct τ coef k) =
      elementMatrix ((augmentedElement (c (idx 0)))⁻¹ * augmentedElement (c (idx k))) := by
    intro k
    induction k with
    | zero =>
      rw [show partialProduct τ coef 0 = 1 from rfl, map_one, inv_mul_cancel]
      rfl
    | succ k ih =>
      rw [show partialProduct τ coef (k + 1) = partialProduct τ coef k * factor (τ k) (coef k)
        from rfl, map_mul, ih, ← hmat k]
      simp only [elementMatrix, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (((augmentedElement (c (idx k)) : GL (Fin 2) (Truncated F m)) :
        Matrix (Fin 2) (Fin 2) (Truncated F m)))]
      rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, Units.val_one,
        Matrix.one_mul]
  have hidx0 : idx (n + 1) = idx 0 := by
    simp only [hidx, Nat.cast_zero]
    exact (Fin.natCast_eq_zero).2 dvd_rfl
  have hone : (Truncated.mk F m).mapMatrix (partialProduct τ coef (n + 1)) = 1 := by
    rw [hprod, hidx0, inv_mul_cancel]
    rfl
  have hW : ∀ k < m, ∀ a b, ((partialProduct τ coef (n + 1)) a b).coeff k =
      ((1 : Matrix (Fin 2) (Fin 2) (Polynomial F)) a b).coeff k := by
    intro k hk a b
    have hab := congrFun (congrFun hone a) b
    have h1 : (1 : Matrix (Fin 2) (Fin 2) (Truncated F m)) a b =
        Truncated.mk F m ((1 : Matrix (Fin 2) (Fin 2) (Polynomial F)) a b) := by
      by_cases hab' : a = b
      · subst hab'
        simp
      · simp [Matrix.one_apply_ne hab']
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, h1] at hab
    exact Truncated.mk_eq_mk_iff.1 hab k hk
  have halt : ∀ i j, i < j → j < n + 1 → coef i ≠ 0 → coef j ≠ 0 →
      (∀ k, i < k → k < j → coef k = 0) → τ i ≠ τ j := by
    intro i j hij _ hi hj hgap
    have hli := (hcoef i).1 hi
    have hlj := (hcoef j).1 hj
    have hmid : ∀ d, i + 1 + d ≤ j → (fwd (i + 1 + d) ↔ ¬fwd i) := by
      intro d
      induction d with
      | zero =>
        intro _
        rw [add_zero, hrec i]
        simp [hli]
      | succ d ih =>
        intro hd
        have hleaf : IsLeafVertex (w (i + 1 + d)) := by
          by_contra hnl
          exact (hcoef (i + 1 + d)).2 hnl (hgap _ (by omega) (by omega))
        rw [show i + 1 + (d + 1) = i + 1 + d + 1 by omega, hrec, ih (by omega)]
        simp [hleaf]
    have hfj : fwd j ↔ ¬fwd i := by
      have := hmid (j - (i + 1)) (by omega)
      rwa [show i + 1 + (j - (i + 1)) = j by omega] at this
    intro heq
    have t1 := hτ i hli
    have t2 := hτ j hlj
    rw [heq, t2, hfj] at t1
    tauto
  have hpos : 0 < nonzeroCount coef (n + 1) := by
    by_contra h0
    have hzero : ∀ k < n + 1, coef k = 0 := by
      intro k hk
      by_contra hk0
      exact h0 (Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hk0⟩⟩)
    have hleaf : ∀ k < n + 1, IsLeafVertex (w k) := fun k hk => by
      by_contra hnl
      exact (hcoef k).2 hnl (hzero k hk)
    have hl0 := hleaf 0 (by omega)
    have hl1 := hleaf 1 (by omega)
    have hln := hleaf n (by omega)
    have hv0 : w n = v (idx 0) := by simp only [hw]; rw [hidx0]
    obtain ⟨δ, hδ⟩ : ∃ δ, c (idx 0) = .inr δ := by
      apply leaf_ends
      · rcases hends (idx 0) with he | he
        · rw [he]
          rw [← hv0]
          exact hln
        · rw [he, ← hsucc]
          exact hl0
      · rcases hends (idx 0) with he | he
        · rw [he, ← hsucc]
          exact hl0
        · rw [he, ← hv0]
          exact hln
    obtain ⟨δ', hδ'⟩ : ∃ δ', c (idx 1) = .inr δ' := by
      apply leaf_ends
      · rcases hends (idx 1) with he | he
        · rw [he]
          exact hl0
        · rw [he, ← hsucc]
          exact hl1
      · rcases hends (idx 1) with he | he
        · rw [he, ← hsucc]
          exact hl1
        · rw [he]
          exact hl0
    have h1 := hinc1 0
    have h2 := hinc2 0
    rw [hδ] at h1
    rw [show (0 : ℕ) + 1 = 1 from rfl, hδ'] at h2
    have := session_eq_of_incident hl0 h1 h2
    exact hne 0 (by rw [hδ, hδ', this])
  have hle := le_nonzeroCount τ coef (n + 1) halt m hpos hW
  have hcount : nonzeroCount coef (n + 1) ≤ n + 1 :=
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  omega

end B0082
