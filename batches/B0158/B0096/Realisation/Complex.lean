module

public import B0096.Realisation.Counting
public import B0096.Realisation.PairOfPants

@[expose] public section

namespace B0096

noncomputable section

structure System (S : Type) where
  Name : Type
  Equation : Type
  [finite_name : Finite Name]
  [fintype : Fintype Equation]
  name : Equation → Fin 3 → Name
  letter : Equation → Fin 3 → Option S

attribute [instance] System.finite_name System.fintype

variable {S : Type}

@[simp] def word : Option S → FreeGroup S
  | none => 1
  | some s => .of s

def System.terms (A : System S) {Q : Type} [Group Q] (φ : FreeGroup S →* Q)
    (x : Q × A.Equation) (i : Fin 3) : Q × A.Name :=
  (x.1 * φ (word (A.letter x.2 i)), A.name x.2 i)

namespace System

variable (A : System S)

inductive Vertex
  | base
  | loopVertex (s : S)
  | inner (ρ : A.Equation) (x : PairOfPants.Inner)
  | apex
  | outer (v : A.Name) (j : Fin 4)

instance [Finite S] : Finite A.Vertex := .of_equiv _ (proxy_equiv% A.Vertex)

namespace Vertex

variable {A} {u v w : A.Vertex}

def height : A.Vertex → ℕ
  | base => 0
  | loopVertex _ => 1
  | inner _ x => PairOfPants.height (.inl x)
  | apex => 11
  | outer _ j => j + 12

abbrev IsHigh (v : A.Vertex) : Prop := 11 ≤ v.height

def letter : A.Vertex → Option S
  | loopVertex s => some s
  | inner ρ (.collar i _) => A.letter ρ i
  | _ => none

def step (u v : A.Vertex) : Option S := if v.IsHigh then u.letter else none

theorem not_isHigh_inner (ρ : A.Equation) (x : PairOfPants.Inner) : ¬(inner ρ x).IsHigh := by
  cases x <;> grind [height, PairOfPants.height]

theorem letter_eq_none (h : v.IsHigh) : v.letter = none := by
  obtain _ | _ | ⟨_, _ | _⟩ | _ | _ := v <;> grind [letter, height, PairOfPants.height]

theorem step_eq_none (h : u.height ≤ v.height) : step v u = none :=
  ite_eq_right_iff.2 fun high => letter_eq_none (high.trans h)

end Vertex

open Vertex

@[simp] def place (ρ : A.Equation) : PairOfPants.Point → A.Vertex
  | .inl x => .inner ρ x
  | .inr (i, j) => .outer (A.name ρ i) j

structure IsFace (t : Set A.Vertex) : Prop where
  distinct : t.InjOn height
  letter_eq : ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t, ¬u.IsHigh → ¬v.IsHigh → w.IsHigh → u.letter = v.letter
  small : t.encard ≤ 3 ∨ ∃ ρ σ, t ⊆ Set.range (A.place ρ ∘ PairOfPants.vertices σ)

variable {A}

theorem IsFace.mono {t t' : Set A.Vertex} (h : A.IsFace t) (le : t' ⊆ t) : A.IsFace t' where
  distinct := h.distinct.mono le
  letter_eq u hu v hv w hw := h.letter_eq u (le hu) v (le hv) w (le hw)
  small := h.small.imp (Set.encard_mono le).trans fun ⟨ρ, σ, h⟩ => ⟨ρ, σ, le.trans h⟩

theorem isFace_singleton (v : A.Vertex) : A.IsFace {v} := ⟨by simp, by simp, by simp⟩

theorem isFace_pair {u v : A.Vertex} (h : u.height < v.height) : A.IsFace {u, v} :=
  ⟨by grind [Set.InjOn], by grind, .inl <| by grw [Set.encard_insert_le]; norm_num⟩

theorem isFace_triple {u v w : A.Vertex} (h : u.height < v.height) (h' : v.height < w.height)
    (same : ¬v.IsHigh → w.IsHigh → u.letter = v.letter) : A.IsFace {u, v, w} :=
  ⟨by grind [Set.InjOn], by
    rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) <;> grind,
    .inl <| by grw [Set.encard_insert_le, Set.encard_insert_le]; norm_num⟩

variable (A)

def complex : AbstractSimplicialComplex A.Vertex where
  faces := {s | s.Nonempty ∧ A.IsFace s}
  isRelLowerSet_faces _ h := ⟨h.1, fun _ le nonempty => ⟨nonempty, h.2.mono le⟩⟩
  singleton_mem v := by simpa using isFace_singleton v

variable [Finite S]

variable {A} in
theorem spans_iff {t : Set A.Vertex} : Spans A.complex t ↔ A.IsFace t := by
  refine ⟨fun ⟨_, hs, le⟩ => hs.2.mono le, fun h => ?_⟩
  obtain rfl | nonempty := t.eq_empty_or_nonempty
  · exact ⟨_, A.complex.singleton_mem base, Set.empty_subset _⟩
  · exact ⟨t.toFinite.toFinset, ⟨by simpa, by simpa⟩, by simp⟩

def tetrahedron (x : A.Equation × PairOfPants.Cell) : heightSet A.complex height 3 :=
  have heights : height ∘ A.place x.1 = PairOfPants.height :=
    funext fun | .inl _ | .inr _ => rfl
  have rising : StrictMono ((height ∘ A.place x.1) ∘ PairOfPants.vertices x.2) :=
    heights ▸ PairOfPants.strictMono_height x.2
  ⟨A.place x.1 ∘ PairOfPants.vertices x.2, rising, spans_iff.2
    { distinct := Function.Injective.injOn_range rising.injective
      letter_eq := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨l, rfl⟩
        have touches := PairOfPants.eq_of_touches_cuff x.2 l
        rcases h : PairOfPants.vertices x.2 l with _ | ⟨i, j⟩
        · simp [h, not_isHigh_inner]
        · obtain ⟨_, ha | ha⟩ := touches i j h a <;> obtain ⟨_, hb | hb⟩ := touches i j h b <;>
            simp [ha, hb, IsHigh, height, Vertex.letter]
      small := .inr ⟨_, _, le_rfl⟩ }⟩

theorem exists_tetrahedron {n : ℕ} (τ : heightSet A.complex height (n + 3)) :
    ∃ x π, StrictMono π ∧ (A.tetrahedron x).1 ∘ π = τ.1 := by
  obtain small | ⟨ρ, σ, le⟩ := (spans_iff.1 τ.2.2).small
  · have := τ.2.1.injective.of_comp.encard_range.ge.trans small
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
    exact absurd (mod_cast this : n + 3 + 1 ≤ 3) (by omega)
  obtain ⟨π, e⟩ := Set.range_subset_range_iff_exists_comp.1 le
  have rising := τ.2.1
  rw [e] at rising
  exact ⟨(ρ, σ), π, fun _ _ lt => (A.tetrahedron (ρ, σ)).2.1.lt_iff_lt.1 (rising lt), e.symm⟩

theorem bijective_tetrahedron : A.tetrahedron.Bijective := by
  refine ⟨fun (ρ, σ) (ρ', σ') e => ?_, fun τ => ?_⟩
  · have same (l) : A.place ρ (PairOfPants.vertices σ l) = A.place ρ' (PairOfPants.vertices σ' l) :=
      congrFun (congrArg Subtype.val e) l
    have of_place {x y} : A.place ρ x = A.place ρ' y →
        PairOfPants.forgetCuff x = PairOfPants.forgetCuff y ∧ (x.isLeft → ρ = ρ') := by
      cases x <;> cases y <;> simp +contextual [PairOfPants.forgetCuff]
    exact Prod.ext ((of_place (same 0)).2 (PairOfPants.isLeft_vertices σ))
      (PairOfPants.eq_of_forgetCuff_eq _ _ fun l => (of_place (same l)).1)
  · obtain ⟨x, π, rising, e⟩ := A.exists_tetrahedron (n := 0) τ
    exact ⟨x, Subtype.ext (by rw [← e, rising.eq_id]; rfl)⟩

instance : IsEmpty (heightSet A.complex height 4) := ⟨fun τ => by
  obtain ⟨-, π, rising, -⟩ := A.exists_tetrahedron (n := 1) τ
  simpa using Fintype.card_le_of_injective π rising.injective⟩

theorem card_le_four {s : Finset A.Vertex} (hs : s ∈ A.complex.faces) : s.card ≤ 4 := by
  have four (x) : (Set.range (A.tetrahedron x).1).ncard = 4 := by
    rw [Set.ncard_range_of_injective (A.tetrahedron x).2.1.injective.of_comp, Nat.card_fin]
  obtain small | ⟨ρ, σ, le⟩ := hs.2.small
  · exact le_trans (by simpa using small) (Nat.le_succ 3)
  · simpa using (Set.ncard_le_ncard le).trans (four (ρ, σ)).le

theorem isGreatest_card (ρ : A.Equation) : IsGreatest (Finset.card '' A.complex.faces) 4 := by
  have four (x) : (Set.range (A.tetrahedron x).1).ncard = 4 := by
    rw [Set.ncard_range_of_injective (A.tetrahedron x).2.1.injective.of_comp, Nat.card_fin]
  obtain ⟨s, hs, le⟩ := (A.tetrahedron (ρ, .inl 0)).2.2
  exact ⟨⟨s, hs, (card_le_four A hs).antisymm (by simpa [four] using Set.ncard_le_ncard le)⟩,
    Set.forall_mem_image.2 fun s hs => card_le_four A hs⟩

def labels : Cocycle A.complex (FreeGroup S) where
  label u v := word (step u v) * (word (step v u))⁻¹
  mul_label {u v w} h := by
    have same := (spans_iff.1 h).letter_eq
    have uv := same u (by simp) v (by simp) w (by simp)
    have uw := same u (by simp) w (by simp) v (by simp)
    have vw := same v (by simp) w (by simp) u (by simp)
    by_cases hu : u.IsHigh <;> by_cases hv : v.IsHigh <;> by_cases hw : w.IsHigh <;>
      simp [step, hu, hv, hw, letter_eq_none, uv, uw, vw, -word, word.eq_1]

variable {A}

theorem label_eq {u v : A.Vertex} (h : u.height ≤ v.height) :
    A.labels.label u v = word (step u v) := by
  simp [labels, step_eq_none h, -word, word.eq_1]

theorem label_loopVertex (s : S) : A.labels.label (loopVertex s) apex = .of s :=
  label_eq (by simp [height])

omit [Finite S] in
theorem height_pos {v : A.Vertex} (h : v ≠ base) : 0 < v.height := by
  obtain _ | _ | ⟨_, _ | _⟩ | _ | _ := v <;> simp_all [height]

omit [Finite S] in
theorem edge_induction {P : ∀ u v : A.Vertex, u.height < v.height → Prop}
    (tree : ∀ v h, P base v h) (generator : ∀ s h, P (loopVertex s) apex h)
    (triangle : ∀ {u v w} h h', A.IsFace {u, v, w} → P u v h → (P v w h' ↔ P u w (h.trans h'))) :
    ∀ u v h, P u v h := by
  have unlabelled (u v h) (blank : step u v = none) : P u v h := by
    obtain rfl | ne := eq_or_ne u base
    · exact tree v h
    have face := isFace_triple (u := base) (height_pos ne) h
      fun _ high => blank.symm.trans (ite_eq_left high)
    exact (triangle (u := base) (height_pos ne) h face (tree _ _)).2 (tree _ _)
  intro u v h
  obtain blank | ⟨s, labelled⟩ := (step u v).eq_none_or_eq_some
  · exact unlabelled u v h blank
  obtain ⟨high, hs⟩ : v.IsHigh ∧ u.letter = s := by simpa [step] using labelled
  have near : u.height < (apex : A.Vertex).height :=
    not_le.1 fun high => by simp [letter_eq_none high] at hs
  suffices P u apex near by
    obtain rfl | lt : v = apex ∨ 11 < v.height := by
      obtain _ | _ | ⟨_, _ | _⟩ | _ | _ := v <;> grind [height, PairOfPants.height]
    exacts [this, (triangle near lt (isFace_triple near lt (absurd le_rfl)) this).1
      (unlabelled _ _ _ (ite_eq_left high))]
  obtain rfl | lt : u = loopVertex s ∨ 1 < u.height := by
    obtain _ | _ | ⟨_, _ | _⟩ | _ | _ := u <;> grind [height, PairOfPants.height, Vertex.letter]
  · exact generator s _
  · exact (triangle (u := loopVertex s) lt near (isFace_triple lt near fun _ _ => hs.symm)
      (unlabelled _ _ _ (ite_eq_right near.not_ge))).2 (generator s _)

theorem label_base (v : A.Vertex) : A.labels.label base v = 1 :=
  (label_eq (Nat.zero_le _)).trans (by simp [step, Vertex.letter])

end System

end

end B0096

