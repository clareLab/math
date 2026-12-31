module

public import B0190.Pictures.Incidence

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram

noncomputable section

variable {α : Type*}

section Split

variable {m n : ℕ} (f : Option (Fin m) → List α) (g : Option (Fin n) → List α)
  (F : Option (Fin (m + n)) → List α) (h0 : F none = f none ++ g none)
  (h1 : ∀ i, F (some (Fin.castAdd n i)) = f (some i))
  (h2 : ∀ i, F (some (Fin.natAdd m i)) = g (some i))

include h0 h1 in
theorem Site.splitLeft_lt (t : Site f) :
    t.1.2 < (F (t.1.1.map (Fin.castAdd n))).length := by
  obtain ⟨⟨_ | i, j⟩, hj⟩ := t
  · change j < (F none).length
    change j < (f none).length at hj
    rw [h0, List.length_append]
    omega
  · change j < (F (some (Fin.castAdd n i))).length
    rw [h1]
    exact hj

include h0 h2 in
theorem Site.splitRight_lt (t : Site g) :
    t.1.1.elim ((f none).length + t.1.2) (fun _ => t.1.2) <
      (F (t.1.1.map (Fin.natAdd m))).length := by
  obtain ⟨⟨_ | i, j⟩, hj⟩ := t
  · change (f none).length + j < (F none).length
    change j < (g none).length at hj
    rw [h0, List.length_append]
    omega
  · change j < (F (some (Fin.natAdd m i))).length
    rw [h2]
    exact hj

def Site.splitSymm : Site f ⊕ Site g → Site F :=
  Sum.elim (fun t => ⟨(t.1.1.map (Fin.castAdd n), t.1.2), Site.splitLeft_lt f g F h0 h1 t⟩)
    (fun t => ⟨(t.1.1.map (Fin.natAdd m), t.1.1.elim ((f none).length + t.1.2) (fun _ => t.1.2)),
      Site.splitRight_lt f g F h0 h2 t⟩)

theorem Site.splitSymm_bijective : Function.Bijective (Site.splitSymm f g F h0 h1 h2) := by
  constructor
  · rintro (⟨⟨_ | i, j⟩, hj⟩ | ⟨⟨_ | i, j⟩, hj⟩) (⟨⟨_ | i', j'⟩, hj'⟩ | ⟨⟨_ | i', j'⟩, hj'⟩) h <;>
      simp only [Site.splitSymm, Sum.elim_inl, Sum.elim_inr, Option.map_none, Option.map_some,
        Option.elim_none, Option.elim_some, Subtype.mk.injEq, Prod.mk.injEq, reduceCtorEq,
        false_and, Option.some.injEq, Fin.castAdd_inj, Fin.natAdd_inj] at h
    · obtain ⟨-, rfl⟩ := h
      rfl
    · change j < (f none).length at hj
      omega
    · obtain ⟨rfl, rfl⟩ := h
      rfl
    · exact absurd h.1 (by intro e; have := congrArg Fin.val e; simp at this; omega)
    · change j' < (f none).length at hj'
      omega
    · have e : j = j' := by omega
      subst e
      rfl
    · exact absurd h.1 (by intro e; have := congrArg Fin.val e; simp at this; omega)
    · obtain ⟨rfl, rfl⟩ := h
      rfl
  · rintro ⟨⟨_ | k, j⟩, hj⟩
    · by_cases h : j < (f none).length
      · exact ⟨.inl ⟨(none, j), h⟩, rfl⟩
      · refine ⟨.inr ⟨(none, j - (f none).length), ?_⟩, ?_⟩
        · change j < (F none).length at hj
          rw [h0, List.length_append] at hj
          change j - (f none).length < (g none).length
          omega
        · apply Subtype.ext
          simp only [Site.splitSymm, Sum.elim_inr, Option.map_none, Option.elim_none]
          congr 1
          omega
    · by_cases h : k.val < m
      · refine ⟨.inl ⟨(some ⟨k.val, h⟩, j), ?_⟩, ?_⟩
        · have hk : k = Fin.castAdd n ⟨k.val, h⟩ := Fin.ext rfl
          change j < (F (some k)).length at hj
          rw [hk, h1] at hj
          exact hj
        · apply Subtype.ext
          simp only [Site.splitSymm, Sum.elim_inl, Option.map_some]
          congr
      · have hk : k = Fin.natAdd m ⟨k.val - m, by omega⟩ := Fin.ext (by simp; omega)
        refine ⟨.inr ⟨(some ⟨k.val - m, by omega⟩, j), ?_⟩, ?_⟩
        · change j < (F (some k)).length at hj
          rw [hk, h2] at hj
          exact hj
        · apply Subtype.ext
          simp only [Site.splitSymm, Sum.elim_inr, Option.map_some, Option.elim_some]
          rw [← hk]

def Site.splitEquiv : Site f ⊕ Site g ≃ Site F :=
  Equiv.ofBijective _ (Site.splitSymm_bijective f g F h0 h1 h2)

theorem Site.letter_splitEquiv (σ : Site f ⊕ Site g) :
    (Site.splitEquiv f g F h0 h1 h2 σ).letter = Sum.elim Site.letter Site.letter σ := by
  rcases σ with ⟨⟨_ | i, j⟩, hj⟩ | ⟨⟨_ | i, j⟩, hj⟩
  · change (F none)[j]'_ = (f none)[j]'hj
    simp only [h0]
    rw [List.getElem_append_left]
  · change (F (some (Fin.castAdd n i)))[j]'_ = (f (some i))[j]'hj
    simp only [h1]
  · change (F none)[(f none).length + j]'_ = (g none)[j]'hj
    simp only [h0]
    rw [List.getElem_append_right (by omega)]
    simp
  · change (F (some (Fin.natAdd m i)))[j]'_ = (g (some i))[j]'hj
    simp only [h2]

end Split

variable {P : Presentation α} {G : α → Type*} {a b c d : List α}

def tensorRule (Δ : Diagram P G a b) (Γ : Diagram P G c d) :
    Fin (Δ.cells + Γ.cells) → P.Name × Bool :=
  Fin.append Δ.rule Γ.rule

def tensorSource (Δ : Diagram P G a b) (Γ : Diagram P G c d) :
    Site (P.sourceWord a Δ.rule) ⊕ Site (P.sourceWord c Γ.rule) ≃
      Site (P.sourceWord (a ++ c) (tensorRule Δ Γ)) :=
  Site.splitEquiv _ _ _ rfl (fun i => by simp [Presentation.sourceWord, tensorRule])
    (fun i => by simp [Presentation.sourceWord, tensorRule])

def tensorTarget (Δ : Diagram P G a b) (Γ : Diagram P G c d) :
    Site (P.targetWord b Δ.rule) ⊕ Site (P.targetWord d Γ.rule) ≃
      Site (P.targetWord (b ++ d) (tensorRule Δ Γ)) :=
  Site.splitEquiv _ _ _ rfl (fun i => by simp [Presentation.targetWord, tensorRule])
    (fun i => by simp [Presentation.targetWord, tensorRule])

theorem tensor_acyclic (Δ : Diagram P G a b) (Γ : Diagram P G c d) :
    ∃ h : Fin (Δ.cells + Γ.cells) → ℕ,
      ∀ (s : Site (P.sourceWord (a ++ c) (tensorRule Δ Γ))) (i j : Fin (Δ.cells + Γ.cells)),
        s.1.1 = some i →
          ((tensorSource Δ Γ).symm.trans ((Equiv.sumCongr Δ.edge Γ.edge).trans
            (tensorTarget Δ Γ)) s).1.1 = some j → h i < h j := by
  obtain ⟨f, hf⟩ := Δ.acyclic
  obtain ⟨g, hg⟩ := Γ.acyclic
  let N := Finset.univ.sup f + 1
  have hn (i : Fin Δ.cells) : f i < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_univ i))
  refine ⟨Fin.append f (fun i => N + g i), ?_⟩
  intro s i j hi hj
  obtain ⟨σ, rfl⟩ := (tensorSource Δ Γ).surjective s
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at hj
  rcases σ with ⟨⟨_ | p, k⟩, hk⟩ | ⟨⟨_ | p, k⟩, hk⟩
  · exact nomatch hi
  · change some (Fin.castAdd Γ.cells p) = some i at hi
    obtain rfl := Option.some.inj hi
    simp only [Equiv.sumCongr_apply, Sum.map_inl] at hj
    generalize ht : Δ.edge ⟨(some p, k), hk⟩ = t at hj
    obtain ⟨⟨_ | q, l⟩, hl⟩ := t
    · exact nomatch hj
    · change some (Fin.castAdd Γ.cells q) = some j at hj
      obtain rfl := Option.some.inj hj
      simp only [Fin.append_left]
      exact hf _ p q rfl (by rw [ht])
  · exact nomatch hi
  · change some (Fin.natAdd Δ.cells p) = some i at hi
    obtain rfl := Option.some.inj hi
    simp only [Equiv.sumCongr_apply, Sum.map_inr] at hj
    generalize ht : Γ.edge ⟨(some p, k), hk⟩ = t at hj
    obtain ⟨⟨_ | q, l⟩, hl⟩ := t
    · exact nomatch hj
    · change some (Fin.natAdd Δ.cells q) = some j at hj
      obtain rfl := Option.some.inj hj
      simp only [Fin.append_right]
      exact Nat.add_lt_add_left (hg _ p q rfl (by rw [ht])) _

theorem letter_tensorSource (Δ : Diagram P G a b) (Γ : Diagram P G c d)
    (σ : Site (P.sourceWord a Δ.rule) ⊕ Site (P.sourceWord c Γ.rule)) :
    (tensorSource Δ Γ σ).letter = Sum.elim Site.letter Site.letter σ :=
  Site.letter_splitEquiv _ _ _ _ _ _ σ

theorem letter_tensorTarget (Δ : Diagram P G a b) (Γ : Diagram P G c d)
    (σ : Site (P.targetWord b Δ.rule) ⊕ Site (P.targetWord d Γ.rule)) :
    (tensorTarget Δ Γ σ).letter = Sum.elim Site.letter Site.letter σ :=
  Site.letter_splitEquiv _ _ _ _ _ _ σ

def tensor (Δ : Diagram P G a b) (Γ : Diagram P G c d) : Diagram P G (a ++ c) (b ++ d) where
  cells := Δ.cells + Γ.cells
  rule := tensorRule Δ Γ
  edge := (tensorSource Δ Γ).symm.trans ((Equiv.sumCongr Δ.edge Γ.edge).trans (tensorTarget Δ Γ))
  label s := Sum.elim Δ.label Γ.label ((tensorSource Δ Γ).symm s)
  letter_edge s := by
    obtain ⟨σ, rfl⟩ := (tensorSource Δ Γ).surjective s
    change (tensorTarget Δ Γ (Equiv.sumCongr Δ.edge Γ.edge
      ((tensorSource Δ Γ).symm (tensorSource Δ Γ σ)))).letter = (tensorSource Δ Γ σ).letter
    rw [Equiv.symm_apply_apply, letter_tensorTarget, letter_tensorSource]
    rcases σ with σ | σ
    · exact Δ.letter_edge σ
    · exact Γ.letter_edge σ
  letter_label s := by
    obtain ⟨σ, rfl⟩ := (tensorSource Δ Γ).surjective s
    rw [Equiv.symm_apply_apply, letter_tensorSource]
    rcases σ with σ | σ
    · exact Δ.letter_label σ
    · exact Γ.letter_label σ
  acyclic := tensor_acyclic Δ Γ

variable [∀ x, Group (G x)]

def shiftColours (k : ℕ) (x : Colours G) : Colours G := fun i => x (k + i)

omit [∀ x, Group (G x)] in
theorem siteValues_tensorSource (Δ : Diagram P G a b) (Γ : Diagram P G c d)
    (u : Fin (Δ.cells + Γ.cells) → Colours G) (x : Colours G)
    (σ : Site (P.sourceWord a Δ.rule) ⊕ Site (P.sourceWord c Γ.rule)) :
    siteValues u x (tensorSource Δ Γ σ).1.1 (tensorSource Δ Γ σ).1.2 =
      Sum.elim (fun t => siteValues (u ∘ Fin.castAdd Γ.cells) x t.1.1 t.1.2)
        (fun t => siteValues (u ∘ Fin.natAdd Δ.cells) (shiftColours a.length x) t.1.1 t.1.2)
        σ := by
  rcases σ with ⟨⟨_ | p, k⟩, hk⟩ | ⟨⟨_ | p, k⟩, hk⟩ <;> rfl

omit [∀ x, Group (G x)] in
theorem siteValues_tensorTarget (Δ : Diagram P G a b) (Γ : Diagram P G c d)
    (v : Fin (Δ.cells + Γ.cells) → Colours G) (y : Colours G)
    (σ : Site (P.targetWord b Δ.rule) ⊕ Site (P.targetWord d Γ.rule)) :
    siteValues v y (tensorTarget Δ Γ σ).1.1 (tensorTarget Δ Γ σ).1.2 =
      Sum.elim (fun t => siteValues (v ∘ Fin.castAdd Γ.cells) y t.1.1 t.1.2)
        (fun t => siteValues (v ∘ Fin.natAdd Δ.cells) (shiftColours b.length y) t.1.1 t.1.2)
        σ := by
  rcases σ with ⟨⟨_ | p, k⟩, hk⟩ | ⟨⟨_ | p, k⟩, hk⟩ <;> rfl

theorem incidence_tensor_aux (Δ : Diagram P G a b) (Γ : Diagram P G c d)
    (u v : Fin (Δ.cells + Γ.cells) → Colours G) (x y : Colours G) :
    (tensor Δ Γ).Incidence u v x y ↔
      Δ.Incidence (fun i => u (Fin.castAdd Γ.cells i)) (fun i => v (Fin.castAdd Γ.cells i)) x y ∧
        Γ.Incidence (fun i => u (Fin.natAdd Δ.cells i)) (fun i => v (Fin.natAdd Δ.cells i))
          (shiftColours a.length x) (shiftColours b.length y) := by
  have key (σ : Site (P.sourceWord a Δ.rule) ⊕ Site (P.sourceWord c Γ.rule)) :
      (siteValues u x (tensorSource Δ Γ σ).1.1 (tensorSource Δ Γ σ).1.2 =
        act ((tensor Δ Γ).label (tensorSource Δ Γ σ))
          (siteValues v y ((tensor Δ Γ).edge (tensorSource Δ Γ σ)).1.1
            ((tensor Δ Γ).edge (tensorSource Δ Γ σ)).1.2)) ↔
      Sum.elim (fun s => siteValues (u ∘ Fin.castAdd Γ.cells) x s.1.1 s.1.2 =
          act (Δ.label s) (siteValues (v ∘ Fin.castAdd Γ.cells) y (Δ.edge s).1.1
            (Δ.edge s).1.2))
        (fun s => siteValues (u ∘ Fin.natAdd Δ.cells) (shiftColours a.length x) s.1.1 s.1.2 =
          act (Γ.label s) (siteValues (v ∘ Fin.natAdd Δ.cells) (shiftColours b.length y)
            (Γ.edge s).1.1 (Γ.edge s).1.2)) σ := by
    change (siteValues u x (tensorSource Δ Γ σ).1.1 (tensorSource Δ Γ σ).1.2 =
        act (Sum.elim Δ.label Γ.label ((tensorSource Δ Γ).symm (tensorSource Δ Γ σ)))
          (siteValues v y (tensorTarget Δ Γ (Equiv.sumCongr Δ.edge Γ.edge
            ((tensorSource Δ Γ).symm (tensorSource Δ Γ σ)))).1.1
            (tensorTarget Δ Γ (Equiv.sumCongr Δ.edge Γ.edge
            ((tensorSource Δ Γ).symm (tensorSource Δ Γ σ)))).1.2)) ↔ _
    rw [Equiv.symm_apply_apply, siteValues_tensorSource, siteValues_tensorTarget]
    rcases σ with σ | σ <;> rfl
  constructor
  · intro h
    exact ⟨fun s => (key (.inl s)).mp (h _), fun s => (key (.inr s)).mp (h _)⟩
  · rintro ⟨h₁, h₂⟩ s
    obtain ⟨σ, rfl⟩ := (tensorSource Δ Γ).surjective s
    refine (key σ).mpr ?_
    rcases σ with σ | σ
    · exact h₁ σ
    · exact h₂ σ


theorem incidence_tensor (Δ : Diagram P G a b) (Γ : Diagram P G c d)
    (u v : Fin (tensor Δ Γ).cells → Colours G) (x y : Colours G) :
    (tensor Δ Γ).Incidence u v x y ↔
      Δ.Incidence (fun i => u (Fin.castAdd Γ.cells i)) (fun i => v (Fin.castAdd Γ.cells i)) x y ∧
        Γ.Incidence (fun i => u (Fin.natAdd Δ.cells i)) (fun i => v (Fin.natAdd Δ.cells i))
          (shiftColours a.length x) (shiftColours b.length y) :=
  incidence_tensor_aux Δ Γ u v x y
end

end B0196
