module

public import B0058.Nilspace.Arrow

@[expose] public section

namespace B0058

open Function

def reflect {ι : Type*} (w v : ι → Fin 2) : ι → Fin 2 :=
  fun i => if w i = 1 then v i else Fin.rev (v i)

theorem reflect_reflect {ι : Type*} (w v : ι → Fin 2) : reflect w (reflect w v) = v := by
  funext i
  simp only [reflect]
  split_ifs <;> simp

theorem reflect_one {ι : Type*} (w : ι → Fin 2) : reflect w 1 = w := by
  funext i
  simp only [reflect, Pi.one_apply]
  split_ifs with hw
  · exact hw.symm
  · rcases fin_two_cases (w i) with h | h <;> simp_all

theorem reflect_eq_one_iff {ι : Type*} (w v : ι → Fin 2) : reflect w v = 1 ↔ v = w := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [reflect, Pi.one_apply] at this
    split_ifs at this with hw
    · rw [this, hw]
    · rcases fin_two_cases (v i) with h' | h' <;> rcases fin_two_cases (w i) with h'' | h'' <;>
        simp_all
  · rintro rfl
    funext i
    simp only [reflect, Pi.one_apply]
    split_ifs with hw
    · exact hw
    · rcases fin_two_cases (v i) with h' | h' <;> simp_all

theorem IsDiscreteCubeMorphism.reflect {ι : Type*} [Fintype ι] (w : ι → Fin 2) :
    IsDiscreteCubeMorphism (B0058.reflect w) := by
  refine IsDiscreteCubeMorphism.of_forall fun i => Or.inr ?_
  by_cases hw : w i = 1
  · exact ⟨i, fun x => x, fun v => by simp [B0058.reflect, hw]⟩
  · exact ⟨i, Fin.rev, fun v => by simp [B0058.reflect, hw]⟩

namespace Nilspace

variable {X : Type*} {N : Nilspace X} {α β : Type*} [Fintype α]

def pointArrow (x y : X) (v : α → Fin 2) : X :=
  if ∀ a, v a = 1 then y else x

variable (N) in
def Rel (s : ℕ) (x y : X) : Prop :=
  pointArrow (α := Fin (s + 1)) x y ∈ N.cubeOn (Fin (s + 1))

theorem pointArrow_comp {γ : Type*} [Fintype γ] (σ : γ → α) (hσ : Surjective σ) (x y : X) :
    (fun v : α → Fin 2 => pointArrow (α := γ) x y (v ∘ σ)) = pointArrow x y := by
  funext v
  have : (∀ c, (v ∘ σ) c = 1) ↔ ∀ a, v a = 1 :=
    ⟨fun h a => by obtain ⟨c, rfl⟩ := hσ a; exact h c, fun h c => h (σ c)⟩
  simp only [pointArrow]
  exact ite_eq_ite_of_iff this

theorem rel_iff_of_card {s : ℕ} (hα : Fintype.card α = s + 1) {x y : X} :
    N.Rel s x y ↔ pointArrow (α := α) x y ∈ N.cubeOn α := by
  set e : α ≃ Fin (s + 1) := Fintype.equivFinOfCardEq hα
  rw [Rel, ← mem_cubeOn_equiv e, pointArrow_comp _ e.symm.surjective]

theorem arrow_const_mem_iff [Fintype β] [DecidableEq α] [DecidableEq β] {x y : X} :
    arrow (α := α) (fun _ : β → Fin 2 => x) (fun _ => y) ∈ N.cubeOn (α ⊕ β) ↔
      pointArrow (α := α) x y ∈ N.cubeOn α := by
  constructor
  · intro h
    have hφ : IsDiscreteCubeMorphism (fun w : α → Fin 2 => Sum.elim w (fun _ : β => 0)) := by
      refine IsDiscreteCubeMorphism.of_forall fun i => ?_
      rcases i with a | b
      · exact Or.inr ⟨a, fun x => x, fun _ => rfl⟩
      · exact Or.inl ⟨0, fun _ => rfl⟩
    convert comp_mem_cubeOn h hφ using 1
    funext w
    simp only [Function.comp_apply, arrow, pointArrow, Sum.elim_inl]
    exact ite_eq_ite_of_iff Iff.rfl
  · intro h
    convert comp_mem_cubeOn h (IsDiscreteCubeMorphism.reindex (Sum.inl : α → α ⊕ β)) using 1
    funext v
    simp only [Function.comp_apply, arrow, pointArrow]

theorem rel_iff_arrow {s : ℕ} {x y : X} : N.Rel s x y ↔
    arrow (α := Fin (s + 1)) (fun _ : Empty → Fin 2 => x) (fun _ => y)
      ∈ N.cubeOn (Fin (s + 1) ⊕ Empty) := by
  rw [arrow_const_mem_iff]
  exact Iff.rfl

theorem Rel.refl (s : ℕ) (x : X) : N.Rel s x x := by
  have h := const_mem_cubeOn (N := N) (ι := Fin (s + 1)) x
  unfold Rel
  convert h using 1
  funext v
  simp [pointArrow]

theorem Rel.symm {s : ℕ} {x y : X} (h : N.Rel s x y) : N.Rel s y x :=
  rel_iff_arrow.2 (arrow_symm (rel_iff_arrow.1 h))

theorem Rel.trans {s : ℕ} {x y z : X} (h : N.Rel s x y) (h' : N.Rel s y z) : N.Rel s x z :=
  rel_iff_arrow.2 (arrow_trans (rel_iff_arrow.1 h) (rel_iff_arrow.1 h'))

theorem Rel.of_succ {s : ℕ} {x y : X} (h : N.Rel (s + 1) x y) : N.Rel s x y := by
  have hφ : IsDiscreteCubeMorphism (fun w : Fin (s + 1) → Fin 2 => (Fin.cons 1 w : Fin (s + 2) →
      Fin 2)) := by
    refine IsDiscreteCubeMorphism.of_forall fun i => ?_
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact Or.inl ⟨1, fun _ => rfl⟩
    · exact Or.inr ⟨j, fun x => x, fun _ => rfl⟩
  have h' := comp_mem_cubeOn h hφ
  unfold Rel
  convert h' using 1
  funext w
  simp only [Function.comp_apply, pointArrow]
  exact ite_eq_ite_of_iff (by simp [Fin.forall_fin_succ])

theorem Rel.of_le {s t : ℕ} (hst : t ≤ s) {x y : X} (h : N.Rel s x y) : N.Rel t x y := by
  induction s with
  | zero =>
    obtain rfl : t = 0 := by omega
    exact h
  | succ s ih =>
    rcases Nat.lt_or_ge t (s + 1) with hlt | hge
    · exact ih (by omega) h.of_succ
    · obtain rfl : t = s + 1 := by omega
      exact h

theorem rel_of_eqOn [DecidableEq α] {s : ℕ} (hα : Fintype.card α = s + 1)
    {c c' : (α → Fin 2) → X} (hc : c ∈ N.cubeOn α) (hc' : c' ∈ N.cubeOn α)
    (h : ∀ v, v ≠ 1 → c v = c' v) : N.Rel s (c 1) (c' 1) := by
  have hl := comp_mem_cubeOn hc (IsDiscreteCubeMorphism.reindex (Sum.inl : α → α ⊕ Empty))
  have hl' := comp_mem_cubeOn hc' (IsDiscreteCubeMorphism.reindex (Sum.inl : α → α ⊕ Empty))
  have key := arrow_mem_of_eqOn hl hl' (fun v hv => h _ (fun h0 => hv fun a => by
    simpa using congrFun h0 a))
  rw [rel_iff_of_card hα, ← arrow_const_mem_iff (β := Empty)]
  exact key

theorem update_one_mem [DecidableEq α] {s : ℕ} (hα : Fintype.card α = s + 1)
    {c : (α → Fin 2) → X} (hc : c ∈ N.cubeOn α) {y : X} (h : N.Rel s (c 1) y) :
    Function.update c 1 y ∈ N.cubeOn α := by
  have hl := comp_mem_cubeOn hc (IsDiscreteCubeMorphism.reindex (Sum.inl : α → α ⊕ Empty))
  have harrow : arrow (α := α) (fun y' : Empty → Fin 2 => (c ∘ fun v => v ∘ Sum.inl)
      (Sum.elim (fun _ => 1) y')) (fun _ => y) ∈ N.cubeOn (α ⊕ Empty) := by
    rw [rel_iff_of_card hα, ← arrow_const_mem_iff (β := Empty)] at h
    exact h
  have key := update_mem_of_arrow hl harrow
  have hφ : IsDiscreteCubeMorphism (fun w : α → Fin 2 => Sum.elim w (fun _ : Empty => 0)) := by
    refine IsDiscreteCubeMorphism.of_forall fun i => ?_
    rcases i with a | b
    · exact Or.inr ⟨a, fun x => x, fun _ => rfl⟩
    · exact b.elim
  convert comp_mem_cubeOn key hφ using 1
  funext w
  simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_comp_inl]
  by_cases hw : w = 1
  · subst hw
    simp
  · have hw' : ¬ ∀ a, w a = 1 := fun h' => hw (funext h')
    simp [Function.update_of_ne hw, hw']

theorem update_mem [DecidableEq α] {s : ℕ} (hα : Fintype.card α = s + 1)
    {c : (α → Fin 2) → X} (hc : c ∈ N.cubeOn α) (w : α → Fin 2) {y : X}
    (h : N.Rel s (c w) y) : Function.update c w y ∈ N.cubeOn α := by
  have h1 := comp_mem_cubeOn hc (IsDiscreteCubeMorphism.reflect w)
  have h2 : (c ∘ reflect w) 1 = c w := by
    rw [Function.comp_apply, reflect_one]
  have h3 := update_one_mem hα h1 (h2 ▸ h)
  convert comp_mem_cubeOn h3 (IsDiscreteCubeMorphism.reflect w) using 1
  funext v
  simp only [Function.comp_apply]
  by_cases hv : v = w
  · rw [hv, Function.update_self, (reflect_eq_one_iff w w).2 rfl, Function.update_self]
  · rw [Function.update_of_ne hv, Function.update_of_ne (fun h' => hv ((reflect_eq_one_iff w v).1
      h')), Function.comp_apply, reflect_reflect]

theorem mem_of_rel [DecidableEq α] {s : ℕ} (hα : Fintype.card α ≤ s + 1)
    {c c' : (α → Fin 2) → X} (hc : c ∈ N.cubeOn α) (h : ∀ v, N.Rel s (c' v) (c v)) :
    c' ∈ N.cubeOn α := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card α = n := ⟨_, rfl⟩
  cases n with
  | zero => exact mem_cubeOn_of_card_le_one (by omega) c'
  | succ n =>
    have hR : ∀ v, N.Rel n (c v) (c' v) := fun v => ((h v).of_le (by omega)).symm
    suffices key : ∀ D : Finset (α → Fin 2), ∀ d : (α → Fin 2) → X, (∀ v, v ∉ D → d v = c v) →
        (∀ v, N.Rel n (c v) (d v)) → d ∈ N.cubeOn α from
      key Finset.univ c' (fun v hv => absurd (Finset.mem_univ v) hv) hR
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro d hd _
      convert hc using 1
      funext v
      exact hd v (Finset.notMem_empty v)
    | insert w D hw ih =>
      intro d hd hdR
      have h1 : Function.update d w (c w) ∈ N.cubeOn α := by
        refine ih _ (fun v hv => ?_) (fun v => ?_)
        · by_cases hvw : v = w
          · subst hvw
            exact Function.update_self ..
          · rw [Function.update_of_ne hvw]
            exact hd v (by simp [hvw, hv])
        · by_cases hvw : v = w
          · subst hvw
            rw [Function.update_self]
            exact Rel.refl _ _
          · rw [Function.update_of_ne hvw]
            exact hdR v
      have h2 := update_mem hn h1 w (y := d w) (by rw [Function.update_self]; exact hdR w)
      convert h2 using 1
      funext v
      by_cases hvw : v = w
      · subst hvw
        rw [Function.update_self]
      · rw [Function.update_of_ne hvw, Function.update_of_ne hvw]

end Nilspace

end B0058
