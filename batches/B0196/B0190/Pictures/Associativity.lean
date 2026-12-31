module

public import B0190.Pictures.Substitution

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

def comp (Δ : Diagram P G a b) (Γ : Diagram P G b c) : Diagram P G a c :=
  (Gluing.ofPair Δ Γ).composite

theorem isComposite_comp (Δ : Diagram P G a b) (Γ : Diagram P G b c) :
    Δ.IsComposite Γ (Δ.comp Γ) :=
  (Gluing.ofPair Δ Γ).isComposite

theorem Readable.comp {Δ : Diagram P G a b} {Γ : Diagram P G b c} {g : Geometry}
    (h : Δ.Readable g) (k : Γ.Readable g) : (Δ.comp Γ).Readable g :=
  .composite Δ Γ _ h k (Δ.isComposite_comp Γ)

def Equivalent (Δ Γ : Diagram P G a b) : Prop :=
  ∃ e : Fin Δ.cells ≃ Fin Γ.cells, (∀ i, Γ.rule (e i) = Δ.rule i) ∧
    ∀ u v x y, Γ.Incidence u v x y ↔ Δ.Incidence (u ∘ e) (v ∘ e) x y

theorem Equivalent.isomorphic {Δ Γ : Diagram P G a b} (h : Δ.Equivalent Γ) :
    Δ.Isomorphic Γ := by
  obtain ⟨e, he, hw⟩ := h
  exact isomorphic_of_incidence e he (fun u v x y => (hw u v x y).mp)

theorem Equivalent.refl (Δ : Diagram P G a b) : Δ.Equivalent Δ :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ _ _ _ => Iff.rfl⟩

theorem Equivalent.symm {Δ Γ : Diagram P G a b} (h : Δ.Equivalent Γ) : Γ.Equivalent Δ := by
  obtain ⟨e, he, hw⟩ := h
  refine ⟨e.symm, fun i => by rw [← he, Equiv.apply_symm_apply], ?_⟩
  intro u v x y
  rw [hw]
  simp [Function.comp_def]

theorem Equivalent.trans {Δ Γ Θ : Diagram P G a b} (h : Δ.Equivalent Γ)
    (k : Γ.Equivalent Θ) : Δ.Equivalent Θ := by
  obtain ⟨e, he, hw⟩ := h
  obtain ⟨f, hf, hv⟩ := k
  exact ⟨e.trans f, fun i => (hf _).trans (he i),
    fun u v x y => (hv _ _ _ _).trans (hw _ _ _ _)⟩

theorem equivalent_composites {Δ Δ' : Diagram P G a b} {Γ Γ' : Diagram P G b c}
    {Θ Θ' : Diagram P G a c} (h : Δ.IsComposite Γ Θ) (h' : Δ'.IsComposite Γ' Θ')
    (hΔ : Δ.Equivalent Δ') (hΓ : Γ.Equivalent Γ') : Θ.Equivalent Θ' := by
  obtain ⟨e, hl, hr, hw⟩ := h.incidence
  obtain ⟨e', hl', hr', hw'⟩ := h'.incidence
  obtain ⟨f, hf, h₁⟩ := hΔ
  obtain ⟨g, hg, h₂⟩ := hΓ
  let k := e.symm.trans ((Equiv.sumCongr f g).trans e')
  have kl (i) : k (e (.inl i)) = e' (.inl (f i)) := by simp [k]
  have kr (i) : k (e (.inr i)) = e' (.inr (g i)) := by simp [k]
  refine ⟨k, ?_, ?_⟩
  · intro i
    obtain ⟨j | j, rfl⟩ := e.surjective i
    · rw [kl, hl', hf, hl]
    · rw [kr, hr', hg, hr]
  intro u v x y
  rw [hw', hw]
  apply exists_congr
  intro z
  rw [h₁, h₂]
  simp only [Function.comp_def, kl, kr]

theorem Equivalent.comp {Δ Δ' : Diagram P G a b} {Γ Γ' : Diagram P G b c}
    (h : Δ.Equivalent Δ') (k : Γ.Equivalent Γ') : (Δ.comp Γ).Equivalent (Δ'.comp Γ') :=
  equivalent_composites (isComposite_comp _ _) (isComposite_comp _ _) h k

theorem comp_assoc (Δ : Diagram P G a b) (Γ : Diagram P G b c) (Θ : Diagram P G c d) :
    ((Δ.comp Γ).comp Θ).Equivalent (Δ.comp (Γ.comp Θ)) := by
  obtain ⟨e, el, er, ew⟩ := (Δ.isComposite_comp Γ).incidence
  obtain ⟨f, fl, fr, fw⟩ := (Γ.isComposite_comp Θ).incidence
  obtain ⟨g, gl, gr, gw⟩ := ((Δ.comp Γ).isComposite_comp Θ).incidence
  obtain ⟨h, hl, hr, hw⟩ := (Δ.isComposite_comp (Γ.comp Θ)).incidence
  let k := g.symm.trans ((Equiv.sumCongr e.symm (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) f).trans h)))
  have k₁ (i) : k (g (.inl (e (.inl i)))) = h (.inl i) := by simp [k]
  have k₂ (i) : k (g (.inl (e (.inr i)))) = h (.inr (f (.inl i))) := by simp [k]
  have k₃ (i) : k (g (.inr i)) = h (.inr (f (.inr i))) := by simp [k]
  refine ⟨k, ?_, ?_⟩
  · intro i
    obtain ⟨j | j, rfl⟩ := g.surjective i
    · obtain ⟨p | p, rfl⟩ := e.surjective j
      · rw [k₁, hl, gl, el]
      · rw [k₂, hr, fl, gl, er]
    · rw [k₃, hr, fr, gr]
  intro u v x y
  simp only [hw, gw, ew, fw, Function.comp_def, k₁, k₂, k₃]
  constructor
  · rintro ⟨s, hs, t, ht, hy⟩
    exact ⟨t, ⟨s, hs, ht⟩, hy⟩
  · rintro ⟨t, ⟨s, hs, ht⟩, hy⟩
    exact ⟨s, hs, t, ht, hy⟩

end Diagram

end

end B0190.Statements
