module

public import B0190.Pictures.Reversal

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

variable {g : Geometry}

theorem reversible_permutation (P : Presentation α) (G : α → Type*) [∀ x, Group (G x)]
    (e : Fin a.length ≃ Fin b.length) (he : ∀ i, b.get (e i) = a.get i)
    (l : ∀ i, G (a.get i)) (σ : ℕ → ℕ) (hσ : ∀ i, (e i).val = σ i)
    (hg : g.Allows a.length σ) : (permutation P G e he l).Reversible g := by
  obtain ⟨τ, hτ, hg'⟩ := inverse_allowed e σ hσ hg
  have he' (i) : a.get (e.symm i) = b.get i := by rw [← he, Equiv.apply_symm_apply]
  let k : ∀ j, G (b.get j) := fun j => he' j ▸ (l (e.symm j))⁻¹
  have hk (i : Fin a.length) :
      (⟨b.get (e i), k (e i)⟩ : (z : α) × G z) = ⟨a.get i, (l i)⁻¹⟩ := by
    have hc (z z' : α) (hz : z = z') (p : G z) :
        (⟨z', hz ▸ p⟩ : (x : α) × G x) = ⟨z, p⟩ := by subst z'; rfl
    unfold k
    rw [hc, Equiv.symm_apply_apply]
  refine ⟨_, readable_permutation P G e.symm he' k τ hτ hg', .iso ?_⟩
  have h : (permutation P G e he l).IsComposite (permutation P G e.symm he' k)
      (identity P G a) := by
    refine ⟨Equiv.equivOfIsEmpty (Fin 0 ⊕ Fin 0) (Fin 0), fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, ?_, fun _ _ i => Fin.elim0 i⟩
    rintro ⟨⟨_ | c, j⟩, hj⟩ s hs
    · let i : Fin a.length := ⟨j, hj⟩
      have hh : s = Site.boundary _ i := Subtype.ext hs
      subst s
      refine ⟨fun h => ?_, fun _ t ht => ?_⟩
      · change false = true at h
        contradiction
      have hh : t = Site.boundary _ (e i) := Subtype.ext ht
      subst t
      refine ⟨?_, a.get i, l i, (l i)⁻¹, rfl, hk i, ?_⟩
      · change (none, i.val) = (none, (e.symm (e i)).val)
        rw [Equiv.symm_apply_apply]
      · rw [mul_inv_cancel]
        rfl
    · exact Fin.elim0 c
  exact h.equivalent

theorem IsPermutation.reversible {Δ : Diagram P G a b} {σ : ℕ → ℕ} (h : Δ.IsPermutation σ)
    (hg : g.Allows a.length σ) : Δ.Reversible g := by
  obtain ⟨n, rule, w, l, hw, hl, hd⟩ := Δ
  obtain ⟨hn, hσ⟩ := h
  change n = 0 at hn
  subst n
  have h₀ : rule = Fin.elim0 := funext (fun i => i.elim0)
  subst rule
  let e : Fin a.length ≃ Fin b.length :=
    boundarySiteEquiv.trans (w.trans boundarySiteEquiv.symm)
  have he (i : Fin a.length) : b.get (e i) = a.get i := by
    have hh := hw (boundarySiteEquiv i)
    generalize hy : w (boundarySiteEquiv i) = t at hh
    change b.get (boundarySiteEquiv.symm (w (boundarySiteEquiv i))) = a.get i
    rw [hy]
    obtain ⟨⟨_ | c, j⟩, hj⟩ := t
    · exact hh
    · exact c.elim0
  have hs (i : Fin a.length) : (e i).val = σ i :=
    congrArg Prod.snd (hσ (boundarySiteEquiv i))
  have hz (i : Fin a.length) : (l (boundarySiteEquiv i)).1 = a.get i :=
    hl (boundarySiteEquiv i)
  let k : ∀ i, G (a.get i) := fun i => hz i ▸ (l (boundarySiteEquiv i)).2
  have hk (i : Fin a.length) :
      (⟨a.get i, k i⟩ : (z : α) × G z) = l (boundarySiteEquiv i) := by
    have hc (z : α) (p : (x : α) × G x) (h : p.1 = z) :
        (⟨z, h ▸ p.2⟩ : (x : α) × G x) = p := by subst z; rfl
    exact hc _ _ (hz i)
  apply Reversible.of_equivalent (reversible_permutation P G e he k σ hs hg)
  apply Isomorphic.equivalent
  refine ⟨Equiv.refl (Fin 0), fun i => Fin.elim0 i, ?_⟩
  intro s t ht
  change t.val = (s.val.1.map id, s.val.2) at ht
  have hst : t = s := Subtype.ext (by simpa using ht)
  subst t
  obtain ⟨i, rfl⟩ := boundarySiteEquiv.surjective s
  refine ⟨?_, hk i⟩
  change (boundarySiteEquiv (f := P.targetWord b Fin.elim0) (e i)).val =
    ((w (boundarySiteEquiv i)).val.1.map id, (w (boundarySiteEquiv i)).val.2)
  change (boundarySiteEquiv (boundarySiteEquiv.symm (w (boundarySiteEquiv i)))).val = _
  simp

theorem Readable.reversible {Δ : Diagram P G a b} (h : Δ.Readable g) : Δ.Reversible g := by
  induction h with
  | permutation _ _ h hg => exact h.reversible hg
  | elementary _ h => exact h.reversible
  | composite _ _ _ _ _ h ih ih' => exact ih.comp ih' h

end Diagram

end

end B0190.Statements
