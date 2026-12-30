module

public import B0190.Pictures.Interpretation

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram.Interpretation

variable {α V : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c : List α} (M : Interpretation P G V) [Inhabited V]

omit [Inhabited V] in
theorem edgeMap_mul (x : α) (g h : G x) (v : V) :
    M.edgeMap ⟨x, g * h⟩ v = M.edgeMap ⟨x, h⟩ (M.edgeMap ⟨x, g⟩ v) := by
  simp [edgeMap]
  rfl

omit [Inhabited V] in
theorem edgeMap_one (p : (x : α) × G x) (h : p.2 = 1) (v : V) :
    M.edgeMap p v = v := by
  simp [edgeMap, h]
  rfl

theorem evaluate_isomorphic {Δ Γ : Diagram P G a b} (h : Δ.Isomorphic Γ) :
    M.evaluate Δ = M.evaluate Γ := by
  obtain ⟨e, he, hw⟩ := h
  apply Equiv.ext
  intro x
  apply M.evaluate_eq
  obtain ⟨u, v, hu, hv, hl, hc⟩ := M.evaluates Γ x
  refine ⟨u ∘ Option.map e, v ∘ Option.map e, hu, hv, ?_, ?_⟩
  · intro s
    let t := Site.map (F := P.sourceWord a Γ.rule) e
      (by rintro (_ | i); · rfl
          simp [Presentation.sourceWord, he]) s
    obtain ⟨ht, ht'⟩ := hw s t rfl
    have hh := hl t
    rw [ht, Function.comp_apply, ht'] at hh
    exact hh
  · intro i
    have hh := hc (e i)
    simp only [Function.comp_apply, Presentation.sourceWord, he] at hh
    exact hh

theorem dipole_agrees (Δ : Diagram P G a b) (i j : Fin Δ.cells)
    (hr : Δ.rule j = ((Δ.rule i).1, !(Δ.rule i).2))
    (hw : ∀ s : Site (P.sourceWord a Δ.rule), s.val.1 = some i →
      (Δ.edge s).val = (some j, s.val.2) ∧ (Δ.label s).2 = 1)
    (u v : Values Δ.cells V)
    (hl : ∀ s, v (Δ.edge s).val.1 (Δ.edge s).val.2 =
      M.edgeMap (Δ.label s) (u s.val.1 s.val.2))
    (hc : ∀ c, Agrees (P.output (Δ.rule c)).length (u (some c))
      (M.ruleMap (Δ.rule c) (v (some c)))) :
    Agrees (P.input (Δ.rule i)).length (u (some j)) (v (some i)) := by
  have ha : Agrees (P.output (Δ.rule i)).length (u (some i)) (v (some j)) := by
    intro k hk
    let s : Site (P.sourceWord a Δ.rule) := ⟨(some i, k), hk⟩
    obtain ⟨h, h'⟩ := hw s rfl
    have hh := hl s
    rw [h, M.edgeMap_one _ h'] at hh
    exact hh.symm
  have hh := hc j
  rw [hr] at hh
  have he : P.output ((Δ.rule i).1, !(Δ.rule i).2) = P.input (Δ.rule i) := by
    cases Δ.rule i with
    | mk r d => cases d <;> rfl
  rw [he] at hh
  have hv := (M.agrees_inverse (Δ.rule i) (v (some i)) (v (some j))).mp
    (fun k hk => (ha k hk).symm.trans (hc i k hk))
  exact fun k hk => (hh k hk).trans (hv k hk).symm

theorem evaluate_deletion {Δ Γ : Diagram P G a b} (h : Δ.IsDipoleDeletion Γ) :
    M.evaluate Γ = M.evaluate Δ := by
  obtain ⟨i, j, e, hr, hw, _, _, he, hd⟩ := h
  apply Equiv.ext
  intro x
  apply M.evaluate_eq
  obtain ⟨u, v, hu, hv, hl, hc⟩ := M.evaluates Δ x
  have ha := M.dipole_agrees Δ i j hr hw u v hl hc
  refine ⟨u ∘ Option.map e, v ∘ Option.map e, hu, hv, ?_, ?_⟩
  · intro s'
    let s := Site.map (F := P.sourceWord a Δ.rule) e
      (by rintro (_ | k); · rfl
          simp [Presentation.sourceWord, he]) s'
    obtain ⟨h₁, h₂⟩ := hd s' s rfl
    have hs := hl s
    by_cases h : (Δ.edge s).val.1 = some i
    · have hk := (Δ.edge s).property
      rw [h] at hk hs
      change (Δ.edge s).val.2 < (P.input (Δ.rule i)).length at hk
      have hlen : P.output (Δ.rule j) = P.input (Δ.rule i) := by
        rw [hr]
        cases Δ.rule i with
        | mk r d => cases d <;> rfl
      let t : Site (P.sourceWord a Δ.rule) :=
        ⟨(some j, (Δ.edge s).val.2), by change _ < (P.output (Δ.rule j)).length; rwa [hlen]⟩
      obtain ⟨ht, z, p, q, hp, hq, hz⟩ := h₂ h t rfl
      have hh := hl t
      rw [ht, Function.comp_apply, hq] at hh
      rw [Function.comp_apply, hp] at hs
      have hj : u t.val.1 t.val.2 = M.edgeMap ⟨z, p⟩ (u s.val.1 s.val.2) :=
        (ha _ hk).trans hs
      rw [hj, ← M.edgeMap_mul, ← hz] at hh
      exact hh
    · obtain ⟨ht, ht'⟩ := h₁ h
      rw [ht, Function.comp_apply, ← ht'] at hs
      exact hs
  · intro k
    have hh := hc (e k)
    simp only [Function.comp_apply, Presentation.sourceWord, he] at hh
    exact hh

end Diagram.Interpretation

end

end B0190.Statements
