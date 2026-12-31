module

public import B0196.Pictures.Recast
public import B0190.Pictures.Separation

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram

namespace Interpretation

variable {α V : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  (M : Diagram.Interpretation P G V) [Inhabited V] {a b : List α}

omit [Inhabited V] in
theorem edgeMap_one (x : α) (t : V) : M.edgeMap ⟨x, 1⟩ t = t := by
  simp only [Diagram.Interpretation.edgeMap, map_one]
  rfl

theorem evaluate_identity (a : List α) : M.evaluate (identity P G a) = Equiv.refl _ := by
  ext z i
  rw [identity, M.evaluate_straight]
  simp only [Pi.one_apply, map_one]
  rfl

theorem evaluate_straight_symm (l : ∀ i, G (a.get i)) (z : Fin a.length → V) (i : Fin a.length) :
    (M.evaluate (straight G P a l)).symm z i = M.action (a.get i) (l i) (z i) := by
  have h : (M.evaluate (straight G P a l)).symm z = fun j => M.action (a.get j) (l j) (z j) := by
    rw [Equiv.symm_apply_eq]
    funext j
    rw [M.evaluate_straight]
    simp
  rw [h]

theorem evaluate_reduces (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) {Δ Γ : Diagram P G a b}
    (h : Δ.Reduces Γ) : M.evaluate Δ = M.evaluate Γ := by
  induction h with
  | iso h => exact M.evaluate_isomorphic h.isomorphic
  | delete h => exact (M.evaluate_deletion (h.deletion hn)).symm
  | trans _ _ h k => exact h.trans k

theorem evaluate_comp {c : List α} (Δ : Diagram P G a b) (Γ : Diagram P G b c) :
    M.evaluate (Δ.comp Γ) = (M.evaluate Δ).trans (M.evaluate Γ) :=
  M.evaluate_composite (isComposite_comp Δ Γ)

theorem evaluate_eq_symm (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) {Δ : Diagram P G a b}
    {Γ : Diagram P G b a} (h : (Δ.comp Γ).Reduces (identity P G a)) :
    M.evaluate Γ = (M.evaluate Δ).symm := by
  have k := evaluate_reduces M hn h
  rw [evaluate_comp, evaluate_identity] at k
  calc M.evaluate Γ = (M.evaluate Δ).symm.trans ((M.evaluate Δ).trans (M.evaluate Γ)) := by
        ext x
        simp
    _ = (M.evaluate Δ).symm := by rw [k, Equiv.trans_refl]

theorem evaluate_elementary_apply (p s : List α) (r : P.Name × Bool)
    (w : Fin (p ++ P.input r ++ s).length → V) :
    (∀ (i : ℕ) (hi : i < p.length),
      M.evaluate (elementary p s P G r) w ⟨i, by simp only [List.length_append]; omega⟩ =
        w ⟨i, by simp only [List.length_append]; omega⟩) ∧
    (∀ (i : ℕ) (hi : i < (P.output r).length),
      M.evaluate (elementary p s P G r) w ⟨p.length + i, by simp only [List.length_append]; omega⟩ =
        M.step r (fun j => w ⟨p.length + j, by
          simp only [List.length_append]; have := j.isLt; omega⟩) ⟨i, hi⟩) ∧
    (∀ (i : ℕ) (hi : i < s.length),
      M.evaluate (elementary p s P G r) w
          ⟨p.length + (P.output r).length + i, by simp only [List.length_append]; omega⟩ =
        w ⟨p.length + (P.input r).length + i, by simp only [List.length_append]; omega⟩) := by
  obtain ⟨u, v, hu, hv, hl, hc⟩ := M.evaluates (elementary p s P G r) w
  have hb (j : ℕ) (hj : j < p.length + (P.input r).length + s.length) :
      v (elementaryEdge p (P.input r) (P.output r) s
          ⟨(none, j), by simpa only [siteWord, List.length_append] using hj⟩).val.1
        (elementaryEdge p (P.input r) (P.output r) s
          ⟨(none, j), by simpa only [siteWord, List.length_append] using hj⟩).val.2 =
        u none j :=
    (hl (Site.boundary _ ⟨j, by
      change j < (p ++ P.input r ++ s).length
      simpa only [List.length_append] using hj⟩)).trans (edgeMap_one M _ _)
  have hcell (i : ℕ) (hi : i < (P.output r).length) :
      v none (p.length + i) = u (some (0 : Fin 1)) i :=
    (hl ⟨(some (0 : Fin 1), i), hi⟩).trans (edgeMap_one M _ _)
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have h := hb i (by omega)
    simp [elementaryEdge, hi] at h
    exact (hv _).symm.trans (h.trans (hu ⟨i, by
      change i < (p ++ P.input r ++ s).length; simp only [List.length_append]; omega⟩))
  · refine (hv _).symm.trans ((hcell i hi).trans ((hc (0 : Fin 1) i hi).trans
      ((M.ruleMap_apply r _ ⟨i, hi⟩).trans ?_)))
    refine congrArg (fun f => M.step r f ⟨i, hi⟩) (funext fun k => ?_)
    have h₁ : ¬ p.length + k < p.length := by omega
    have h₂ : p.length + k < p.length + (P.input r).length := by have := k.isLt; omega
    have h := hb (p.length + k) (by have := k.isLt; omega)
    simp [elementaryEdge, h₁, h₂] at h
    exact h.trans (hu ⟨p.length + k, by
      change p.length + k < (p ++ P.input r ++ s).length
      simp only [List.length_append]; have := k.isLt; omega⟩)
  · have h₁ : ¬ p.length + (P.input r).length + i < p.length := by omega
    have h₂ : ¬ p.length + (P.input r).length + i < p.length + (P.input r).length := by omega
    have h₃ : p.length + (P.input r).length + i - (P.input r).length + (P.output r).length =
        p.length + (P.output r).length + i := by omega
    have h := hb (p.length + (P.input r).length + i) (by omega)
    simp [elementaryEdge, h₁, h₂, h₃] at h
    exact (hv _).symm.trans (h.trans (hu ⟨p.length + (P.input r).length + i, by
      change p.length + (P.input r).length + i < (p ++ P.input r ++ s).length
      simp only [List.length_append]; omega⟩))


theorem evaluate_recast_elementary_apply (p s : List α) (r : P.Name × Bool)
    (ha : p ++ P.input r ++ s = a) (hb : p ++ P.output r ++ s = b) (w : Fin a.length → V) :
    (∀ (i : ℕ) (hi : i < p.length),
      M.evaluate (recast (elementary p s P G r) ha hb) w
          ⟨i, by rw [← hb]; simp only [List.length_append]; omega⟩ =
        w ⟨i, by rw [← ha]; simp only [List.length_append]; omega⟩) ∧
    (∀ (i : ℕ) (hi : i < (P.output r).length),
      M.evaluate (recast (elementary p s P G r) ha hb) w
          ⟨p.length + i, by rw [← hb]; simp only [List.length_append]; omega⟩ =
        M.step r (fun j => w ⟨p.length + j, by
          rw [← ha]; simp only [List.length_append]; have := j.isLt; omega⟩) ⟨i, hi⟩) ∧
    (∀ (i : ℕ) (hi : i < s.length),
      M.evaluate (recast (elementary p s P G r) ha hb) w
          ⟨p.length + (P.output r).length + i, by
            rw [← hb]; simp only [List.length_append]; omega⟩ =
        w ⟨p.length + (P.input r).length + i, by
          rw [← ha]; simp only [List.length_append]; omega⟩) := by
  subst ha hb
  exact evaluate_elementary_apply M p s r w

end Interpretation

end B0196
