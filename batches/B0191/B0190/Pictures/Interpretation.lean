module

public import B0190.Pictures.Evaluation
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α V : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b : List α}

structure Interpretation (P : Presentation α) (G : α → Type*) [∀ x, Group (G x)]
    (V : Type*) where
  table : ∀ r, (Fin (P.lhs r).length → V) ≃ (Fin (P.rhs r).length → V)
  action : ∀ x, G x →* Equiv.Perm V

namespace Interpretation

variable (M : Interpretation P G V) [Inhabited V]

def step (r : P.Name × Bool) :
    (Fin (P.input r).length → V) ≃ (Fin (P.output r).length → V) := by
  obtain ⟨r, _ | _⟩ := r
  · exact (M.table r).symm
  · exact M.table r

def ruleMap (r : P.Name × Bool) (x : ℕ → V) (j : ℕ) : V :=
  if h : j < (P.output r).length then M.step r (fun i => x i) ⟨j, h⟩ else default

theorem ruleMap_apply (r : P.Name × Bool) (x : ℕ → V) (i : Fin (P.output r).length) :
    M.ruleMap r x i = M.step r (fun j => x j) i := by
  simp [ruleMap]

theorem agrees_ruleMap (r : P.Name × Bool) (x y : ℕ → V)
    (h : Agrees (P.input r).length x y) :
    Agrees (P.output r).length (M.ruleMap r x) (M.ruleMap r y) := by
  intro i hi
  simp [ruleMap, hi, show (fun j : Fin (P.input r).length => x j) =
    (fun j : Fin (P.input r).length => y j) from funext fun j => h j j.isLt]

theorem agrees_inverse (r : P.Name × Bool) (x y : ℕ → V) :
    Agrees (P.output r).length y (M.ruleMap r x) ↔
      Agrees (P.input r).length x (M.ruleMap (r.1, !r.2) y) := by
  have he (s : P.Name × Bool) (u v : ℕ → V) :
      Agrees (P.output s).length v (M.ruleMap s u) ↔
        (fun j : Fin (P.output s).length => v j) = M.step s (fun i => u i) := by
    constructor
    · intro h
      funext i
      exact (h i i.isLt).trans (M.ruleMap_apply s u i)
    · intro h j hj
      exact (congrFun h ⟨j, hj⟩).trans (M.ruleMap_apply s u ⟨j, hj⟩).symm
  have inv {m n : ℕ} (e : (Fin m → V) ≃ (Fin n → V)) (a : Fin m → V) (b : Fin n → V) :
      b = e a ↔ a = e.symm b := by
    constructor <;> intro h <;> rw [h] <;> simp
  obtain ⟨r, _ | _⟩ := r
  · exact (he (r, false) x y).trans ((inv (M.table r).symm _ _).trans (he (r, true) y x).symm)
  · exact (he (r, true) x y).trans ((inv (M.table r) _ _).trans (he (r, false) y x).symm)

def edgeMap (l : (x : α) × G x) : Equiv.Perm V := (M.action l.1 l.2).symm

def Evaluates (Δ : Diagram P G a b) (x : Fin a.length → V) (y : Fin b.length → V) : Prop :=
  Evaluation Δ.edge (M.edgeMap ∘ Δ.label) (M.ruleMap ∘ Δ.rule) x y

def ReverseEvaluation (Δ : Diagram P G a b) (y : Fin b.length → V) (x : Fin a.length → V) :
    Prop :=
  Evaluation Δ.edge.symm (fun t => (M.edgeMap (Δ.label (Δ.edge.symm t))).symm)
    (fun i => M.ruleMap ((Δ.rule i).1, !(Δ.rule i).2)) y x

theorem evaluates_iff (Δ : Diagram P G a b) (x : Fin a.length → V) (y : Fin b.length → V) :
    M.Evaluates Δ x y ↔ M.ReverseEvaluation Δ y x := by
  constructor
  · rintro ⟨u, v, hu, hv, hw, hc⟩
    refine ⟨v, u, hv, hu, ?_, fun c => (M.agrees_inverse _ _ _).mp (hc c)⟩
    intro t
    obtain ⟨s, rfl⟩ := Δ.edge.surjective t
    simp [hw, Function.comp_apply]
  · rintro ⟨v, u, hv, hu, hw, hc⟩
    refine ⟨u, v, hu, hv, ?_, fun c => (M.agrees_inverse _ _ _).mpr (hc c)⟩
    intro s
    have h := hw (Δ.edge s)
    rw [Equiv.symm_apply_apply] at h
    rw [h]
    simp

omit [∀ x, Group (G x)] [Inhabited V] in
theorem reverse_acyclic (Δ : Diagram P G a b) :
    ∃ h : Fin Δ.cells → ℕ, ∀ t i j, t.val.1 = some i →
      (Δ.edge.symm t).val.1 = some j → h i < h j := by
  obtain ⟨f, hf⟩ := Δ.acyclic
  refine ⟨fun i => Finset.univ.sup f - f i, ?_⟩
  intro t i j hi hj
  have hh := hf (Δ.edge.symm t) j i hj (by simpa)
  have he : f i ≤ Finset.univ.sup f := Finset.le_sup (f := f) (Finset.mem_univ _)
  dsimp only
  omega

theorem exists_equiv (Δ : Diagram P G a b) :
    ∃ e : (Fin a.length → V) ≃ (Fin b.length → V), ∀ x, M.Evaluates Δ x (e x) := by
  have hf (x : Fin a.length → V) : ∃ y, M.Evaluates Δ x y :=
    exists_evaluation _ _ _ (fun i => M.agrees_ruleMap (Δ.rule i)) Δ.acyclic x
  have hr (c : Fin Δ.cells) (x y : ℕ → V) :
      Agrees (P.output (Δ.rule c)).length x y →
        Agrees (P.input (Δ.rule c)).length
          (M.ruleMap ((Δ.rule c).1, !(Δ.rule c).2) x)
          (M.ruleMap ((Δ.rule c).1, !(Δ.rule c).2) y) := by
    cases h : Δ.rule c with
    | mk r d =>
      cases d
      · exact M.agrees_ruleMap (r, true) x y
      · exact M.agrees_ruleMap (r, false) x y
  have hb (y : Fin b.length → V) : ∃ x, M.ReverseEvaluation Δ y x :=
    exists_evaluation _ _ _ hr (reverse_acyclic Δ) y
  choose f h using hf
  choose g k using hb
  refine ⟨⟨f, g, ?_, ?_⟩, h⟩
  · intro x
    exact evaluation_unique _ _ _ hr (reverse_acyclic Δ) (k _) ((M.evaluates_iff _ _ _).mp (h x))
  · intro y
    exact evaluation_unique _ _ _ (fun i => M.agrees_ruleMap (Δ.rule i)) Δ.acyclic
      (h _) ((M.evaluates_iff _ _ _).mpr (k y))

def evaluate (Δ : Diagram P G a b) : (Fin a.length → V) ≃ (Fin b.length → V) :=
  (M.exists_equiv Δ).choose

theorem evaluates (Δ : Diagram P G a b) (x : Fin a.length → V) :
    M.Evaluates Δ x (M.evaluate Δ x) :=
  (M.exists_equiv Δ).choose_spec x

theorem evaluate_eq {Δ : Diagram P G a b} {x : Fin a.length → V} {y : Fin b.length → V}
    (h : M.Evaluates Δ x y) : M.evaluate Δ x = y :=
  evaluation_unique _ _ _ (fun i => M.agrees_ruleMap (Δ.rule i)) Δ.acyclic (M.evaluates _ _) h

end Interpretation

end Diagram

end

end B0190.Statements
