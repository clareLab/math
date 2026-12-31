module

public import B0196.Pictures.Tensor
public import B0196.Pictures.Composite
public import B0190.Pictures.Compatibility

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram

noncomputable section

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d a' b' c' d' : List α}

omit [∀ x, Group (G x)] in
theorem siteValues_source_congr (Δ : Diagram P G a b) (u : Fin Δ.cells → Colours G)
    {x x' : Colours G} (hx : ∀ i < a.length, x i = x' i) (s : Site (P.sourceWord a Δ.rule)) :
    siteValues u x s.1.1 s.1.2 = siteValues u x' s.1.1 s.1.2 := by
  obtain ⟨⟨_ | i, j⟩, hj⟩ := s
  · exact hx j hj
  · rfl

omit [∀ x, Group (G x)] in
theorem siteValues_target_congr (Δ : Diagram P G a b) (v : Fin Δ.cells → Colours G)
    {y y' : Colours G} (hy : ∀ i < b.length, y i = y' i) (t : Site (P.targetWord b Δ.rule)) :
    siteValues v y t.1.1 t.1.2 = siteValues v y' t.1.1 t.1.2 := by
  obtain ⟨⟨_ | i, j⟩, hj⟩ := t
  · exact hy j hj
  · rfl

theorem incidence_congr (Δ : Diagram P G a b) (u v : Fin Δ.cells → Colours G)
    {x x' y y' : Colours G} (hx : ∀ i < a.length, x i = x' i)
    (hy : ∀ i < b.length, y i = y' i) :
    Δ.Incidence u v x y ↔ Δ.Incidence u v x' y' := by
  unfold Incidence
  refine forall_congr' fun s => ?_
  rw [siteValues_source_congr Δ u hx s, siteValues_target_congr Δ v hy (Δ.edge s)]

def joinColours (n : ℕ) (y z : Colours G) : Colours G :=
  fun i => if i < n then y i else z (i - n)

omit [∀ x, Group (G x)] in
theorem joinColours_lt (n : ℕ) (y z : Colours G) {i : ℕ} (h : i < n) :
    joinColours n y z i = y i := by
  simp [joinColours, h]

omit [∀ x, Group (G x)] in
theorem shiftColours_joinColours (n : ℕ) (y z : Colours G) :
    shiftColours n (joinColours n y z) = z := by
  funext i
  simp [shiftColours, joinColours]

omit [∀ x, Group (G x)] in
theorem tensor_rule_castAdd (Δ : Diagram P G a b) (Γ : Diagram P G c d) (i : Fin Δ.cells) :
    (tensor Δ Γ).rule (Fin.castAdd Γ.cells i) = Δ.rule i := by
  simp [tensor, tensorRule]

omit [∀ x, Group (G x)] in
theorem tensor_rule_natAdd (Δ : Diagram P G a b) (Γ : Diagram P G c d) (i : Fin Γ.cells) :
    (tensor Δ Γ).rule (Fin.natAdd Δ.cells i) = Γ.rule i := by
  simp [tensor, tensorRule]

def interchangeEquiv (k l m n : ℕ) : Fin ((k + l) + (m + n)) ≃ Fin ((k + m) + (l + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans
      ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)))

theorem interchangeEquiv_cc {k l m n : ℕ} (i : Fin k) :
    interchangeEquiv k l m n (Fin.castAdd _ (Fin.castAdd _ i)) =
      Fin.castAdd _ (Fin.castAdd _ i) := by
  simp [interchangeEquiv]

theorem interchangeEquiv_cn {k l m n : ℕ} (i : Fin l) :
    interchangeEquiv k l m n (Fin.castAdd _ (Fin.natAdd _ i)) =
      Fin.natAdd _ (Fin.castAdd _ i) := by
  simp [interchangeEquiv]

theorem interchangeEquiv_nc {k l m n : ℕ} (i : Fin m) :
    interchangeEquiv k l m n (Fin.natAdd _ (Fin.castAdd _ i)) =
      Fin.castAdd _ (Fin.natAdd _ i) := by
  simp [interchangeEquiv]

theorem interchangeEquiv_nn {k l m n : ℕ} (i : Fin n) :
    interchangeEquiv k l m n (Fin.natAdd _ (Fin.natAdd _ i)) =
      Fin.natAdd _ (Fin.natAdd _ i) := by
  simp [interchangeEquiv]

theorem tensor_comp (Δ : Diagram P G a b) (Δ' : Diagram P G b b') (Γ : Diagram P G c d)
    (Γ' : Diagram P G d d') :
    (tensor (Δ.comp Δ') (Γ.comp Γ')).Equivalent ((tensor Δ Γ).comp (tensor Δ' Γ')) := by
  obtain ⟨e, h1, h2, h3, h4⟩ : ∃ e : Fin (tensor (Δ.comp Δ') (Γ.comp Γ')).cells ≃
      Fin ((tensor Δ Γ).comp (tensor Δ' Γ')).cells,
      (∀ i, e (Fin.castAdd _ (Fin.castAdd _ i)) = Fin.castAdd _ (Fin.castAdd _ i)) ∧
      (∀ i, e (Fin.castAdd _ (Fin.natAdd _ i)) = Fin.natAdd _ (Fin.castAdd _ i)) ∧
      (∀ i, e (Fin.natAdd _ (Fin.castAdd _ i)) = Fin.castAdd _ (Fin.natAdd _ i)) ∧
      (∀ i, e (Fin.natAdd _ (Fin.natAdd _ i)) = Fin.natAdd _ (Fin.natAdd _ i)) :=
    ⟨interchangeEquiv Δ.cells Δ'.cells Γ.cells Γ'.cells, interchangeEquiv_cc,
      interchangeEquiv_cn, interchangeEquiv_nc, interchangeEquiv_nn⟩
  refine ⟨e, ?_, ?_⟩
  · intro k
    induction k using Fin.addCases with
    | left k =>
      induction k using Fin.addCases with
      | left i =>
        rw [h1]
        exact (comp_rule_castAdd _ _ _).trans ((tensor_rule_castAdd _ _ _).trans
          ((comp_rule_castAdd _ _ _).symm.trans (tensor_rule_castAdd _ _ _).symm))
      | right i =>
        rw [h2]
        exact (comp_rule_natAdd _ _ _).trans ((tensor_rule_castAdd _ _ _).trans
          ((comp_rule_natAdd _ _ _).symm.trans (tensor_rule_castAdd _ _ _).symm))
    | right k =>
      induction k using Fin.addCases with
      | left i =>
        rw [h3]
        exact (comp_rule_castAdd _ _ _).trans ((tensor_rule_natAdd _ _ _).trans
          ((comp_rule_castAdd _ _ _).symm.trans (tensor_rule_natAdd _ _ _).symm))
      | right i =>
        rw [h4]
        exact (comp_rule_natAdd _ _ _).trans ((tensor_rule_natAdd _ _ _).trans
          ((comp_rule_natAdd _ _ _).symm.trans (tensor_rule_natAdd _ _ _).symm))
  · intro u v x z
    rw [incidence_comp, incidence_tensor]
    simp only [incidence_tensor, incidence_comp]
    constructor
    · rintro ⟨y, ⟨hΔ, hΓ⟩, hΔ', hΓ'⟩
      refine ⟨⟨y, ?_, ?_⟩, ⟨shiftColours b.length y, ?_, ?_⟩⟩
      · convert hΔ using 1 <;> funext i
        · exact congrArg u (h1 i)
        · exact congrArg v (h1 i)
      · convert hΔ' using 1 <;> funext i
        · exact congrArg u (h2 i)
        · exact congrArg v (h2 i)
      · convert hΓ using 1 <;> funext i
        · exact congrArg u (h3 i)
        · exact congrArg v (h3 i)
      · convert hΓ' using 1 <;> funext i
        · exact congrArg u (h4 i)
        · exact congrArg v (h4 i)
    · rintro ⟨⟨y₁, hΔ, hΔ'⟩, ⟨y₂, hΓ, hΓ'⟩⟩
      refine ⟨joinColours b.length y₁ y₂, ⟨?_, ?_⟩, ?_, ?_⟩
      · refine (incidence_congr _ _ _ (fun _ _ => rfl)
          (fun i hi => (joinColours_lt _ _ _ hi).symm)).mp ?_
        convert hΔ using 1 <;> funext i
        · exact (congrArg u (h1 i)).symm
        · exact (congrArg v (h1 i)).symm
      · rw [shiftColours_joinColours]
        convert hΓ using 1 <;> funext i
        · exact (congrArg u (h3 i)).symm
        · exact (congrArg v (h3 i)).symm
      · refine (incidence_congr _ _ _ (fun i hi => (joinColours_lt _ _ _ hi).symm)
          (fun _ _ => rfl)).mp ?_
        convert hΔ' using 1 <;> funext i
        · exact (congrArg u (h2 i)).symm
        · exact (congrArg v (h2 i)).symm
      · rw [shiftColours_joinColours]
        convert hΓ' using 1 <;> funext i
        · exact (congrArg u (h4 i)).symm
        · exact (congrArg v (h4 i)).symm

end

end B0196
