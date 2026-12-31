module

public import B0196.Identification.Theorem
public import B0196.Identification.Criteria
public import B0196.Iterated.Reduction
public import B0196.Planar.Results
public import B0196.Thompson.Solvable
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements Identification

universe w

noncomputable section

def letterLevel : IteratedLetter → ℕ
  | .y => 0
  | .x n => n
  | .z n => n

theorem iteratedWord_index (n : ℕ) : ∀ c ∈ iteratedWord n, letterLevel c ≤ n := by
  cases n <;> simp [iteratedWord, letterLevel]

theorem iteratedPresentation_index : ∀ (n : ℕ) (r : (iteratedPresentation n).Name),
    (∀ c ∈ (iteratedPresentation n).lhs r, letterLevel c ≤ n) ∧
      (∀ c ∈ (iteratedPresentation n).rhs r, letterLevel c ≤ n)
  | 0, r => PEmpty.elim r
  | n + 1, r => by
    match r with
    | WreathName.inner r =>
      obtain ⟨h1, h2⟩ := iteratedPresentation_index n r
      exact ⟨fun c hc => (h1 c hc).trans (Nat.le_succ n),
        fun c hc => (h2 c hc).trans (Nat.le_succ n)⟩
    | WreathName.left =>
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · simp only [iteratedPresentation, wreathPresentation, List.mem_singleton] at hc
        subst hc
        simp [letterLevel]
      · simp only [iteratedPresentation, wreathPresentation, List.mem_cons] at hc
        rcases hc with rfl | hc
        · simp [letterLevel]
        · exact (iteratedWord_index n c hc).trans (Nat.le_succ n)
    | WreathName.right =>
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · simp only [iteratedPresentation, wreathPresentation, List.mem_singleton] at hc
        subst hc
        simp [letterLevel]
      · simp only [iteratedPresentation, wreathPresentation, List.mem_append,
          List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact (iteratedWord_index n c hc).trans (Nat.le_succ n)
        · simp [letterLevel]

theorem not_mem_side_of_index {n k : ℕ} (hk : n < k) (r : (iteratedPresentation n).Name) :
    IteratedLetter.x k ∉ (iteratedPresentation n).lhs r ∧
      IteratedLetter.x k ∉ (iteratedPresentation n).rhs r ∧
      IteratedLetter.z k ∉ (iteratedPresentation n).lhs r ∧
        IteratedLetter.z k ∉ (iteratedPresentation n).rhs r := by
  obtain ⟨h1, h2⟩ := iteratedPresentation_index n r
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h1 _ h; simp [letterLevel] at this; omega
  · have := h2 _ h; simp [letterLevel] at this; omega
  · have := h1 _ h; simp [letterLevel] at this; omega
  · have := h2 _ h; simp [letterLevel] at this; omega

theorem not_mem_iteratedWord_of_index {n k : ℕ} (hk : n < k) :
    IteratedLetter.x k ∉ iteratedWord n ∧ IteratedLetter.z k ∉ iteratedWord n := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := iteratedWord_index n _ h; simp [letterLevel] at this; omega
  · have := iteratedWord_index n _ h; simp [letterLevel] at this; omega

theorem iteratedPresentation_nonempty : ∀ (n : ℕ) (r : (iteratedPresentation n).Name),
    (iteratedPresentation n).lhs r ≠ [] ∧ (iteratedPresentation n).rhs r ≠ []
  | 0, r => PEmpty.elim r
  | n + 1, r => nonempty_sides (iteratedPresentation n) _ _ _ (iteratedPresentation_nonempty n) r

theorem iteratedWord_ne_nil (n : ℕ) : iteratedWord n ≠ [] := by
  cases n <;> simp [iteratedWord]

theorem reachable_empty {α : Type*} {a b : List α}
    (h : ReachableWord (emptyPresentation α) .planar a b) : b = a := by
  induction h with
  | refl => rfl
  | step p s r _ _ => exact r.1.elim
  | rearrange _ hc ih => exact (show _ = _ from hc).trans ih

theorem iterated_rigid : ∀ n : ℕ,
    Rigid (iteratedPresentation n) (.x (n + 1)) (.z (n + 1)) (iteratedWord n)
  | 0 => by
    have hb : ∀ C : Block (iteratedPresentation 0) (iteratedWord 0), C.1 = [.y] :=
      fun C => reachable_empty C.2
    refine ⟨iteratedPresentation_nonempty 0, iteratedWord_ne_nil 0, by simp, by simp [iteratedWord],
      by simp [iteratedWord], fun r => PEmpty.elim r, fun r => PEmpty.elim r,
      fun B r => r.1.elim, fun B s h => ?_, fun B s h => ?_⟩
    · cases B with
      | nil => simp [blockWord, iteratedWord] at h
      | cons C M => exact ⟨C, M, rfl, hb C⟩
    · rcases List.eq_nil_or_concat B with rfl | ⟨L, C, rfl⟩
      · simp [blockWord, iteratedWord] at h
      · exact ⟨L, C, by simp [List.concat_eq_append], hb C⟩
  | n + 1 => by
    have hR := iterated_rigid n
    have hblock : ∀ C : Block (iteratedPresentation (n + 1)) (iteratedWord (n + 1)),
        ∃ c, C.1 = .x (n + 1) :: c ++ [.z (n + 1)] ∧ IteratedLetter.x (n + 1) ∉ c ∧
          IteratedLetter.z (n + 1) ∉ c := by
      intro C
      obtain ⟨B, hB⟩ := reachable_word hR C.2
      exact ⟨blockWord _ _ B, hB, not_mem_blockWord hR.x_not_mem hR.x_not_mem_side B,
        not_mem_blockWord hR.z_not_mem hR.z_not_mem_side B⟩
    have hblock' : ∀ C : Block (iteratedPresentation (n + 1)) (iteratedWord (n + 1)),
        ∃ c, C.1 = c ++ [.z (n + 1)] ∧ IteratedLetter.z (n + 1) ∉ c := by
      intro C
      obtain ⟨c, hc, -, hz⟩ := hblock C
      exact ⟨.x (n + 1) :: c, hc, by simp [hz]⟩
    have hside : ∀ r : (iteratedPresentation (n + 1)).Name × Bool,
        IteratedLetter.z (n + 1) ∉ (iteratedPresentation (n + 1)).input r ∨
          ∃ ℓ, (iteratedPresentation (n + 1)).input r = ℓ ++ [.z (n + 1)] ∧
            IteratedLetter.z (n + 1) ∉ ℓ := by
      rintro ⟨r, d⟩
      match r, d with
      | WreathName.inner r, true =>
        exact .inl (not_mem_side_of_index (Nat.lt_succ_self n) r).2.2.1
      | WreathName.inner r, false =>
        exact .inl (not_mem_side_of_index (Nat.lt_succ_self n) r).2.2.2
      | WreathName.left, true =>
        exact .inl (by simp [Presentation.input, iteratedPresentation, wreathPresentation])
      | WreathName.left, false =>
        exact .inl (by simp [Presentation.input, iteratedPresentation, wreathPresentation,
          (not_mem_iteratedWord_of_index (Nat.lt_succ_self n)).2])
      | WreathName.right, true =>
        exact .inr ⟨[], by simp [Presentation.input, iteratedPresentation, wreathPresentation],
          by simp⟩
      | WreathName.right, false =>
        exact .inr ⟨iteratedWord n, by simp [Presentation.input, iteratedPresentation,
          wreathPresentation], (not_mem_iteratedWord_of_index (Nat.lt_succ_self n)).2⟩
    refine ⟨iteratedPresentation_nonempty (n + 1), iteratedWord_ne_nil (n + 1), by simp,
      (not_mem_iteratedWord_of_index (by omega)).1, (not_mem_iteratedWord_of_index (by omega)).2,
      fun r => ⟨(not_mem_side_of_index (by omega) r).1, (not_mem_side_of_index (by omega) r).2.1⟩,
      fun r => ⟨(not_mem_side_of_index (by omega) r).2.2.1,
        (not_mem_side_of_index (by omega) r).2.2.2⟩,
      fun B r s s' h => ?_, prefix_of_blocks hblock, suffix_of_blocks (by simp) hblock⟩
    have hne : (iteratedPresentation (n + 1)).input r ≠ [] := by
      obtain ⟨r, _ | _⟩ := r
      · exact (iteratedPresentation_nonempty (n + 1) r).2
      · exact (iteratedPresentation_nonempty (n + 1) r).1
    exact split_of_blocks hblock' hne (hside r) B s s' h

def sequenceSplit (m : ℕ) (hm : 0 < m) : (ℕ → Bool) ≃ (ℕ → (Fin m → (ℕ → Bool))) :=
  ((Equiv.arrowCongr Nat.pairEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry ℕ ℕ Bool)).trans
    (Equiv.arrowCongr (Equiv.refl ℕ) (Interpretation.streamEquiv Bool m hm).symm)

theorem iteratedWord_length_pos (n : ℕ) : 0 < (iteratedWord n).length :=
  List.length_pos_iff.mpr (iteratedWord_ne_nil n)

theorem readable_empty {α : Type*} {G : α → Type*} [∀ s, Group (G s)]
    [∀ s, Subsingleton (G s)] :
    ∀ {a c : List α} (Δ : Diagram (emptyPresentation α) G a c), Δ.Readable .planar →
      ∃ h : a = c, Δ.Equivalent (recast (identity _ G a) rfl h) := by
  intro a c Δ hΔ
  induction hΔ with
  | permutation Δ σ hp hg =>
    obtain ⟨hb, l, hl⟩ := straight_isomorphic Δ σ hp hg
    subst hb
    have hl1 : l = 1 := Subsingleton.elim _ _
    subst hl1
    exact ⟨rfl, (Isomorphic.equivalent hl).symm⟩
  | elementary Δ he =>
    obtain ⟨p, s, r, -⟩ := he
    exact r.1.elim
  | composite Δ₁ Δ₂ Δ _ _ hc ih₁ ih₂ =>
    obtain ⟨h₁, e₁⟩ := ih₁
    obtain ⟨h₂, e₂⟩ := ih₂
    subst h₁ h₂
    exact ⟨rfl, (IsComposite.equivalent hc).symm.trans ((e₁.comp e₂).trans (identity_comp _))⟩

theorem pictureProduct_empty_eq_bot {α : Type*} {G : α → Type*} [∀ s, Group (G s)]
    [∀ s, Subsingleton (G s)] (w : List α) :
    pictureProduct (emptyPresentation α) G .planar w = ⊥ := by
  refine eq_bot_iff.mpr ((Subgroup.closure_le _).mpr ?_)
  rintro _ ⟨Λ, hΛ, rfl⟩
  obtain ⟨h, e⟩ := readable_empty Λ hΛ
  rw [Subgroup.coe_bot, Set.mem_singleton_iff, ← of_identity]
  exact (Reduces.iso e).of_eq (fun r => PEmpty.elim r)

def emptyInterpretation {α V : Type*} (G : α → Type*) [∀ s, Group (G s)] :
    Diagram.Interpretation (emptyPresentation α) G V where
  table r := PEmpty.elim r
  action _ := 1

theorem iteratedDiagramGroup_zero (a : iteratedDiagramGroup 0) : a = 1 := by
  have h :
      pictureProduct (iteratedPresentation 0) (fun _ => PUnit.{1}) .planar (iteratedWord 0) = ⊥ :=
    pictureProduct_empty_eq_bot (iteratedWord 0)
  have key : ∀ g, g ∈ pictureProduct (iteratedPresentation 0) (fun _ => PUnit.{1}) .planar
      (iteratedWord 0) → g = 1 := by
    rw [h]
    intro g hg
    exact Subgroup.mem_bot.mp hg
  exact Subtype.ext (key _ a.2)

theorem iterated_faithful : ∀ n : ℕ, ∃ M : Diagram.Interpretation (iteratedPresentation n)
    (fun _ => PUnit.{1}) (ℕ → Bool), Function.Injective ((M.diagramAction (iteratedWord n)).comp
      (pictureProduct (iteratedPresentation n) (fun _ => PUnit.{1}) .planar
        (iteratedWord n)).subtype)
  | 0 => ⟨emptyInterpretation _, fun a b _ => by
    rw [iteratedDiagramGroup_zero a, iteratedDiagramGroup_zero b]⟩
  | n + 1 => by
    obtain ⟨M, hM⟩ := iterated_faithful n
    have hpos := iteratedWord_length_pos n
    have hx : (fun _ _ => false : Fin (iteratedWord n).length → ℕ → Bool) ≠ fun _ _ => true := by
      intro h
      have := congrFun (congrFun h ⟨0, hpos⟩) 0
      simp at this
    exact ⟨extension (IteratedLetter.x (n + 1)) (IteratedLetter.z (n + 1)) (sequenceSplit _ hpos) M,
      extension_injective (IteratedLetter.x (n + 1)) (IteratedLetter.z (n + 1))
        (sequenceSplit _ hpos) M
        (iterated_rigid n) hM hx⟩

def iteratedZeroEquiv : iteratedDiagramGroup 0 ≃* (iteratedWreath 0).1 where
  toFun _ := 1
  invFun _ := 1
  left_inv a := (iteratedDiagramGroup_zero a).symm
  right_inv _ := Subsingleton.elim _ _
  map_mul' _ _ := (mul_one 1).symm

theorem iterated_equiv : ∀ n : ℕ, Nonempty (iteratedDiagramGroup n ≃* (iteratedWreath n).1)
  | 0 => ⟨iteratedZeroEquiv⟩
  | n + 1 => by
    obtain ⟨M, hM⟩ := iterated_faithful n
    obtain ⟨e⟩ := iterated_equiv n
    have hpos := iteratedWord_length_pos n
    have hx : (fun _ _ => false : Fin (iteratedWord n).length → ℕ → Bool) ≠ fun _ _ => true := by
      intro h
      have := congrFun (congrFun h ⟨0, hpos⟩) 0
      simp at this
    exact ⟨(wreathEquiv (iterated_rigid n) (sequenceSplit _ hpos) M hM hx).symm.trans
      ((restrictedWreath.congr e).trans (iteratedWreathSuccEquiv n).symm)⟩

theorem residuallyFinite_iteratedWreath_one : Group.ResiduallyFinite (iteratedWreath 1).1 := by
  rw [residuallyFinite_congr (iteratedWreathSuccEquiv 0), restrictedWreath_residuallyFinite_iff]
  exact ⟨Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0, 0} fun g hg =>
    absurd (Subsingleton.elim g 1) hg, fun _ _ => Subsingleton.elim _ _⟩

theorem residuallyFinite_iteratedWreath_two : Group.ResiduallyFinite (iteratedWreath 2).1 := by
  rw [residuallyFinite_congr (iteratedWreathSuccEquiv 1), restrictedWreath_residuallyFinite_iff]
  refine ⟨residuallyFinite_iteratedWreath_one, fun a b => ?_⟩
  let e := (iteratedWreathSuccEquiv 0).trans
    (restrictedWreath.equivOfSubsingleton (A := (iteratedWreath 0).1))
  exact e.injective (by rw [map_mul, map_mul, mul_comm])

theorem isLocallyEmbeddable_iteratedWreath :
    ∀ n : ℕ, IsLocallyEmbeddableInFiniteGroups (iteratedWreath n).1
  | 0 =>
    haveI : Finite (iteratedWreath 0).1 := inferInstanceAs (Finite PUnit)
    isLocallyEmbeddable_of_finite _
  | n + 1 => (isLocallyEmbeddable_congr (iteratedWreathSuccEquiv n)).2
    (restrictedWreath.isLocallyEmbeddable_iff.2 (isLocallyEmbeddable_iteratedWreath n))

theorem iterated_wreath_diagram_groups : IteratedWreathDiagramGroups.{w} := fun n hn => by
  obtain ⟨e⟩ := iterated_equiv n
  obtain ⟨hS, hd, hd', hF, h3⟩ := (iteratedWreathDiagramGroups_of.{w}
    (fun n _ => iterated_equiv n) Thompson.not_isSolvable_thompsonF).1 n hn
  refine ⟨⟨e⟩, hS, hd, hd', (isLocallyEmbeddable_congr e).2 (isLocallyEmbeddable_iteratedWreath n),
    hF, ⟨fun hR => ?_, fun h2 => ?_⟩, fun h => (h3 h).2⟩
  · by_contra h
    exact (h3 (by omega)).1 hR
  · rw [residuallyFinite_congr e]
    clear hS hd hd' hF h3 e
    interval_cases n
    · exact residuallyFinite_iteratedWreath_one
    · exact residuallyFinite_iteratedWreath_two

end

end B0196
