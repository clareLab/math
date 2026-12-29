module

public import B0181.Configuration.ComplementaryPairs
public import B0181.Configuration.IntegerRelations
public import B0181.SplitCharacteristicSets

@[expose] public section

open B0178

namespace B0181.TripleLabel

abbrev ImageIndex (ι J : Type) := (ι × Fin 3) × J

abbrev SplitLabel (ι J : Type) := TripleLabel ι J ⊕ ImageIndex ι J × Bool

variable {ι J K : Type} [Field K]

def splitSystem (ι J : Type) :
    SplitSystem (SplitLabel ι J) Empty ((ι × Fin 3) × ι × Fin 3) J (ImageIndex ι J) where
  one := .inl (none, none)
  summand₁ := Empty.elim
  summand₂ := Empty.elim
  sum := Empty.elim
  factor₁ g := .inl (first g.1)
  factor₂ g := .inl (second g.2)
  product g := .inl (product g.1 g.2)
  operator t := t.2
  argument t := .inl (first t.1)
  value t := .inr (t, true)
  complement t := .inr (t, false)

theorem splitSystem_admissible (ι J : Type) : (splitSystem ι J).IsAdmissible := by
  refine ⟨fun g => ?_, fun t i => ?_, ?_⟩
  · simp [splitSystem, first, second]
  · fin_cases i <;> simp [SplitSystem.operand, splitSystem, first]
  · rintro ⟨⟨a, j⟩, i⟩ ⟨⟨b, k⟩, l⟩ he
    fin_cases i <;> fin_cases l <;>
      simp [splitSystem, SplitSystem.operand, first] at he ⊢ <;> grind

instance [Nonempty ι] : Nonempty (splitSystem ι J).Nonunit := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨⟨.inl (first (i, 0)), by simp [first, splitSystem]⟩⟩

def project (v : SplitLabel ι J → K) : TripleLabel ι J → K
  | (some (i, some j), none) => v (.inr ((i, j), true)) + v (.inr ((i, j), false))
  | z => v (.inl z)

def expandTerm (a : Bool × TripleLabel ι J) : List (Bool × SplitLabel ι J) :=
  match a.2 with
  | (some (i, some j), none) => [(a.1, .inr ((i, j), true)), (a.1, .inr ((i, j), false))]
  | z => [(a.1, .inl z)]

def expandRelation (l : Relation ι J) := l.flatMap expandTerm

theorem signedSum_expandRelation (v : SplitLabel ι J → K) (l : Relation ι J) :
    signedSum v (expandRelation l) = signedSum (project v) l := by
  induction l with
  | nil => simp [signedSum, expandRelation]
  | cons a l ih =>
    rw [show expandRelation (a :: l) = expandTerm a ++ expandRelation l from rfl,
      show a :: l = [a] ++ l from rfl, signedSum_append, signedSum_append, ih]
    congr 1
    rcases a with ⟨b, (_ | ⟨i, _ | j⟩), _ | y⟩ <;>
      cases b <;> simp [signedSum, signedValue, expandTerm, project, add_comm]

theorem isSolution_project {v : SplitLabel ι J → K} {σ : J → K ≃+* K}
    (hv : (splitSystem ι J).IsSolution σ v) :
    (system ι J).IsSolution σ (project v) :=
  ⟨hv.one, fun g => g.elim, hv.product, fun t => (hv.apply t).symm⟩

theorem exists_splitSolution [Finite ι] [Fintype J] [Infinite K] {p : ℕ} [Fact p.Prime]
    [CharP K p] (x : ι → K) (σ : J → K ≃+* K) :
    ∃ c : SplitLabel ι J → K, (splitSystem ι J).IsInjectiveSolution σ c ∧
      leftSum (project c) = x ∧ rightSum (project c) = x := by
  let n (j : J) := (Fintype.equivFin J j).val + 1
  have hn : Function.Injective n := fun i j he =>
    (Fintype.equivFin J).injective (Fin.ext (Nat.succ.inj he))
  obtain ⟨v, hv, hl, hr⟩ := exists_tripleSolution (p := p) x hn (fun _ => Nat.succ_pos _)
  let y (t : ImageIndex ι J) := σ t.2 (v (first t.1))
  have hy (t : ImageIndex ι J) : y t ≠ 0 :=
    (map_ne_zero_iff _ (σ t.2).injective).mpr (hv.ne_zero _)
  obtain ⟨c, hc, hc₀, he, hs, hd⟩ := exists_complementary_pairs hy hv.injective hv.ne_zero
  have h (z : TripleLabel ι J) : c (.inl z) = v z := congrFun he z
  refine ⟨c, ⟨⟨(h _).trans hv.one, fun g => g.elim, ?_, ?_⟩, hc, hc₀, ?_⟩, ?_, ?_⟩
  · intro g
    simp only [splitSystem, h]
    exact hv.product g
  · intro t
    simp only [splitSystem, h]
    exact hs t
  · intro t u _ i hi
    have H : i = 1 ∨ i = 2 := by omega
    rcases H with rfl | rfl
    · simp only [splitSystem, SplitSystem.operand, h]
      exact hd t u true
    · simp only [splitSystem, SplitSystem.operand, h]
      exact hd t u false
  · rw [← hl]
    funext i
    exact Finset.sum_congr rfl fun j _ => h (first (i, j))
  · rw [← hr]
    funext i
    exact Finset.sum_congr rfl fun j _ => h (second (i, j))

end B0181.TripleLabel
