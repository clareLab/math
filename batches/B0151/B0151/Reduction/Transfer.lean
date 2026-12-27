module

public import B0151.Membership.FiniteDimensional
public import B0151.Game.Correspondence
public import B0151.Computability.Halting

@[expose] public section

namespace B0151

open B0040

def wordOfList (n : ℕ) (w : List (ℕ × Bool)) : Word n :=
  w.filterMap fun z => if h : z.1 < n then some (⟨z.1, h⟩, z.2) else none

def presentationOfLists (n : ℕ) (rels : List (List (ℕ × Bool))) : FinPres :=
  ⟨n, rels.map (wordOfList n)⟩

def ComputableReductionEveryModulus : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ f : (ℕ × List (List (ℕ × Bool))) × List (ℕ × Bool) → Instance m,
    Computable f ∧ ∀ (n : ℕ) (rels : List (List (ℕ × Bool))) (w : List (ℕ × Bool)),
      ((f ((n, rels), w)).toLin.HasOpSol ↔
        (presentationOfLists n rels).word (wordOfList n w) ≠ 1) ∧
      ((f ((n, rels), w)).toLin.HasFinOpSol ↔
        NontrivialInFiniteQuotient ((presentationOfLists n rels).word (wordOfList n w)))

def ManyOneCompleteWordProblem : Prop :=
  ∃ (P : FinPres) (κ : Nat.Partrec.Code → Word P.n), Computable κ ∧
    ∀ c, (Nat.Partrec.Code.eval c 0).Dom ↔ P.word (κ c) = 1

def InseparableWordProblem : Prop :=
  ∃ P : FinPres, ∀ q : Word P.n → Prop, ComputablePred q →
    (∀ w, NontrivialInFiniteQuotient (P.word w) → q w) → ∃ w, q w ∧ P.word w = 1

def listOfWord (n : ℕ) (w : Word n) : List (ℕ × Bool) := w.map fun z => (z.1.val, z.2)

theorem wordOfList_listOfWord (n : ℕ) (w : Word n) : wordOfList n (listOfWord n w) = w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    show List.filterMap (fun z : ℕ × Bool => if h : z.1 < n then some ((⟨z.1, h⟩ : Fin n), z.2)
      else none) (((z.1 : ℕ), z.2) :: listOfWord n w) = z :: w
    rw [List.filterMap_cons_some (f := fun z : ℕ × Bool => if h : z.1 < n then
      some ((⟨z.1, h⟩ : Fin n), z.2) else none) (a := ((z.1 : ℕ), z.2)) (dite_eq_left z.1.2)]
    exact congrArg (List.cons z) ih

theorem computable_listOfWord (n : ℕ) : Computable (listOfWord n) :=
  (Primrec.list_map (f := id) (g := fun (_ : Word n) (z : Fin n × Bool) => ((z.1 : ℕ), z.2))
    Primrec.id
    (Primrec.pair (Primrec.fin_val.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))).to_comp

theorem map_wordOfList_listOfWord (n : ℕ) (rels : List (Word n)) :
    (rels.map (listOfWord n)).map (wordOfList n) = rels := by
  rw [List.map_map]
  exact (List.map_congr_left fun w _ => wordOfList_listOfWord n w).trans (List.map_id rels)

theorem word_eq_one_iff_listOfWord (P : FinPres) (w : Word P.n) :
    (presentationOfLists P.n (P.rels.map (listOfWord P.n))).word
      (wordOfList P.n (listOfWord P.n w)) = 1 ↔ P.word w = 1 := by
  obtain ⟨n, rels⟩ := P
  show (⟨n, (rels.map (listOfWord n)).map (wordOfList n)⟩ : FinPres).word
    (wordOfList n (listOfWord n w)) = 1 ↔ (⟨n, rels⟩ : FinPres).word w = 1
  rw [map_wordOfList_listOfWord, wordOfList_listOfWord]

theorem nontrivialInFiniteQuotient_iff_listOfWord (P : FinPres) (w : Word P.n) :
    NontrivialInFiniteQuotient ((presentationOfLists P.n (P.rels.map (listOfWord P.n))).word
      (wordOfList P.n (listOfWord P.n w))) ↔ NontrivialInFiniteQuotient (P.word w) := by
  obtain ⟨n, rels⟩ := P
  show NontrivialInFiniteQuotient
      ((⟨n, (rels.map (listOfWord n)).map (wordOfList n)⟩ : FinPres).word
        (wordOfList n (listOfWord n w))) ↔ NontrivialInFiniteQuotient ((⟨n, rels⟩ : FinPres).word w)
  rw [map_wordOfList_listOfWord, wordOfList_listOfWord]

theorem finDimStrategiesUndecidable_of (hc : ComputableReductionEveryModulus)
    (hq : InseparableWordProblem) :
    Statements.FinDimStrategiesUndecidable := by
  intro m hm
  obtain ⟨f, hf, hfs⟩ := hc m hm
  obtain ⟨P, hP⟩ := hq
  have hre : REPred fun X : Instance m => HasPerfectFinDimStrategy X :=
    rePred_congr (fun X => (hasPerfectFinDimStrategy_iff_hasFinOpSol hm X).symm)
      (rePred_hasFinOpSol hm)
  refine ⟨hre, fun p hp hsep => ?_, hasPerfectFinDimStrategy_iff_maxEntangled hm,
    hasPerfectFinDimStrategy_iff_hasFinOpSol hm⟩
  have hg : Computable fun w : Word P.n =>
      f ((P.n, P.rels.map (listOfWord P.n)), listOfWord P.n w) :=
    hf.comp (Computable.pair (Computable.const _) (computable_listOfWord P.n))
  obtain ⟨w, hpw, hw⟩ := hP (fun w => p (f ((P.n, P.rels.map (listOfWord P.n)), listOfWord P.n w)))
    (ComputablePred.computable_of_manyOneReducible ⟨_, hg, fun _ => Iff.rfl⟩ hp)
    (fun w hw => hsep _ (by
      rw [hasPerfectFinDimStrategy_iff_hasFinOpSol hm, (hfs _ _ _).2,
        nontrivialInFiniteQuotient_iff_listOfWord]
      exact hw))
  refine ⟨_, hpw, ?_⟩
  rw [hasPerfectCommutingStrategy_iff_hasOpSol hm, (hfs _ _ _).1, not_not,
    word_eq_one_iff_listOfWord]
  exact hw

theorem commutingStrategiesCoREComplete_of (hc : ComputableReductionEveryModulus)
    (hd : ManyOneCompleteWordProblem) :
    Statements.CommutingStrategiesCoREComplete := by
  intro m hm
  obtain ⟨f, hf, hfs⟩ := hc m hm
  obtain ⟨P, κ, hκ, hκs⟩ := hd
  have hK : ManyOneReducible (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom)
      (fun X : Instance m => ¬ HasPerfectCommutingStrategy X) := by
    refine ⟨fun c => f ((P.n, P.rels.map (listOfWord P.n)), listOfWord P.n (κ c)),
      hf.comp (Computable.pair (Computable.const _) ((computable_listOfWord P.n).comp hκ)),
      fun c => ?_⟩
    show (Nat.Partrec.Code.eval c 0).Dom ↔ ¬ HasPerfectCommutingStrategy
      (f ((P.n, P.rels.map (listOfWord P.n)), listOfWord P.n (κ c)))
    rw [hasPerfectCommutingStrategy_iff_hasOpSol hm, (hfs _ _ _).1, not_not,
      word_eq_one_iff_listOfWord, ← hκs]
  refine ⟨hasPerfectCommutingStrategy_iff_hasOpSol hm,
    rePred_congr (fun X => not_congr (hasPerfectCommutingStrategy_iff_hasOpSol hm X).symm)
      (rePred_not_hasOpSol hm), fun α _ p hp => (manyOneReducible_halting hp).trans hK,
    fun hdec => not_computablePred_of_manyOneReducible_halting hK hdec.not⟩

end B0151
