module

public import B0151.Presentation.Relators
public import B0151.Representation.Truncation
public import B0040.Statements.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public section

namespace B0151

open RepresentationSpace B0040

inductive MachineGenerator (K N : ℕ) : Type
  | state (i : Fin (N + 1)) (β : Finset (Fin (K + 1)))
  | letter (t : Fin 4) (n : Fin K)
  | flag (e : Fin (K + 1))
  deriving Fintype

abbrev generatorCount (K N : ℕ) : ℕ := Fintype.card (MachineGenerator K N)

noncomputable def generatorIndex (K N : ℕ) : MachineGenerator K N ≃ Fin (generatorCount K N) :=
  Fintype.equivFin _

section Free

variable (K N : ℕ)

noncomputable def freeState (i : ℕ) (β : Finset (Fin (K + 1))) :
    FreeGroup (Fin (generatorCount K N)) :=
  if h : i ≤ N then FreeGroup.of (generatorIndex K N (.state ⟨i, Nat.lt_succ_of_le h⟩ β)) else 1

noncomputable def freeLetter (t : Fin 4) (n : Fin K) : FreeGroup (Fin (generatorCount K N)) :=
  FreeGroup.of (generatorIndex K N (.letter t n))

noncomputable def freeFlag (e : Fin (K + 1)) : FreeGroup (Fin (generatorCount K N)) :=
  FreeGroup.of (generatorIndex K N (.flag e))

noncomputable def freeRelator (M : List (CounterCommand K)) (ι : RelationIndex K N M.length) :
    FreeGroup (Fin (generatorCount K N)) :=
  (relationPair (freeState K N) (freeLetter K N 0) (freeLetter K N 1) (freeLetter K N 2)
      (freeLetter K N 3) (freeFlag K N) M ι).1 *
    (relationPair (freeState K N) (freeLetter K N 0) (freeLetter K N 1) (freeLetter K N 2)
      (freeLetter K N 3) (freeFlag K N) M ι).2⁻¹

noncomputable abbrev machinePresentation (M : List (CounterCommand K)) : FinPres :=
  ⟨generatorCount K N, (Finset.univ : Finset (RelationIndex K N M.length)).toList.map
    fun ι => (freeRelator K N M ι).toWord⟩

end Free

variable {K N : ℕ} {M : List (CounterCommand K)}

theorem mem_relSet {r : FreeGroup (Fin (generatorCount K N))} :
    r ∈ (machinePresentation K N M).relSet ↔ ∃ ι, r = freeRelator K N M ι := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨ι, -, rfl⟩ := List.mem_map.mp hu
    exact ⟨ι, FreeGroup.mk_toWord⟩
  · rintro ⟨ι, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨ι, Finset.mem_toList.mpr (Finset.mem_univ ι), rfl⟩,
      FreeGroup.mk_toWord.symm⟩

theorem presented_relations :
    ModuleRelations
        (fun i β => PresentedGroup.mk (machinePresentation K N M).relSet (freeState K N i β))
        (fun n => PresentedGroup.mk _ (freeLetter K N 0 n))
        (fun n => PresentedGroup.mk _ (freeLetter K N 1 n))
        (fun n => PresentedGroup.mk _ (freeLetter K N 2 n))
        (fun n => PresentedGroup.mk _ (freeLetter K N 3 n))
        (fun e => PresentedGroup.mk _ (freeFlag K N e)) ∧
      MachineRelations
        (fun i β => PresentedGroup.mk (machinePresentation K N M).relSet (freeState K N i β))
        (fun n => PresentedGroup.mk _ (freeLetter K N 0 n))
        (fun n => PresentedGroup.mk _ (freeLetter K N 1 n)) M := by
  refine relations_of_relationPair (N := N) (fun i hi β => ?_) fun ι => ?_
  · simp only [freeState, dite_eq_right (show ¬ i ≤ N by omega), map_one]
  · rw [relationPair_map (x := freeState K N) (a := freeLetter K N 0) (b := freeLetter K N 1)
      (c := freeLetter K N 2) (d := freeLetter K N 3) (A := freeFlag K N)]
    have h1 := PresentedGroup.one_of_mem (mem_relSet.mpr ⟨ι, rfl⟩)
    rw [freeRelator, map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1

section Representation

variable {J : Submodule (ZMod 2) (RepresentationSpace K)} (hJ : IsInvariant J)

noncomputable def generatorValue :
    MachineGenerator K N → Equiv.Perm (RepresentationSpace K ⧸ J)
  | .state i β => stateTranslation J N i β
  | .letter t n => letter hJ t n
  | .flag e => flagLetter hJ e

noncomputable def generatorAssignment (K N : ℕ) {J : Submodule (ZMod 2) (RepresentationSpace K)}
    (hJ : IsInvariant J) (k : Fin (generatorCount K N)) :
    Equiv.Perm (RepresentationSpace K ⧸ J) :=
  generatorValue (N := N) hJ ((generatorIndex K N).symm k)

theorem lift_of_generator (g : MachineGenerator K N) :
    FreeGroup.lift (generatorAssignment K N hJ) (FreeGroup.of (generatorIndex K N g)) =
      generatorValue hJ g := by
  rw [FreeGroup.lift_apply_of, generatorAssignment, Equiv.symm_apply_apply]

theorem lift_freeState (i : ℕ) (β : Finset (Fin (K + 1))) :
    FreeGroup.lift (generatorAssignment K N hJ) (freeState K N i β) = stateTranslation J N i β := by
  unfold freeState
  split_ifs with h
  · rw [lift_of_generator]
    rfl
  · rw [map_one, stateTranslation, stateVector, ite_eq_right h, translation_zero]

theorem lift_freeLetter (t : Fin 4) (n : Fin K) :
    FreeGroup.lift (generatorAssignment K N hJ) (freeLetter K N t n) = letter hJ t n :=
  lift_of_generator hJ _

theorem lift_freeFlag (e : Fin (K + 1)) :
    FreeGroup.lift (generatorAssignment K N hJ) (freeFlag K N e) = flagLetter hJ e :=
  lift_of_generator hJ _

variable {hJ}

theorem lift_relator (hJM : machineSubmodule M ≤ J) (hv : IsValidMachine M)
    (hN : ∀ θ ∈ M, θ.source ≤ N ∧ θ.target ≤ N) :
    ∀ r ∈ (machinePresentation K N M).relSet,
      FreeGroup.lift (generatorAssignment K N hJ) r = 1 := by
  intro r hr
  obtain ⟨ι, rfl⟩ := mem_relSet.mp hr
  have e := relationPair_map (x := freeState K N) (a := freeLetter K N 0) (b := freeLetter K N 1)
    (c := freeLetter K N 2) (d := freeLetter K N 3) (A := freeFlag K N)
    (FreeGroup.lift (generatorAssignment K N hJ)) ι
  have hst : (fun i β => FreeGroup.lift (generatorAssignment K N hJ) (freeState K N i β)) =
      stateTranslation J N := funext fun i => funext fun β => lift_freeState hJ i β
  have hle : ∀ t, (fun n => FreeGroup.lift (generatorAssignment K N hJ) (freeLetter K N t n)) =
      letter hJ t := fun t => funext fun n => lift_freeLetter hJ t n
  have hfl : (fun e => FreeGroup.lift (generatorAssignment K N hJ) (freeFlag K N e)) =
      flagLetter hJ := funext fun e => lift_freeFlag hJ e
  rw [hst, hle 0, hle 1, hle 2, hle 3, hfl] at e
  have h := relationPair_holds (moduleRelations (N := N) (hJ := hJ))
    (machineRelations hJM hv hN) ι
  rw [e] at h
  rw [freeRelator, map_mul, map_inv, mul_inv_eq_one]
  exact h

noncomputable def representationHom (hJM : machineSubmodule M ≤ J) (hv : IsValidMachine M)
    (hN : ∀ θ ∈ M, θ.source ≤ N ∧ θ.target ≤ N) :
    (machinePresentation K N M).Grp →* Equiv.Perm (RepresentationSpace K ⧸ J) :=
  PresentedGroup.toGroup (lift_relator (hJ := hJ) hJM hv hN)

end Representation

section Words

variable (K N)

def inputVector (m : ℕ) : Fin K → ℕ := fun g => if (g : ℕ) = 0 then m else 0

noncomputable def starStepList (hK : 0 < K) (w : List (Fin (generatorCount K N) × Bool)) :
    List (Fin (generatorCount K N) × Bool) :=
  conjugateWordList [([], false), ([(generatorIndex K N (.letter 0 ⟨0, hK⟩), true)], true),
    ([(generatorIndex K N (.letter 0 ⟨0, hK⟩), false)], false),
    ([(generatorIndex K N (.letter 1 ⟨0, hK⟩), false)], true)] w

noncomputable def flagStepList (n : Fin K) (w : List (Fin (generatorCount K N) × Bool)) :
    List (Fin (generatorCount K N) × Bool) :=
  conjugateWordList [([], false), ([(generatorIndex K N (.flag n.succ), true)], true)] w

noncomputable def machineWord (hK : 0 < K) (hN : 1 ≤ N) (m : ℕ) : Word (generatorCount K N) :=
  (List.finRange K).foldr (fun n w => flagStepList K N n w)
    ((starStepList K N hK)^[m] [(generatorIndex K N (.state ⟨1, by omega⟩ {0}), true)])

variable {K N}

theorem primrec_machineWord (hK : 0 < K) (hN : 1 ≤ N) : Primrec (machineWord K N hK hN) := by
  have hF : ∀ l : List (Fin K), Primrec fun w : List (Fin (generatorCount K N) × Bool) =>
      l.foldr (fun n w => flagStepList K N n w) w := by
    intro l
    induction l with
    | nil => exact Primrec.id
    | cons n l ih => exact (primrec_conjugateWordList _).comp ih
  have hS : Primrec₂ fun (_ : ℕ) (w : List (Fin (generatorCount K N) × Bool)) =>
      starStepList K N hK w := (primrec_conjugateWordList _).comp Primrec.snd
  exact (hF _).comp (Primrec.nat_iterate Primrec.id (Primrec.const _) hS)

theorem exponentList_inputVector (hK : 0 < K) (m : ℕ) :
    exponentList (inputVector K m) = List.replicate m ⟨0, hK⟩ := by
  have hall : ∀ g ∈ exponentList (inputVector K m), g = ⟨0, hK⟩ := fun g hg => by
    have := mem_exponentList hg
    simp only [inputVector] at this
    split_ifs at this with h
    · exact Fin.ext h
    · exact absurd rfl this
  refine List.eq_replicate_iff.mpr ⟨?_, hall⟩
  rw [← List.count_eq_length.mpr fun g hg => (hall g hg).symm, count_exponentList]
  simp [inputVector]

theorem composeList_replicate {α ι : Type*} (φ : ι → α → α) (n : ι) (m : ℕ) (f : α) :
    composeList φ (List.replicate m n) f = (φ n)^[m] f := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, composeList_cons, ih, Function.iterate_succ_apply']

theorem mk_starStepList (hK : 0 < K) (w : List (Fin (generatorCount K N) × Bool)) :
    FreeGroup.mk (starStepList K N hK w) =
      starOp (freeLetter K N 0) (freeLetter K N 1) ⟨0, hK⟩ (FreeGroup.mk w) := by
  rw [starStepList, mk_conjugateWordList]
  rfl

theorem mk_flagStepList (n : Fin K) (w : List (Fin (generatorCount K N) × Bool)) :
    FreeGroup.mk (flagStepList K N n w) = flagOp (freeFlag K N) n (FreeGroup.mk w) := by
  rw [flagStepList, mk_conjugateWordList]
  rfl

theorem mk_machineWord (hK : 0 < K) (hN : 1 ≤ N) (m : ℕ) :
    FreeGroup.mk (machineWord K N hK hN m) = configElement (freeState K N) (freeLetter K N 0)
      (freeLetter K N 1) (freeFlag K N) (1, inputVector K m) := by
  have hF : ∀ (l : List (Fin K)) (w : List (Fin (generatorCount K N) × Bool)),
      FreeGroup.mk (l.foldr (fun n w => flagStepList K N n w) w) =
        composeList (flagOp (freeFlag K N)) l (FreeGroup.mk w) := by
    intro l w
    induction l with
    | nil => rfl
    | cons n l ih => rw [List.foldr_cons, mk_flagStepList, ih, composeList_cons]
  have hS : ∀ (k : ℕ) (w : List (Fin (generatorCount K N) × Bool)),
      FreeGroup.mk ((starStepList K N hK)^[k] w) =
        (starOp (freeLetter K N 0) (freeLetter K N 1) ⟨0, hK⟩)^[k] (FreeGroup.mk w) := by
    intro k w
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        mk_starStepList, ih]
  rw [machineWord, hF, hS, configElement]
  dsimp only
  rw [exponentList_inputVector hK, composeList_replicate]
  congr 2
  simp only [freeState, dite_eq_left hN]
  rfl

end Words

theorem word_machineWord (hK : 0 < K) (hN : 1 ≤ N) (m : ℕ) :
    (machinePresentation K N M).word (machineWord K N hK hN m) =
      PresentedGroup.mk _ (configElement (freeState K N) (freeLetter K N 0)
        (freeLetter K N 1) (freeFlag K N) (1, inputVector K m)) := by
  rw [FinPres.word, mk_machineWord]

theorem representationHom_machineWord {J : Submodule (ZMod 2) (RepresentationSpace K)}
    {hJ : IsInvariant J} (hJM : machineSubmodule M ≤ J) (hv : IsValidMachine M)
    (hN : ∀ θ ∈ M, θ.source ≤ N ∧ θ.target ≤ N) (hK : 0 < K) (hN1 : 1 ≤ N) {m : ℕ}
    (hker : J ≤ LinearMap.ker (acceptanceFunctional M (1, inputVector K m))) :
    representationHom (hJ := hJ) hJM hv hN
      ((machinePresentation K N M).word (machineWord K N hK hN1 m)) ≠ 1 := by
  rw [word_machineWord]
  show FreeGroup.lift (generatorAssignment K N hJ) _ ≠ 1
  rw [map_configElement]
  have hst : (fun i β => FreeGroup.lift (generatorAssignment K N hJ) (freeState K N i β)) =
      stateTranslation J N := funext fun i => funext fun β => lift_freeState hJ i β
  have hle : ∀ t, (fun n => FreeGroup.lift (generatorAssignment K N hJ) (freeLetter K N t n)) =
      letter hJ t := fun t => funext fun n => lift_freeLetter hJ t n
  have hfl : (fun e => FreeGroup.lift (generatorAssignment K N hJ) (freeFlag K N e)) =
      flagLetter hJ := funext fun e => lift_freeFlag hJ e
  rw [hst, hle 0, hle 1, hfl, configElement_eq hN1]
  intro h
  rw [← translation_zero] at h
  exact mk_single_ne_zero hker (translation_injective h)

theorem machineWord_eq_one (hK : 0 < K) (hN : 1 ≤ N) (hv : IsValidMachine M) {m : ℕ}
    (h : IsAccepted M (1, inputVector K m)) :
    (machinePresentation K N M).word (machineWord K N hK hN m) = 1 := by
  rw [word_machineWord, map_configElement]
  exact presented_relations.1.configElement_eq_one presented_relations.2 hv h

theorem machineWord_ne_one (hK : 0 < K) (hN1 : 1 ≤ N) (hv : IsValidMachine M)
    (hN : ∀ θ ∈ M, θ.source ≤ N ∧ θ.target ≤ N) {m : ℕ}
    (h : ¬ IsAccepted M (1, inputVector K m)) :
    (machinePresentation K N M).word (machineWord K N hK hN1 m) ≠ 1 := by
  intro e
  have := representationHom_machineWord (hJ := isInvariant_machineSubmodule) le_rfl hv hN hK hN1
    (machineSubmodule_le_ker hv h)
  rw [e, map_one] at this
  exact this rfl

theorem nontrivialInFiniteQuotient_machineWord (hK : 0 < K) (hN1 : 1 ≤ N) (hv : IsValidMachine M)
    (hN : ∀ θ ∈ M, θ.source ≤ N ∧ θ.target ≤ N) {m : ℕ}
    (h : ¬ IsAccepted M (1, inputVector K m))
    (hfin : {c' | Relation.EqvGen (CounterStep M) (1, inputVector K m) c'}.Finite) :
    NontrivialInFiniteQuotient ((machinePresentation K N M).word (machineWord K N hK hN1 m)) := by
  obtain ⟨J, hJ, hJM, hker, hfJ⟩ := exists_finite_quotient hv h hfin
  exact ⟨Equiv.Perm (RepresentationSpace K ⧸ J), inferInstance, inferInstance,
    representationHom (hJ := hJ) hJM hv hN, representationHom_machineWord hJM hv hN hK hN1 hker⟩

end B0151
