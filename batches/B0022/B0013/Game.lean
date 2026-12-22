module

public import B0013.Obstruction

@[expose] public section

namespace B0013
open Statements Finset

variable {K L : ClauseSet} {ps : List Block} {a b : Assignment} {c : Clause} {l : Literal}

theorem mem_vars (hc : c ∈ K) (hl : l ∈ c) : l.1 ∈ vars K :=
  mem_biUnion.mpr ⟨c, hc, List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩

theorem step_off {p : Block} {y x f : Assignment}
    (h : AgreeOff (· ∈ scope ps) (step a p y x) f) :
    AgreeOff (· ∈ scope (p :: ps)) a f := by
  intro i hi
  simp only [scope, mem_union, not_or] at hi
  simpa only [step, put, hi.1, hi.2.1, ↓reduceIte] using h i hi.2.2

theorem lose_transfer (ps : List Block) (D : Finset ℕ) (z : Assignment)
    (free : Disjoint D (exist ps))
    (link : ∀ i, i ∉ D → a i = b i)
    (past : ∀ i ∈ D, i ∉ scope ps → b i = z i)
    (change : ∀ f, AgreeOff (· ∈ scope ps) a f → Falsified K f → Falsified L (put f D z))
    (loss : Lose K ps a) : Lose L ps b := by
  induction ps generalizing a b with
  | nil =>
    have eq : put a D z = b := by
      funext i
      unfold put
      split
      · rename_i h; exact (past i h (by simp [scope])).symm
      · rename_i h; exact link i h
    change Falsified L b
    rw [← eq]
    exact change a (fun _ _ => rfl) loss
  | cons p ps ih =>
    obtain ⟨y, bad⟩ := loss
    refine ⟨put y D z, fun x => ?_⟩
    refine ih (a := step a p y x) (Disjoint.mono_right
      (show exist ps ⊆ exist (p :: ps) from subset_union_right) free) ?_ ?_ ?_ (bad x)
    · intro i hi
      simp only [step, put, link i hi, hi, ↓reduceIte]
    · intro i hi out
      have off : i ∉ p.2 := fun e => disjoint_left.mp free hi (mem_union_left _ e)
      by_cases inside : i ∈ p.1
      · simp [step, put, off, inside, hi]
      have prev := past i hi (by simp [scope, off, inside, out])
      simp [step, put, off, inside, prev]
    exact fun f hf => change f (step_off hf)

theorem lift_loss
    (change : ∀ f, AgreeOff (· ∈ scope ps) a f → Falsified K f → Falsified L f)
    (loss : Lose K ps a) : Lose L ps a := by
  apply lose_transfer ps ∅ a (by simp) (fun _ _ => rfl) (by simp) _ loss
  intro f hf miss
  rw [show put f ∅ a = f by funext i; simp [put]]
  exact change f hf miss

theorem witness (loss : Lose K ps a) (good : ¬ Lose (K.erase c) ps a) :
    ∃ f, AgreeOff (· ∈ scope ps) a f ∧ ¬ Holds c f := by
  by_contra! no
  apply good
  refine lift_loss (K := K) ?_ loss
  rintro f eq ⟨e, he, bad⟩
  have ne : e ≠ c := fun ec => bad (ec.symm ▸ no f eq)
  exact ⟨e, mem_erase.mpr ⟨ne, he⟩, bad⟩

theorem falsified_iff (f : CNF) (a : Assignment) : Falsified f.toFinset a ↔ eval f a ≠ true := by
  simp [Falsified, eval, List.all_eq_true, Holds]

theorem monotone (sub : K ⊆ L) (loss : Lose K ps a) : Lose L ps a :=
  lift_loss (fun _ _ ⟨q, mem, bad⟩ => ⟨q, sub mem, bad⟩) loss

theorem copy_loss (sub : K ⊆ L) (agree : ∀ i ∈ vars K, a i = b i)
    (loss : Lose K ps a) : Lose L ps b := by
  induction ps generalizing a b with
  | nil =>
    obtain ⟨c, hc, no⟩ := loss
    refine ⟨c, sub hc, fun holds => no ?_⟩
    obtain ⟨l, hl, e⟩ := List.any_eq_true.mp holds
    exact List.any_eq_true.mpr ⟨l, hl, by rw [agree l.1 (mem_vars hc hl)]; exact e⟩
  | cons p ps ih =>
    obtain ⟨y, bad⟩ := loss
    refine ⟨y, fun x => ih ?_ (bad x)⟩
    intro i hi
    simp only [step, put, agree i hi]

theorem outside (same : ∀ i ∈ vars K, i ∉ scope ps → a i = b i) :
    Lose K ps a ↔ Lose K ps b := by
  induction ps generalizing a b with
  | nil =>
    have eq (i) (hi : i ∈ vars K) := same i hi (by simp [scope])
    exact ⟨copy_loss Subset.rfl eq, copy_loss Subset.rfl (fun i hi => (eq i hi).symm)⟩
  | cons p ps ih =>
    have move (y x : Assignment) : Lose K ps (step a p y x) ↔ Lose K ps (step b p y x) := by
      apply ih
      intro i hi out
      by_cases last : i ∈ p.2
      · simp [step, put, last]
      by_cases first : i ∈ p.1
      · simp [step, put, first]
      have h := same i hi (by simp [scope, out, first, last])
      simp [step, put, h]
    constructor
    · rintro ⟨y, lose⟩
      exact ⟨y, fun x => (move y x).mp (lose x)⟩
    rintro ⟨y, lose⟩
    exact ⟨y, fun x => (move y x).mpr (lose x)⟩

end B0013
