module

public import B0089.Formula

@[expose] public section

namespace B0089

open B0009 B0009.Statements B0009.Resolution Finset

structure ConfigurationSequence (Q : BlockCNF) (k s : Nat)
    (rule : Family → Formula → Prop) where
  last : Nat
  config : Nat → Family
  downloads : Nat → Nat
  length : Nat → Nat
  config_zero : config 0 = ∅
  downloads_zero : downloads 0 = 0
  length_zero : length 0 = 0
  within : ∀ t ≤ last, Within k s (config t)
  step : ∀ t < last, ∃ a b, Move (Q.image asDNF) rule (config t) (config (t + 1)) a b ∧
    downloads (t + 1) = downloads t + a ∧ length (t + 1) = length t + b

variable {Q : BlockCNF} {k s s' d l : Nat} {rule : Family → Formula → Prop} {D E : Family}

theorem move_downloads_le_one (h : Move (Q.image asDNF) rule D E d l) : d ≤ 1 := by
  cases h <;> decide

namespace ConfigurationSequence

def start (Q : BlockCNF) (k s : Nat) (rule : Family → Formula → Prop) :
    ConfigurationSequence Q k s rule where
  last := 0
  config _ := ∅
  downloads _ := 0
  length _ := 0
  config_zero := rfl
  downloads_zero := rfl
  length_zero := rfl
  within := by simp [Within]
  step := by simp

def push (S : ConfigurationSequence Q k s rule)
    (step : Move (Q.image asDNF) rule (S.config S.last) E d l) (ok : Within k s E) :
    ConfigurationSequence Q k s rule where
  last := S.last + 1
  config i := if i ≤ S.last then S.config i else E
  downloads i := if i ≤ S.last then S.downloads i else S.downloads S.last + d
  length i := if i ≤ S.last then S.length i else S.length S.last + l
  config_zero := by simp [S.config_zero]
  downloads_zero := by simp [S.downloads_zero]
  length_zero := by simp [S.length_zero]
  within i _ := by split; exact S.within i (by omega); exact ok
  step i hi := by
    by_cases earlier : i < S.last
    · simpa only [ite_eq_left earlier.le, ite_eq_left (show i+1 ≤ S.last from earlier)]
        using S.step i earlier
    have eq : i = S.last := by omega
    subst i
    exact ⟨d, l, by simpa using step, by simp, by simp⟩

theorem of_source (h : Source Q k s rule ∅ D d l) :
    ∃ S : ConfigurationSequence Q k s rule,
      S.config S.last = D ∧ S.downloads S.last = d ∧ S.length S.last = l := by
  induction h with
  | idle => exact ⟨start Q k s rule, rfl, rfl, rfl⟩
  | next _ step ok ih =>
    obtain ⟨S, rfl, rfl, rfl⟩ := ih
    exact ⟨S.push step ok, by simp [push], by simp [push], by simp [push]⟩

def toRefutation (S : ConfigurationSequence Q k s rule) (h : (∅ : Formula) ∈ S.config S.last) :
    Statements.Refutation Q k s rule :=
  { S with refuted := h }

end ConfigurationSequence

namespace Statements.Refutation

variable (T : Statements.Refutation Q k s rule)

theorem prefix_source (i : Nat) (hi : i ≤ T.last) :
    Source Q k s rule ∅ (T.config i) (T.downloads i) (T.length i) := by
  induction i with
  | zero => rw [T.config_zero, T.downloads_zero, T.length_zero]; exact .idle (by simp [Within])
  | succ i ih =>
    obtain ⟨_, _, step, a, b⟩ := T.step i hi
    rw [a, b]
    exact (ih (by omega)).next step (T.within _ hi)

theorem refutes : Refutes Q k s rule (T.downloads T.last) (T.length T.last) :=
  ⟨_, T.prefix_source _ le_rfl, T.refuted⟩

theorem downloads_step {i : Nat} (hi : i < T.last) :
    T.downloads i ≤ T.downloads (i + 1) ∧ T.downloads (i + 1) ≤ T.downloads i + 1 := by
  obtain ⟨a, _, step, eq, _⟩ := T.step i hi
  have := move_downloads_le_one step
  omega

theorem mono {i j : Nat} (ij : i ≤ j) (endAt : j ≤ T.last) :
    T.downloads i ≤ T.downloads j := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (T.downloads_step endAt).1

def raiseSpace (h : s ≤ s') : Statements.Refutation Q k s' rule :=
  { T with within := fun t ht => ⟨(T.within t ht).1.trans h, (T.within t ht).2⟩ }

end Statements.Refutation

theorem refutes_iff :
    Refutes Q k s rule d l ↔ ∃ T : Statements.Refutation Q k s rule,
      T.downloads T.last = d ∧ T.length T.last = l := by
  constructor
  · rintro ⟨F, path, done⟩
    obtain ⟨S, eq, a, b⟩ := ConfigurationSequence.of_source path
    exact ⟨S.toRefutation (by rwa [eq]), a, b⟩
  · rintro ⟨T, rfl, rfl⟩
    exact T.refutes

end B0089
