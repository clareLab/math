module

public import B0194.Rank.RelationLength

@[expose] public noncomputable section

namespace B0194.PP

open Matrix

universe u

variable {R : Type u} [Ring R] {ι κ μ ν : Type}
  [Fintype κ]
  (ρ : SylvesterRank R) {P Q W : Formula R κ}

def IsLinearTerm (f : ∀ M : TestModule R, Tuple M κ → Tuple M μ) : Prop :=
  ∃ A : Matrix μ κ R, ∀ M x, f M x = act A x

theorem coordinates (e : μ → κ) :
    IsLinearTerm (fun (M : TestModule R) (x : Tuple M κ) => x ∘ e) := by
  classical
  refine ⟨Matrix.of fun i j => if e i = j then 1 else 0, fun M x => ?_⟩
  ext i
  simp [act, ite_smul]

variable {f g : ∀ M : TestModule R, Tuple M κ → Tuple M μ}

theorem IsLinearTerm.sub (hf : IsLinearTerm f) (hg : IsLinearTerm g) :
    IsLinearTerm (fun M x => f M x - g M x) := by
  obtain ⟨A, ha⟩ := hf
  obtain ⟨B, hb⟩ := hg
  refine ⟨A - B, fun M x => ?_⟩
  simp only [ha, hb]
  ext i
  simp [act, sub_smul, Finset.sum_sub_distrib]

theorem IsLinearTerm.pair {h : ∀ M : TestModule R, Tuple M κ → Tuple M ν}
    (hf : IsLinearTerm f) (hh : IsLinearTerm h) :
    IsLinearTerm (fun M x => Sum.elim (f M x) (h M x)) := by
  obtain ⟨A, ha⟩ := hf
  obtain ⟨B, hb⟩ := hh
  refine ⟨fromRows A B, fun M x => ?_⟩
  simp only [ha, hb]
  funext i
  cases i <;> rfl

theorem Definable.substitute [Fintype μ] {U : Formula R μ} (hu : Definable U)
    (hf : IsLinearTerm f) :
    Definable (fun M x => U M (f M x)) := by
  obtain ⟨A, ha⟩ := hf
  simp only [ha]
  exact hu.precomp A

def sum (P Q : Formula R κ) : Formula R κ :=
  fun M y => ∃ x, P M x ∧ Q M (y - x)

theorem length_sum_inf (hp : Definable P) (hq : Definable Q) :
    Definable (sum P Q) ∧
    length ρ (sum P Q) + length ρ (P ⊓ Q) = length ρ P + length ρ Q := by
  let T : Relation R κ κ := fun M x y => P M x ∧ Q M (y - x)
  have hl := coordinates (R := R) (Sum.inl : κ → κ ⊕ κ)
  have hr := coordinates (R := R) (Sum.inr : κ → κ ⊕ κ)
  have ht : Definable (graph T) := (hp.substitute hl).inf (hq.substitute (hr.sub hl))
  have hd : domain T = P := by
    funext M x
    exact propext ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨x, hx, by
      simpa using hq.zero M⟩⟩
  have hv : vertical T = Q := by
    funext M x
    simp [vertical, T, hp.zero]
  have hk : kernel T = P ⊓ Q := by
    funext M x
    change (P M x ∧ Q M (0 - x)) = (P M x ∧ Q M x)
    exact propext (and_congr_right fun _ =>
      ⟨fun h => by simpa using hq.sub (hq.zero M) h, fun h => hq.sub (hq.zero M) h⟩)
  have he := (split_image ρ ht).2.2.symm.trans (split_domain ρ ht).2.2
  rw [hd, hv, hk] at he
  exact ⟨(split_image ρ ht).1, he⟩

theorem length_inf_le (hp : Definable P) (hq : Definable Q) (hw : Definable W)
    (h : P ≤ W) (h' : Q ≤ W) :
    length ρ P + length ρ Q ≤ length ρ W + length ρ (P ⊓ Q) := by
  obtain ⟨hs, he⟩ := length_sum_inf ρ hp hq
  rw [← he]
  refine add_le_add_left (length_mono ρ hs hw ?_) _
  rintro M y ⟨x, hx, hy⟩
  simpa using hw.add (h' M _ hy) (h M _ hx)

end B0194.PP
