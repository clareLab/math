module

public import B0194.Rank.RelationOperations

@[expose] public noncomputable section

namespace B0194.PP

universe u

variable {R : Type u} [Ring R] {κ μ ν : Type}
  [Fintype κ] [Fintype μ] [Fintype ν]
  {ρ : SylvesterRank R} {T S U : Relation R κ μ}

theorem Admissible.inf (ht : Admissible ρ T) (hs : Admissible ρ S) (hu : Admissible ρ U)
    (h : T ≤ U) (h' : S ≤ U) : Admissible ρ (T ⊓ S) := by
  have he := length_inf_le ρ ht.pp hs.pp hu.pp (fun M x => h M _ _) (fun M x => h' M _ _)
  have hl := length_mono ρ (ht.pp.inf hs.pp) ht.pp inf_le_left
  rw [ht.length_graph, hs.length_graph, hu.length_graph] at he
  rw [ht.length_graph] at hl
  refine ht.subrelation (ht.pp.inf hs.pp) inf_le_left ?_
  change length ρ (graph T ⊓ graph S) = _
  linarith

def relationSetoid (ρ : SylvesterRank R) (κ μ : Type) [Fintype κ] [Fintype μ] :
    Setoid {T : Relation R κ μ // Admissible ρ T} where
  r T S := ∃ U, Admissible ρ U ∧ U ≤ T.val ∧ U ≤ S.val
  iseqv := by
    constructor
    · exact fun T => ⟨_, T.property, le_rfl, le_rfl⟩
    · exact fun ⟨U, hu, h, h'⟩ => ⟨U, hu, h', h⟩
    · rintro a b c ⟨X, hx, h₁, h₂⟩ ⟨Y, hy, h₃, h₄⟩
      exact ⟨_, hx.inf hy b.property h₂ h₃, inf_le_left.trans h₁, inf_le_right.trans h₄⟩

def Hom (ρ : SylvesterRank R) (κ μ : Type) [Fintype κ] [Fintype μ] :=
  Quotient (relationSetoid ρ κ μ)

def mk (h : Admissible ρ T) : Hom ρ κ μ := Quotient.mk (relationSetoid ρ κ μ) ⟨T, h⟩

theorem mk_eq (ht : Admissible ρ T) (hs : Admissible ρ S) :
    mk ht = mk hs ↔ ∃ U, Admissible ρ U ∧ U ≤ T ∧ U ≤ S :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem mk_eq_of_le (ht : Admissible ρ T) (hs : Admissible ρ S) (h : T ≤ S) :
    mk ht = mk hs :=
  (mk_eq ht hs).mpr ⟨T, ht, le_rfl, h⟩

namespace Hom

@[elab_as_elim]
theorem induction {motive : Hom ρ κ μ → Prop} (x : Hom ρ κ μ)
    (h : ∀ {T : Relation R κ μ} (ht : Admissible ρ T), motive (mk ht)) : motive x :=
  Quotient.inductionOn (s := relationSetoid ρ κ μ) x (fun y => h y.property)

def rank : Hom ρ κ μ → ℝ :=
  Quotient.lift (s := relationSetoid ρ κ μ) (fun x => length ρ (image x.val)) (by
    rintro a b ⟨U, hu, h, h'⟩
    exact (hu.image_eq a.property h).symm.trans (hu.image_eq b.property h'))

theorem rank_mk (ht : Admissible ρ T) : rank (mk ht) = length ρ (image T) := rfl

instance : Add (Hom ρ κ μ) where
  add := Quotient.map₂ (sa := relationSetoid ρ κ μ) (sb := relationSetoid ρ κ μ)
    (sc := relationSetoid ρ κ μ)
    (fun x y => ⟨_, x.property.add y.property⟩) (by
      rintro a b ⟨X, hx, ha, hb⟩ c d ⟨Y, hy, hc, hd⟩
      exact ⟨_, hx.add hy,
        fun M x y ⟨z, h, h'⟩ => ⟨z, ha M x z h, hc M x _ h'⟩,
        fun M x y ⟨z, h, h'⟩ => ⟨z, hb M x z h, hd M x _ h'⟩⟩)

theorem mk_add (ht : Admissible ρ T) (hs : Admissible ρ S) :
    mk ht + mk hs = mk (ht.add hs) := rfl

def compose : Hom ρ μ ν → Hom ρ κ μ → Hom ρ κ ν :=
  Quotient.map₂ (sa := relationSetoid ρ μ ν) (sb := relationSetoid ρ κ μ)
    (sc := relationSetoid ρ κ ν)
    (fun x y => ⟨_, x.property.comp y.property⟩) (by
      rintro a b ⟨X, hx, ha, hb⟩ c d ⟨Y, hy, hc, hd⟩
      exact ⟨_, hx.comp hy,
        fun M x y ⟨z, h, h'⟩ => ⟨z, hc M x z h, ha M z y h'⟩,
        fun M x y ⟨z, h, h'⟩ => ⟨z, hd M x z h, hb M z y h'⟩⟩)

theorem mk_comp {V : Relation R μ ν} (hv : Admissible ρ V) (ht : Admissible ρ T) :
    compose (mk hv) (mk ht) = mk (hv.comp ht) := rfl

theorem rank_compose (g : Hom ρ μ ν) (f : Hom ρ κ μ) :
    rank (compose g f) ≤ rank g ∧ rank (compose g f) ≤ rank f := by
  induction g using induction with
  | h hg =>
    induction f using induction with
    | h hf => exact hg.image_comp_le hf

end Hom

end B0194.PP
