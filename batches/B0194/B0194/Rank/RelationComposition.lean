module

public import B0194.Rank.RelationAddition

@[expose] public noncomputable section

namespace B0194.PP.Hom

open scoped Classical

universe u

variable {R : Type u} [Ring R] {κ μ ν α : Type}
  [Fintype κ] [Fintype μ] [Fintype ν] [Fintype α]
  {ρ : SylvesterRank R}

theorem compose_assoc (h : Hom ρ ν α) (g : Hom ρ μ ν) (f : Hom ρ κ μ) :
    (h.compose g).compose f = h.compose (g.compose f) := by
  induction h using induction with
  | h hh =>
    induction g using induction with
    | h hg =>
      induction f using induction with
      | h hf =>
        refine mk_eq_of_le ((hh.comp hg).comp hf) (hh.comp (hg.comp hf)) ?_
        rintro M x y ⟨z, a, w, b, c⟩
        exact ⟨w, ⟨z, a, b⟩, c⟩

@[simp] theorem identity_compose (f : Hom ρ κ μ) : (identity ρ μ).compose f = f := by
  induction f using induction with
  | h hf =>
    refine (mk_eq_of_le hf ((admissible_linearRelation ρ 1).comp hf) ?_).symm
    exact fun M x y h => ⟨y, h, one_act y⟩

@[simp] theorem compose_identity (f : Hom ρ κ μ) : f.compose (identity ρ κ) = f := by
  induction f using induction with
  | h hf =>
    refine (mk_eq_of_le hf (hf.comp (admissible_linearRelation ρ 1)) ?_).symm
    exact fun M x y h => ⟨x, one_act x, h⟩

theorem add_compose (g h : Hom ρ μ ν) (f : Hom ρ κ μ) :
    (g + h).compose f = g.compose f + h.compose f := by
  induction g using induction with
  | h hg =>
    induction h using induction with
    | h hh =>
      induction f using induction with
      | h hf =>
        refine mk_eq_of_le ((hg.add hh).comp hf) ((hg.comp hf).add (hh.comp hf)) ?_
        rintro M x y ⟨z, a, w, b, c⟩
        exact ⟨w, ⟨z, a, b⟩, z, a, c⟩

theorem compose_add (h : Hom ρ μ ν) (f g : Hom ρ κ μ) :
    h.compose (f + g) = h.compose f + h.compose g := by
  induction h using induction with
  | @h T ht =>
    induction f using induction with
    | h hf =>
      induction g using induction with
      | h hg =>
        refine (mk_eq_of_le ((ht.comp hf).add (ht.comp hg)) (ht.comp (hf.add hg)) ?_).symm
        rintro M x y ⟨z, ⟨w, a, b⟩, t, c, d⟩
        refine ⟨t + w, ⟨w, a, by simpa using c⟩, ?_⟩
        have h0 : T M 0 0 := ht.pp.zero M
        simpa [sub_eq_add_neg, add_assoc] using ht.pp.sub_graph d (ht.pp.sub_graph h0 b)

@[simp] theorem compose_zero (g : Hom ρ μ ν) : g.compose (0 : Hom ρ κ μ) = 0 := by
  have h := compose_add g (0 : Hom ρ κ μ) 0
  rw [zero_add] at h
  exact add_left_cancel (show _ + g.compose (0 : Hom ρ κ μ) = _ + 0 from
    h.symm.trans (add_zero _).symm)

@[simp] theorem zero_compose (f : Hom ρ κ μ) : (0 : Hom ρ μ ν).compose f = 0 := by
  have h := add_compose (0 : Hom ρ μ ν) 0 f
  rw [zero_add] at h
  exact add_left_cancel (show _ + (0 : Hom ρ μ ν).compose f = _ + 0 from
    h.symm.trans (add_zero _).symm)

theorem exists_leftInverse (f : Hom ρ κ κ) (hf : f.rank = Fintype.card κ) :
    ∃ g : Hom ρ κ κ, g.compose f = identity ρ κ ∧ f.compose g = identity ρ κ := by
  induction f using induction with
  | @h T ht =>
    have hu := ht.inverse rfl hf
    have hi := admissible_linearRelation ρ (1 : Matrix κ κ R)
    refine ⟨mk hu, (mk_eq (hu.comp ht) hi).mpr ?_, (mk_eq (ht.comp hu) hi).mpr ?_⟩
    · refine ⟨_, hi.restrict (split_domain ρ ht.pp).1 ht.dom, ?_, fun _ _ _ a => a.1⟩
      rintro M x y ⟨h, z, a⟩
      have he : x = y := (one_act x).symm.trans h
      rw [← he]
      exact ⟨z, a, a⟩
    refine ⟨_, hi.restrict (split_domain ρ hu.pp).1 hu.dom, ?_, fun _ _ _ a => a.1⟩
    rintro M x y ⟨h, z, a⟩
    have he : x = y := (one_act x).symm.trans h
    rw [← he]
    exact ⟨z, a, a⟩

instance : Ring (Hom ρ κ κ) where
  mul := compose
  one := identity ρ κ
  mul_assoc := compose_assoc
  one_mul := identity_compose
  mul_one := compose_identity
  left_distrib := compose_add
  right_distrib := add_compose
  zero_mul := zero_compose
  mul_zero := compose_zero

end B0194.PP.Hom
