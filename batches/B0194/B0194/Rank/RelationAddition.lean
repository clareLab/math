module

public import B0194.Rank.MatrixRelation

@[expose] public noncomputable section

namespace B0194.PP

open scoped Classical

universe u

variable {R : Type u} [Ring R] {κ μ ν : Type}
  [Fintype κ] [Fintype μ] [Fintype ν]
  {ρ : SylvesterRank R} {T S : Relation R κ μ}

theorem Definable.sub_graph (ht : Definable (graph T)) {M : TestModule R}
    {x x' : Tuple M κ} {y y' : Tuple M μ} (h : T M x y) (h' : T M x' y') :
    T M (x - x') (y - y') :=
  ht.sub (x := Sum.elim x y) (y := Sum.elim x' y') h h'

theorem Admissible.restrict (ht : Admissible ρ T) {P : Formula R κ}
    (hp : Definable P) (h : length ρ P = Fintype.card κ) :
    Admissible ρ (PP.restrict T P) := by
  have he : domain (PP.restrict T P) = domain T ⊓ P := by
    funext M x
    exact propext ⟨fun ⟨y, a, b⟩ => ⟨⟨y, a⟩, b⟩, fun ⟨⟨y, a⟩, b⟩ => ⟨y, a, b⟩⟩
  have hs := ht.pp.restrict hp
  refine ⟨hs, ?_, length_zero_of_le ρ (split_domain ρ hs).2.1
    (split_domain ρ ht.pp).2.1 ht.vert (fun _ _ a => a.1)⟩
  rw [he, length_inf_full ρ (split_domain ρ ht.pp).1 hp h, ht.dom]

namespace Hom

theorem add_comm_aux (f g : Hom ρ κ μ) : f + g = g + f := by
  induction f using induction with
  | @h T ht =>
    induction g using induction with
    | @h S hs =>
      refine mk_eq_of_le (ht.add hs) (hs.add ht) ?_
      rintro M x y ⟨z, a, b⟩
      exact ⟨y - z, b, by simpa using a⟩

theorem add_assoc_aux (f g h : Hom ρ κ μ) : f + g + h = f + (g + h) := by
  induction f using induction with
  | @h T ht =>
    induction g using induction with
    | @h S hs =>
      induction h using induction with
      | @h U hu =>
        refine mk_eq_of_le ((ht.add hs).add hu) (ht.add (hs.add hu)) ?_
        rintro M x y ⟨z, ⟨w, a, b⟩, c⟩
        exact ⟨w, a, z - w, b, by simpa using c⟩

theorem add_zero_aux (f : Hom ρ κ μ) : f + 0 = f := by
  induction f using induction with
  | @h T ht =>
    refine (mk_eq_of_le ht (ht.add (admissible_linearRelation ρ 0)) ?_).symm
    exact fun M x y a => ⟨y, a, by simp [linearRelation]⟩

instance : Neg (Hom ρ κ μ) :=
  ⟨fun f => (ofMatrix ρ (-1 : Matrix μ μ R)).compose f⟩

theorem neg_add_aux (f : Hom ρ κ μ) : -f + f = 0 := by
  induction f using induction with
  | @h T ht =>
    have hn := (admissible_linearRelation ρ (-1 : Matrix μ μ R)).comp ht
    have hz := admissible_linearRelation ρ (0 : Matrix μ κ R)
    have hd := hz.restrict (split_domain ρ ht.pp).1 ht.dom
    refine (mk_eq (hn.add ht) hz).mpr ⟨_, hd, ?_, fun _ _ _ a => a.1⟩
    rintro M x y ⟨h, z, hz'⟩
    change act (0 : Matrix μ κ R) x = y at h
    rw [zero_act] at h
    subst y
    refine ⟨-z, ⟨z, hz', ?_⟩, by simpa using hz'⟩
    change act (-1 : Matrix μ μ R) z = -z
    ext i
    simp [act, Matrix.one_apply, ite_smul]

instance : AddCommGroup (Hom ρ κ μ) where
  add_assoc := add_assoc_aux
  zero_add f := (add_comm_aux 0 f).trans (add_zero_aux f)
  add_zero := add_zero_aux
  add_comm := add_comm_aux
  neg_add_cancel := neg_add_aux
  nsmul := nsmulRec
  zsmul := zsmulRec

end Hom

end B0194.PP
