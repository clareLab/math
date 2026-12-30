module

public import B0194.Rank.RankRealization

@[expose] public noncomputable section

namespace B0194.PP

open Matrix

universe u

variable {R : Type u} [Ring R] {κ μ : Type} [Fintype κ] [Fintype μ]
  (ρ : SylvesterRank R) (A : Matrix μ κ R) (E : Matrix μ μ R) (F : Matrix κ κ R)

def inverseRelation : Relation R μ κ :=
  corestrict (comp (inverse (linearRelation A)) (linearRelation E)) (image (linearRelation F))

theorem inverseRelation_iff {M : TestModule R} (x : Tuple M μ) (y : Tuple M κ) :
    inverseRelation A E F M x y ↔ act A y = act E x ∧ image (linearRelation F) M y := by
  constructor
  · rintro ⟨⟨z, hx, hy⟩, h⟩
    exact ⟨Eq.trans hy (Eq.symm hx), h⟩
  exact fun ⟨he, h⟩ => ⟨⟨_, rfl, he⟩, h⟩

theorem admissible_inverseRelation (hea : E * A = A) (haf : A * F = A)
    (he : ρ.rankOf E = ρ.rankOf A) (hf : ρ.rankOf F = ρ.rankOf A) :
    Admissible ρ (inverseRelation A E F) := by
  have ha := admissible_linearRelation ρ A
  have hh := admissible_linearRelation ρ E
  have ht := admissible_linearRelation ρ F
  have hi : Definable (graph (inverse (linearRelation A))) :=
    (reindex ρ (Equiv.sumComm μ κ) ha.pp).1
  have hp : Definable (graph (inverseRelation A E F)) :=
    (hi.comp hh.pp).corestrict (split_image ρ ht.pp).1
  have hv : vertical (inverseRelation A E F) =
      kernel (linearRelation A) ⊓ image (linearRelation F) := by
    funext M y
    change inverseRelation A E F M 0 y = _
    rw [inverseRelation_iff, act_zero]
    rfl
  have hz : length ρ (vertical (inverseRelation A E F)) = 0 := by
    have hc := ha.length_comp ht
    change Hom.rank ((ofMatrix ρ A).compose (ofMatrix ρ F)) + _ =
      Hom.rank (ofMatrix ρ F) at hc
    rw [← ofMatrix_mul, haf, rank_ofMatrix, rank_ofMatrix, hf] at hc
    rw [hv]
    linarith
  have hk : kernel (inverseRelation A E F) = kernel (linearRelation E) := by
    funext M x
    change inverseRelation A E F M x 0 = (act E x = 0)
    rw [inverseRelation_iff, act_zero, and_iff_left (show image (linearRelation F) M 0 from
      ⟨0, act_zero F⟩), eq_comm (a := (0 : Tuple M μ))]
  have hm : image (inverseRelation A E F) = image (linearRelation F) := by
    funext M y
    apply propext
    refine ⟨fun ⟨x, hx⟩ => ((inverseRelation_iff A E F x y).mp hx).2, fun hy => ?_⟩
    refine ⟨act A y, (inverseRelation_iff A E F _ _).mpr ⟨?_, hy⟩⟩
    rw [← mul_act, hea]
  have hl := (split_domain ρ hp).2.2
  rw [hz, add_zero, (split_image ρ hp).2.2, hk, hm] at hl
  have hi' : length ρ (image (linearRelation F)) = ρ.rankOf F := rank_ofMatrix ρ F
  have hk' : length ρ (kernel (linearRelation E)) = Fintype.card μ - ρ.rankOf E :=
    length_kernel ρ E
  rw [hi', hk', hf, he] at hl
  exact ⟨hp, by linarith, hz⟩

theorem exists_cornerInverse (hea : E * A = A) (haf : A * F = A)
    (he : ρ.rankOf E = ρ.rankOf A) (hf : ρ.rankOf F = ρ.rankOf A) :
    ∃ B : Matrix κ μ (End ρ),
      A.map (scalar ρ) * B = E.map (scalar ρ) ∧ B * A.map (scalar ρ) = F.map (scalar ρ) := by
  have hg := admissible_inverseRelation ρ A E F hea haf he hf
  let g := mk hg
  have hl : (ofMatrix ρ A).compose g = ofMatrix ρ E := by
    apply mk_eq_of_le ((admissible_linearRelation ρ A).comp hg) (admissible_linearRelation ρ E)
    rintro M x y ⟨z, hz, hy⟩
    exact (((inverseRelation_iff A E F x z).mp hz).1.symm.trans hy)
  have hr : g.compose (ofMatrix ρ A) = ofMatrix ρ F := by
    symm
    apply mk_eq_of_le (admissible_linearRelation ρ F) (hg.comp (admissible_linearRelation ρ A))
    intro M x y hy
    refine ⟨act A x, rfl, (inverseRelation_iff A E F _ _).mpr ⟨?_, x, hy⟩⟩
    change act F x = y at hy
    rw [← hy, ← mul_act, haf, ← mul_act, hea]
  exact ⟨entries g, by rw [← entries_ofMatrix, ← entries_compose, hl, entries_ofMatrix],
    by rw [← entries_ofMatrix, ← entries_compose, hr, entries_ofMatrix]⟩

end B0194.PP
