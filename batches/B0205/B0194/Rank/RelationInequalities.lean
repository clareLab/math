module

public import B0194.Rank.RelationMatrix

@[expose] public noncomputable section

namespace B0194.PP

open Matrix Hom

universe u

variable {R : Type u} [Ring R] {κ μ ν α : Type}
  [Fintype κ] [Fintype μ] [Fintype ν] [Fintype α]
  {ρ : SylvesterRank R} {T : Relation R κ μ} {U : Relation R μ ν}

theorem Admissible.length_comp (hu : Admissible ρ U) (ht : Admissible ρ T) :
    length ρ (image (PP.comp U T)) + length ρ (kernel U ⊓ image T) = length ρ (image T) := by
  have hp := (split_image ρ ht.pp).1
  have hr := hu.pp.restrict hp
  have hd : domain (PP.restrict U (image T)) = image T ⊓ domain U := by
    funext M x
    exact propext ⟨fun ⟨y, a, b⟩ => ⟨b, y, a⟩, fun ⟨b, y, a⟩ => ⟨y, a, b⟩⟩
  have hi : image (PP.comp U T) = image (PP.restrict U (image T)) := by
    funext M z
    exact propext ⟨fun ⟨x, y, a, b⟩ => ⟨y, b, x, a⟩, fun ⟨y, b, x, a⟩ => ⟨x, y, a, b⟩⟩
  obtain ⟨_, hv, he⟩ := split_domain ρ hr
  have hz := length_zero_of_le ρ hv (split_domain ρ hu.pp).2.1 hu.vert (fun _ _ h => h.1)
  rw [hd, length_inf_full ρ hp (split_domain ρ hu.pp).1 hu.dom, hz, add_zero] at he
  rw [hi]
  exact (split_image ρ hr).2.2.symm.trans he

theorem rank_compose_add_rank_compose_le (g : Hom ρ μ ν) (f : Hom ρ κ μ) (h : Hom ρ α κ) :
    rank (g.compose f) + rank (f.compose h) ≤ rank f + rank (g.compose (f.compose h)) := by
  induction g using Hom.induction with
  | @h U hu =>
    induction f using Hom.induction with
    | @h T ht =>
      induction h using Hom.induction with
      | @h S hs =>
        have hk := (split_image ρ hu.pp).2.1
        have hle := length_mono ρ (hk.inf (split_image ρ (ht.comp hs).pp).1)
          (hk.inf (split_image ρ ht.pp).1) (inf_le_inf_left _ (fun M z ⟨_, y, _, b⟩ => ⟨y, b⟩))
        simp only [mk_comp, rank_mk]
        linarith [hu.length_comp ht, hu.length_comp (ht.comp hs)]

theorem rank_add_le (f g : Hom ρ κ μ) : rank (f + g) ≤ rank f + rank g := by
  induction f using Hom.induction with
  | @h T ht =>
    induction g using Hom.induction with
    | @h S hs =>
      have hi := (split_image ρ ht.pp).1
      have hj := (split_image ρ hs.pp).1
      obtain ⟨hp, he⟩ := length_sum_inf ρ hi hj
      refine le_trans (length_mono ρ (split_image ρ (ht.add hs).pp).1 hp ?_) ?_
      · exact fun M y ⟨x, z, a, b⟩ => ⟨z, ⟨x, a⟩, x, b⟩
      exact (le_add_of_nonneg_right (length_bounds ρ (hi.inf hj)).1).trans_eq he

theorem matrixRank_add_le (A B : Matrix μ κ (End ρ)) :
    matrixRank (A + B) ≤ matrixRank A + matrixRank B := by
  have he : ofEntries (A + B) = ofEntries A + ofEntries B := by
    apply entries_injective
    simp [entries_add]
  rw [matrixRank, he]
  exact rank_add_le _ _

theorem matrixRank_mul_add_mul (A : Matrix ν μ (End ρ)) (B : Matrix μ κ (End ρ))
    (C : Matrix κ α (End ρ)) :
    matrixRank (A * B) + matrixRank (B * C) ≤ matrixRank B + matrixRank (A * (B * C)) := by
  simp only [matrixRank, ofEntries_mul]
  exact rank_compose_add_rank_compose_le _ _ _

end B0194.PP
