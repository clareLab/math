module

public import B0194.Rank.FormulaSum

@[expose] public noncomputable section

namespace B0194.PP

universe u

variable {R : Type u} [Ring R] {κ μ ν : Type}
  [Fintype κ] [Fintype μ] [Fintype ν]
  (ρ : SylvesterRank R) {T S : Relation R κ μ}

structure Admissible (T : Relation R κ μ) : Prop where
  pp : Definable (graph T)
  dom : length ρ (domain T) = Fintype.card κ
  vert : length ρ (vertical T) = 0

def restrict (T : Relation R κ μ) (P : Formula R κ) : Relation R κ μ :=
  fun M x y => T M x y ∧ P M x

def corestrict (T : Relation R κ μ) (Q : Formula R μ) : Relation R κ μ :=
  fun M x y => T M x y ∧ Q M y

theorem Definable.restrict {P : Formula R κ} (ht : Definable (graph T)) (hp : Definable P) :
    Definable (graph (restrict T P)) :=
  ht.inf (hp.substitute (coordinates Sum.inl))

theorem Definable.corestrict {Q : Formula R μ} (ht : Definable (graph T)) (hq : Definable Q) :
    Definable (graph (corestrict T Q)) :=
  ht.inf (hq.substitute (coordinates Sum.inr))

theorem length_inf_full {P Q : Formula R κ} (hp : Definable P) (hq : Definable Q)
    (h : length ρ Q = Fintype.card κ) : length ρ (P ⊓ Q) = length ρ P := by
  have hh := length_inf_le ρ hp hq definable_top le_top le_top
  rw [length_top, h] at hh
  exact le_antisymm (length_mono ρ (hp.inf hq) hp inf_le_left) (by linarith)

theorem length_full_of_le {P Q : Formula R κ} (hp : Definable P) (hq : Definable Q)
    (h : length ρ P = Fintype.card κ) (hle : P ≤ Q) : length ρ Q = Fintype.card κ :=
  le_antisymm (length_bounds ρ hq).2 (h.ge.trans (length_mono ρ hp hq hle))

theorem length_zero_of_le {P Q : Formula R κ} (hp : Definable P) (hq : Definable Q)
    (h : length ρ Q = 0) (hle : P ≤ Q) : length ρ P = 0 :=
  le_antisymm ((length_mono ρ hp hq hle).trans_eq h) (length_bounds ρ hp).1

theorem length_preimage_snd {Q : Formula R μ} (hq : Definable Q) :
    length ρ (fun M (z : Tuple M (κ ⊕ μ)) => Q M (z ∘ Sum.inr)) =
      Fintype.card κ + length ρ Q := by
  let U : Relation R κ μ := fun M _ y => Q M y
  have hu : Definable (graph U) := hq.substitute (coordinates Sum.inr)
  have he : domain U = ⊤ := by
    funext M x
    exact propext (iff_true_intro ⟨0, hq.zero M⟩)
  have hh := (split_domain ρ hu).2.2
  rw [he, length_top] at hh
  exact hh

variable {ρ}

theorem Admissible.length_graph (ht : Admissible ρ T) :
    length ρ (graph T) = Fintype.card κ := by
  rw [(split_domain ρ ht.pp).2.2, ht.dom, ht.vert, add_zero]

theorem Admissible.subrelation (ht : Admissible ρ T) (hs : Definable (graph S))
    (hle : S ≤ T) (h : length ρ (graph S) = Fintype.card κ) : Admissible ρ S := by
  obtain ⟨_, hv, he⟩ := split_domain ρ hs
  have hz := length_zero_of_le ρ hv (split_domain ρ ht.pp).2.1 ht.vert (fun M y => hle M 0 y)
  rw [hz, add_zero] at he
  exact ⟨hs, he.symm.trans h, hz⟩

theorem Admissible.image_restrict_le (ht : Admissible ρ T) {P : Formula R κ}
    (hp : Definable P) : length ρ (image (restrict T P)) ≤ length ρ P := by
  have hs := ht.pp.restrict hp
  obtain ⟨hd, hv, he⟩ := split_domain ρ hs
  obtain ⟨_, hk, he'⟩ := split_image ρ hs
  have h := length_mono ρ hd hp (fun _ _ ⟨_, _, h⟩ => h)
  have hz := length_zero_of_le ρ hv (split_domain ρ ht.pp).2.1 ht.vert (fun _ _ h => h.1)
  linarith [(length_bounds ρ hk).1]

theorem Admissible.corestrict_full (ht : Admissible ρ T) {Q : Formula R μ}
    (hq : Definable Q) (h : length ρ Q = Fintype.card μ) :
    Admissible ρ (corestrict T Q) := by
  refine ht.subrelation (ht.pp.corestrict hq) (fun _ _ _ a => a.1) ?_
  have hl := hq.substitute (coordinates (Sum.inr : μ → κ ⊕ μ))
  refine (length_inf_full ρ ht.pp hl ?_).trans ht.length_graph
  rw [length_preimage_snd ρ hq, h, Fintype.card_sum, Nat.cast_add]

theorem Admissible.image_eq (ht : Admissible ρ T) (hs : Admissible ρ S)
    (h : T ≤ S) : length ρ (image T) = length ρ (image S) := by
  obtain ⟨hi, hk, he⟩ := split_image ρ ht.pp
  obtain ⟨hi', hk', he'⟩ := split_image ρ hs.pp
  have h₁ := length_mono ρ hi hi' (fun M _ ⟨x, hx⟩ => ⟨x, h M _ _ hx⟩)
  have h₂ := length_mono ρ hk hk' (fun M x => h M x 0)
  linarith [ht.length_graph, hs.length_graph]

end B0194.PP
