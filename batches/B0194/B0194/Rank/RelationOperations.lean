module

public import B0194.Rank.AdmissibleRelation

@[expose] public noncomputable section

namespace B0194.PP

universe u

variable {R : Type u} [Ring R] {κ μ ν : Type}
  [Fintype κ] [Fintype μ] [Fintype ν]
  {ρ : SylvesterRank R} {T S : Relation R κ μ} {U : Relation R μ ν}

def comp (U : Relation R μ ν) (T : Relation R κ μ) : Relation R κ ν :=
  fun M x z => ∃ y, T M x y ∧ U M y z

def add (T S : Relation R κ μ) : Relation R κ μ :=
  fun M x z => ∃ y, T M x y ∧ S M x (z - y)

theorem Definable.comp (hu : Definable (graph U)) (ht : Definable (graph T)) :
    Definable (graph (PP.comp U T)) := by
  have hx := coordinates (R := R) (fun i : κ => Sum.inl (Sum.inl i) : κ → (κ ⊕ ν) ⊕ μ)
  have hy := coordinates (R := R) (Sum.inr : μ → (κ ⊕ ν) ⊕ μ)
  have hz := coordinates (R := R) (fun i : ν => Sum.inl (Sum.inr i) : ν → (κ ⊕ ν) ⊕ μ)
  exact ((ht.substitute (hx.pair hy)).inf (hu.substitute (hy.pair hz))).proj

theorem Definable.add_graph (ht : Definable (graph T)) (hs : Definable (graph S)) :
    Definable (graph (PP.add T S)) := by
  have hx := coordinates (R := R) (fun i : κ => Sum.inl (Sum.inl i) : κ → (κ ⊕ μ) ⊕ μ)
  have hy := coordinates (R := R) (Sum.inr : μ → (κ ⊕ μ) ⊕ μ)
  have hz := coordinates (R := R) (fun i : μ => Sum.inl (Sum.inr i) : μ → (κ ⊕ μ) ⊕ μ)
  exact ((ht.substitute (hx.pair hy)).inf (hs.substitute (hx.pair (hz.sub hy)))).proj

theorem Admissible.comp (hu : Admissible ρ U) (ht : Admissible ρ T) :
    Admissible ρ (PP.comp U T) := by
  have hd := (split_domain ρ hu.pp).1
  have hv := (split_domain ρ ht.pp).2.1
  have he : domain (PP.comp U T) = domain (corestrict T (domain U)) := by
    funext M x
    exact propext ⟨fun ⟨z, y, h, h'⟩ => ⟨y, h, z, h'⟩, fun ⟨y, h, z, h'⟩ => ⟨z, y, h, h'⟩⟩
  have he' : vertical (PP.comp U T) = image (restrict U (vertical T)) := by
    funext M z
    exact propext ⟨fun ⟨y, h, h'⟩ => ⟨y, h', h⟩, fun ⟨y, h, h'⟩ => ⟨y, h', h⟩⟩
  refine ⟨hu.pp.comp ht.pp, ?_, ?_⟩
  · rw [he, (ht.corestrict_full hd hu.dom).dom]
  rw [he']
  exact le_antisymm ((hu.image_restrict_le hv).trans_eq ht.vert)
    (length_bounds ρ (split_image ρ (hu.pp.restrict hv)).1).1

theorem Admissible.add (ht : Admissible ρ T) (hs : Admissible ρ S) :
    Admissible ρ (PP.add T S) := by
  have he : domain (PP.add T S) = domain T ⊓ domain S := by
    funext M x
    apply propext
    constructor
    · rintro ⟨z, y, h, h'⟩
      exact ⟨⟨y, h⟩, z - y, h'⟩
    · rintro ⟨⟨y, h⟩, z, h'⟩
      exact ⟨z + y, y, h, by simpa using h'⟩
  obtain ⟨hd, hv, _⟩ := split_domain ρ ht.pp
  obtain ⟨hd', hv', _⟩ := split_domain ρ hs.pp
  refine ⟨ht.pp.add_graph hs.pp, ?_, ?_⟩
  · rw [he, length_inf_full ρ hd hd' hs.dom, ht.dom]
  change length ρ (sum (vertical T) (vertical S)) = 0
  obtain ⟨hp, h⟩ := length_sum_inf ρ hv hv'
  rw [ht.vert, hs.vert] at h
  linarith [(length_bounds ρ hp).1, (length_bounds ρ (hv.inf hv')).1]

theorem Admissible.inverse (ht : Admissible ρ T)
    (hh : Fintype.card κ = Fintype.card μ)
    (h : length ρ (image T) = Fintype.card μ) : Admissible ρ (inverse T) := by
  have he := (split_image ρ ht.pp).2.2
  rw [ht.length_graph, hh, h] at he
  refine ⟨(reindex ρ (Equiv.sumComm μ κ) ht.pp).1, h, ?_⟩
  change length ρ (kernel T) = 0
  linarith

theorem Admissible.image_comp_le (hu : Admissible ρ U) (ht : Admissible ρ T) :
    length ρ (image (PP.comp U T)) ≤ length ρ (image U) ∧
    length ρ (image (PP.comp U T)) ≤ length ρ (image T) := by
  refine ⟨length_mono ρ (split_image ρ (hu.comp ht).pp).1 (split_image ρ hu.pp).1 ?_, ?_⟩
  · exact fun _ _ ⟨_, y, _, h⟩ => ⟨y, h⟩
  have h : image (PP.comp U T) = image (restrict U (image T)) := by
    funext M z
    exact propext ⟨fun ⟨x, y, a, b⟩ => ⟨y, b, x, a⟩, fun ⟨y, b, x, a⟩ => ⟨x, y, a, b⟩⟩
  rw [h]
  exact hu.image_restrict_le (split_image ρ ht.pp).1

end B0194.PP
