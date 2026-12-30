module

public import B0192.Descent.Span
public import B0192.Descent.Restriction

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)
  {L M N : Subgroup G} {i : DivRep (X.sub L)}

def IndependentCosets (i : DivRep (X.sub L)) (M : Subgroup G) : Prop :=
  ∀ (n : ℕ) (g : Fin n → L), (∀ a b, (g a : G) * (g b : G)⁻¹ ∈ M → a = b) →
    LinearIndependent (X.coefficientField i M) fun a => i.map (X.subUnit L (g a))

theorem sum_eq_zero_of_independentCosets {ι : Type*} (hi : X.IndependentCosets i M)
    (s : Finset ι) (g : ι → L) (hg : ∀ a ∈ s, ∀ b ∈ s, (g a : G) * (g b : G)⁻¹ ∈ M → a = b)
    (c : ι → i.D) (hc : ∀ a ∈ s, c a ∈ X.coefficientField i M)
    (hz : ∑ a ∈ s, c a * i.map (X.subUnit L (g a)) = 0) : ∀ a ∈ s, c a = 0 := by
  classical
  let e := s.equivFin.symm
  have he := hi _ (fun k => g (e k)) (fun k l h =>
    e.injective (Subtype.ext (hg _ (e k).2 _ (e l).2 h)))
  rw [Fintype.linearIndependent_iff] at he
  have hh := he (fun k => ⟨c (e k), hc _ (e k).2⟩) (by
    let f := fun a => c a * i.map (X.subUnit L (g a))
    change ∑ k, f (e k) = 0
    rw [Equiv.sum_comp e (fun k : s => f k)]
    exact (Finset.sum_attach s f).trans hz)
  intro a ha
  obtain ⟨k, hk⟩ := e.surjective ⟨a, ha⟩
  have h0 : c (e k) = 0 := congrArg Subtype.val (hh k)
  rwa [hk] at h0

theorem coefficientField_le_map {j : DivRep (X.sub N)} (h : M ≤ N)
    (e : j.D →+* i.D)
    (he : ∀ s : X.sub N, ∀ t : X.sub L, (s : X.R) = t → e (j.map s) = i.map t) :
    X.coefficientField i M ≤ (X.coefficientField j M).map e := by
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨t, ht, rfl⟩
  let s : X.sub N := ⟨t, X.sub_mono h ht⟩
  exact Subfield.mem_map.2 ⟨j.map s, Subfield.subset_closure ⟨s, ht, rfl⟩, he s t rfl⟩

theorem sum_eq_zero_of_isLinnell {j : DivRep (X.sub N)} (h : M ≤ N) (hn : N ≤ L)
    (hj : X.IsLinnell N j) (e : j.D →+* i.D)
    (he : ∀ s : X.sub N, ∀ t : X.sub L, (s : X.R) = t → e (j.map s) = i.map t)
    {ι : Type*} (s : Finset ι) (g : ι → N)
    (hg : ∀ a ∈ s, ∀ b ∈ s, (g a : G) * (g b : G)⁻¹ ∈ M → a = b)
    (c : ι → i.D) (hc : ∀ a, c a ∈ X.coefficientField i M)
    (hz : ∑ a ∈ s, c a * i.map (X.subUnit L (Subgroup.inclusion hn (g a))) = 0) :
    ∀ a ∈ s, c a = 0 := by
  choose d hd hed using fun a => Subfield.mem_map.1
    (X.coefficientField_le_map h e he (hc a))
  have hz' : ∑ a ∈ s, d a * j.map (X.subUnit N (g a)) = 0 := by
    apply e.injective
    rw [map_sum, map_zero, ← hz]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, hed, he _ (X.subUnit L (Subgroup.inclusion hn (g a))) rfl]
  have h0 := X.sum_eq_zero_of_independentCosets (i := j) (M := M) (hj.2.2 _ h)
    s g hg d (fun a _ => hd a) hz'
  intro a ha
  rw [← hed, h0 a ha, map_zero]

theorem coefficientField_mono (i : DivRep (X.sub L)) (h : M ≤ N) :
    X.coefficientField i M ≤ X.coefficientField i N :=
  Subfield.closure_mono (Set.image_mono fun _ hx => X.sub_mono h hx)

theorem sum_eq_zero_of_cosets {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hi : X.IndependentCosets i N) (r : κ → L)
    (hr : ∀ a b, (r a : G) * (r b : G)⁻¹ ∈ N → a = b)
    (p : ι → κ) (c : ι → i.D) (hc : ∀ a, c a ∈ X.coefficientField i N)
    (hz : ∑ a, c a * i.map (X.subUnit L (r (p a))) = 0) :
    ∀ b, ∑ a ∈ Finset.univ.filter (fun a => p a = b), c a = 0 := by
  let d := fun b => ∑ a ∈ Finset.univ.filter (fun a => p a = b), c a
  refine fun b => X.sum_eq_zero_of_independentCosets hi Finset.univ r
    (fun a _ b _ => hr a b) d (fun _ _ => Subfield.sum_mem _ (fun a _ => hc a)) ?_
    b (Finset.mem_univ _)
  simp only [d, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ hz
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

end B0192.CrossedProduct
