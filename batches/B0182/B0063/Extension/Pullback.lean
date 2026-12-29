module

public import B0063.Extension.Basic
public import B0058.Homogeneity.Main

@[expose] public section

namespace B0063

open Finset Function B0058 B0058.Nilspace Nilspace

variable {W W' X A : Type*} [AddCommGroup A] [AddAction A X]

def Pullback (b : W → W') (π : X → W') : Type _ :=
  {q : W × X // b q.1 = π q.2}

variable {NW : Nilspace W} {NW' : Nilspace W'} {NX : Nilspace X} {π : X → W'} {t : ℕ}

@[instance_reducible]
def pullbackAction (b : W → W') (hπ : IsExtension A NW' NX.toCubeStructure π t) :
    AddAction A (Pullback b π) where
  vadd a q := ⟨(q.1.1, a +ᵥ q.1.2), by rw [hπ.map_vadd]; exact q.2⟩
  zero_vadd q := Subtype.ext (Prod.ext rfl (zero_vadd A _))
  add_vadd a a' q := Subtype.ext (Prod.ext rfl (add_vadd a a' _))

def pullbackCubes (NW : Nilspace W) (NX : Nilspace X) (b : W → W') :
    CubeStructure (Pullback b π) where
  cube n := {c | (fun v => (c v).1.1) ∈ NW.cube n ∧ (fun v => (c v).1.2) ∈ NX.cube n}

theorem isExtension_pullback (b : W → W')
    (hb : NW.toCubeStructure.IsMorphism NW'.toCubeStructure b)
    (hπ : IsExtension A NW' NX.toCubeStructure π t) :
    @IsExtension W (Pullback b π) A _ (pullbackAction b hπ) NW (pullbackCubes NW NX b)
      (fun q => q.1.1) t := by
  let _ := pullbackAction b hπ
  refine ⟨fun a q => rfl, fun q q' hqq => ?_, fun a a' q h => ?_, fun n c d hc hd => ?_,
    fun n c c' d hc hc' hd => ?_, fun n c hc => ?_, fun n c hc => hc.1⟩
  · have hqq' : q.1.1 = q'.1.1 := hqq
    obtain ⟨a, ha⟩ := hπ.exists_vadd q.1.2 q'.1.2 (by rw [← q.2, ← q'.2, hqq'])
    exact ⟨a, Subtype.ext (Prod.ext hqq' ha)⟩
  · exact hπ.eq_of_vadd_eq a a' q.1.2 (congrArg (fun r : Pullback b π => r.1.2) h)
  · exact ⟨hc.1, hπ.vadd_mem n _ d hc.2 hd⟩
  · exact hπ.isDegreeLT_of_vadd n _ _ d hc.2 hc'.2
      (fun v => congrArg (fun r : Pullback b π => r.1.2) (hd v))
  · obtain ⟨c₂, hc₂, hc₂b⟩ := hπ.exists_lift n _ (hb n c hc)
    exact ⟨fun v => ⟨(c v, c₂ v), (hc₂b v).symm⟩, ⟨hc, hc₂⟩, fun v => rfl⟩

def pullbackNilspace (b : W → W') (hb : NW.toCubeStructure.IsMorphism NW'.toCubeStructure b)
    (hπ : IsExtension A NW' NX.toCubeStructure π t) (ht : 1 ≤ t) : Nilspace (Pullback b π) :=
  let _ := pullbackAction b hπ
  Nilspace.ofExtension (isExtension_pullback b hb hπ) ht
    (fun φ hφ _ hc => ⟨NW.comp_mem φ hφ _ hc.1, NX.comp_mem φ hφ _ hc.2⟩)
    (fun _ => ⟨NW.ergodic _, NX.ergodic _⟩)

theorem isPolynomialMap_pullbackNilspace_iff {b : W → W'}
    {hb : NW.toCubeStructure.IsMorphism NW'.toCubeStructure b}
    {hπ : IsExtension A NW' NX.toCubeStructure π t} {ht : 1 ≤ t} {G : Type*} [AddCommGroup G]
    {f : G → Pullback b π} :
    (pullbackNilspace b hb hπ ht).IsPolynomialMap f ↔
      NW.IsPolynomialMap (fun x => (f x).1.1) ∧ NX.IsPolynomialMap (fun x => (f x).1.2) :=
  ⟨fun hf => ⟨fun m x h => (hf m x h).1, fun m x h => (hf m x h).2⟩,
    fun hf m x h => ⟨hf.1 m x h, hf.2 m x h⟩⟩

theorem isHomogeneous_pullbackNilspace {b : W → W'}
    {hb : NW.toCubeStructure.IsMorphism NW'.toCubeStructure b}
    {hπ : IsExtension A NW' NX.toCubeStructure π t} {ht : 1 ≤ t} {p : ℕ} [NeZero p]
    (hW : NW.IsHomogeneous p) (hX : NX.IsHomogeneous p) :
    (pullbackNilspace b hb hπ ht).IsHomogeneous p := by
  rw [isHomogeneous_iff] at hW hX ⊢
  intro n f hf
  rw [isPolynomialMap_pullbackNilspace_iff] at hf ⊢
  exact ⟨hW n _ hf.1, hX n _ hf.2⟩

end B0063
