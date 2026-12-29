module

public import B0183.ProP.MatrixRepresentation
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Matrix Module IsLocalRing

universe u v w

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {ι : Type v} {κ : Type w} [Fintype κ] (s : R)

def congruenceKernel (A : Matrix ι κ R) (h : ℕ) :
    Submodule (ResidueField R) (κ → ResidueField R) where
  carrier := {z | ∃ x : κ → R, residue R ∘ x = z ∧ ∃ y, A *ᵥ x = s ^ h • y}
  zero_mem' := ⟨0, by ext; simp, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl, y, hy⟩ ⟨w, rfl, z, hz⟩
    exact ⟨x + w, by ext; simp, y + z, by rw [mulVec_add, hy, hz, smul_add]⟩
  smul_mem' := by
    rintro a _ ⟨x, rfl, y, hy⟩
    obtain ⟨b, rfl⟩ := residue_surjective a
    exact ⟨b • x, by ext; simp, b • y, by rw [mulVec_smul, hy, smul_comm]⟩

def congruenceRank (A : Matrix ι κ R) (h : ℕ) : ℕ :=
  Fintype.card κ - finrank (ResidueField R) (congruenceKernel s A h)

theorem congruenceRank_mono (A : Matrix ι κ R) : Monotone (congruenceRank s A) := by
  intro i j hij
  apply Nat.sub_le_sub_left
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl, y, hy⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact ⟨x, rfl, s ^ d • y, by rw [hy, pow_add, mul_smul]⟩

theorem congruenceRank_zero (A : Matrix ι κ R) : congruenceRank s A 0 = 0 := by
  have he : congruenceKernel s A 0 = ⊤ := by
    refine top_unique fun z _ => ?_
    choose x hx using fun i => residue_surjective (z i)
    exact ⟨x, funext hx, A *ᵥ x, by simp⟩
  rw [congruenceRank, he, finrank_top, Module.finrank_pi, Nat.sub_self]

theorem residue_mulVec (A : Matrix ι κ R) (x : κ → R) :
    A.map (residue R) *ᵥ (residue R ∘ x) = residue R ∘ (A *ᵥ x) := by
  ext i
  simp [mulVec, dotProduct, map_sum]

variable (hs : ∀ a ∈ maximalIdeal R, s ∣ a) (hm : s ∈ maximalIdeal R)

include hs hm in
theorem congruenceRank_one [Fintype ι] (A : Matrix ι κ R) :
    congruenceRank s A 1 = (A.map (residue R)).rank := by
  let L := (A.map (residue R)).mulVecLin
  have he : congruenceKernel s A 1 = LinearMap.ker L := by
    ext z
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨x, rfl, y, hy⟩
      change A.map (residue R) *ᵥ _ = _
      rw [residue_mulVec, hy, pow_one]
      ext
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul,
        (residue_eq_zero_iff s).mpr hm, zero_mul, Pi.zero_apply]
    · intro hz
      choose x hx using fun i => residue_surjective (z i)
      have h : residue R ∘ x = z := funext hx
      change A.map (residue R) *ᵥ z = 0 at hz
      rw [← h, residue_mulVec] at hz
      choose y hy using fun i => hs _ ((residue_eq_zero_iff _).mp (congrFun hz i))
      exact ⟨x, h, y, by rw [pow_one]; exact funext hy⟩
  unfold congruenceRank
  rw [he]
  have h := L.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  change _ = finrank (ResidueField R) (LinearMap.range L)
  omega

theorem congruenceRank_submatrix {α : Type v} {β : Type w} [Fintype β]
    (A : Matrix ι κ R) (e : α ≃ ι) (f : β ≃ κ) (h : ℕ) :
    congruenceRank s (A.submatrix e f) h = congruenceRank s A h := by
  have aux {ι α : Type v} {κ β : Type w} [Fintype κ] [Fintype β]
      (M : Matrix ι κ R) (i : α ≃ ι) (j : β ≃ κ) :
      finrank (ResidueField R) (congruenceKernel s M h) ≤
        finrank (ResidueField R) (congruenceKernel s (M.submatrix i j) h) := by
    let T : (κ → ResidueField R) →ₗ[ResidueField R] (β → ResidueField R) :=
      LinearMap.pi fun b => LinearMap.proj (j b)
    have hi : Function.Injective T := fun _ _ he => funext fun a => by
      obtain ⟨b, rfl⟩ := j.surjective a
      exact congrFun he b
    have hm : Submodule.map T (congruenceKernel s M h) ≤
        congruenceKernel s (M.submatrix i j) h := by
      rintro _ ⟨_, ⟨x, rfl, y, hy⟩, rfl⟩
      refine ⟨x ∘ j, rfl, y ∘ i, funext fun a => ?_⟩
      change (∑ b, M (i a) (j b) * x (j b)) = _
      rw [Equiv.sum_comp j (fun b => M (i a) b * x b)]
      exact congrFun hy (i a)
    exact (Submodule.equivMapOfInjective T hi _).finrank_eq.le.trans (Submodule.finrank_mono hm)
  have hi := aux (A.submatrix e f) e.symm f.symm
  have he : (A.submatrix e f).submatrix e.symm f.symm = A := by
    ext i j
    simp
  rw [he] at hi
  unfold congruenceRank
  rw [Fintype.card_congr f, le_antisymm hi (aux A e f)]

end B0188
