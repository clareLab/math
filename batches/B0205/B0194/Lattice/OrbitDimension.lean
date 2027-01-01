module

public import B0194.Lattice.FibreDimension

@[expose] public noncomputable section

namespace B0194

variable {G V ι A : Type*} [Group G] [MulAction G V] {J : A → Type*}
  (r : A → V) (e : (Σ a, J a) ≃ ι) (t : ∀ a, J a → G)

def orbitEmbedding (a : A) (p : J a × MulAction.stabilizer G (r a)) : ι × G :=
  (e ⟨a, p.1⟩, t a p.1 * (p.2 : G))

theorem orbitEmbedding_injective (a : A) : Function.Injective (orbitEmbedding r e t a) := by
  rintro ⟨i, g⟩ ⟨j, h⟩ he
  have h1 : (⟨a, i⟩ : Σ a, J a) = ⟨a, j⟩ := e.injective (congrArg Prod.fst he)
  have hij := sigma_mk_injective h1
  subst j
  have h2 : t a i * (g : G) = t a i * (h : G) := congrArg Prod.snd he
  rw [show g = h from Subtype.ext (mul_left_cancel h2)]

variable (label : ι → V) (hr : ∀ a b (g : G), g • r a = r b → a = b)
  (ht : ∀ a i, t a i • r a = label (e ⟨a, i⟩))

include hr ht in
theorem range_orbitEmbedding (a : A) :
    Set.range (orbitEmbedding r e t a) = {p : ι × G | p.2⁻¹ • label p.1 = r a} := by
  ext p
  constructor
  · rintro ⟨⟨i, h⟩, rfl⟩
    change (t a i * (h : G))⁻¹ • label (e ⟨a, i⟩) = r a
    rw [← ht, mul_inv_rev, mul_smul, inv_smul_smul]
    exact (h⁻¹).property
  · obtain ⟨i, g⟩ := p
    obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective i
    change g⁻¹ • label (e ⟨b, j⟩) = r a → _
    intro hg
    rw [← ht, ← mul_smul] at hg
    have hba := hr b a _ hg
    subst b
    have h : (t a j)⁻¹ * g ∈ MulAction.stabilizer G (r a) := by
      change ((t a j)⁻¹ * g) • r a = r a
      rw [show (t a j)⁻¹ * g = (g⁻¹ * t a j)⁻¹ by rw [mul_inv_rev, inv_inv]]
      exact (congrArg ((g⁻¹ * t a j)⁻¹ • ·) hg.symm).trans (inv_smul_smul _ _)
    exact ⟨(j, ⟨_, h⟩), Prod.ext rfl (mul_inv_cancel_left _ _)⟩

variable (X : Submodule ℂ (L2 (ι × G))) (hi : IsRightInvariant X)
  (hs : ∀ v, ∀ x ∈ X, l2Select {p : ι × G | p.2⁻¹ • label p.1 = v} x ∈ X)

include hr ht hi hs

theorem isRightInvariant_orbit_fibre (a : A) :
    IsRightInvariant (fibreSpace _ (orbitEmbedding_injective r e t a) X) := by
  refine isRightInvariant_fibreSpace _ _ X hi ?_ (MulAction.stabilizer G (r a)).subtype ?_
  · rw [range_orbitEmbedding r e t label hr ht]
    exact hs _
  · rintro ⟨i, g⟩ h
    exact Prod.ext rfl (mul_assoc (t a i) (g : G) (h : G)).symm

theorem vnDim_eq_sum_stabilizer [Fintype A] [∀ a, Fintype (J a)] [Fintype ι]
    (hc : IsClosed (X : Set (L2 (ι × G)))) :
    vnDim X = ∑ a, vnDim (fibreSpace _ (orbitEmbedding_injective r e t a) X) := by
  refine vnDim_eq_sum_fibreSpace X hi hc _ (orbitEmbedding_injective r e t) ?_ e
    (fun _ _ => rfl)
  intro a
  rw [range_orbitEmbedding r e t label hr ht]
  exact hs _

end B0194
