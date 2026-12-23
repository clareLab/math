module

public import B0062.Sofic.Hamming
public import B0062.Tiling.Basic

@[expose] public section

namespace B0062

noncomputable section

section

variable {G : Type*} [Group G] [DecidableEq G]

def shiftEquiv (Ω : Finset G) (g : G) :
    {x : Ω // g * (x : G) ∈ Ω} ≃ {y : Ω // g⁻¹ * (y : G) ∈ Ω} where
  toFun x := ⟨⟨g * x.1, x.2⟩, by simp⟩
  invFun y := ⟨⟨g⁻¹ * y.1, y.2⟩, by simp⟩
  left_inv x := by
    ext
    simp
  right_inv y := by
    ext
    simp

def translationPerm (Ω : Finset G) (g : G) : Equiv.Perm Ω :=
  if g = 1 then 1 else (shiftEquiv Ω g).extendSubtype

theorem translationPerm_apply (Ω : Finset G) (g : G) (x : Ω) (hx : g * (x : G) ∈ Ω) :
    ((translationPerm Ω g x : Ω) : G) = g * x := by
  unfold translationPerm
  split_ifs with hg
  · subst hg
    simp
  · rw [Equiv.extendSubtype_apply_of_mem (shiftEquiv Ω g) x hx]
    rfl

theorem translationPerm_one (Ω : Finset G) : translationPerm Ω 1 = 1 := by
  rw [translationPerm, ite_eq_left rfl]

theorem hammingDist_translationPerm_mul_le (Ω : Finset G) (g h : G) :
    hammingDist (translationPerm Ω (g * h)) (translationPerm Ω g * translationPerm Ω h) ≤
      (bdry {h, g * h} Ω).card := by
  unfold hammingDist
  refine Finset.card_le_card_of_injOn (fun x => (x : G)) ?_
    (fun x _ y _ hxy => Subtype.ext hxy)
  intro x hx
  rw [Finset.mem_coe, Finset.mem_filter] at hx
  replace hx := hx.2
  rw [Finset.mem_coe, mem_bdry]
  refine ⟨x.2, ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : h * (x : G) ∈ Ω := hcon h (by simp)
  have h2 : g * h * (x : G) ∈ Ω := hcon (g * h) (by simp)
  have h3 : ((translationPerm Ω h x : Ω) : G) = h * x := translationPerm_apply _ _ _ h1
  have h4 : g * ((translationPerm Ω h x : Ω) : G) ∈ Ω := by
    rw [h3, ← mul_assoc]
    exact h2
  apply hx
  apply Subtype.ext
  rw [Equiv.Perm.mul_apply, translationPerm_apply _ _ _ h2, translationPerm_apply _ _ _ h4, h3,
    mul_assoc]

theorem fixCount_translationPerm_le (Ω : Finset G) {g : G} (hg : g ≠ 1) :
    fixCount (translationPerm Ω g) ≤ (bdry {g} Ω).card := by
  unfold fixCount
  refine Finset.card_le_card_of_injOn (fun x => (x : G)) ?_
    (fun x _ y _ hxy => Subtype.ext hxy)
  intro x hx
  rw [Finset.mem_coe, Finset.mem_filter] at hx
  replace hx := hx.2
  rw [Finset.mem_coe, mem_bdry]
  refine ⟨x.2, g, Finset.mem_singleton_self g, fun hgx => hg ?_⟩
  have h1 := translationPerm_apply Ω g x hgx
  rw [hx] at h1
  exact mul_eq_right.mp h1.symm

end

end

end B0062
