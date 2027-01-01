module

public import B0199.Cohomology.Maps

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {L : Type} [Field L]
  [Algebra F L] {n : ℕ}

def IsEquivariantP {G : Type} [Group G] (ρ : Representation ℚ_[p] G (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (f : Module.End ℚ_[p] (SpaceP p n)) : Prop :=
  (∀ g x, f (ρ g x) = ρ g (f x)) ∧ ∀ x, f (Z x) = Z (f x)

variable {p}

section Equivariant

variable {G : Type} [Group G] {ρ : Representation ℚ_[p] G (SpaceP p n)}
  {Z : Module.End ℚ_[p] (SpaceP p n)}

theorem IsEquivariantP.add {f g : Module.End ℚ_[p] (SpaceP p n)} (hf : IsEquivariantP p ρ Z f)
    (hg : IsEquivariantP p ρ Z g) : IsEquivariantP p ρ Z (f + g) :=
  ⟨fun h x => by simp [hf.1, hg.1], fun x => by simp [hf.2, hg.2]⟩

theorem IsEquivariantP.smul (c : ℚ_[p]) {f : Module.End ℚ_[p] (SpaceP p n)}
    (hf : IsEquivariantP p ρ Z f) : IsEquivariantP p ρ Z (c • f) :=
  ⟨fun h x => by simp [hf.1], fun x => by simp [hf.2]⟩

theorem IsEquivariantP.mul {f g : Module.End ℚ_[p] (SpaceP p n)} (hf : IsEquivariantP p ρ Z f)
    (hg : IsEquivariantP p ρ Z g) : IsEquivariantP p ρ Z (f * g) :=
  ⟨fun h x => by simp [mul_apply_eq_comp, hf.1, hg.1],
    fun x => by simp [mul_apply_eq_comp, hf.2, hg.2]⟩

theorem isEquivariantP_zero : IsEquivariantP p ρ Z 0 :=
  ⟨fun h x => by simp, fun x => by simp⟩

theorem isEquivariantP_one : IsEquivariantP p ρ Z 1 :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem isEquivariantP_self (hZ : ∀ g, Z * ρ g = ρ g * Z) : IsEquivariantP p ρ Z Z :=
  ⟨fun g x => by rw [← mul_apply_eq_comp, hZ, mul_apply_eq_comp], fun x => rfl⟩

end Equivariant

variable {ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n)} {Z : Module.End ℚ_[p] (SpaceP p n)}
  {C : LocalConditionsP p L ρ Z}

theorem localTwistP_intertwine {f : Module.End ℚ_[p] (SpaceP p n)} (hf : IsEquivariantP p ρ Z f)
    (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p)) (d : decomposition L v)
    (x : SpaceP p n) : f (localTwistP p L ρ Z v ψ d x) = localTwistP p L ρ Z v ψ d (f x) :=
  twistP_intertwine p (ρ := fun d : decomposition L v => ρ d)
    (σ := fun d : decomposition L v => ρ d) (fun g x => hf.1 g x) hf.2 ψ d x

theorem localMapP_add {f g : Module.End ℚ_[p] (SpaceP p n)} (hf : IsEquivariantP p ρ Z f)
    (hg : IsEquivariantP p ρ Z g) (hfC : LocalMapP p ρ Z ρ Z f C C)
    (hgC : LocalMapP p ρ Z ρ Z g C C) : LocalMapP p ρ Z ρ Z (f + g) C C := by
  intro v ψ z w hw hz
  have h1 := hfC v ψ z (cocycleMapP p _ _ f (localTwistP_intertwine hf v ψ) z) (fun _ => rfl) hz
  have h2 := hgC v ψ z (cocycleMapP p _ _ g (localTwistP_intertwine hg v ψ) z) (fun _ => rfl) hz
  have he : (Submodule.Quotient.mk w : H1P p (localTwistP p L ρ Z v ψ)) =
      Submodule.Quotient.mk (cocycleMapP p _ _ f (localTwistP_intertwine hf v ψ) z) +
        Submodule.Quotient.mk (cocycleMapP p _ _ g (localTwistP_intertwine hg v ψ) z) := by
    rw [← Submodule.Quotient.mk_add]
    congr 1
    exact Subtype.ext (funext fun d => by rw [hw]; rfl)
  rw [he]
  exact add_mem h1 h2

theorem localMapP_smul (c : ℚ_[p]) {f : Module.End ℚ_[p] (SpaceP p n)}
    (hf : IsEquivariantP p ρ Z f) (hfC : LocalMapP p ρ Z ρ Z f C C) :
    LocalMapP p ρ Z ρ Z (c • f) C C := by
  intro v ψ z w hw hz
  have h1 := hfC v ψ z (cocycleMapP p _ _ f (localTwistP_intertwine hf v ψ) z) (fun _ => rfl) hz
  have he : (Submodule.Quotient.mk w : H1P p (localTwistP p L ρ Z v ψ)) =
      c • Submodule.Quotient.mk (cocycleMapP p _ _ f (localTwistP_intertwine hf v ψ) z) := by
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (funext fun d => by rw [hw]; rfl)
  rw [he]
  exact Submodule.smul_mem _ c h1

theorem localMapP_zero : LocalMapP p ρ Z ρ Z 0 C C := by
  intro v ψ z w hw _
  have : w = 0 := Subtype.ext (funext fun d => by rw [hw]; rfl)
  rw [this, Submodule.Quotient.mk_zero]
  exact zero_mem _

theorem localMapP_one : LocalMapP p ρ Z ρ Z 1 C C := by
  intro v ψ z w hw hz
  have : w = z := Subtype.ext (funext fun d => by rw [hw]; rfl)
  rwa [this]

theorem localMapP_mul {f g : Module.End ℚ_[p] (SpaceP p n)} (hg : IsEquivariantP p ρ Z g)
    (hfC : LocalMapP p ρ Z ρ Z f C C) (hgC : LocalMapP p ρ Z ρ Z g C C) :
    LocalMapP p ρ Z ρ Z (f * g) C C := by
  intro v ψ z w hw hz
  have h1 := hgC v ψ z (cocycleMapP p _ _ g (localTwistP_intertwine hg v ψ) z) (fun _ => rfl) hz
  exact hfC v ψ _ w (fun d => by rw [hw]; rfl) h1

theorem localMapP_pow {f : Module.End ℚ_[p] (SpaceP p n)} (hf : IsEquivariantP p ρ Z f)
    (hfC : LocalMapP p ρ Z ρ Z f C C) (k : ℕ) : LocalMapP p ρ Z ρ Z (f ^ k) C C := by
  induction k with
  | zero => exact localMapP_one
  | succ k ih => rw [pow_succ]; exact localMapP_mul hf ih hfC

omit [NumberField F] in
theorem isEquivariantP_pow {f : Module.End ℚ_[p] (SpaceP p n)} (hf : IsEquivariantP p ρ Z f)
    (k : ℕ) : IsEquivariantP p ρ Z (f ^ k) := by
  induction k with
  | zero => exact isEquivariantP_one
  | succ k ih => rw [pow_succ]; exact ih.mul hf

theorem localMapP_sum {ι : Type} (s : Finset ι) (f : ι → Module.End ℚ_[p] (SpaceP p n))
    (hf : ∀ i ∈ s, IsEquivariantP p ρ Z (f i)) (hfC : ∀ i ∈ s, LocalMapP p ρ Z ρ Z (f i) C C) :
    IsEquivariantP p ρ Z (∑ i ∈ s, f i) ∧ LocalMapP p ρ Z ρ Z (∑ i ∈ s, f i) C C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨isEquivariantP_zero, localMapP_zero⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfC i (Finset.mem_insert_of_mem hi))
    have ha' := hf a (Finset.mem_insert_self a s)
    exact ⟨ha'.add ih'.1, localMapP_add ha' ih'.1 (hfC a (Finset.mem_insert_self a s)) ih'.2⟩

theorem localMapP_of_mem_span (S : Set (Module.End ℚ_[p] (SpaceP p n)))
    (hS : ∀ f ∈ S, IsEquivariantP p ρ Z f ∧ LocalMapP p ρ Z ρ Z f C C)
    {f : Module.End ℚ_[p] (SpaceP p n)} (hf : f ∈ Submodule.span ℚ_[p] S) :
    IsEquivariantP p ρ Z f ∧ LocalMapP p ρ Z ρ Z f C C := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact ⟨isEquivariantP_zero, localMapP_zero⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, localMapP_add hx.1 hy.1 hx.2 hy.2⟩
  | smul c x _ hx => exact ⟨hx.1.smul c, localMapP_smul c hx.1 hx.2⟩

end B0199.Cyclic
