module

public import B0038.Linear.Rank

@[expose] public section

namespace B0038

open Module

universe u

noncomputable section

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

def defect (F : Module.End k V) (Z : Submodule k V) : ℕ :=
  rk (Z.mkQ ∘ₗ F ∘ₗ Z.subtype)

def compress {Z C : Submodule k V} (h : IsCompl Z C) (F : Module.End k V) : Module.End k Z :=
  Submodule.projectionOnto Z C h ∘ₗ F ∘ₗ Z.subtype

section Basic

variable {U W Y : Type*} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
  [AddCommGroup Y] [Module k Y]

theorem rk_eq_of_ker_eq [FiniteDimensional k U] [FiniteDimensional k W] [FiniteDimensional k Y]
    (f : U →ₗ[k] W) (g : U →ₗ[k] Y) (h : LinearMap.ker f = LinearMap.ker g) :
    rk f = rk g :=
  le_antisymm (rk_le_of_ker_le f g h.ge) (rk_le_of_ker_le g f h.le)

theorem finrank_inf_eq_comap [FiniteDimensional k U] (Z X : Submodule k U) :
    finrank k ↥(X ⊓ Z) = finrank k ↥(X.comap Z.subtype) := by
  rw [← Submodule.finrank_map_subtype_eq Z (X.comap Z.subtype), Submodule.map_comap_subtype,
    inf_comm]

theorem finrank_map_add_finrank_inf_ker [FiniteDimensional k U] [FiniteDimensional k W]
    (f : U →ₗ[k] W) (S : Submodule k U) :
    finrank k ↥(S.map f) + finrank k ↥(LinearMap.ker f ⊓ S) = finrank k S := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker (f ∘ₗ S.subtype)
  have h₂ : LinearMap.range (f ∘ₗ S.subtype) = S.map f := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have h₃ : LinearMap.ker (f ∘ₗ S.subtype) = (LinearMap.ker f).comap S.subtype :=
    LinearMap.ker_comp _ _
  rw [h₂, h₃, ← finrank_inf_eq_comap] at h₁
  exact h₁

end Basic

theorem mem_ker_defect [FiniteDimensional k V] {F : Module.End k V} {Z : Submodule k V} (z : Z) :
    z ∈ LinearMap.ker (Z.mkQ ∘ₗ F ∘ₗ Z.subtype) ↔ F z ∈ Z := by
  simp [Submodule.Quotient.mk_eq_zero]

theorem rk_sub_compress [FiniteDimensional k V] {Z C : Submodule k V} (h : IsCompl Z C)
    (F : Module.End k V) :
    rk (F ∘ₗ Z.subtype - Z.subtype ∘ₗ compress h F) = defect F Z := by
  unfold defect
  apply rk_eq_of_ker_eq
  ext z
  rw [mem_ker_defect, LinearMap.mem_ker]
  change F z - ((Submodule.projectionOnto Z C h (F z) : Z) : V) = 0 ↔ F z ∈ Z
  rw [sub_eq_zero]
  constructor
  · intro hz
    rw [hz]
    exact Submodule.coe_mem _
  · intro hz
    rw [Submodule.projectionOnto_apply_of_mem_left h hz]

theorem defect_le_finrank [FiniteDimensional k V] (F : Module.End k V)
    (Z : Submodule k V) : defect F Z ≤ finrank k Z :=
  rk_le_finrank_dom _

theorem defect_add_le [FiniteDimensional k V] (F G : Module.End k V) (Z : Submodule k V) :
    defect (F + G) Z ≤ defect F Z + defect G Z := by
  unfold defect
  rw [LinearMap.add_comp, LinearMap.comp_add]
  exact rk_add_le _ _

theorem defect_sub_le [FiniteDimensional k V] (F G : Module.End k V) (Z : Submodule k V) :
    defect (F - G) Z ≤ defect F Z + defect G Z := by
  unfold defect
  rw [LinearMap.sub_comp, LinearMap.comp_sub]
  exact rk_sub_le _ _

theorem defect_smul_le [FiniteDimensional k V] (c : k) (F : Module.End k V) (Z : Submodule k V) :
    defect (c • F) Z ≤ defect F Z := by
  unfold defect
  rw [LinearMap.smul_comp, LinearMap.comp_smul]
  exact rk_smul_le _ _

@[simp] theorem defect_zero [FiniteDimensional k V] (Z : Submodule k V) : defect
    (0 : Module.End k V) Z = 0 := by
  unfold defect
  rw [LinearMap.zero_comp, LinearMap.comp_zero, rk_zero]

@[simp] theorem defect_one [FiniteDimensional k V] (Z : Submodule k V) : defect
    (1 : Module.End k V) Z = 0 := by
  unfold defect
  have e : Z.mkQ ∘ₗ (1 : Module.End k V) ∘ₗ Z.subtype = 0 := by
    refine LinearMap.ext fun z => ?_
    simp [Submodule.Quotient.mk_eq_zero]
  rw [e, rk_zero]

theorem defect_mul_le [FiniteDimensional k V] (F G : Module.End k V) (Z : Submodule k V) :
    defect (F * G) Z ≤ defect F Z + defect G Z := by
  obtain ⟨C, h⟩ := Submodule.exists_isCompl Z
  have e : Z.mkQ ∘ₗ (F * G) ∘ₗ Z.subtype =
      (Z.mkQ ∘ₗ F ∘ₗ Z.subtype) ∘ₗ compress h G +
        (Z.mkQ ∘ₗ F) ∘ₗ (G ∘ₗ Z.subtype - Z.subtype ∘ₗ compress h G) := by
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      mul_apply_eq_comp, map_sub, Submodule.subtype_apply]
    abel
  have e2 := rk_sub_compress h G
  unfold defect at e2 ⊢
  rw [e]
  calc _ ≤ rk ((Z.mkQ ∘ₗ F ∘ₗ Z.subtype) ∘ₗ compress h G) +
        rk ((Z.mkQ ∘ₗ F) ∘ₗ (G ∘ₗ Z.subtype - Z.subtype ∘ₗ compress h G)) := rk_add_le _ _
    _ ≤ rk (Z.mkQ ∘ₗ F ∘ₗ Z.subtype) + rk (G ∘ₗ Z.subtype - Z.subtype ∘ₗ compress h G) :=
        add_le_add (rk_comp_le_left _ _) (rk_comp_le_right _ _)
    _ = _ := by rw [e2]

theorem defect_pow_le [FiniteDimensional k V] (F : Module.End k V) (Z : Submodule k V) (m : ℕ) :
    defect (F ^ m) Z ≤ m * defect F Z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    calc defect (F ^ m * F) Z ≤ defect (F ^ m) Z + defect F Z := defect_mul_le _ _ _
      _ ≤ m * defect F Z + defect F Z := Nat.add_le_add_right ih _
      _ = (m + 1) * defect F Z := by ring

theorem defect_sum_le [FiniteDimensional k V] {ι : Type*} (s : Finset ι) (F : ι → Module.End k V)
    (Z : Submodule k V) :
    defect (∑ i ∈ s, F i) Z ≤ ∑ i ∈ s, defect (F i) Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (defect_add_le _ _ _).trans (Nat.add_le_add_left ih _)

theorem defect_ker_le [FiniteDimensional k V] (F P : Module.End k V) :
    defect F (LinearMap.ker P) ≤ rk (comm P F) := by
  unfold defect
  calc _ ≤ rk (comm P F ∘ₗ (LinearMap.ker P).subtype) := by
        apply rk_le_of_ker_le
        intro z hz
        rw [mem_ker_defect, LinearMap.mem_ker]
        rw [LinearMap.mem_ker] at hz
        have hz' : P (F z) - F (P z) = 0 := hz
        have hPz : P z = 0 := LinearMap.mem_ker.1 z.2
        rw [hPz, map_zero, sub_zero] at hz'
        exact hz'
    _ ≤ rk (comm P F) := rk_comp_le_left _ _

theorem defect_range_le [FiniteDimensional k V] (F P : Module.End k V) :
    defect F (LinearMap.range P) ≤ rk (comm P F) := by
  unfold defect
  have e : (LinearMap.range P).mkQ ∘ₗ F ∘ₗ (LinearMap.range P).subtype ∘ₗ P.rangeRestrict =
      -((LinearMap.range P).mkQ ∘ₗ comm P F) := by
    refine LinearMap.ext fun x => ?_
    change (LinearMap.range P).mkQ (F (P x)) =
      -((LinearMap.range P).mkQ (P (F x) - F (P x)))
    have h1 : (LinearMap.range P).mkQ (P (F x)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self P _)
    rw [map_sub, h1, zero_sub, neg_neg]
  have e2 := rk_comp_of_surjective P.rangeRestrict
    ((LinearMap.range P).mkQ ∘ₗ F ∘ₗ (LinearMap.range P).subtype) P.surjective_rangeRestrict
  rw [← e2, LinearMap.comp_assoc, LinearMap.comp_assoc, e, rk_neg]
  exact rk_comp_le_right _ _

section Compress

variable {Z C : Submodule k V} (h : IsCompl Z C)

theorem compress_apply [FiniteDimensional k V] (F : Module.End k V) (z : Z) :
    compress h F z = Submodule.projectionOnto Z C h (F z) := rfl

theorem compress_add [FiniteDimensional k V] (F G : Module.End k V) :
    compress h (F + G) = compress h F + compress h G := by
  unfold compress
  rw [LinearMap.add_comp, LinearMap.comp_add]

theorem compress_sub [FiniteDimensional k V] (F G : Module.End k V) :
    compress h (F - G) = compress h F - compress h G := by
  unfold compress
  rw [LinearMap.sub_comp, LinearMap.comp_sub]

theorem compress_smul [FiniteDimensional k V] (c : k) (F : Module.End k V) : compress h
    (c • F) = c • compress h F := by
  unfold compress
  rw [LinearMap.smul_comp, LinearMap.comp_smul]

@[simp] theorem compress_zero [FiniteDimensional k V] : compress h (0 : Module.End k V) = 0 := by
  unfold compress
  rw [LinearMap.zero_comp, LinearMap.comp_zero]

@[simp] theorem compress_one [FiniteDimensional k V] : compress h (1 : Module.End k V) = 1 := by
  refine LinearMap.ext fun z => ?_
  rw [compress_apply, one_apply_eq_self, one_apply_eq_self,
    Submodule.projectionOnto_apply_left]

theorem compress_sum [FiniteDimensional k V] {ι : Type*} (s : Finset ι) (F : ι → Module.End k V) :
    compress h (∑ i ∈ s, F i) = ∑ i ∈ s, compress h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, compress_add, ih]

theorem rk_compress_le [FiniteDimensional k V] (F : Module.End k V) : rk (compress h F) ≤ rk F :=
  (rk_comp_le_right _ _).trans (rk_comp_le_left _ _)

theorem rk_compress_mul_sub_le [FiniteDimensional k V] (F G : Module.End k V) :
    rk (compress h (F * G) - compress h F * compress h G) ≤ defect G Z := by
  have e : compress h (F * G) - compress h F * compress h G =
      (Submodule.projectionOnto Z C h ∘ₗ F) ∘ₗ (G ∘ₗ Z.subtype - Z.subtype ∘ₗ compress h G) := by
    refine LinearMap.ext fun z => ?_
    simp only [compress_apply, LinearMap.sub_apply, LinearMap.comp_apply, mul_apply_eq_comp,
      map_sub, Submodule.subtype_apply]
  rw [e, ← rk_sub_compress h G]
  exact rk_comp_le_right _ _

theorem rk_compress_pow_sub_le [FiniteDimensional k V] (P : Module.End k V) (J : ℕ) :
    rk (compress h (P ^ J) - compress h P ^ J) ≤ J * defect P Z := by
  induction J with
  | zero => simp
  | succ J ih =>
    have e : compress h (P ^ (J + 1)) - compress h P ^ (J + 1) =
        (compress h (P ^ J * P) - compress h (P ^ J) * compress h P) +
          (compress h (P ^ J) - compress h P ^ J) * compress h P := by
      rw [pow_succ, pow_succ, sub_mul]
      abel
    rw [e]
    calc _ ≤ rk (compress h (P ^ J * P) - compress h (P ^ J) * compress h P) +
          rk ((compress h (P ^ J) - compress h P ^ J) * compress h P) := rk_add_le _ _
      _ ≤ defect P Z + J * defect P Z :=
          add_le_add (rk_compress_mul_sub_le h _ _) ((rk_mul_le_left _ _).trans ih)
      _ = (J + 1) * defect P Z := by ring

theorem rk_comm_compress_le [FiniteDimensional k V] (F G : Module.End k V) :
    rk (comm (compress h F) (compress h G)) ≤ rk (comm F G) + defect F Z + defect G Z := by
  have e : comm (compress h F) (compress h G) =
      compress h (comm F G) - (compress h (F * G) - compress h F * compress h G) +
        (compress h (G * F) - compress h G * compress h F) := by
    rw [comm, comm, compress_sub]
    abel
  rw [e]
  calc _ ≤ rk (compress h (comm F G) - (compress h (F * G) - compress h F * compress h G)) +
        rk (compress h (G * F) - compress h G * compress h F) := rk_add_le _ _
    _ ≤ rk (compress h (comm F G)) + rk (compress h (F * G) - compress h F * compress h G) +
        rk (compress h (G * F) - compress h G * compress h F) :=
        Nat.add_le_add_right (rk_sub_le _ _) _
    _ ≤ rk (comm F G) + defect G Z + defect F Z :=
        add_le_add (add_le_add (rk_compress_le h _) (rk_compress_mul_sub_le h _ _))
          (rk_compress_mul_sub_le h _ _)
    _ = rk (comm F G) + defect F Z + defect G Z := by ring

theorem finrank_ker_compress_le [FiniteDimensional k V] (F : Module.End k V) :
    finrank k (LinearMap.ker (compress h F)) ≤ finrank k ↥(LinearMap.ker F ⊓ Z) + defect F Z := by
  have h₁ := finrank_le_inf_add (LinearMap.ker (compress h F))
    (LinearMap.ker (Z.mkQ ∘ₗ F ∘ₗ Z.subtype))
  have h₂ := rk_add_finrank_ker (Z.mkQ ∘ₗ F ∘ₗ Z.subtype)
  have h₃ : LinearMap.ker (compress h F) ⊓ LinearMap.ker (Z.mkQ ∘ₗ F ∘ₗ Z.subtype) ≤
      (LinearMap.ker F).comap Z.subtype := by
    intro z hz
    rw [Submodule.mem_inf] at hz
    obtain ⟨hz1, hz2⟩ := hz
    rw [mem_ker_defect] at hz2
    rw [LinearMap.mem_ker, compress_apply,
      Submodule.projectionOnto_apply_of_mem_left h hz2] at hz1
    rw [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_ker]
    exact congrArg Subtype.val hz1
  have h₄ := Submodule.finrank_mono h₃
  rw [← finrank_inf_eq_comap] at h₄
  unfold defect
  omega

theorem rk_shear_compress_le [FiniteDimensional k V] (A B : Module.End k V) (D : ℕ) :
    rk ((compress h A - compress h B ^ D) - compress h (A - B ^ D)) ≤ D * defect B Z := by
  rw [compress_sub, show compress h A - compress h B ^ D - (compress h A - compress h (B ^ D)) =
    compress h (B ^ D) - compress h B ^ D by abel]
  exact rk_compress_pow_sub_le h B D

end Compress

theorem defect_shear_le [FiniteDimensional k V] (A B : Module.End k V) (D : ℕ) (Z : Submodule k V) :
    defect (A - B ^ D) Z ≤ defect A Z + D * defect B Z :=
  (defect_sub_le _ _ _).trans (Nat.add_le_add_left (defect_pow_le _ _ _) _)

end

end B0038
