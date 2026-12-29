module

public import B0188.LinearAlgebra.ReducedImage
public import B0188.ProP.CongruenceKernel

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Matrix IsLocalRing

universe u v w

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
  {ι : Type v} {κ : Type w} [Fintype κ]
  (s : R) (hn : s ≠ 0) (hm : s ∈ maximalIdeal R)
  (hs : ∀ a ∈ maximalIdeal R, s ∣ a) (A : Matrix ι κ R)

include hn hm hs in
theorem reducedImageLength_succ (h : ℕ) :
    reducedImageLength s A (h + 1) =
      reducedImageLength s A h + congruenceRank s A (h + 1) := by
  let L := LinearMap.ker (reducedMatrixMap s A h)
  let M := LinearMap.ker (reducedMatrixMap s A (h + 1))
  let N := congruenceKernel s A (h + 1)
  have he (x : κ → R) : s • x ∈ M ↔ x ∈ L := by
    unfold M L
    rw [mem_ker_reducedMatrixMap,
      mem_ker_reducedMatrixMap, mulVec_smul, pow_succ']
    simp only [mul_smul]
    exact exists_congr fun y => smul_right_injective _ hn |>.eq_iff
  let f : ((κ → R) ⧸ L) →ₗ[R] ((κ → R) ⧸ M) :=
    L.liftQ (s • M.mkQ) fun x hx => by
      rw [LinearMap.mem_ker, LinearMap.smul_apply, ← map_smul, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact (he x).mpr hx
  have hf (x : κ → R) : f (L.mkQ x) = M.mkQ (s • x) := (map_smul M.mkQ s x).symm
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨x, rfl⟩ := L.mkQ_surjective z
    rw [hf, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, he, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact id
  let r : (κ → R) →ₗ[R] (κ → ResidueField R) :=
    { toFun := fun x => residue R ∘ x
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp [Algebra.smul_def] }
  let g : ((κ → R) ⧸ M) →ₗ[R] ((κ → ResidueField R) ⧸ N) :=
    M.liftQ ((N.mkQ.restrictScalars R).comp r) fun x hx => by
      change N.mkQ (residue R ∘ x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨x, rfl, (mem_ker_reducedMatrixMap _ _ _ _).mp hx⟩
  have hg (x : κ → R) : g (M.mkQ x) = N.mkQ (residue R ∘ x) := rfl
  have hsur : Function.Surjective g := by
    intro z
    obtain ⟨y, rfl⟩ := N.mkQ_surjective z
    choose x hx using fun i => residue_surjective (y i)
    exact ⟨M.mkQ x, (hg x).trans (congrArg N.mkQ (funext hx))⟩
  have hex : Function.Exact f g := by
    intro z
    obtain ⟨x, rfl⟩ := M.mkQ_surjective z
    rw [hg, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨w, hw, hy⟩
      have hz (i : κ) : s ∣ x i - w i := by
        apply hs
        rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
        exact (congrFun hw i).symm
      choose y hy' using hz
      have hx : x - w = s • y := funext hy'
      refine ⟨L.mkQ y, ?_⟩
      rw [hf, ← hx, map_sub, show M.mkQ w = 0 from
        (Submodule.Quotient.mk_eq_zero M).mpr ((mem_ker_reducedMatrixMap _ _ _ _).mpr hy),
        sub_zero]
    · rintro ⟨t, ht⟩
      obtain ⟨y, rfl⟩ := L.mkQ_surjective t
      rw [hf] at ht
      have hw : s • y - x ∈ M := (Submodule.Quotient.eq M).mp ht
      refine ⟨-(s • y - x), ?_, (mem_ker_reducedMatrixMap _ _ _ _).mp (M.neg_mem hw)⟩
      ext i
      simp [map_mul, (residue_eq_zero_iff s).mpr hm]
  have hl := Module.length_eq_add_of_exact f g hi hsur hex
  have hd : Module.finrank (ResidueField R) ((κ → ResidueField R) ⧸ N) =
      congruenceRank s A (h + 1) := by
    have hc := N.finrank_quotient_add_finrank
    rw [Module.finrank_pi] at hc
    exact Nat.eq_sub_of_add_eq hc
  rw [Module.length_eq_of_surjective (R := ResidueField R)
    (M := (κ → ResidueField R) ⧸ N) residue_surjective, Module.length_eq_finrank, hd] at hl
  unfold reducedImageLength
  rw [← (reducedMatrixMap s A (h + 1)).quotKerEquivRange.length_eq,
    ← (reducedMatrixMap s A h).quotKerEquivRange.length_eq]
  exact hl

include hn hm hs in
theorem reducedImageLength_eq_sum (h : ℕ) :
    reducedImageLength s A h =
      ↑(∑ j ∈ Finset.range h, congruenceRank s A (j + 1)) := by
  induction h with
  | zero => simp [reducedImageLength_zero]
  | succ h ih =>
    rw [reducedImageLength_succ s hn hm hs, ih, Finset.sum_range_succ, Nat.cast_add]

end B0188
