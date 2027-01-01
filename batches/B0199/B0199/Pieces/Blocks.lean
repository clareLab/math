module

public import B0199.Pieces.Core
public import B0199.Galois.Nondegenerate

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  {A : CyclicRealization p F L}
  (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))

theorem proj_proj_self (a : Fin D.length) (x : SpaceP p (2 * A.dimension * (p - 1))) :
    D.proj a (D.proj a x) = D.proj a x :=
  D.proj_self a _ (D.mem a x)

theorem proj_proj_other {a b : Fin D.length} (h : a ≠ b)
    (x : SpaceP p (2 * A.dimension * (p - 1))) :
    D.proj a (D.proj b x) = 0 :=
  D.proj_other a b h _ (D.mem b x)

theorem isEquivariantP_proj (a : Fin D.length) :
    IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (D.proj a) :=
  ⟨fun g x => D.commute a (some g) x, fun x => D.commute a none x⟩

def blockProj (s : Finset (Fin D.length)) :
    Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))) :=
  ∑ a ∈ s, D.proj a

theorem blockProj_apply (s : Finset (Fin D.length)) (x : SpaceP p (2 * A.dimension * (p - 1))) :
    blockProj D s x = ∑ a ∈ s, D.proj a x := by
  rw [blockProj, LinearMap.sum_apply]

theorem proj_blockProj (s : Finset (Fin D.length)) (a : Fin D.length)
    (x : SpaceP p (2 * A.dimension * (p - 1))) :
    D.proj a (blockProj D s x) = if a ∈ s then D.proj a x else 0 := by
  rw [blockProj_apply, map_sum]
  split_ifs with ha
  · rw [Finset.sum_eq_single a (fun b _ hb => proj_proj_other D (Ne.symm hb) x)
      (fun h => absurd ha h), proj_proj_self]
  · exact Finset.sum_eq_zero fun b hb => proj_proj_other D (fun h => ha (by rw [h]; exact hb)) x

theorem blockProj_blockProj (s : Finset (Fin D.length))
    (x : SpaceP p (2 * A.dimension * (p - 1))) :
    blockProj D s (blockProj D s x) = blockProj D s x := by
  calc blockProj D s (blockProj D s x) = ∑ a ∈ s, D.proj a (blockProj D s x) :=
        blockProj_apply D s _
    _ = ∑ a ∈ s, D.proj a x := Finset.sum_congr rfl fun a ha => by
      simp only [proj_blockProj, ha, ↓reduceIte]
    _ = blockProj D s x := (blockProj_apply D s x).symm

theorem blockProj_of_mem (s : Finset (Fin D.length)) {a : Fin D.length} (ha : a ∈ s)
    {x : SpaceP p (2 * A.dimension * (p - 1))} (hx : x ∈ D.part a) : blockProj D s x = x := by
  rw [blockProj_apply, Finset.sum_eq_single a (fun b _ hb => D.proj_other b a hb x hx)
    (fun h => absurd ha h), D.proj_self a x hx]

theorem blockProj_commute (s : Finset (Fin D.length)) (j : Option Gal(L/F))
    (x : SpaceP p (2 * A.dimension * (p - 1))) :
    blockProj D s (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension)) j x) =
      actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension)) j
        (blockProj D s x) := by
  rw [blockProj_apply, blockProj_apply, map_sum]
  exact Finset.sum_congr rfl fun a _ => D.commute a j x

def blockPiece (s : Finset (Fin D.length)) : Piece A where
  part := LinearMap.range (blockProj D s)
  proj := blockProj D s
  commute := blockProj_commute D s
  mem x := ⟨x, rfl⟩
  proj_self := by
    rintro _ ⟨y, rfl⟩
    exact blockProj_blockProj D s y

def SelfDualPart (i : Fin D.length) : Prop :=
  ∃ f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))),
    IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) f ∧
    ∃ x ∈ D.part i, ∃ y ∈ D.part i, weilD p A.weil x (f y) ≠ 0

theorem exists_dual_part (hP : PolarisationP A) (i : Fin D.length) (hns : ¬ SelfDualPart D i) :
    ∃ j, j ≠ i ∧ ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0 := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (D.simple i).2.1
  have hy : ∃ y, weilD p A.weil x y ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (weilD_left_nondegenerate A.weil hP.2.1 x h)
  obtain ⟨y, hy⟩ := hy
  rw [← D.sum y, map_sum] at hy
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  refine ⟨j, fun hji => hns ⟨D.proj i, isEquivariantP_proj D i, x, hx, D.proj i y, D.mem i y, ?_⟩,
    x, hx, D.proj j y, D.mem j y, hj⟩
  rw [proj_proj_self]
  exact hji ▸ hj

theorem proj_apply_eq_zero_of_not_selfDual {i j : Fin D.length} (hns : ¬ SelfDualPart D i)
    {x₀ y₀ : SpaceP p (2 * A.dimension * (p - 1))} (hy₀ : y₀ ∈ D.part j)
    (h₀ : weilD p A.weil x₀ y₀ ≠ 0) (hx₀ : x₀ ∈ D.part i)
    (E : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))))
    (hE : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) E)
    (x : SpaceP p (2 * A.dimension * (p - 1))) (hx : x ∈ D.part i) : D.proj j (E x) = 0 := by
  by_contra hne
  have hF := (isEquivariantP_proj D j).mul hE
  have hst : IsStableUnder (actionFamily p (fun g => tensorD p A.rep g)
      (zetaOp p (2 * A.dimension))) ((D.part i).map (D.proj j * E)) := by
    rw [isStableUnder_actionFamily]
    have hi := isStableUnder_actionFamily.mp (D.simple i).1
    refine ⟨fun g _ ⟨z, hz, hze⟩ => ⟨_, hi.1 g z hz, ?_⟩, fun _ ⟨z, hz, hze⟩ => ⟨_, hi.2 z hz, ?_⟩⟩
    · rw [← hze]
      exact hF.1 g z
    · rw [← hze]
      exact hF.2 z
  have hle : (D.part i).map (D.proj j * E) ≤ D.part j := by
    rintro _ ⟨z, -, rfl⟩
    exact D.mem j _
  rcases (D.simple j).2.2 _ hle hst with h | h
  · apply hne
    have : (D.proj j * E) x ∈ (D.part i).map (D.proj j * E) := ⟨x, hx, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact this
  · rw [← h] at hy₀
    obtain ⟨x₂, hx₂, hx₂e⟩ := hy₀
    exact hns ⟨D.proj j * E, hF, x₀, hx₀, x₂, hx₂, by rw [hx₂e]; exact h₀⟩

theorem proj_apply_eq_zero_of_not_selfDual' {i j : Fin D.length} (hns : ¬ SelfDualPart D i)
    {x₀ y₀ : SpaceP p (2 * A.dimension * (p - 1))} (hy₀ : y₀ ∈ D.part j)
    (h₀ : weilD p A.weil x₀ y₀ ≠ 0) (hx₀ : x₀ ∈ D.part i)
    (E : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))))
    (hE : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) E)
    (y : SpaceP p (2 * A.dimension * (p - 1))) (hy : y ∈ D.part j) : D.proj i (E y) = 0 := by
  by_contra hne
  set g := D.proj i * E with hg
  have hG := (isEquivariantP_proj D i).mul hE
  have hj := isStableUnder_actionFamily.mp (D.simple j).1
  have hi := isStableUnder_actionFamily.mp (D.simple i).1
  have hmaps : ∀ z ∈ D.part j, g z ∈ D.part i := fun z _ => D.mem i _
  have hker : D.part j ⊓ LinearMap.ker g = ⊥ := by
    have hst : IsStableUnder (actionFamily p (fun g => tensorD p A.rep g)
        (zetaOp p (2 * A.dimension))) (D.part j ⊓ LinearMap.ker g) := by
      rw [isStableUnder_actionFamily]
      refine ⟨fun a z hz => Submodule.mem_inf.mpr ⟨hj.1 a z (Submodule.mem_inf.mp hz).1, ?_⟩,
        fun z hz => Submodule.mem_inf.mpr ⟨hj.2 z (Submodule.mem_inf.mp hz).1, ?_⟩⟩
      · rw [LinearMap.mem_ker, hG.1, LinearMap.mem_ker.mp (Submodule.mem_inf.mp hz).2, map_zero]
      · rw [LinearMap.mem_ker, hG.2, LinearMap.mem_ker.mp (Submodule.mem_inf.mp hz).2, map_zero]
    rcases (D.simple j).2.2 _ inf_le_left hst with h | h
    · exact h
    · exfalso
      have : y ∈ D.part j ⊓ LinearMap.ker g := by rw [h]; exact hy
      exact hne (LinearMap.mem_ker.mp (Submodule.mem_inf.mp this).2)
  have himg : (D.part j).map g = D.part i := by
    have hst : IsStableUnder (actionFamily p (fun g => tensorD p A.rep g)
        (zetaOp p (2 * A.dimension))) ((D.part j).map g) := by
      rw [isStableUnder_actionFamily]
      refine ⟨fun a _ ⟨z, hz, hze⟩ => ⟨_, hj.1 a z hz, ?_⟩,
        fun _ ⟨z, hz, hze⟩ => ⟨_, hj.2 z hz, ?_⟩⟩
      · rw [← hze]
        exact hG.1 a z
      · rw [← hze]
        exact hG.2 z
    rcases (D.simple i).2.2 _ (by rintro _ ⟨z, hz, rfl⟩; exact hmaps z hz) hst with h | h
    · exfalso
      have : g y ∈ (D.part j).map g := ⟨y, hy, rfl⟩
      rw [h, Submodule.mem_bot] at this
      exact hne this
    · exact h
  let r : D.part j →ₗ[ℚ_[p]] D.part i := g.restrict hmaps
  have hr : Function.Bijective r := by
    refine ⟨fun a b hab => ?_, fun c => ?_⟩
    · have h1 : g (a.1 - b.1) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val hab
      have h2 : a.1 - b.1 ∈ D.part j ⊓ LinearMap.ker g :=
        Submodule.mem_inf.mpr ⟨sub_mem a.2 b.2, h1⟩
      rw [hker, Submodule.mem_bot, sub_eq_zero] at h2
      exact Subtype.ext h2
    · have : c.1 ∈ (D.part j).map g := by rw [himg]; exact c.2
      obtain ⟨z, hz, hze⟩ := this
      exact ⟨⟨z, hz⟩, Subtype.ext hze⟩
  let e := LinearEquiv.ofBijective r hr
  let f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))) :=
    (D.part j).subtype ∘ₗ e.symm.toLinearMap ∘ₗ
      LinearMap.codRestrict (D.part i) (D.proj i) (D.mem i)
  have hfe : ∀ z (hz : z ∈ D.part i), f z = (e.symm ⟨z, hz⟩).1 := by
    intro z hz
    change (e.symm ⟨D.proj i z, D.mem i z⟩).1 = _
    have hc : (⟨D.proj i z, D.mem i z⟩ : D.part i) = ⟨z, hz⟩ := Subtype.ext (D.proj_self i z hz)
    rw [hc]
  have hsymm : ∀ (T : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))))
      (hT : ∀ z ∈ D.part j, T z ∈ D.part j) (hTi : ∀ z ∈ D.part i, T z ∈ D.part i)
      (hgT : ∀ z, g (T z) = T (g z)) (z : SpaceP p (2 * A.dimension * (p - 1)))
      (hz : z ∈ D.part i), (e.symm ⟨T z, hTi z hz⟩).1 = T (e.symm ⟨z, hz⟩).1 := by
    intro T hT hTi hgT z hz
    have h1 : e ⟨T (e.symm ⟨z, hz⟩).1, hT _ (e.symm ⟨z, hz⟩).2⟩ = ⟨T z, hTi z hz⟩ := by
      apply Subtype.ext
      change g (T (e.symm ⟨z, hz⟩).1) = T z
      rw [hgT]
      have : g (e.symm ⟨z, hz⟩).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
      rw [this]
    rw [← h1, LinearEquiv.symm_apply_apply]
  have hfeq : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) f := by
    refine ⟨fun a z => ?_, fun z => ?_⟩
    · change (e.symm ⟨D.proj i (tensorD p A.rep a z), D.mem i _⟩).1 =
        tensorD p A.rep a (e.symm ⟨D.proj i z, D.mem i z⟩).1
      have hc : (⟨D.proj i (tensorD p A.rep a z), D.mem i _⟩ : D.part i) =
          ⟨tensorD p A.rep a (D.proj i z), hi.1 a _ (D.mem i z)⟩ :=
        Subtype.ext (D.commute i (some a) z)
      rw [hc]
      exact hsymm _ (hj.1 a) (hi.1 a) (hG.1 a) _ (D.mem i z)
    · change (e.symm ⟨D.proj i (zetaOp p (2 * A.dimension) z), D.mem i _⟩).1 =
        zetaOp p (2 * A.dimension) (e.symm ⟨D.proj i z, D.mem i z⟩).1
      have hc : (⟨D.proj i (zetaOp p (2 * A.dimension) z), D.mem i _⟩ : D.part i) =
          ⟨zetaOp p (2 * A.dimension) (D.proj i z), hi.2 _ (D.mem i z)⟩ :=
        Subtype.ext (D.commute i none z)
      rw [hc]
      exact hsymm _ hj.2 hi.2 hG.2 _ (D.mem i z)
  have hgy₀ : g y₀ ∈ D.part i := D.mem i _
  refine hns ⟨f, hfeq, x₀, hx₀, g y₀, hgy₀, ?_⟩
  rw [hfe _ hgy₀]
  have : e.symm ⟨g y₀, hgy₀⟩ = ⟨y₀, hy₀⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [this]
  exact h₀

end B0199.Cyclic
