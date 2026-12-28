module

public import B0175.Chains.LineSubgroup
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public section

namespace B0175

open Lueck

variable (S : Lueck.Setting)

noncomputable def labelTranslationEquiv {P : Type*} [Group P] (c : P) :
    (Monoid.CoprodI fun _ : P × Bool => Multiplicative S.F) ≃*
      Monoid.CoprodI fun _ : P × Bool => Multiplicative S.F where
  toFun := labelTranslation S c
  invFun := labelTranslation S c⁻¹
  left_inv g := by
    rw [← MonoidHom.comp_apply, labelTranslation_comp, inv_mul_cancel]
    exact DFunLike.congr_fun (labelTranslation_one S) g
  right_inv g := by
    rw [← MonoidHom.comp_apply, labelTranslation_comp, mul_inv_cancel]
    exact DFunLike.congr_fun (labelTranslation_one S) g
  map_mul' := map_mul _

noncomputable def labelAction (P : Type*) [Group P] :
    P →* MulAut (Monoid.CoprodI fun _ : P × Bool => Multiplicative S.F) where
  toFun := labelTranslationEquiv S
  map_one' := MulEquiv.ext fun g => DFunLike.congr_fun (labelTranslation_one S) g
  map_mul' c c' := MulEquiv.ext fun g =>
    (DFunLike.congr_fun (labelTranslation_comp S c c') g).symm

theorem labelAction_apply {P : Type*} [Group P] (c : P) (g) :
    labelAction S P c g = labelTranslation S c g := rfl

noncomputable def labelMap {Q P : Type*} (f : Q → P) :
    (Monoid.CoprodI fun _ : Q × Bool => Multiplicative S.F) →*
      Monoid.CoprodI fun _ : P × Bool => Multiplicative S.F :=
  Monoid.CoprodI.lift fun i =>
    Monoid.CoprodI.of (M := fun _ : P × Bool => Multiplicative S.F) (i := (f i.1, i.2))

theorem labelMap_of {Q P : Type*} (f : Q → P) (i : Q × Bool) (t : Multiplicative S.F) :
    labelMap S f (Monoid.CoprodI.of (i := i) t) =
      Monoid.CoprodI.of (M := fun _ : P × Bool => Multiplicative S.F) (i := (f i.1, i.2)) t := by
  simp [labelMap]

theorem labelMap_comp_labelTranslation {Q P : Type*} [Group Q] [Group P] (f : Q →* P) (c : Q) :
    (labelMap S f).comp (labelTranslation S c) = (labelTranslation S (f c)).comp (labelMap S f) :=
  Monoid.CoprodI.ext_hom _ _ fun i => MonoidHom.ext fun t => by
    simp [labelMap_of, labelTranslation_of]

theorem labelMap_comp_crossEmbedding {Q P : Type*} (f : Q → P) (x y : Q) :
    (labelMap S f).comp (crossEmbedding S x y) = crossEmbedding S (f x) (f y) :=
  Monoid.Coprod.hom_ext (MonoidHom.ext fun t => by simp [crossEmbedding, labelMap_of])
    (MonoidHom.ext fun t => by simp [crossEmbedding, labelMap_of])

def letterInclusion : Bool → (Multiplicative S.F →* S.G)
  | false => Monoid.Coprod.inl
  | true => Monoid.Coprod.inr

theorem crossEmbedding_of_letter {P : Type*} (x : P) (b : Bool) (t : Multiplicative S.F) :
    crossEmbedding S x x (letterInclusion S b t) =
      Monoid.CoprodI.of (M := fun _ : P × Bool => Multiplicative S.F) (i := (x, b)) t := by
  cases b <;> simp [crossEmbedding, letterInclusion]

theorem letterInclusion_mem_range {P : Type*} {x y : P} (i : P × Bool)
    (hi : i = (x, false) ∨ i = (y, true)) (t : Multiplicative S.F) :
    Monoid.CoprodI.of (M := fun _ : P × Bool => Multiplicative S.F) (i := i) t ∈
      (crossEmbedding S x y).range := by
  rcases hi with rfl | rfl
  · exact ⟨Monoid.Coprod.inl t, by simp [crossEmbedding]⟩
  · exact ⟨Monoid.Coprod.inr t, by simp [crossEmbedding]⟩

open Classical in
noncomputable def crossProjection {P : Type*} (x y : P) :
    (Monoid.CoprodI fun _ : P × Bool => Multiplicative S.F) →* S.G :=
  Monoid.CoprodI.lift fun i =>
    if i = (x, false) then Monoid.Coprod.inl else if i = (y, true) then Monoid.Coprod.inr else 1

theorem crossProjection_comp_crossEmbedding {P : Type*} (x y : P) :
    (crossProjection S x y).comp (crossEmbedding S x y) = MonoidHom.id _ :=
  Monoid.Coprod.hom_ext (MonoidHom.ext fun t => by simp [crossProjection, crossEmbedding])
    (MonoidHom.ext fun t => by simp [crossProjection, crossEmbedding])

def BaseGroup : Type := S.G

instance : Group (BaseGroup S) := inferInstanceAs (Group S.G)

def toBaseGroup : S.G ≃* BaseGroup S where
  toFun g := g
  invFun g := g
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

abbrev ExtendedGroup : Type := Monoid.Coprod (BaseGroup S) (FreeGroup (Fin 2))

noncomputable def baseInclusion : S.G →* ExtendedGroup S :=
  Monoid.Coprod.inl.comp (toBaseGroup S).toMonoidHom

noncomputable def baseProjection : ExtendedGroup S →* S.G :=
  (toBaseGroup S).symm.toMonoidHom.comp Monoid.Coprod.fst

theorem baseProjection_baseInclusion (g : S.G) :
    baseProjection S (baseInclusion S g) = g := by
  simp [baseProjection, baseInclusion]

def conjugation (x : ExtendedGroup S) : ExtendedGroup S →* ExtendedGroup S where
  toFun y := x * y * x⁻¹
  map_one' := by simp
  map_mul' a b := by group

theorem conjugation_apply (x y : ExtendedGroup S) : conjugation S x y = x * y * x⁻¹ := rfl

noncomputable def positionEmbedding (s : FreeGroup (Fin 2)) : S.G →* ExtendedGroup S :=
  Monoid.Coprod.lift ((baseInclusion S).comp Monoid.Coprod.inl)
    ((conjugation S (Monoid.Coprod.inr s)).comp ((baseInclusion S).comp Monoid.Coprod.inr))

abbrev LabelledSemidirect (P : Type*) [Group P] : Type _ :=
  (Monoid.CoprodI fun _ : P × Bool => Multiplicative S.F) ⋊[labelAction S P] P

noncomputable def semidirectDecomposition :
    ExtendedGroup S →* LabelledSemidirect S (FreeGroup (Fin 2)) :=
  Monoid.Coprod.lift
    (SemidirectProduct.inl.comp ((crossEmbedding S 1 1).comp (toBaseGroup S).symm.toMonoidHom))
    SemidirectProduct.inr

theorem semidirectDecomposition_inl (g : BaseGroup S) :
    semidirectDecomposition S (Monoid.Coprod.inl g) =
      SemidirectProduct.inl (crossEmbedding S 1 1 ((toBaseGroup S).symm g)) := by
  simp [semidirectDecomposition]

theorem semidirectDecomposition_baseInclusion (g : S.G) :
    semidirectDecomposition S (baseInclusion S g) =
      SemidirectProduct.inl (crossEmbedding S 1 1 g) := by
  simp [semidirectDecomposition, baseInclusion]

noncomputable def letterConjugate :
    (Monoid.CoprodI fun _ : FreeGroup (Fin 2) × Bool => Multiplicative S.F) →* ExtendedGroup S :=
  Monoid.CoprodI.lift fun i =>
    (conjugation S (Monoid.Coprod.inr i.1)).comp ((baseInclusion S).comp (letterInclusion S i.2))

theorem letterConjugate_labelTranslation (e : FreeGroup (Fin 2))
    (n : Monoid.CoprodI fun _ : FreeGroup (Fin 2) × Bool => Multiplicative S.F) :
    letterConjugate S (labelTranslation S e n) =
      Monoid.Coprod.inr e * letterConjugate S n * (Monoid.Coprod.inr e)⁻¹ := by
  induction n using Monoid.CoprodI.induction_on with
  | one => simp
  | of i t =>
    simp only [letterConjugate, labelTranslation_of, Monoid.CoprodI.lift_of, MonoidHom.comp_apply,
      conjugation_apply, map_mul, mul_inv_rev]
    group
  | mul x y hx hy =>
    rw [map_mul, map_mul, hx, hy, map_mul]
    group

theorem letterConjugate_comp_crossEmbedding :
    (letterConjugate S).comp (crossEmbedding S 1 1) = baseInclusion S :=
  Monoid.Coprod.hom_ext
    (MonoidHom.ext fun t => by
      simp [letterConjugate, crossEmbedding, letterInclusion, conjugation_apply])
    (MonoidHom.ext fun t => by
      simp [letterConjugate, crossEmbedding, letterInclusion, conjugation_apply])

noncomputable def semidirectInverse (x : LabelledSemidirect S (FreeGroup (Fin 2))) :
    ExtendedGroup S :=
  letterConjugate S x.left * Monoid.Coprod.inr x.right

theorem semidirectInverse_mul (x y : LabelledSemidirect S (FreeGroup (Fin 2))) :
    semidirectInverse S (x * y) = semidirectInverse S x * semidirectInverse S y := by
  simp only [semidirectInverse, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul,
    labelAction_apply, letterConjugate_labelTranslation]
  group

theorem semidirectInverse_semidirectDecomposition (d : ExtendedGroup S) :
    semidirectInverse S (semidirectDecomposition S d) = d := by
  induction d using Monoid.Coprod.induction_on with
  | inl g =>
    have h := DFunLike.congr_fun (letterConjugate_comp_crossEmbedding S) ((toBaseGroup S).symm g)
    rw [MonoidHom.comp_apply] at h
    rw [semidirectInverse, semidirectDecomposition_inl, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, h]
    simp [baseInclusion]
  | inr e => simp [semidirectInverse, semidirectDecomposition]
  | mul x y hx hy => rw [map_mul, semidirectInverse_mul, hx, hy]

theorem semidirectDecomposition_injective : Function.Injective (semidirectDecomposition S) :=
  Function.LeftInverse.injective (g := semidirectInverse S)
    (semidirectInverse_semidirectDecomposition S)

theorem semidirectDecomposition_comp_positionEmbedding (s : FreeGroup (Fin 2)) :
    (semidirectDecomposition S).comp (positionEmbedding S s) =
      SemidirectProduct.inl.comp (crossEmbedding S 1 s) := by
  refine Monoid.Coprod.hom_ext (MonoidHom.ext fun t => ?_) (MonoidHom.ext fun t => ?_)
  · simp [semidirectDecomposition, positionEmbedding, crossEmbedding,
      baseInclusion]
  · have h := SemidirectProduct.inl_aut (φ := labelAction S (FreeGroup (Fin 2))) s
      (Monoid.CoprodI.of (M := fun _ : FreeGroup (Fin 2) × Bool => Multiplicative S.F)
        (i := (1, true)) t)
    simp only [labelAction_apply, labelTranslation_of, mul_one, map_inv] at h
    simp [semidirectDecomposition, positionEmbedding, crossEmbedding, conjugation_apply,
      baseInclusion, h]

theorem rightHom_comp_semidirectDecomposition :
    SemidirectProduct.rightHom.comp (semidirectDecomposition S) = Monoid.Coprod.snd :=
  Monoid.Coprod.hom_ext (MonoidHom.ext fun g => by simp [semidirectDecomposition])
    (MonoidHom.ext fun e => by simp [semidirectDecomposition])

theorem positionEmbedding_injective (s : FreeGroup (Fin 2)) :
    Function.Injective (positionEmbedding S s) := by
  intro a b h
  have h' := congrArg (semidirectDecomposition S) h
  rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply,
    semidirectDecomposition_comp_positionEmbedding] at h'
  have h'' := SemidirectProduct.inl_injective h'
  have hl := DFunLike.congr_fun (crossProjection_comp_crossEmbedding S (1 : FreeGroup (Fin 2)) s)
  exact (hl a).symm.trans ((congrArg (crossProjection S 1 s) h'').trans (hl b))

theorem snd_positionEmbedding (s : FreeGroup (Fin 2)) (g : S.G) :
    Monoid.Coprod.snd (positionEmbedding S s g) = 1 := by
  have h := DFunLike.congr_fun (rightHom_comp_semidirectDecomposition S) (positionEmbedding S s g)
  rw [MonoidHom.comp_apply, ← MonoidHom.comp_apply (semidirectDecomposition S),
    semidirectDecomposition_comp_positionEmbedding] at h
  simpa using h.symm

theorem baseProjection_comp_positionEmbedding (s : FreeGroup (Fin 2)) :
    (baseProjection S).comp (positionEmbedding S s) = MonoidHom.id _ :=
  Monoid.Coprod.hom_ext
    (MonoidHom.ext fun t => by
      simp [positionEmbedding, baseProjection, baseInclusion])
    (MonoidHom.ext fun t => by
      simp [positionEmbedding, conjugation_apply, baseProjection, baseInclusion])

noncomputable def quotientSemidirect {P : Type*} [Group P] (f : FreeGroup (Fin 2) →* P) :
    ExtendedGroup S →* LabelledSemidirect S P :=
  (SemidirectProduct.map (φ₁ := labelAction S (FreeGroup (Fin 2))) (φ₂ := labelAction S P)
    (labelMap S f) f fun e => MonoidHom.ext fun g =>
    DFunLike.congr_fun (labelMap_comp_labelTranslation S f e) g).comp (semidirectDecomposition S)

theorem quotientSemidirect_positionEmbedding {P : Type*} [Group P] (f : FreeGroup (Fin 2) →* P)
    (s : FreeGroup (Fin 2)) (g : S.G) :
    quotientSemidirect S f (positionEmbedding S s g) =
      SemidirectProduct.inl (crossEmbedding S 1 (f s) g) := by
  have h := DFunLike.congr_fun (semidirectDecomposition_comp_positionEmbedding S s) g
  simp only [MonoidHom.comp_apply] at h
  simp only [quotientSemidirect, MonoidHom.comp_apply, h, SemidirectProduct.map_inl]
  rw [← MonoidHom.comp_apply (labelMap S f), labelMap_comp_crossEmbedding, map_one]

theorem rightHom_quotientSemidirect {P : Type*} [Group P] (f : FreeGroup (Fin 2) →* P)
    (d : ExtendedGroup S) :
    SemidirectProduct.rightHom (quotientSemidirect S f d) = f (Monoid.Coprod.snd d) := by
  have h := DFunLike.congr_fun (rightHom_comp_semidirectDecomposition S) d
  simp only [MonoidHom.comp_apply] at h
  simp only [quotientSemidirect, MonoidHom.comp_apply, ← h]
  rfl

theorem quotientSemidirect_eq_of_snd {P : Type*} [Group P] (f : FreeGroup (Fin 2) →* P)
    {d : ExtendedGroup S} {z : Monoid.CoprodI fun _ : FreeGroup (Fin 2) × Bool =>
      Multiplicative S.F} (hz : semidirectDecomposition S d = SemidirectProduct.inl z) :
    quotientSemidirect S f d = SemidirectProduct.inl (labelMap S f z) := by
  simp [quotientSemidirect, hz]

theorem exists_inl_of_snd_eq_one {d : ExtendedGroup S} (hd : Monoid.Coprod.snd d = 1) :
    ∃ z, semidirectDecomposition S d = SemidirectProduct.inl z := by
  have h := DFunLike.congr_fun (rightHom_comp_semidirectDecomposition S) d
  simp only [MonoidHom.comp_apply, hd] at h
  have hm : semidirectDecomposition S d ∈ (SemidirectProduct.inl :
      _ →* LabelledSemidirect S (FreeGroup (Fin 2))).range := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact MonoidHom.mem_ker.2 h
  obtain ⟨z, hz⟩ := hm
  exact ⟨z, hz.symm⟩

end B0175
