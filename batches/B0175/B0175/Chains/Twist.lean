module

public import B0175.Chains.DepthChain
public import B0175.Entropy.MarkerLines

@[expose] public section

namespace B0175

variable (S : Lueck.Setting)

noncomputable def lineExponent : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun i => if i = 0 then Multiplicative.ofAdd 1 else 1

noncomputable def phaseHom : ExtendedGroup S →* Multiplicative ℤ :=
  lineExponent.comp Monoid.Coprod.snd

noncomputable def cyclicPreimage : Subgroup (ExtendedGroup S) :=
  (Subgroup.zpowers (FreeGroup.of 0)).comap Monoid.Coprod.snd

noncomputable def twistHom (r : FreeGroup (Fin 2)) : ExtendedGroup S →* ExtendedGroup S :=
  Monoid.Coprod.lift ((positionEmbedding S r).comp (toBaseGroup S).symm.toMonoidHom)
    Monoid.Coprod.inr

theorem positionEmbedding_one : positionEmbedding S 1 = baseInclusion S := by
  apply Monoid.Coprod.hom_ext <;> ext t <;> simp [positionEmbedding, conjugation]

theorem twistHom_comp_positionEmbedding (r s : FreeGroup (Fin 2)) :
    (twistHom S r).comp (positionEmbedding S s) = positionEmbedding S (s * r) := by
  apply Monoid.Coprod.hom_ext <;> ext t
  · simp [twistHom, positionEmbedding, baseInclusion, conjugation]
  · simp [twistHom, positionEmbedding, baseInclusion, conjugation, mul_assoc]

theorem twistHom_comp_baseInclusion (r : FreeGroup (Fin 2)) :
    (twistHom S r).comp (baseInclusion S) = positionEmbedding S r := by
  rw [← positionEmbedding_one, twistHom_comp_positionEmbedding, one_mul]

theorem twistHom_comp_twistHom (r r' : FreeGroup (Fin 2)) :
    (twistHom S r).comp (twistHom S r') = twistHom S (r' * r) := by
  apply Monoid.Coprod.hom_ext
  · ext g
    have h := DFunLike.congr_fun (twistHom_comp_positionEmbedding S r r')
      ((toBaseGroup S).symm g)
    simpa [twistHom] using h
  · ext e
    simp [twistHom]

theorem twistHom_one : twistHom S 1 = MonoidHom.id _ := by
  apply Monoid.Coprod.hom_ext
  · ext g
    have h := DFunLike.congr_fun (positionEmbedding_one S) ((toBaseGroup S).symm g)
    simpa [twistHom, baseInclusion] using h
  · ext e
    simp [twistHom]

noncomputable def twist : MulAut (ExtendedGroup S) :=
  MonoidHom.toMulEquiv (twistHom S (FreeGroup.of 1)) (twistHom S (FreeGroup.of 1)⁻¹)
    (by rw [twistHom_comp_twistHom, mul_inv_cancel, twistHom_one])
    (by rw [twistHom_comp_twistHom, inv_mul_cancel, twistHom_one])

theorem twist_apply (d : ExtendedGroup S) : twist S d = twistHom S (FreeGroup.of 1) d := rfl

theorem twist_pow_positionEmbedding (m : ℕ) (s : FreeGroup (Fin 2)) (g : S.G) :
    (twist S ^ m) (positionEmbedding S s g) = positionEmbedding S (s * FreeGroup.of 1 ^ m) g := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have h1 := DFunLike.congr_fun (twistHom_comp_positionEmbedding S (FreeGroup.of 1) s) g
    simp only [MonoidHom.comp_apply] at h1
    rw [pow_succ, MulAut.mul_apply, twist_apply, h1, ih, mul_assoc, ← pow_succ']

theorem snd_twistHom (r : FreeGroup (Fin 2)) :
    (Monoid.Coprod.snd).comp (twistHom S r) = Monoid.Coprod.snd := by
  apply Monoid.Coprod.hom_ext
  · ext g
    simp [twistHom, snd_positionEmbedding]
  · ext e
    simp [twistHom]

theorem snd_twist (d : ExtendedGroup S) : Monoid.Coprod.snd (twist S d) = Monoid.Coprod.snd d :=
  DFunLike.congr_fun (snd_twistHom S _) d

theorem snd_twist_pow (m : ℕ) (d : ExtendedGroup S) :
    Monoid.Coprod.snd ((twist S ^ m) d) = Monoid.Coprod.snd d := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', MulAut.mul_apply, snd_twist, ih]

theorem phaseHom_twist_pow (m : ℕ) (d : ExtendedGroup S) :
    phaseHom S ((twist S ^ m) d) = phaseHom S d := by
  simp only [phaseHom, MonoidHom.comp_apply, snd_twist_pow]

theorem phaseHom_positionEmbedding (s : FreeGroup (Fin 2)) (g : S.G) :
    phaseHom S (positionEmbedding S s g) = 1 := by
  simp [phaseHom, snd_positionEmbedding]

theorem positionEmbedding_mem_cyclicPreimage (s : FreeGroup (Fin 2)) (g : S.G) :
    positionEmbedding S s g ∈ cyclicPreimage S := by
  show Monoid.Coprod.snd (positionEmbedding S s g) ∈ Subgroup.zpowers (FreeGroup.of (0 : Fin 2))
  rw [snd_positionEmbedding]
  exact one_mem _

theorem twist_pow_mem_cyclicPreimage_iff (m : ℕ) (d : ExtendedGroup S) :
    (twist S ^ m) d ∈ cyclicPreimage S ↔ d ∈ cyclicPreimage S := by
  show Monoid.Coprod.snd ((twist S ^ m) d) ∈ Subgroup.zpowers (FreeGroup.of (0 : Fin 2)) ↔
    Monoid.Coprod.snd d ∈ Subgroup.zpowers (FreeGroup.of (0 : Fin 2))
  rw [snd_twist_pow]

theorem lineExponent_of_zero :
    lineExponent (FreeGroup.of (0 : Fin 2)) = Multiplicative.ofAdd 1 := by
  simp [lineExponent]

theorem phaseHom_inr_of_zero :
    phaseHom S (Monoid.Coprod.inr (FreeGroup.of 0)) = Multiplicative.ofAdd 1 := by
  simp [phaseHom, lineExponent]

end B0175
