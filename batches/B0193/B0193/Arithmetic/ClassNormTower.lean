module

public import B0193.Arithmetic.ClassNorm

@[expose] public section

namespace B0193

open scoped nonZeroDivisors

noncomputable def normOnClasses (R S : Type) [CommRing R] [CommRing S] [IsDedekindDomain R]
    [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S] :
    ClassGroup S →* ClassGroup R :=
  (exists_class_norm R S).choose

theorem normOnClasses_spec (R S : Type) [CommRing R] [CommRing S] [IsDedekindDomain R]
    [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S] :
    IsClassNorm R S (normOnClasses R S) :=
  (exists_class_norm R S).choose_spec

theorem class_norm_tower : Statements.ClassNormTower := by
  intro R S T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g h hf hg hh
  ext x
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
  let J := idealNorm S T I
  let K := idealNorm R S J
  rw [MonoidHom.comp_apply, hg I J rfl, hf J K rfl]
  exact (hh I K (Ideal.relNorm_relNorm R S I.val).symm).symm

noncomputable def primaryMap {G H : Type} [CommGroup G] [CommGroup H] (p : ℕ)
    (f : G →* H) : CommGroup.primaryComponent G p →* CommGroup.primaryComponent H p :=
  (f.comp (CommGroup.primaryComponent G p).subtype).codRestrict _ (by
    intro x
    obtain ⟨n, hn⟩ := CommGroup.mem_primaryComponent.mp x.property
    apply CommGroup.mem_primaryComponent.mpr
    exact ⟨n, by change f x.val ^ p ^ n = 1; rw [← map_pow, hn, map_one]⟩)

end B0193
