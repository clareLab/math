module

public import B0199.Galois.Centralizer
public import B0199.Algebra.Coordinates
public import B0199.Cohomology.Conditions

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

section Semisimple

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {G : Type} [Group G]

theorem columnInsert_injective (c : Fin (p - 1)) :
    Function.Injective (columnInsert p (m := m) c) := by
  intro y z h
  have := congrArg (tensorColumns p m) h
  rw [tensorColumns_columnInsert, tensorColumns_columnInsert] at this
  exact Pi.single_injective c this

theorem simple_columnInsert (ρ : Representation ℚ_[p] G (SpaceP p m))
    (S : Submodule ℚ_[p] (SpaceP p m))
    (hS : IsSimpleUnder (fun g => ρ g) S) (c : Fin (p - 1)) :
    IsSimpleUnder (fun g => tensorD p ρ g) (S.map (columnInsert p c)) := by
  have hst : IsStableUnder (fun g => tensorD p ρ g) (S.map (columnInsert p c)) := by
    rintro g _ ⟨y, hy, rfl⟩
    exact ⟨ρ g y, hS.1 g y hy, (tensorMap_columnInsert p (ρ g) c y).symm⟩
  refine ⟨hst, ?_, fun W hW hWst => ?_⟩
  · intro h0
    apply hS.2.1
    refine eq_bot_iff.mpr fun y hy => ?_
    have : columnInsert p c y ∈ S.map (columnInsert p c) := ⟨y, hy, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    exact columnInsert_injective c (this.trans (map_zero _).symm)
  · have hW' : IsStableUnder (fun g => ρ g) (W.comap (columnInsert p c)) := by
      intro g y hy
      change columnInsert p c (ρ g y) ∈ W
      rw [← tensorMap_columnInsert]
      exact hWst g _ hy
    have hle : W.comap (columnInsert p c) ≤ S := by
      intro y hy
      obtain ⟨s, hs, he⟩ := hW hy
      rwa [← columnInsert_injective c he]
    have hWeq : W = (W.comap (columnInsert p c)).map (columnInsert p c) := by
      refine le_antisymm (fun x hx => ?_) (Submodule.map_comap_le _ _)
      obtain ⟨y, -, rfl⟩ := hW hx
      exact ⟨y, hx, rfl⟩
    rcases hS.2.2 _ hle hW' with h | h
    · left
      rw [hWeq, h, Submodule.map_bot]
    · right
      rw [hWeq, h]

theorem iSup_columnInsert (ρ : Representation ℚ_[p] G (SpaceP p m))
    (D : Decomposition (fun g => ρ g)) :
    ⨆ k : Fin (p - 1) × Fin D.length, (D.part k.2).map (columnInsert p k.1) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  rw [← sum_columnInsert p x]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [← D.sum (columnProj p c x), map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  exact Submodule.mem_iSup_of_mem (c, j) ⟨_, D.mem j _, rfl⟩

theorem isSemisimpleUnder_tensorD (ρ : Representation ℚ_[p] G (SpaceP p m))
    (h : SemisimpleP p ρ 1) :
    IsSemisimpleUnder (actionFamily p (fun g => tensorD p ρ g) (zetaOp p m)) := by
  have h1 : IsSemisimpleUnder (fun g => ρ g) := by
    intro W hW
    obtain ⟨W', hc, hW', -⟩ := h W hW (fun x hx => hx)
    exact ⟨W', hc, hW'⟩
  obtain ⟨D⟩ := nonempty_decomposition _ h1
  have h2 : IsSemisimpleUnder (fun g => tensorD p ρ g) :=
    isSemisimpleUnder_of_iSup _ (fun k : Fin (p - 1) × Fin D.length =>
      (D.part k.2).map (columnInsert p k.1))
      (fun k => simple_columnInsert ρ _ (D.simple k.2) k.1) (iSup_columnInsert ρ D)
  have hp : ((p : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact isSemisimpleUnder_of_finite_order _ p hp (zetaOp_pow_prime p)
    (fun g x => zetaOp_tensorMap p (ρ g) x) h2

end Semisimple

section Parts

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  (A : CyclicRealization p F L)
  (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
  (i : Fin D.length)

theorem part_stable : (∀ g, ∀ x ∈ D.part i, tensorD p A.rep g x ∈ D.part i) ∧
    ∀ x ∈ D.part i, zetaOp p (2 * A.dimension) x ∈ D.part i :=
  isStableUnder_actionFamily.mp (D.simple i).1

def partRep : Representation ℚ_[p] Gal(L/F) (SpaceP p (Module.finrank ℚ_[p] (D.part i))) :=
  restrictRep p (tensorD p A.rep) (D.proj i) (D.mem i) (D.proj_self i) (part_stable A D i).1

def partOp : Module.End ℚ_[p] (SpaceP p (Module.finrank ℚ_[p] (D.part i))) :=
  restrictOp p (zetaOp p (2 * A.dimension)) (D.proj i) (D.mem i)

def partRetraction : SpaceP p (2 * A.dimension * (p - 1)) →ₗ[ℚ_[p]]
    SpaceP p (Module.finrank ℚ_[p] (D.part i)) :=
  retractionP p (D.part i) (D.proj i) (D.mem i)

def partInclusion : SpaceP p (Module.finrank ℚ_[p] (D.part i)) →ₗ[ℚ_[p]]
    SpaceP p (2 * A.dimension * (p - 1)) :=
  inclusionP p (D.part i)

theorem proj_rep (g : Gal(L/F)) (x : SpaceP p (2 * A.dimension * (p - 1))) :
    D.proj i (tensorD p A.rep g x) = tensorD p A.rep g (D.proj i x) :=
  D.commute i (some g) x

theorem proj_op (x : SpaceP p (2 * A.dimension * (p - 1))) :
    D.proj i (zetaOp p (2 * A.dimension) x) = zetaOp p (2 * A.dimension) (D.proj i x) :=
  D.commute i none x

theorem partRetraction_rep (g : Gal(L/F)) (x : SpaceP p (2 * A.dimension * (p - 1))) :
    partRetraction A D i (tensorD p A.rep g x) = partRep A D i g (partRetraction A D i x) :=
  retractionP_rep p (D.mem i) (D.proj_self i) (part_stable A D i).1 (proj_rep A D i) g x

theorem partRetraction_op (x : SpaceP p (2 * A.dimension * (p - 1))) :
    partRetraction A D i (zetaOp p (2 * A.dimension) x) =
      partOp A D i (partRetraction A D i x) :=
  retractionP_op p (D.mem i) (D.proj_self i) (part_stable A D i).2 (proj_op A D i) x

theorem partInclusion_rep (g : Gal(L/F)) (y : SpaceP p (Module.finrank ℚ_[p] (D.part i))) :
    partInclusion A D i (partRep A D i g y) = tensorD p A.rep g (partInclusion A D i y) :=
  inclusionP_restrictRep p (D.mem i) (D.proj_self i) (part_stable A D i).1 g y

theorem partInclusion_op (y : SpaceP p (Module.finrank ℚ_[p] (D.part i))) :
    partInclusion A D i (partOp A D i y) = zetaOp p (2 * A.dimension) (partInclusion A D i y) :=
  inclusionP_restrictOp p (D.mem i) (D.proj_self i) (part_stable A D i).2 y

theorem partInclusion_retraction (x : SpaceP p (2 * A.dimension * (p - 1))) :
    partInclusion A D i (partRetraction A D i x) = D.proj i x :=
  inclusionP_retractionP p (D.mem i) x

theorem partRetraction_inclusion (y : SpaceP p (Module.finrank ℚ_[p] (D.part i))) :
    partRetraction A D i (partInclusion A D i y) = y :=
  retractionP_inclusionP p (D.mem i) (D.proj_self i) y

theorem partInclusion_injective : Function.Injective (partInclusion A D i) :=
  inclusionP_injective p

theorem partRetraction_twist (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p))
    (d : decomposition L v) (x : SpaceP p (2 * A.dimension * (p - 1))) :
    partRetraction A D i (localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ d x) =
      localTwistP p L (partRep A D i) (partOp A D i) v ψ d (partRetraction A D i x) :=
  twistP_intertwine p (ρ := fun d : decomposition L v => tensorD p A.rep d)
    (σ := fun d : decomposition L v => partRep A D i d)
    (fun g x => partRetraction_rep A D i g x) (partRetraction_op A D i) ψ d x

theorem partInclusion_twist (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p))
    (d : decomposition L v) (y : SpaceP p (Module.finrank ℚ_[p] (D.part i))) :
    partInclusion A D i (localTwistP p L (partRep A D i) (partOp A D i) v ψ d y) =
      localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ d
        (partInclusion A D i y) :=
  twistP_intertwine p (ρ := fun d : decomposition L v => partRep A D i d)
    (σ := fun d : decomposition L v => tensorD p A.rep d)
    (fun g y => partInclusion_rep A D i g y) (partInclusion_op A D i) ψ d y

def partConditions : LocalConditionsP p L (partRep A D i) (partOp A D i) := fun v ψ =>
  (A.twistKummer v ψ).map (h1MapP p _ _ (partRetraction A D i) (partRetraction_twist A D i v ψ))

theorem localMap_partRetraction :
    LocalMapP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (partRep A D i) (partOp A D i)
      (partRetraction A D i) A.twistKummer (partConditions A D i) := by
  intro v ψ u w hw hu
  refine ⟨_, hu, ?_⟩
  rw [h1MapP_mk]
  congr 1
  exact Subtype.ext (funext fun d => (hw d).symm)

theorem partRep_simple (W : Submodule ℚ_[p] (SpaceP p (Module.finrank ℚ_[p] (D.part i))))
    (hW : ∀ g, ∀ y ∈ W, partRep A D i g y ∈ W) (hWZ : ∀ y ∈ W, partOp A D i y ∈ W) :
    W = ⊥ ∨ W = ⊤ :=
  restrict_simple p (D.mem i) (D.proj_self i) (D.simple i) W hW hWZ

theorem partIdempotent_eq_one (e : Module.End ℚ_[p] (SpaceP p (Module.finrank ℚ_[p] (D.part i))))
    (he : ∀ g y, e (partRep A D i g y) = partRep A D i g (e y))
    (hZ : ∀ y, e (partOp A D i y) = partOp A D i (e y)) (hee : e * e = e) (h0 : e ≠ 0) :
    e = 1 := by
  rcases partRep_simple A D i (LinearMap.range e) (by
      rintro g _ ⟨y, rfl⟩
      exact ⟨_, he g y⟩) (by
      rintro _ ⟨y, rfl⟩
      exact ⟨_, hZ y⟩) with h | h
  · exact absurd (LinearMap.range_eq_bot.mp h) h0
  · refine LinearMap.ext fun y => ?_
    obtain ⟨z, rfl⟩ : y ∈ LinearMap.range e := h ▸ Submodule.mem_top
    rw [← mul_apply_eq_comp, hee]
    rfl

theorem exists_generating (χ : PChar p F L) (hχ : A.selmerTwist χ ≠ ⊥) :
    ∃ i, IsGeneratingP p L (partRep A D i) (partOp A D i) A.badPrimes (partConditions A D i) χ := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hnz : ∃ i, ¬ ∃ x, ∀ g, D.proj i (u.1 g) =
      twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1 g x - x := by
    by_contra h
    push Not at h
    exact hc0 (mk_eq_zero_of_sum p Finset.univ D.proj (fun x => D.sum x) u
      (fun i _ => h i))
  obtain ⟨i, hi⟩ := hnz
  refine ⟨i, ?_⟩
  have hint := twistP_intertwine p (fun g x => partRetraction_rep A D i g x)
    (partRetraction_op A D i) χ.1
  let w := cocycleMapP p _ _ (partRetraction A D i) hint u
  have hw : Submodule.Quotient.mk w ∈
      selmerP p L (partRep A D i) (partOp A D i) A.badPrimes (partConditions A D i) χ :=
    mem_selmerP_of_map p (partRetraction_rep A D i) (partRetraction_op A D i)
      (localMap_partRetraction A D i) u w (fun _ => rfl) hc
  refine ⟨w, hw, fun e he hZ hee h0 => ?_⟩
  rw [partIdempotent_eq_one A D i e he hZ hee h0]
  rintro ⟨y, hy⟩
  apply hi
  refine ⟨partInclusion A D i y, fun g => ?_⟩
  have := congrArg (partInclusion A D i) (hy g)
  rw [one_apply_eq_self, map_sub] at this
  rw [← partInclusion_retraction]
  refine this.trans ?_
  congr 1
  exact twistP_intertwine p (fun g y => partInclusion_rep A D i g y) (partInclusion_op A D i)
    χ.1 g y

end Parts

end B0199.Cyclic
