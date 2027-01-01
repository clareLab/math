module

public import B0199.Cohomology.Levels

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix

namespace FiniteGaloisModule

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] (X : FiniteGaloisModule F L)

omit [NumberField F] in
theorem mk_restrict_eq {H : Subgroup Gal(L/F)} (u w : X.cocycles ⊤)
    (h : (QuotientAddGroup.mk u : X.H1 ⊤) = QuotientAddGroup.mk w) :
    (QuotientAddGroup.mk (X.restrictCocycle le_top u) : X.H1 H) =
      QuotientAddGroup.mk (X.restrictCocycle le_top w) := by
  rw [QuotientAddGroup.eq] at h ⊢
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun g => ha ⟨g.1, trivial⟩⟩

theorem mem_finiteSelmer_of_rep (C : ∀ v : Place F, AddSubgroup (X.H1 (decomposition L v)))
    (u₀ : X.cocycles ⊤)
    (h : ∀ v, (QuotientAddGroup.mk (X.restrictCocycle le_top u₀) : X.H1 _) ∈ C v) :
    (QuotientAddGroup.mk u₀ : X.H1 ⊤) ∈ X.finiteSelmer fun v => (C v : Set _) := by
  intro u hu v
  rw [X.mk_restrict_eq u u₀ hu]
  exact h v

def unramifiedSubgroup (q : PrimeIdeal F) : AddSubgroup (X.H1 (decomposition L (.inl q))) where
  carrier := X.unramifiedClasses q
  zero_mem' := by
    intro u hu
    have h : u ∈ X.coboundaries _ := (QuotientAddGroup.eq_zero_iff u).mp hu
    obtain ⟨a, ha⟩ := h
    exact ⟨a, fun g _ => ha g⟩
  add_mem' := by
    intro c₁ c₂ h₁ h₂ u hu
    obtain ⟨u₁, rfl⟩ := QuotientAddGroup.mk_surjective c₁
    obtain ⟨a₁, ha₁⟩ := h₁ u₁ rfl
    obtain ⟨a₂, ha₂⟩ := h₂ (-u₁ + u) (by rw [QuotientAddGroup.mk_add, hu]; simp)
    refine ⟨a₁ + a₂, fun g hg => ?_⟩
    have e₁ := ha₁ g hg
    have e₂ := ha₂ g hg
    change -u₁.1 g + u.1 g = _ at e₂
    have hsplit : u.1 g = u₁.1 g + (-u₁.1 g + u.1 g) := by abel
    rw [hsplit, e₂, e₁, smul_add]
    abel
  neg_mem' := by
    intro c h u hu
    obtain ⟨a, ha⟩ := h (-u) (by rw [QuotientAddGroup.mk_neg, hu, neg_neg])
    refine ⟨-a, fun g hg => ?_⟩
    have e := ha g hg
    change -u.1 g = _ at e
    rw [smul_neg]
    rw [neg_eq_iff_eq_neg] at e
    rw [e]
    abel

end FiniteGaloisModule

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}

namespace IntegralRepresentation

variable (σ : IntegralRepresentation p Gal(L/F) m)

def restrictTo (H : Subgroup Gal(L/F)) : H → SpaceP p m →ₗ[ℚ_[p]] SpaceP p m :=
  fun h => σ.toFun h

def integralCocycles (H : Subgroup Gal(L/F)) : AddSubgroup (cocyclesP p (σ.restrictTo H)) where
  carrier := {u | ∀ h, u.1 h ∈ integralCube p m}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun hu hw h i => norm_add_le_one p (hu h i) (hw h i)
  neg_mem' := fun hu h i => by
    change ‖-(_ : ℚ_[p])‖ ≤ 1
    rw [norm_neg]
    exact hu h i

variable {σ}

theorem reduce_zero (n : ℕ) : reduce n (0 : SpaceP p m) = 0 := by
  funext i
  change reductionP p n 0 = 0
  rw [reductionP_of_norm p (by simp)]
  have : integralOf p (0 : ℚ_[p]) (by simp) = 0 := PadicInt.ext rfl
  rw [this, map_zero]

def lift {n : ℕ} (a : Fin m → ZMod (p ^ n)) : SpaceP p m := fun i => ((a i).val : ℚ_[p])

theorem lift_mem {n : ℕ} (a : Fin m → ZMod (p ^ n)) : lift a ∈ integralCube p m := by
  intro i
  change ‖(((a i).val : ℤ_[p]) : ℚ_[p])‖ ≤ 1
  exact PadicInt.norm_le_one _

theorem reduce_lift {n : ℕ} (a : Fin m → ZMod (p ^ n)) : reduce n (lift a) = a := by
  funext i
  change reductionP p n (((a i).val : ℤ_[p]) : ℚ_[p]) = a i
  rw [reductionP_of_norm p (PadicInt.norm_le_one _)]
  have : integralOf p (((a i).val : ℤ_[p]) : ℚ_[p]) (PadicInt.norm_le_one _) =
      ((a i).val : ℤ_[p]) := PadicInt.ext rfl
  rw [this, map_natCast, ZMod.natCast_zmod_val]

theorem exists_eq_pow_smul_of_reduce {n : ℕ} {x : SpaceP p m} (hx : x ∈ integralCube p m)
    (h : reduce n x = 0) : ∃ t ∈ integralCube p m, x = (p : ℚ_[p]) ^ n • t := by
  have hi : ∀ i, ∃ z : ℤ_[p], integralOf p (x i) (hx i) = (p : ℤ_[p]) ^ n * z := by
    intro i
    have h0 := congrFun h i
    change reductionP p n (x i) = 0 at h0
    rw [reductionP_of_norm p (hx i), ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton] at h0
    exact h0
  choose z hz using hi
  refine ⟨fun i => (z i : ℚ_[p]), fun i => PadicInt.norm_le_one _, funext fun i => ?_⟩
  have := congrArg (fun y : ℤ_[p] => (y : ℚ_[p])) (hz i)
  simpa [coe_integralOf] using this

end IntegralRepresentation

open IntegralRepresentation

variable {σ : IntegralRepresentation p Gal(L/F) m} (hσ : ContinuousIntegral σ)

def reduceHom (n : ℕ) (H : Subgroup Gal(L/F)) :
    σ.integralCocycles H →+ (levelModule σ hσ n).cocycles H where
  toFun u := reduceCocycle hσ n H u.1.1 u.1.2.1 u.2 u.1.2.2
  map_zero' := Subtype.ext (funext fun _ => reduce_zero n)
  map_add' u w := Subtype.ext (funext fun h => reduce_add (u.2 h) (w.2 h))

theorem reduceHom_apply (n : ℕ) (H : Subgroup Gal(L/F)) (u : σ.integralCocycles H) (h : H) :
    (reduceHom hσ n H u).1 h = reduce n (u.1.1 h) := rfl

def levelClass (n : ℕ) (H : Subgroup Gal(L/F)) :
    σ.integralCocycles H →+ (levelModule σ hσ n).H1 H :=
  (QuotientAddGroup.mk' _).comp (reduceHom hσ n H)

def withClassIn (H : Subgroup Gal(L/F)) (W : Submodule ℚ_[p] (H1P p (σ.restrictTo H))) :
    AddSubgroup (σ.integralCocycles H) :=
  W.toAddSubgroup.comap ((Submodule.mkQ _).toAddMonoidHom.comp (σ.integralCocycles H).subtype)

def propagated (n : ℕ) (H : Subgroup Gal(L/F)) (W : Submodule ℚ_[p] (H1P p (σ.restrictTo H))) :
    AddSubgroup ((levelModule σ hσ n).H1 H) :=
  (withClassIn H W).map (levelClass hσ n H)

variable [NumberField F]

open scoped Classical in
def levelConditions (S : Finset (PrimeIdeal F))
    (R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))) (n : ℕ) :
    ∀ v : Place F, AddSubgroup ((levelModule σ hσ n).H1 (decomposition L v))
  | .inl q => if q ∈ S then propagated hσ n _ (R (.inl q))
      else (levelModule σ hσ n).unramifiedSubgroup q
  | .inr v => propagated hσ n _ (R (.inr v))

def levelSelmer (S : Finset (PrimeIdeal F))
    (R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))) (n : ℕ) :
    Set ((levelModule σ hσ n).H1 ⊤) :=
  (levelModule σ hσ n).finiteSelmer fun v => (levelConditions hσ S R n v : Set _)

variable (σ) in
def rationalSelmer
    (R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))) :
    Submodule ℚ_[p] (H1P p σ.toFun) :=
  ⨅ v, (R v).comap (restrictionH1P p (decomposition L v) σ.toFun (σ.restrictTo _) fun _ => rfl)

end B0199.Cyclic
