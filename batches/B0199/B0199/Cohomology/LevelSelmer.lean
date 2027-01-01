module

public import B0199.Cohomology.LevelMaps

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

namespace FiniteGaloisModule

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] (X : FiniteGaloisModule F L)

theorem mem_unramifiedClasses_of_rep (q : PrimeIdeal F) (u : X.cocycles (decomposition L (.inl q)))
    (h : ∃ a : X.M, ∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/F) →
      u.1 g = g.1 • a - a) :
    (QuotientAddGroup.mk u : X.H1 _) ∈ X.unramifiedClasses q := by
  obtain ⟨a, ha⟩ := h
  intro w hw
  rw [QuotientAddGroup.eq] at hw
  obtain ⟨b, hb⟩ := hw
  refine ⟨a - b, fun g hg => ?_⟩
  have e := hb g
  rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply, ha g hg] at e
  rw [neg_add_eq_iff_eq_add] at e
  have e' : w.1 g = (g.1 • a - a) - (g.1 • b - b) := by rw [e]; abel
  rw [e', smul_sub]
  abel

end FiniteGaloisModule

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ : IntegralRepresentation p Gal(L/F) m} (hσ : ContinuousIntegral σ)

theorem CongruentMod.mem_integralCube {n : ℕ} {x y : SpaceP p m} (h : CongruentMod n x y)
    (hy : y ∈ integralCube p m) : x ∈ integralCube p m := by
  obtain ⟨t, ht, e⟩ := h
  have hx : x = y + (p : ℚ_[p]) ^ n • t := by rw [← e]; abel
  rw [hx]
  exact fun i => norm_add_le_one p (hy i) (norm_mul_le_one p (norm_p_pow_le_one p _) (ht i))

theorem levelMatrix_eq_one_of_eq_one {n : ℕ} {g : Gal(L/F)} (hg : σ.toFun g = 1) :
    σ.levelMatrix n g = 1 := by
  ext i j
  have h : σ.entry g i j = if i = j then 1 else 0 := by
    apply PadicInt.ext
    rw [coe_entry, hg, one_apply_eq_self]
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  simp only [levelMatrix, Matrix.of_apply, h, Matrix.one_apply]
  split_ifs <;> simp

def castLevel {k n : ℕ} (hkn : k ≤ n) : (levelModule σ hσ n).M →+ (levelModule σ hσ k).M :=
  castVec hkn

def mulLevel {k n : ℕ} (hkn : k ≤ n) : (levelModule σ hσ k).M →+ (levelModule σ hσ n).M :=
  mulVec hkn

theorem castLevel_smul {k n : ℕ} (hkn : k ≤ n) (g : Gal(L/F)) (a : (levelModule σ hσ n).M) :
    castLevel hσ hkn (g • a) = g • castLevel hσ hkn a :=
  σ.castVec_levelMatrix hkn g a

theorem mulLevel_smul {k n : ℕ} (hkn : k ≤ n) (g : Gal(L/F)) (a : (levelModule σ hσ k).M) :
    mulLevel hσ hkn (g • a) = g • mulLevel hσ hkn a :=
  σ.mulVec_levelMatrix hkn g a

def castH1 {k n : ℕ} (hkn : k ≤ n) (H : Subgroup Gal(L/F)) :
    (levelModule σ hσ n).H1 H →+ (levelModule σ hσ k).H1 H :=
  FiniteGaloisModule.mapH1 (castLevel hσ hkn) (castLevel_smul hσ hkn) H

def mulH1 {k n : ℕ} (hkn : k ≤ n) (H : Subgroup Gal(L/F)) :
    (levelModule σ hσ k).H1 H →+ (levelModule σ hσ n).H1 H :=
  FiniteGaloisModule.mapH1 (mulLevel hσ hkn) (mulLevel_smul hσ hkn) H

theorem castH1_levelClass {k n : ℕ} (hkn : k ≤ n) (H : Subgroup Gal(L/F))
    (z : σ.integralCocycles H) : castH1 hσ hkn H (levelClass hσ n H z) = levelClass hσ k H z := by
  change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
  congr 1
  exact Subtype.ext (funext fun h => castVec_apply_reduce hkn (z.2 h))

def scaleIntegral (N : ℕ) {H : Subgroup Gal(L/F)} (z : σ.integralCocycles H) :
    σ.integralCocycles H :=
  ⟨((p : ℚ_[p]) ^ N) • z.1, fun h i => norm_mul_le_one p (norm_p_pow_le_one p _) (z.2 h i)⟩

theorem mulH1_levelClass {k n : ℕ} (hkn : k ≤ n) (H : Subgroup Gal(L/F))
    (z : σ.integralCocycles H) :
    mulH1 hσ hkn H (levelClass hσ k H z) = levelClass hσ n H (scaleIntegral (n - k) z) := by
  change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
  congr 1
  exact Subtype.ext (funext fun h => mulVec_apply_reduce hkn (z.2 h))

theorem scaleIntegral_mem {N : ℕ} {H : Subgroup Gal(L/F)}
    {W : Submodule ℚ_[p] (H1P p (σ.restrictTo H))} {z : σ.integralCocycles H}
    (hz : z ∈ withClassIn H W) : scaleIntegral N z ∈ withClassIn H W := by
  change Submodule.Quotient.mk (((p : ℚ_[p]) ^ N) • z.1) ∈ W
  rw [Submodule.Quotient.mk_smul]
  exact W.smul_mem _ hz

variable [NumberField F]

theorem castH1_mem_levelConditions {S : Finset (PrimeIdeal F)}
    {R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))} {k n : ℕ}
    (hkn : k ≤ n) (v : Place F) :
    (levelConditions hσ S R n v).map (castH1 hσ hkn _) ≤ levelConditions hσ S R k v := by
  classical
  have hprop : ∀ w : Place F, (propagated hσ n (decomposition L w) (R w)).map (castH1 hσ hkn _) ≤
      propagated hσ k (decomposition L w) (R w) := by
    rintro w _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, (castH1_levelClass hσ hkn _ z).symm⟩
  rcases v with q | w
  · by_cases hq : q ∈ S
    · simp only [levelConditions, hq, ↓reduceIte]
      exact hprop _
    · simp only [levelConditions, hq, ↓reduceIte]
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective c
      obtain ⟨a, ha⟩ := hc u rfl
      refine FiniteGaloisModule.mem_unramifiedClasses_of_rep _ q _ ⟨castLevel hσ hkn a,
        fun g hg => ?_⟩
      rw [FiniteGaloisModule.mapCocycles_apply, ha g hg, map_sub, castLevel_smul]
  · exact hprop _

theorem mulH1_mem_levelConditions {S : Finset (PrimeIdeal F)}
    {R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))} {k n : ℕ}
    (hkn : k ≤ n) (v : Place F) :
    (levelConditions hσ S R k v).map (mulH1 hσ hkn _) ≤ levelConditions hσ S R n v := by
  classical
  have hprop : ∀ w : Place F, (propagated hσ k (decomposition L w) (R w)).map (mulH1 hσ hkn _) ≤
      propagated hσ n (decomposition L w) (R w) := by
    rintro w _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨scaleIntegral (n - k) z, scaleIntegral_mem hz, (mulH1_levelClass hσ hkn _ z).symm⟩
  rcases v with q | w
  · by_cases hq : q ∈ S
    · simp only [levelConditions, hq, ↓reduceIte]
      exact hprop _
    · simp only [levelConditions, hq, ↓reduceIte]
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective c
      obtain ⟨a, ha⟩ := hc u rfl
      refine FiniteGaloisModule.mem_unramifiedClasses_of_rep _ q _ ⟨mulLevel hσ hkn a,
        fun g hg => ?_⟩
      rw [FiniteGaloisModule.mapCocycles_apply, ha g hg, map_sub, mulLevel_smul]
  · exact hprop _

theorem castH1_mem_levelSelmer {S : Finset (PrimeIdeal F)}
    {R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))} {k n : ℕ}
    (hkn : k ≤ n) {c : (levelModule σ hσ n).H1 ⊤} (hc : c ∈ levelSelmer hσ S R n) :
    castH1 hσ hkn ⊤ c ∈ levelSelmer hσ S R k :=
  FiniteGaloisModule.mapH1_mem_finiteSelmer _ _ _ _ (castH1_mem_levelConditions hσ hkn) hc

theorem mulH1_mem_levelSelmer {S : Finset (PrimeIdeal F)}
    {R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))} {k n : ℕ}
    (hkn : k ≤ n) {c : (levelModule σ hσ k).H1 ⊤} (hc : c ∈ levelSelmer hσ S R k) :
    mulH1 hσ hkn ⊤ c ∈ levelSelmer hσ S R n :=
  FiniteGaloisModule.mapH1_mem_finiteSelmer _ _ _ _ (mulH1_mem_levelConditions hσ hkn) hc

end B0199.Cyclic
