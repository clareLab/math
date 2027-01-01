module

public import B0199.Cohomology.SelmerLimit

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ : IntegralRepresentation p Gal(L/F) m} (hσ : ContinuousIntegral σ)
  [NumberField F] {S : Finset (PrimeIdeal F)}
  {R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))}

def compatibleSequence (hfin : ∀ n, (levelSelmer hσ S R n).Finite) {N : ℕ}
    (c : (levelModule σ hσ N).H1 ⊤) (hc : c ∈ stableImage hσ S R N) :
    ∀ k, {w : (levelModule σ hσ (N + k)).cocycles ⊤ //
      QuotientAddGroup.mk w = (stableSequence hσ hfin c hc k).1}
  | 0 => ⟨(QuotientAddGroup.mk_surjective c).choose, (QuotientAddGroup.mk_surjective c).choose_spec⟩
  | k + 1 => ⟨(exists_compatible_step hσ (compatibleSequence hfin c hc k).1
      (stableSequence hσ hfin c hc (k + 1)).1 ((castH1_stableSequence hσ hfin c hc k).trans
        (compatibleSequence hfin c hc k).2.symm)).choose,
      (exists_compatible_step hσ (compatibleSequence hfin c hc k).1
      (stableSequence hσ hfin c hc (k + 1)).1 ((castH1_stableSequence hσ hfin c hc k).trans
        (compatibleSequence hfin c hc k).2.symm)).choose_spec.1⟩

theorem compatibleSequence_cast (hfin : ∀ n, (levelSelmer hσ S R n).Finite) {N : ℕ}
    (c : (levelModule σ hσ N).H1 ⊤) (hc : c ∈ stableImage hσ S R N) (k : ℕ) :
    FiniteGaloisModule.mapCocycles (castLevel hσ (Nat.le_succ (N + k)))
      (castLevel_smul hσ (Nat.le_succ (N + k))) ⊤ (compatibleSequence hσ hfin c hc (k + 1)).1 =
      (compatibleSequence hσ hfin c hc k).1 :=
  (exists_compatible_step hσ (compatibleSequence hσ hfin c hc k).1
    (stableSequence hσ hfin c hc (k + 1)).1 ((castH1_stableSequence hσ hfin c hc k).trans
      (compatibleSequence hσ hfin c hc k).2.symm)).choose_spec.2

theorem exists_integral_of_mem_stableImage
    (hun : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), σ.toFun g = 1)
    (hinvS : ∀ q ∈ S, ∀ x, (∀ g : decomposition L (.inl q), σ.toFun g x = x) → x = 0)
    (hfdS : ∀ q ∈ S, FiniteDimensional ℚ_[p] (R (.inl q)))
    (hinf : ∀ (v : InfinitePlace F) (z : cocyclesP p (σ.restrictTo (decomposition L (.inr v)))),
      (Submodule.Quotient.mk z : H1P p (σ.restrictTo (decomposition L (.inr v)))) = 0)
    (hfrob : ∀ q ∉ S, ∀ z : cocyclesP p (σ.restrictTo (decomposition L (.inl q))),
      (∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/F) → z.1 g = 0) →
        (Submodule.Quotient.mk z : H1P p (σ.restrictTo (decomposition L (.inl q)))) = 0)
    [∀ v : Place F, CompactSpace (decomposition L v)]
    (hfin : ∀ n, (levelSelmer hσ S R n).Finite) {N : ℕ}
    {c : (levelModule σ hσ N).H1 ⊤} (hc : c ∈ stableImage hσ S R N) :
    ∃ (U : cocyclesP p σ.toFun) (hU : ∀ g, U.1 g ∈ integralCube p m),
      Submodule.Quotient.mk U ∈ rationalSelmer σ R ∧
        levelClass hσ N ⊤ (globalRestrict ⊤ U hU) = c := by
  classical
  let w := fun k => (compatibleSequence hσ hfin c hc k).1
  let x : ℕ → Gal(L/F) → SpaceP p m := fun k g => lift ((w k).1 ⟨g, trivial⟩)
  have hx : ∀ k g, CongruentMod (N + k) (x (k + 1) g) (x k g) := by
    intro k g
    have e : @Eq (Fin m → ZMod (p ^ (N + k)))
        (castVec (Nat.le_succ (N + k)) ((w (k + 1)).1 ⟨g, trivial⟩)) ((w k).1 ⟨g, trivial⟩) :=
      congrFun (congrArg Subtype.val (compatibleSequence_cast hσ hfin c hc k)) ⟨g, trivial⟩
    exact CongruentMod.of_reduce_eq (lift_mem _) (lift_mem _)
      (e.trans (reduce_lift_level hσ _).symm)
  obtain ⟨U, hU⟩ := exists_limit_congruent N x hx
  have hUint : ∀ g, U g ∈ integralCube p m := fun g => (hU 0 g).mem_integralCube (lift_mem _)
  have hxc : ∀ k, Continuous (x k) := fun k =>
    (((w k).2.1.comp lift).continuous).comp (continuous_id.subtype_mk fun _ => trivial)
  have hUc := continuous_of_congruent N x hxc U hU
  have hUcoc : ∀ g h, U (g * h) = U g + σ.toFun g (U h) := by
    intro g h
    refine eq_of_forall_congruentMod fun n => ?_
    have h1 := hU n (g * h)
    have h2 := congruentMod_lift_cocycle hσ (w n) ⟨g, trivial⟩ ⟨h, trivial⟩
    have h3 := (hU n g).add ((hU n h).map (σ.toFun g) (σ.integral g))
    exact (h1.trans (h2.trans h3.symm)).mono (Nat.le_add_left n N)
  let Uc : cocyclesP p σ.toFun := ⟨U, hUc, hUcoc⟩
  have hred : ∀ k g, @Eq (Fin m → ZMod (p ^ (N + k))) (reduce (N + k) (U g))
      ((w k).1 ⟨g, trivial⟩) := fun k g =>
    ((hU k g).reduce_eq (lift_mem _)).trans (reduce_lift_level hσ _)
  have hlevk : ∀ k v, levelClass hσ (N + k) (decomposition L v)
      (globalRestrict (decomposition L v) Uc hUint) ∈ levelConditions hσ S R (N + k) v := by
    intro k v
    have hsel := stableImage_subset hσ (N + k) (stableSequence hσ hfin c hc k).2
    have e : levelClass hσ (N + k) (decomposition L v)
        (globalRestrict (decomposition L v) Uc hUint) =
        QuotientAddGroup.mk ((levelModule σ hσ (N + k)).restrictCocycle le_top (w k)) := by
      change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
      congr 1
      exact Subtype.ext (funext fun g => hred k g.1)
    rw [e]
    exact hsel (w k) (compatibleSequence hσ hfin c hc k).2 v
  have hlev : ∀ n v, levelClass hσ n (decomposition L v)
      (globalRestrict (decomposition L v) Uc hUint) ∈ levelConditions hσ S R n v := by
    intro n v
    have h := castH1_mem_levelConditions hσ (S := S) (R := R) (Nat.le_add_left n N) v
      ⟨_, hlevk n v, rfl⟩
    rwa [castH1_levelClass] at h
  refine ⟨Uc, hUint, ?_, ?_⟩
  · refine (Submodule.mem_iInf _).mpr fun v => ?_
    change Submodule.Quotient.mk (globalRestrict (decomposition L v) Uc hUint).1 ∈ R v
    rcases v with q | v
    · by_cases hq : q ∈ S
      · have := hfdS q hq
        refine mem_of_forall_propagated hσ _ (hinvS q hq) _ _ fun n => ?_
        have h := hlev n (.inl q)
        simp only [levelConditions, hq, ↓reduceIte] at h
        exact h
      · rw [hfrob q hq _ fun g hg => ?_]
        · exact (R _).zero_mem
        refine eq_of_forall_congruentMod fun n => ?_
        have h := hlev n (.inl q)
        simp only [levelConditions, hq, ↓reduceIte] at h
        obtain ⟨a, ha⟩ := h _ rfl
        have e := ha g hg
        change reduce n (U g) = σ.levelMatrix n g *ᵥ (show Fin m → ZMod (p ^ n) from a) -
          (show Fin m → ZMod (p ^ n) from a) at e
        rw [levelMatrix_eq_one_of_eq_one (hun q hq g.1 hg), Matrix.one_mulVec, sub_self] at e
        exact CongruentMod.of_reduce_eq (hUint g) (fun i => by simp) (e.trans (reduce_zero n).symm)
    · rw [hinf v]
      exact (R _).zero_mem
  · change QuotientAddGroup.mk _ = c
    rw [← stableSequence_zero hσ hfin c hc, ← (compatibleSequence hσ hfin c hc 0).2]
    congr 1
    exact Subtype.ext (funext fun g => hred 0 g.1)

end B0199.Cyclic
