module

public import B0199.Cohomology.Torsion

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

namespace FiniteGaloisModule

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {X : FiniteGaloisModule F L}

omit [NumberField F] in
theorem restrictCocycle_nsmul {H K : Subgroup Gal(L/F)} (hHK : H ≤ K) (u : X.cocycles K)
    (N : ℕ) : X.restrictCocycle hHK (N • u) = N • X.restrictCocycle hHK u := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, ← ih]
    rfl

theorem card_selmer_le_of_nsmul (C C' : ∀ v : Place F, AddSubgroup (X.H1 (decomposition L v)))
    (N : ℕ) (hCC : ∀ v, ∀ c ∈ C v, N • c ∈ C' v) [Finite (X.selmerSubgroup C')]
    [Finite (X.selmerSubgroup C)] :
    Nat.card (X.selmerSubgroup C) ≤ Nat.card (X.selmerSubgroup C') *
      Nat.card {x : X.H1 ⊤ // x ∈ X.selmerSubgroup C ∧ N • x = 0} := by
  classical
  let Y := X.selmerSubgroup C
  let φ : Y →+ X.H1 ⊤ := (nsmulAddMonoidHom N).comp Y.subtype
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv] at h1
  have hrange : Nat.card φ.range ≤ Nat.card (X.selmerSubgroup C') := by
    refine Nat.card_le_card_of_injective (fun y => ⟨y.1, ?_⟩) fun y y' h => ?_
    · obtain ⟨⟨c, hc⟩, hcy⟩ := y.2
      rw [← hcy]
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective c
      change N • (QuotientAddGroup.mk u : X.H1 ⊤) ∈ X.selmerSubgroup C'
      rw [← QuotientAddGroup.mk_nsmul]
      refine X.mem_finiteSelmer_of_rep C' _ fun v => ?_
      rw [restrictCocycle_nsmul, QuotientAddGroup.mk_nsmul]
      exact hCC v _ (hc u rfl v)
    · apply Subtype.ext
      have h2 := congrArg Subtype.val h
      exact h2
  have : Finite {x : X.H1 ⊤ // x ∈ X.selmerSubgroup C ∧ N • x = 0} :=
    Finite.of_injective (fun x => (⟨x.1, x.2.1⟩ : X.selmerSubgroup C)) fun x x' h => by
      apply Subtype.ext
      have h2 := congrArg Subtype.val h
      exact h2
  have hker : Nat.card φ.ker ≤ Nat.card {x : X.H1 ⊤ // x ∈ X.selmerSubgroup C ∧ N • x = 0} :=
    Nat.card_le_card_of_injective (fun y => ⟨y.1.1, y.1.2, y.2⟩) fun y y' h => by
      apply Subtype.ext
      apply Subtype.ext
      have h2 := congrArg Subtype.val h
      exact h2
  rw [h1]
  exact Nat.mul_le_mul hrange hker

variable (X) in
def orthogonalSubgroup (p : ℕ) [Fact p.Prime] (n : ℕ) (Y : FiniteGaloisModule F L)
    (e : X.M →+ Y.M →+ ZMod (p ^ n))
    (he : ∀ (g : Gal(L/F)) x y,
      e (g • x) (g • y) = PadicInt.toZModPow n (cyclotomicP p L g) * e x y)
    (v : Place F) (C : Set (X.H1 (decomposition L v))) :
    AddSubgroup (Y.H1 (decomposition L v)) where
  carrier := X.orthogonalClasses p n Y e v C
  zero_mem' := by
    intro u w _ hw
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff w).mp hw
    refine ⟨fun g => -e (u.1 g) ((g : Gal(L/F)) • a), ?_, fun g h => ?_⟩
    · have h1 : IsLocallyConstant fun g : decomposition L v => (u.1 g, (g : Gal(L/F)) • a) :=
        IsLocallyConstant.prodMk u.2.1 ((Y.orbit a).comp_continuous continuous_subtype_val)
      exact (h1.comp fun x => -e x.1 x.2)
    · beta_reduce
      rw [ha h, u.2.2 g h, map_add, AddMonoidHom.add_apply, Subgroup.coe_mul, mul_smul,
        he, smul_sub, map_sub]
      ring
  add_mem' := by
    intro c₁ c₂ h₁ h₂ u w hu hw
    obtain ⟨w₁, rfl⟩ := QuotientAddGroup.mk_surjective c₁
    obtain ⟨b₁, hb₁, eb₁⟩ := h₁ u w₁ hu rfl
    obtain ⟨b₂, hb₂, eb₂⟩ := h₂ u (-w₁ + w) hu (by rw [QuotientAddGroup.mk_add, hw]; simp)
    refine ⟨b₁ + b₂, hb₁.add hb₂, fun g h => ?_⟩
    have e₂ := eb₂ g h
    change e (u.1 g) ((g : Gal(L/F)) • (-w₁.1 h + w.1 h)) = _ at e₂
    have hsplit : w.1 h = w₁.1 h + (-w₁.1 h + w.1 h) := by abel
    rw [hsplit, smul_add, map_add, eb₁ g h, e₂]
    simp only [Pi.add_apply]
    ring
  neg_mem' := by
    intro c h u w hu hw
    obtain ⟨b, hb, eb⟩ := h u (-w) hu (by rw [QuotientAddGroup.mk_neg, hw, neg_neg])
    refine ⟨-b, hb.neg, fun g h' => ?_⟩
    have e' := eb g h'
    change e (u.1 g) ((g : Gal(L/F)) • -w.1 h') = _ at e'
    rw [smul_neg, map_neg, neg_eq_iff_eq_neg] at e'
    rw [e']
    simp only [Pi.neg_apply]
    ring

end FiniteGaloisModule

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ : IntegralRepresentation p Gal(L/F) m} (hσ : ContinuousIntegral σ)

theorem mulVec_injective {k n : ℕ} (hkn : k ≤ n) {a : Fin m → ZMod (p ^ k)}
    (h : mulVec hkn a = 0) : a = 0 := by
  have hc : CongruentMod n ((p : ℚ_[p]) ^ (n - k) • lift a) ((p : ℚ_[p]) ^ (n - k) • 0) := by
    rw [smul_zero]
    refine CongruentMod.of_reduce_eq (fun i => norm_mul_le_one p (norm_p_pow_le_one p _)
      (lift_mem a i)) (fun i => by simp) ?_
    rw [reduce_zero]
    exact h
  have hc' := hc.div_pow (Nat.sub_le n k)
  rw [Nat.sub_sub_self hkn] at hc'
  rw [← reduce_lift a, hc'.reduce_eq (fun i => by simp), reduce_zero]

variable [NumberField F]

variable (S : Finset (PrimeIdeal F)) in
open scoped Classical in
def fullConditions (n : ℕ) :
    ∀ v : Place F, AddSubgroup ((levelModule σ hσ n).H1 (decomposition L v))
  | .inl q => if q ∈ S then ⊤ else (levelModule σ hσ n).unramifiedSubgroup q
  | .inr _ => ⊤

variable (S : Finset (PrimeIdeal F)) in
def unramifiedOutside (n : ℕ) : AddSubgroup ((levelModule σ hσ n).H1 ⊤) :=
  (levelModule σ hσ n).selmerSubgroup (fullConditions hσ S n)

theorem mem_unramifiedOutside_of_mulH1 {S : Finset (PrimeIdeal F)}
    (hun : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), σ.toFun g = 1) {k n : ℕ}
    (hkn : k ≤ n) (x : (levelModule σ hσ k).H1 ⊤)
    (hx : mulH1 hσ hkn ⊤ x ∈ unramifiedOutside hσ S n) : x ∈ unramifiedOutside hσ S k := by
  classical
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine (levelModule σ hσ k).mem_finiteSelmer_of_rep _ _ fun v => ?_
  rcases v with q | w
  · by_cases hq : q ∈ S
    · simp only [fullConditions, hq, ↓reduceIte]
      exact AddSubgroup.mem_top _
    · simp only [fullConditions, hq, ↓reduceIte]
      have h := hx _ rfl (.inl q)
      simp only [fullConditions, hq, ↓reduceIte] at h
      obtain ⟨a, ha⟩ := h _ rfl
      refine FiniteGaloisModule.mem_unramifiedClasses_of_rep _ q _ ⟨0, fun g hg => ?_⟩
      have e := ha g hg
      have hg1 := hun q hq g.1 hg
      change mulVec hkn (u.1 ⟨g.1, trivial⟩) =
        σ.levelMatrix n g *ᵥ (show Fin m → ZMod (p ^ n) from a) -
          (show Fin m → ZMod (p ^ n) from a) at e
      rw [levelMatrix_eq_one_of_eq_one hg1, Matrix.one_mulVec, sub_self] at e
      rw [smul_zero, sub_self]
      exact mulVec_injective hkn e
  · exact AddSubgroup.mem_top _

end B0199.Cyclic
