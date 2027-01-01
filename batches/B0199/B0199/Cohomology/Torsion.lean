module

public import B0199.Cohomology.LevelDuality

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ : IntegralRepresentation p Gal(L/F) m} (hσ : ContinuousIntegral σ)

theorem nsmul_mem_integralCube {x : SpaceP p m} (hx : x ∈ integralCube p m) (N : ℕ) :
    N • x ∈ integralCube p m := by
  induction N with
  | zero => intro i; simp
  | succ k ih =>
    rw [succ_nsmul]
    exact fun i => norm_add_le_one p (ih i) (hx i)

theorem reduce_nsmul {n : ℕ} {x : SpaceP p m} (hx : x ∈ integralCube p m) (N : ℕ) :
    reduce n (N • x) = N • reduce n x := by
  induction N with
  | zero => simp [reduce_zero]
  | succ k ih => rw [succ_nsmul, reduce_add (nsmul_mem_integralCube hx k) hx, ih, succ_nsmul]

theorem reduce_lift_sub {n : ℕ} (a b : Fin m → ZMod (p ^ n)) :
    reduce n (lift a - lift b) = a - b := by
  rw [reduce_sub (lift_mem a) (lift_mem b), reduce_lift, reduce_lift]

omit [Fact p.Prime] in
theorem neg_add_of_sub_eq {n : ℕ} (A B r : Fin m → ZMod (p ^ n))
    (M : Matrix (Fin m) (Fin m) (ZMod (p ^ n))) (h : A - B = M *ᵥ r - r) :
    -A + B = M *ᵥ (-r) - -r := by
  rw [Matrix.mulVec_neg, show -A + B = -(A - B) by abel, h]
  abel

theorem mulVec_castVec {k n : ℕ} (hkn : k ≤ n) (a : Fin m → ZMod (p ^ n)) :
    mulVec hkn (castVec hkn a) = (p ^ (n - k)) • a := by
  have h := (CongruentMod.lift_reduce (n := k) (lift_mem a)).smul_pow (n - k)
  rw [Nat.sub_add_cancel hkn] at h
  have hs : (p : ℚ_[p]) ^ (n - k) • lift a = (p ^ (n - k)) • lift a := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p]]
    push_cast
    rfl
  calc mulVec hkn (castVec hkn a) =
        reduce n ((p : ℚ_[p]) ^ (n - k) • lift (reduce k (lift a))) := rfl
    _ = reduce n ((p : ℚ_[p]) ^ (n - k) • lift a) :=
        h.reduce_eq (fun i => norm_mul_le_one p (norm_p_pow_le_one p _) (lift_mem a i))
    _ = reduce n ((p ^ (n - k)) • lift a) := by rw [hs]
    _ = (p ^ (n - k)) • a := by rw [reduce_nsmul (lift_mem a), reduce_lift]

theorem mulH1_castH1 {k n : ℕ} (hkn : k ≤ n) (H : Subgroup Gal(L/F))
    (x : (levelModule σ hσ n).H1 H) :
    mulH1 hσ hkn H (castH1 hσ hkn H x) = (p ^ (n - k)) • x := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  change QuotientAddGroup.mk _ = _
  rw [← QuotientAddGroup.mk_nsmul]
  congr 1
  exact Subtype.ext (funext fun h => mulVec_castVec hkn (u.1 h))

theorem card_ker_mulH1_le {k n : ℕ} (hkn : k ≤ n) :
    Finite {y : (levelModule σ hσ k).H1 ⊤ // mulH1 hσ hkn ⊤ y = 0} ∧
      Nat.card {y : (levelModule σ hσ k).H1 ⊤ // mulH1 hσ hkn ⊤ y = 0} ≤ p ^ ((n - k) * m) := by
  classical
  have hdata : ∀ y : {y : (levelModule σ hσ k).H1 ⊤ // mulH1 hσ hkn ⊤ y = 0},
      ∃ (u : (levelModule σ hσ k).cocycles ⊤) (a : (levelModule σ hσ n).M),
        QuotientAddGroup.mk u = y.1 ∧ ∀ g : (⊤ : Subgroup Gal(L/F)),
          CongruentMod n ((p : ℚ_[p]) ^ (n - k) • lift (u.1 g))
            (σ.toFun g (lift a) - lift a) := by
    rintro ⟨y, hy⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective y
    have h0 : FiniteGaloisModule.mapCocycles (mulLevel hσ hkn) (mulLevel_smul hσ hkn) ⊤ u ∈
        (levelModule σ hσ n).coboundaries ⊤ := (QuotientAddGroup.eq_zero_iff _).mp hy
    obtain ⟨a, ha⟩ := h0
    refine ⟨u, a, rfl, fun g => ?_⟩
    have e := ha g
    have e' : reduce n ((p : ℚ_[p]) ^ (n - k) • lift (u.1 g)) =
        reduce n (σ.toFun g (lift a) - lift a) := e.trans (reduce_smul_sub_lift hσ _ a)
    exact CongruentMod.of_reduce_eq (fun i => norm_mul_le_one p (norm_p_pow_le_one p _)
      (lift_mem _ i)) (sub_mem_integralCube (σ.integral _ _ (lift_mem a)) (lift_mem a)) e'
  choose u a hua hcong using hdata
  let Φ : {y : (levelModule σ hσ k).H1 ⊤ // mulH1 hσ hkn ⊤ y = 0} →
      Fin m → ZMod (p ^ (n - k)) := fun y => reduce (n - k) (lift (a y))
  have hΦ : Function.Injective Φ := by
    intro y y' h
    obtain ⟨s, hs, es⟩ := CongruentMod.of_reduce_eq (lift_mem _) (lift_mem _) h
    apply Subtype.ext
    rw [← hua y, ← hua y', QuotientAddGroup.eq]
    refine ⟨-reduce k s, fun g => ?_⟩
    rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply]
    have h1 := (hcong y g).sub (hcong y' g)
    have e1 : σ.toFun g (lift (a y)) - lift (a y) - (σ.toFun g (lift (a y')) - lift (a y')) =
        (p : ℚ_[p]) ^ (n - k) • (σ.toFun g s - s) := by
      rw [smul_sub, ← map_smul, ← es, map_sub]
      abel
    rw [e1, ← smul_sub] at h1
    have h2 := h1.div_pow (Nat.sub_le n k)
    rw [Nat.sub_sub_self hkn] at h2
    have hσs := σ.integral g _ hs
    have e2 := h2.reduce_eq (sub_mem_integralCube hσs hs)
    have e3 := (reduce_lift_sub ((u y).1 g) ((u y').1 g)).symm.trans (e2.trans (by
      rw [reduce_sub hσs hs, σ.reduce_apply _ hs]))
    exact neg_add_of_sub_eq _ _ _ _ e3
  refine ⟨Finite.of_injective Φ hΦ, ?_⟩
  calc Nat.card {y : (levelModule σ hσ k).H1 ⊤ // mulH1 hσ hkn ⊤ y = 0} ≤
        Nat.card (Fin m → ZMod (p ^ (n - k))) := Nat.card_le_card_of_injective Φ hΦ
    _ = p ^ ((n - k) * m) := by
        rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul]

end B0199.Cyclic
