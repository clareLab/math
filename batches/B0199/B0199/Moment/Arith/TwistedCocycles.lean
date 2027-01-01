module

public import B0199.Moment.Arith.ResidueCount
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField
open scoped Classical Pointwise

theorem encard_le_image_mul {α β : Type*} [AddGroup α] (f : α → β) (s H : Set α)
    (hH : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x - y ∈ H) :
    s.encard ≤ (f '' s).encard * H.encard := by
  choose! r hr using fun b (hb : b ∈ f '' s) => hb
  rw [← Set.encard_prod]
  refine Set.encard_le_encard_of_injOn (f := fun x => (f x, x - r (f x))) ?_ ?_
  · intro x hx
    have hb : f x ∈ f '' s := ⟨x, hx, rfl⟩
    exact ⟨hb, hH x hx _ (hr _ hb).1 (hr _ hb).2.symm⟩
  · intro x _ y _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    rw [h1] at h2
    exact sub_left_injective h2

theorem end_mul_apply {W : Type*} [AddCommMonoid W] (f g : AddMonoid.End W) (x : W) :
    (f * g) x = f (g x) := rfl

theorem add_one_pow_prime {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime) (hpR : (p : R) = 0)
    (Y : R) : (Y + 1) ^ p = Y ^ p + 1 := by
  rw [(Commute.one_right Y).add_pow, Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp [add_comm]
  · intro m hm hm0
    obtain ⟨k, hk⟩ := Nat.Prime.dvd_choose_self hp hm0 (Finset.mem_range.mp hm)
    rw [hk, Nat.cast_mul, hpR, zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr hp.pos) h

theorem natCast_end_eq_zero (p : ℕ) (W : Type*) [AddCommGroup W] [Module (ZMod p) W] :
    (p : AddMonoid.End W) = 0 := by
  ext w
  rw [AddMonoid.End.natCast_apply, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self,
    zero_smul]
  rfl

theorem twisted_one_eq_zero {G U : Type} [Group G] [AddCommGroup U] (A : G → AddMonoid.End U)
    (z : G → U) (hz : ∀ g h, z (g * h) = z g + A g (z h)) (hA1 : A 1 = 1) : z 1 = 0 := by
  have h := hz 1 1
  rw [one_mul, hA1] at h
  exact left_eq_add.mp h

theorem twisted_conj_eq_zero {G U : Type} [Group G] [AddCommGroup U] (A : G → AddMonoid.End U)
    (z : G → U) (hz : ∀ g h, z (g * h) = z g + A g (z h)) (hA1 : A 1 = 1) (w h : G)
    (hw : z w = 0) (hAw : A w = 1) : z (h * w * h⁻¹) = 0 := by
  rw [mul_assoc, hz, hz, hw, hAw, zero_add]
  change z h + A h (z h⁻¹) = 0
  rw [← hz, mul_inv_cancel, twisted_one_eq_zero A z hz hA1]

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

theorem twistedCocycles_bound (K : IntermediateField F L) [FiniteDimensional F K] [IsGalois F K]
    (hμ : ∃ ζ : L, IsPrimitiveRoot ζ p ∧ ζ ∈ K) (n : ℕ) (S : Finset (PrimeIdeal F))
    (Zb : AddMonoid.End (Fin n → ZMod p)) (hY : (Zb - 1) ^ p = 0) :
    ∃ A B : ℕ, ∀ (Ab : Gal(L/F) → AddMonoid.End (Fin n → ZMod p)) (a : Gal(L/F) → ℕ)
      (t : Finset (PrimeIdeal F)), Ab 1 = 1 → (∀ g ∈ K.fixingSubgroup, Ab g = Zb ^ a g) →
      (∀ q : PrimeIdeal F, q ∉ S → q ∉ t →
        ∀ g ∈ (primeAbove L q).inertia Gal(L/F), Ab g = 1) →
      {w : Gal(L/F) → (Fin n → ZMod p) | IsLocallyConstant w ∧
        (∀ g h, w (g * h) = w g + Ab g (w h)) ∧
        ∀ q : PrimeIdeal F, q ∉ S → q ∉ t →
          ∀ g ∈ (primeAbove L q).inertia Gal(L/F), w g = 0}.encard ≤ A * B ^ t.card := by
  have : NumberField K := NumberField.of_module_finite F K
  have hpos := (Fact.out : p.Prime).pos
  have hKL : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  obtain ⟨ζ, hζp, hζK⟩ := hμ
  have hμK : ∃ ζ' : K, IsPrimitiveRoot ζ' p :=
    ⟨⟨ζ, hζK⟩, IsPrimitiveRoot.of_map_of_injective (f := algebraMap K L) hζp
      (algebraMap K L).injective⟩
  set W := Fin n → ZMod p with hWdef
  set N := K.fixingSubgroup with hN
  have : Finite (Gal(L/F) ⧸ N) := Subgroup.quotient_finite_of_isOpen N K.fixingSubgroup_isOpen
  have : Fintype (Gal(L/F) ⧸ N) := Fintype.ofFinite _
  let Φ : Gal(L/K) → Gal(L/F) := fun σ => σ.restrictScalars F
  have hΦN : ∀ σ, Φ σ ∈ N := fun σ => (K.fixingSubgroupEquiv.symm σ).2
  have hΦc : Continuous Φ := continuous_restrictScalars K
  set c₀ := (powerClassSet p K ∅).ncard with hc₀
  set m := Fintype.card (Gal(L/F) ⧸ N) with hm
  set e := Module.finrank F K with he
  let A : ℕ := Fintype.card W ^ m * (c₀ ^ n * p ^ (e * n * S.card)) ^ p
  let B : ℕ := p ^ (e * n * p)
  refine ⟨A, B, fun Ab a t hA1 hAN hAI => ?_⟩
  set TK := B0198.Moment.Arith.primesAbove K (S ∪ t) with hTK
  set V := {ψ : PChar p K L | ∀ Q : PrimeIdeal K, Q ∉ TK →
    ∀ g ∈ (primeAbove L Q).inertia Gal(L/K), ψ.1 g = 1} with hV
  have hVle : V.encard ≤ ((c₀ * p ^ TK.card : ℕ) : ℕ∞) :=
    (encard_unramified_le hμK TK).trans (by exact_mod_cast ncard_powerClassSet_le TK)
  have hVfin : V.Finite := Set.finite_of_encard_le_coe hVle
  have hVn : V.ncard ≤ c₀ * p ^ TK.card := by
    have h := hVfin.cast_ncard_eq ▸ hVle
    exact_mod_cast h
  set Wc := {w : Gal(L/F) → W | IsLocallyConstant w ∧
    (∀ g h, w (g * h) = w g + Ab g (w h)) ∧
    ∀ q : PrimeIdeal F, q ∉ S → q ∉ t →
      ∀ g ∈ (primeAbove L q).inertia Gal(L/F), w g = 0} with hWc
  set C := {x : Gal(L/K) → W | IsLocallyConstant x ∧
    (∀ σ τ, x (σ * τ) = x σ + (Zb ^ a (Φ σ)) (x τ)) ∧
    ∀ Q : PrimeIdeal K, Q ∉ TK → ∀ g ∈ (primeAbove L Q).inertia Gal(L/K), x g = 0} with hC
  set H := {x : Gal(L/K) → W | IsLocallyConstant x ∧ (∀ σ τ, x (σ * τ) = x σ + x τ) ∧
    ∀ Q : PrimeIdeal K, Q ∉ TK → ∀ g ∈ (primeAbove L Q).inertia Gal(L/K), x g = 0} with hH
  set Y : AddMonoid.End W := Zb - 1 with hYdef
  have hZY : ∀ k, Commute Y (Zb ^ k) := fun k =>
    ((Commute.refl Zb).pow_right k).sub_left (Commute.one_left _)
  have hvan : ∀ w ∈ Wc, ∀ Q : PrimeIdeal K, Q ∉ TK →
      ∀ g ∈ (primeAbove L Q).inertia Gal(L/K), w (Φ g) = 0 := by
    intro w hw Q hQ g hg
    set q := B0198.Moment.Arith.primeBelow K Q with hq
    have hqst : q ∉ S ∪ t := fun h => hQ ((B0198.Moment.Arith.mem_primesAbove K _ Q).mpr h)
    have hqS : q ∉ S := fun h => hqst (Finset.mem_union_left _ h)
    have hqt : q ∉ t := fun h => hqst (Finset.mem_union_right _ h)
    obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) Q
    have : (primeAbove L Q).LiesOver q.asIdeal := Ideal.LiesOver.trans _ Q.asIdeal _
    obtain ⟨hP₀, hlies₀⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
    obtain ⟨h, hh⟩ := B0198.RamifiedCharacters.absolute_prime_conjugacy F L q
      (primeAbove L q) (primeAbove L Q) hP₀ hlies₀ hP inferInstance
    have hgI : Φ g ∈ (primeAbove L Q).inertia Gal(L/F) := by
      rw [Ideal.mem_inertia] at hg ⊢
      exact fun x => hg x
    rw [← hh] at hgI
    have hx := inv_mul_mul_mem_inertia _ h (Φ g) hgI
    have e := twisted_conj_eq_zero Ab w hw.2.1 hA1 _ h (hw.2.2 q hqS hqt _ hx)
      (hAI q hqS hqt _ hx)
    rw [show h * (h⁻¹ * Φ g * h) * h⁻¹ = Φ g by group] at e
    exact e
  have hS0 : ∀ w ∈ Wc, (fun σ => w (Φ σ)) ∈ C := by
    intro w hw
    refine ⟨hw.1.comp_continuous hΦc, fun σ τ => ?_, hvan w hw⟩
    show w (Φ σ * Φ τ) = w (Φ σ) + (Zb ^ a (Φ σ)) (w (Φ τ))
    rw [hw.2.1, hAN _ (hΦN σ)]
  have hCY : ∀ x ∈ C, (fun σ => Y (x σ)) ∈ C := by
    intro x hx
    refine ⟨hx.1.comp Y, fun σ τ => ?_, fun Q hQ g hg => ?_⟩
    · show Y (x (σ * τ)) = Y (x σ) + (Zb ^ a (Φ σ)) (Y (x τ))
      rw [hx.2.1, map_add, ← end_mul_apply, (hZY _).eq, end_mul_apply]
    · show Y (x g) = 0
      rw [hx.2.2 Q hQ g hg, map_zero]
  have hfib : ∀ x ∈ C, ∀ y ∈ C, (fun σ => Y (x σ)) = (fun σ => Y (y σ)) → x - y ∈ H := by
    intro x hx y hy hxy
    have hker : ∀ σ, Y (x σ - y σ) = 0 := by
      intro σ
      rw [map_sub, sub_eq_zero]
      exact congrFun hxy σ
    have hfix : ∀ k σ, (Zb ^ k) (x σ - y σ) = x σ - y σ := by
      intro k σ
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ, end_mul_apply]
        have h1 : Zb (x σ - y σ) = x σ - y σ := by
          have h2 : Zb (x σ - y σ) - (x σ - y σ) = 0 := hker σ
          exact sub_eq_zero.mp h2
        rw [h1, ih]
    refine ⟨hx.1.comp₂ hy.1 fun u v => u - v, fun σ τ => ?_, fun Q hQ g hg => ?_⟩
    · show x (σ * τ) - y (σ * τ) = (x σ - y σ) + (x τ - y τ)
      rw [hx.2.1, hy.2.1, ← hfix (a (Φ σ)) τ, map_sub]
      abel
    · show x g - y g = 0
      rw [hx.2.2 Q hQ g hg, hy.2.2 Q hQ g hg, sub_self]
  set S0 := (fun w : Gal(L/F) → W => fun σ => w (Φ σ)) '' Wc with hS0def
  have hSk : ∀ k, (fun x : Gal(L/K) → W => fun σ => (Y ^ k) (x σ)) '' S0 ⊆ C := by
    intro k
    induction k with
    | zero =>
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact hS0 w hw
    | succ k ih =>
      rintro _ ⟨x, hx, rfl⟩
      have hx' := ih ⟨x, hx, rfl⟩
      have e := hCY _ hx'
      convert e using 2 with σ
      beta_reduce
      rw [pow_succ', end_mul_apply]
  have hstep : ∀ k, S0.encard ≤
      ((fun x : Gal(L/K) → W => fun σ => (Y ^ k) (x σ)) '' S0).encard * H.encard ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero (Set.encard H), mul_one]
      refine Set.encard_le_encard ?_
      intro x hx
      refine ⟨x, hx, ?_⟩
      funext σ
      rw [pow_zero]
      rfl
    | succ k ih =>
      refine ih.trans ?_
      set Sk := (fun x : Gal(L/K) → W => fun σ => (Y ^ k) (x σ)) '' S0 with hSkdef
      have himg : (fun x : Gal(L/K) → W => fun σ => Y (x σ)) '' Sk =
          (fun x : Gal(L/K) → W => fun σ => (Y ^ (k + 1)) (x σ)) '' S0 := by
        rw [hSkdef, Set.image_image]
        congr 1
        funext x σ
        rw [pow_succ', end_mul_apply]
      have h1 := encard_le_image_mul (fun x : Gal(L/K) → W => fun σ => Y (x σ)) Sk H
        fun x hx y hy hxy => hfib x (hSk k hx) y (hSk k hy) hxy
      rw [himg] at h1
      calc _ ≤ _ * H.encard * H.encard ^ k := mul_le_mul' h1 le_rfl
        _ = _ := by rw [mul_assoc, ← pow_succ']
  have hYp : Y ^ p = 0 := hY
  have hSp : ((fun x : Gal(L/K) → W => fun σ => (Y ^ p) (x σ)) '' S0).encard ≤ 1 := by
    refine (Set.encard_le_encard (t := {0}) ?_).trans (by simp)
    rintro _ ⟨x, -, rfl⟩
    funext σ
    rw [hYp]
    rfl
  have hHle : H.encard ≤ ((c₀ * p ^ TK.card) ^ n : ℕ) := by
    set Vf := (hVfin.image fun ψ : PChar p K L =>
      (ψ.1 : Gal(L/K) → Multiplicative (ZMod p))).toFinset with hVf
    let Ψ : (Gal(L/K) → W) → (Fin n → Gal(L/K) → Multiplicative (ZMod p)) :=
      fun x i σ => Multiplicative.ofAdd (x σ i)
    have hmaps : ∀ x ∈ H, Ψ x ∈ (Fintype.piFinset fun _ : Fin n => Vf : Set _) := by
      intro x hx
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      let φi : Gal(L/K) →* Multiplicative (ZMod p) :=
        { toFun := fun σ => Multiplicative.ofAdd (x σ i)
          map_one' := by
            show Multiplicative.ofAdd (x 1 i) = 1
            have h1 : x 1 = 0 := by
              have h := hx.2.1 1 1
              rw [one_mul] at h
              exact left_eq_add.mp h
            rw [h1]
            rfl
          map_mul' := fun σ τ => by
            show Multiplicative.ofAdd (x (σ * τ) i) =
              Multiplicative.ofAdd (x σ i) * Multiplicative.ofAdd (x τ i)
            rw [hx.2.1]
            rfl }
      let ψ : PChar p K L := ⟨φi, (hx.1.comp fun u => u i).comp Multiplicative.ofAdd⟩
      have hψV : ψ ∈ V := by
        intro Q hQ g hg
        show Multiplicative.ofAdd (x g i) = 1
        rw [hx.2.2 Q hQ g hg]
        rfl
      rw [hVf, Set.Finite.mem_toFinset]
      exact ⟨ψ, hψV, rfl⟩
    have hinj : Set.InjOn Ψ H := by
      intro x _ y _ he
      funext σ i
      have := congrFun (congrFun he i) σ
      simpa [Ψ] using this
    have hle := Set.encard_le_encard_of_injOn (f := Ψ)
      (t := ((Fintype.piFinset fun _ : Fin n => Vf : Finset _) : Set _))
      (fun x hx => hmaps x hx) hinj
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    refine hle.trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hVf' : Vf.card ≤ c₀ * p ^ TK.card := by
      rw [hVf, ← Set.ncard_eq_toFinset_card _ (hVfin.image _)]
      exact (Set.ncard_image_le hVfin).trans hVn
    exact_mod_cast Nat.pow_le_pow_left hVf' n
  have hres : Wc.encard ≤ (Fintype.card W ^ m : ℕ) * S0.encard := by
    let Ψ : (Gal(L/F) → W) → (Gal(L/F) ⧸ N → W) × (Gal(L/K) → W) :=
      fun w => (fun c => w c.out, fun σ => w (Φ σ))
    have hinj : Set.InjOn Ψ Wc := by
      intro w₁ hw₁ w₂ hw₂ he
      simp only [Ψ, Prod.mk.injEq] at he
      obtain ⟨h1, h2⟩ := he
      have hNeq : ∀ g ∈ N, w₁ g = w₂ g := by
        intro g hg
        have hg' : Φ (K.fixingSubgroupEquiv ⟨g, hg⟩) = g := AlgEquiv.ext fun x => rfl
        rw [← hg']
        exact congrFun h2 _
      funext g
      set c : Gal(L/F) ⧸ N := QuotientGroup.mk g with hcdef
      have hn : c.out⁻¹ * g ∈ N := QuotientGroup.eq.mp ((QuotientGroup.out_eq' c).trans hcdef)
      have hc : w₁ c.out = w₂ c.out := congrFun h1 c
      have hg : g = c.out * (c.out⁻¹ * g) := by group
      rw [hg, hw₁.2.1, hw₂.2.1, hc, hNeq _ hn]
    have hle := Set.encard_le_encard_of_injOn (f := Ψ) (t := Set.univ ×ˢ S0)
      (fun w hw => ⟨Set.mem_univ _, ⟨w, hw, rfl⟩⟩) hinj
    rw [Set.encard_prod, Set.encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fun] at hle
    exact_mod_cast hle
  have hTKc : TK.card ≤ e * (S.card + t.card) :=
    (B0198.Moment.Arith.card_primesAbove_le K (S ∪ t)).trans
      (Nat.mul_le_mul_left _ (Finset.card_union_le S t))
  have hlast : Fintype.card W ^ m * ((c₀ * p ^ TK.card) ^ n) ^ p ≤ A * B ^ t.card := by
    have h3 : (c₀ * p ^ TK.card) ^ n ≤ c₀ ^ n * p ^ (e * n * S.card) * p ^ (e * n * t.card) := by
      rw [mul_pow, mul_assoc, ← pow_add, ← pow_mul]
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos ?_)
      calc TK.card * n ≤ e * (S.card + t.card) * n := Nat.mul_le_mul_right n hTKc
        _ = e * n * S.card + e * n * t.card := by ring
    calc Fintype.card W ^ m * ((c₀ * p ^ TK.card) ^ n) ^ p
        ≤ Fintype.card W ^ m * (c₀ ^ n * p ^ (e * n * S.card) * p ^ (e * n * t.card)) ^ p :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 p)
      _ = A * B ^ t.card := by
          simp only [A, B]
          ring
  calc Wc.encard ≤ (Fintype.card W ^ m : ℕ) * S0.encard := hres
    _ ≤ (Fintype.card W ^ m : ℕ) * (1 * H.encard ^ p) :=
        mul_le_mul' le_rfl ((hstep p).trans (mul_le_mul' hSp le_rfl))
    _ ≤ (Fintype.card W ^ m : ℕ) * (((c₀ * p ^ TK.card) ^ n : ℕ) : ℕ∞) ^ p := by
        rw [one_mul]
        exact mul_le_mul' le_rfl (pow_le_pow_left' hHle p)
    _ = ((Fintype.card W ^ m * ((c₀ * p ^ TK.card) ^ n) ^ p : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((A * B ^ t.card : ℕ) : ℕ∞) := by exact_mod_cast hlast
    _ = _ := by push_cast; rfl

end B0199.Moment.Arith
