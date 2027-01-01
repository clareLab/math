module

public import B0199.Moment.Cube.TwistedResidue
public import B0199.Moment.Cube.SeparatingSet
public import B0198.RamifiedCharacters.Arithmetic.DecompositionByFrobenius

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Topology Filter
open scoped Pointwise

variable {D : Datum}

def trivialChar (D : Datum) : PChar D.p D.F D.L := ⟨1, by exact IsLocallyConstant.const 1⟩

variable (T : Set (SpaceP D.p D.n))

theorem residueAct_eq_twistedAct (k : ℕ) (g : Gal(D.L/D.F)) (x : Residue D T k) :
    residueAct D T k g x = twistedAct D T k (trivialChar D) g x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [twistedAct_mk]
  change Submodule.Quotient.mk (latEnd D T (D.ρ g) (lat_rho D T g) y) = _
  congr 1
  apply Subtype.ext
  change D.ρ g (y : SpaceP D.p D.n) = twistP D.p D.ρ D.Z (trivialChar D).1 g y
  simp [twistP, trivialChar]

def residueZ (k : ℕ) : AddMonoid.End (Residue D T k) :=
  (residueEnd D T k (latEnd D T D.Z (lat_Z D T))
    (latEnd_commute D T _ _ ((Commute.refl D.Z).sub_right (Commute.one_right D.Z)))).toAddMonoidHom

theorem residueZ_pow_mk (k a : ℕ) (y : Lat D T) :
    (residueZ T k ^ a) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨(D.Z ^ a) (y : SpaceP D.p D.n), lat_Z_pow D T a y y.2⟩ := by
  rw [AddMonoid.End.coe_pow]
  induction a with
  | zero =>
    rw [Function.iterate_zero_apply]
    congr 1
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    apply Subtype.ext
    change D.Z ((D.Z ^ a) (y : SpaceP D.p D.n)) = (D.Z ^ (a + 1)) y
    rw [pow_succ', mul_apply_eq_comp]

def localRho (k : ℕ) (v : Place D.F) : decomposition D.L v →* AddMonoid.End (Residue D T k) where
  toFun g := (residueAct D T k g.1).toAddMonoidHom
  map_one' := AddMonoidHom.ext fun x => by
    change residueAct D T k 1 x = x
    rw [residueAct_eq_twistedAct, twistedAct_one']
  map_mul' g h := AddMonoidHom.ext fun x => by
    change residueAct D T k (g.1 * h.1) x = residueAct D T k g.1 (residueAct D T k h.1 x)
    rw [residueAct_eq_twistedAct, residueAct_eq_twistedAct, residueAct_eq_twistedAct,
      twistedAct_mul]

def localChar (χ : PChar D.p D.F D.L) (v : Place D.F) :
    decomposition D.L v →* Multiplicative (ZMod D.p) :=
  χ.1.comp (decomposition D.L v).subtype

theorem localTwist_apply (k : ℕ) (χ : PChar D.p D.F D.L) (v : Place D.F)
    (g : decomposition D.L v) (x : Residue D T k) :
    (residueZ T k ^ (Multiplicative.toAdd (localChar χ v g)).val * localRho T k v g) x =
      twistedAct D T k χ g.1 x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (residueZ T k ^ (Multiplicative.toAdd (χ.1 g.1)).val)
    (Submodule.Quotient.mk (latEnd D T (D.ρ g.1) (lat_rho D T g.1) y)) = _
  rw [residueZ_pow_mk, twistedAct_mk]
  rfl

variable {T}

theorem localCocycle_finite (hloc : Arith.LocalCocycleFiniteness)
    (hstab : IsStableLatticeP D.p D.ρ D.Z T) (k : ℕ) (v : Place D.F) :
    ∃ N : ℕ, ∀ χ : PChar D.p D.F D.L,
      {z : decomposition D.L v → Residue D T k | IsLocallyConstant z ∧ ∀ g h,
        z (g * h) = z g + twistedAct D T k χ (g : Gal(D.L/D.F)) (z h)}.encard ≤ N := by
  have := residue_finite hstab k
  have hcard : ∃ e : ℕ, Nat.card (Residue D T k) = D.p ^ e := by
    have hP : IsAddPGroup D.p (Residue D T k) := fun x => ⟨k, residue_pow_nsmul_eq_zero k x⟩
    obtain ⟨n, hn⟩ := isAddPGroup_iff_card_dvd_pow.mp hP
    obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow (Fact.out : D.p.Prime)).mp hn
    exact ⟨e, he⟩
  have hlc : ∀ x : Residue D T k, IsLocallyConstant fun g => localRho T k v g x := by
    intro x
    refine IsLocallyConstant.iff_isOpen_fiber.mpr fun x' => ?_
    have e : (fun g : decomposition D.L v => localRho T k v g x) ⁻¹' {x'} =
        Subtype.val ⁻¹' {g : Gal(D.L/D.F) | twistedAct D T k (trivialChar D) g x = x'} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact Iff.of_eq (congrArg (· = x') (residueAct_eq_twistedAct T k g.1 x))
    rw [e]
    exact (isOpen_setOf_twistedAct_eq hstab k (trivialChar D) x x').preimage
      continuous_subtype_val
  have hcomm : ∀ g, residueZ T k * localRho T k v g = localRho T k v g * residueZ T k := by
    intro g
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    apply Subtype.ext
    exact congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f (y : SpaceP D.p D.n))
      (show Commute D.Z (D.ρ g.1) from D.commute g.1).eq
  have hZp : residueZ T k ^ D.p = 1 := by
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change (residueZ T k ^ D.p) (Submodule.Quotient.mk y) = Submodule.Quotient.mk y
    rw [residueZ_pow_mk]
    congr 1
    apply Subtype.ext
    change (D.Z ^ D.p) (y : SpaceP D.p D.n) = y
    rw [Z_pow_p]
    rfl
  obtain ⟨N, hN⟩ := hloc D v (Residue D T k) (localRho T k v) (residueZ T k) hcard hlc hcomm hZp
  refine ⟨N, fun χ => ?_⟩
  refine le_trans (Set.encard_le_encard ?_)
    (hN (localChar χ v) (χ.2.comp_continuous continuous_subtype_val))
  intro z hz
  refine ⟨hz.1, fun g h => ?_⟩
  rw [hz.2 g h, localTwist_apply]

theorem eq_on_decomposition (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec)
    (hstab : IsStableLatticeP D.p D.ρ D.Z T) {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D)
    (k : ℕ) (χ : PChar D.p D.F D.L) (θ θ' : Gal(D.L/D.F) → Residue D T k)
    (hθ : IsLocallyConstant θ) (hθ' : IsLocallyConstant θ')
    (hc : ∀ g h, θ (g * h) = θ g + twistedAct D T k χ g (θ h))
    (hc' : ∀ g h, θ' (g * h) = θ' g + twistedAct D T k χ g (θ' h))
    (hτ : θ (selTau D q) = θ' (selTau D q)) (hφ : θ (selPhi D q) = θ' (selPhi D q)) :
    ∀ g ∈ decomposition D.L (.inl q), θ g = θ' g := by
  have hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal := fun h => hq ((hS D).2.1 q h)
  have hqS : q ∉ D.S := fun h => hq ((hS D).1 h)
  let _ := twistedAction T k χ
  have := residue_finite hstab k
  let δ : Gal(D.L/D.F) → Residue D T k := fun g => θ g - θ' g
  have hδc : ∀ g h, δ (g * h) = δ g + g • δ h := by
    intro g h
    change θ (g * h) - θ' (g * h) = θ g - θ' g + twistedAct D T k χ g (θ h - θ' h)
    rw [hc, hc', map_sub]
    abel
  have hδl : IsLocallyConstant δ := IsLocallyConstant.comp₂ hθ hθ' fun a b => a - b
  obtain ⟨-, -, hfrob, hT'⟩ := hT D q hpq
  have hin : ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), δ g = 0 :=
    (hT' (Residue D T k) (fun x => ⟨k, residue_pow_nsmul_eq_zero k x⟩)
      (fun x => isOpen_setOf_twistedAct_eq hstab k χ x x)
      (fun g hg => ⟨1, fun x => by rw [pow_one]; exact twistedAct_pow_p hqS hg k χ x⟩)
      δ hδl hδc (sub_eq_zero.mpr hτ)).1
  have h1 : δ 1 = 0 := by
    have h := hδc 1 1
    rw [mul_one, one_smul] at h
    simpa using h
  let K : Subgroup Gal(D.L/D.F) :=
    { carrier := {g | δ g = 0}
      mul_mem' := fun {a b} ha hb => by
        change δ (a * b) = 0
        rw [hδc, show δ a = 0 from ha, show δ b = 0 from hb, smul_zero, add_zero]
      one_mem' := h1
      inv_mem' := fun {a} ha => by
        change δ a⁻¹ = 0
        have h := hδc a a⁻¹
        rw [mul_inv_cancel, h1, show δ a = 0 from ha, zero_add] at h
        exact (smul_eq_zero_iff_eq a).mp h.symm }
  have hK : IsClosed (K : Set Gal(D.L/D.F)) := hδl.isClosed_fiber 0
  have hφK : selPhi D q ∈ K := sub_eq_zero.mpr hφ
  have hcl : B0198.RamifiedCharacters.procyclicSubgroup (selPhi D q) ≤ K :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr hφK) hK
  intro g hg
  obtain ⟨hprime, hlies⟩ := primeAbove_spec (L := D.L) q
  obtain ⟨s, hs, t, ht, rfl⟩ :=
    (B0198.RamifiedCharacters.decomposition_by_frobenius D.F D.L q (primeAbove D.L q) hprime
      hlies (selPhi D q) hfrob g).mp (MulAction.mem_stabilizer_iff.mp hg)
  have h0 : δ (s * t) = 0 := by
    rw [hδc, hin s hs, show δ t = 0 from hcl ht, smul_zero, add_zero]
  exact sub_eq_zero.mp h0

open scoped Classical in
def oldPlaces (D : Datum) : Finset (Place D.F) :=
  (enlargedSet D).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

open scoped Classical in
theorem mem_oldPlaces {v : Place D.F} (hv : IsOld (enlargedSet D) v) : v ∈ oldPlaces D := by
  rcases v with q | w
  · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (show q ∈ enlargedSet D from hv))
  · exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ (Finset.mem_univ w))

open scoped Classical in
theorem isOld_of_mem_oldPlaces {v : Place D.F} (hv : v ∈ oldPlaces D) :
    IsOld (enlargedSet D) v := by
  rcases v with q | w
  · rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨q', hq', e⟩ := Finset.mem_map.mp h
      cases e
      exact hq'
    · obtain ⟨w', -, e⟩ := Finset.mem_map.mp h
      cases e
  · trivial

variable {d : LowDatum D} {m : ℕ}

theorem strictLabel_old (fr : Shape D d m) (k : ℕ) (x : ActiveTuple m D.F)
    (θ : Gal(D.L/D.F) → Residue D d.lattice k) {v : Place D.F} (hv : IsOld (enlargedSet D) v)
    (g : decomposition D.L v) : (fr.strictLabel k x θ).2.1 v g = θ g.1 := by
  simp only [Shape.strictLabel]
  exact ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hv))

theorem strictLabel_inactive (fr : Shape D d m) (k : ℕ) (x : ActiveTuple m D.F)
    (θ : Gal(D.L/D.F) → Residue D d.lattice k) {q : PrimeIdeal D.F} (hq : q ∈ fr.inactive)
    (g : decomposition D.L (.inl q)) : (fr.strictLabel k x θ).2.1 (.inl q) g = θ g.1 := by
  simp only [Shape.strictLabel]
  exact ite_eq_left_of_eq_true _ _ (eq_true (Or.inr ⟨q, hq, rfl⟩))

theorem strictLabel_other (fr : Shape D d m) (k : ℕ) (x : ActiveTuple m D.F)
    (θ : Gal(D.L/D.F) → Residue D d.lattice k) {v : Place D.F}
    (hv : ¬ (IsOld (enlargedSet D) v ∨ ∃ q ∈ fr.inactive, v = .inl q))
    (g : decomposition D.L v) : (fr.strictLabel k x θ).2.1 v g = 0 := by
  simp only [Shape.strictLabel]
  exact ite_eq_right_of_eq_false _ _ (eq_false hv)

open scoped Classical in
def Shape.valueAt (fr : Shape D d m) (k : ℕ) (ℓ : fr.StrictLabel k)
    (σ : PrimeIdeal D.F → Gal(D.L/D.F)) (w : ↥fr.inactive) : Residue D d.lattice k :=
  if h : σ w.1 ∈ decomposition D.L (.inl w.1) then ℓ.2.1 (.inl w.1) ⟨_, h⟩ else 0

theorem valueAt_strictLabel (fr : Shape D d m) (k : ℕ) (x : ActiveTuple m D.F)
    (θ : Gal(D.L/D.F) → Residue D d.lattice k) (σ : PrimeIdeal D.F → Gal(D.L/D.F))
    (w : ↥fr.inactive) (h : σ w.1 ∈ decomposition D.L (.inl w.1)) :
    fr.valueAt k (fr.strictLabel k x θ) σ w = θ (σ w.1) := by
  rw [Shape.valueAt, dite_eq_left_of_eq_true (eq_true h), strictLabel_inactive fr k x θ w.2]

theorem strictLabelCount_of (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec)
    (hL : Main.LowLatticesSpec) (hloc : Arith.LocalCocycleFiniteness)
    (hsep : SeparatingSetSpec) : StrictLabelCount := by
  intro D d m k
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have := residue_finite hstab k
  obtain ⟨C₀, hC₀⟩ := hsep D d
  choose N hN using localCocycle_finite hloc hstab k
  set B := Nat.card (Residue D d.lattice k) with hB
  have hB1 : 0 < B := Nat.card_pos
  set P := ∏ v : ↥(oldPlaces D), (N v.1 + 1) with hP
  have hP1 : 1 ≤ P :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => Nat.succ_ne_zero _)
  refine ⟨B ^ C₀ * B ^ Fintype.card (Position m) * P * B ^ 2, fun fr x hadm => ?_⟩
  let χ := fr.twistAt x
  let Loc : (v : ↥(oldPlaces D)) → Set (decomposition D.L v.1 → Residue D d.lattice k) :=
    fun v => {z | IsLocallyConstant z ∧ ∀ g h,
      z (g * h) = z g + twistedAct D d.lattice k χ (g : Gal(D.L/D.F)) (z h)}
  have hLocf : ∀ v, (Loc v).Finite ∧ (Loc v).ncard ≤ N v.1 := fun v =>
    Set.encard_le_coe_iff_finite_ncard_le.mp (hN v.1 χ)
  have : ∀ v, Finite ↥(Loc v) := fun v => (hLocf v).1.to_subtype
  have hmemLoc : ∀ θ ∈ representatives D d.lattice k χ, ∀ v : ↥(oldPlaces D),
      (fun g => (fr.strictLabel k x θ).2.1 v.1 g) ∈ Loc v := by
    intro θ hθ v
    have e : (fun g => (fr.strictLabel k x θ).2.1 v.1 g) = fun g => θ g.1 :=
      funext fun g => strictLabel_old fr k x θ (isOld_of_mem_oldPlaces v.2) g
    rw [e]
    exact ⟨hθ.1.comp_continuous continuous_subtype_val, fun g h => hθ.2.1 g.1 h.1⟩
  let n := {ℓ | ∃ θ ∈ representatives D d.lattice k χ, fr.strictLabel k x θ = ℓ}
  let Tgt := (↥fr.separators → Residue D d.lattice k) × (Position m → Residue D d.lattice k) ×
    ((v : ↥(oldPlaces D)) → ↥(Loc v)) ×
    (↥fr.inactive → Residue D d.lattice k × Residue D d.lattice k)
  let Φ : ↥n → Tgt := fun ℓ => (ℓ.1.1, ℓ.1.2.2, fun v => ⟨fun g => ℓ.1.2.1 v.1 g, by
      obtain ⟨θ, hθ, e⟩ := ℓ.2
      rw [← e]
      exact hmemLoc θ hθ v⟩,
    fun w => (fr.valueAt k ℓ.1 (selTau D) w, fr.valueAt k ℓ.1 (selPhi D) w))
  have hΦ : Function.Injective Φ := by
    rintro ⟨_, θ, hθ, rfl⟩ ⟨_, θ', hθ', rfl⟩ h
    apply Subtype.ext
    have h1 : (fr.strictLabel k x θ).1 = (fr.strictLabel k x θ').1 :=
      congrArg (fun t : Tgt => t.1) h
    have h2 : (fr.strictLabel k x θ).2.2 = (fr.strictLabel k x θ').2.2 :=
      congrArg (fun t : Tgt => t.2.1) h
    have h3 : ∀ v : ↥(oldPlaces D), (fun g => (fr.strictLabel k x θ).2.1 v.1 g) =
        fun g => (fr.strictLabel k x θ').2.1 v.1 g := fun v =>
      congrArg Subtype.val (congrFun (congrArg (fun t : Tgt => t.2.2.1) h) v)
    have h4 : ∀ w, fr.valueAt k (fr.strictLabel k x θ) (selTau D) w =
        fr.valueAt k (fr.strictLabel k x θ') (selTau D) w ∧
        fr.valueAt k (fr.strictLabel k x θ) (selPhi D) w =
        fr.valueAt k (fr.strictLabel k x θ') (selPhi D) w := fun w =>
      Prod.ext_iff.mp (congrFun (congrArg (fun t : Tgt => t.2.2.2) h) w)
    refine Prod.ext h1 (Prod.ext ?_ h2)
    funext v g
    by_cases hv : IsOld (enlargedSet D) v
    · exact congrFun (h3 ⟨v, mem_oldPlaces hv⟩) g
    by_cases hw : ∃ q ∈ fr.inactive, v = .inl q
    · obtain ⟨q, hq, rfl⟩ := hw
      have hqS : q ∉ enlargedSet D := by
        have hsupp : q ∈ supportSet D.p D.L (enlargedSet D) fr.base := by
          rw [hadm.2.2.2]
          exact hq
        exact hsupp.1
      have hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal := fun h => hqS ((hS D).2.1 q h)
      obtain ⟨⟨hτin, -⟩, hφd, -, -⟩ := hT D q hpq
      have hτd : selTau D q ∈ decomposition D.L (.inl q) := inertia_le_decomposition q hτin
      have hτ := (h4 ⟨q, hq⟩).1
      have hφ := (h4 ⟨q, hq⟩).2
      rw [valueAt_strictLabel fr k x θ (selTau D) ⟨q, hq⟩ hτd,
        valueAt_strictLabel fr k x θ' (selTau D) ⟨q, hq⟩ hτd] at hτ
      rw [valueAt_strictLabel fr k x θ (selPhi D) ⟨q, hq⟩ hφd,
        valueAt_strictLabel fr k x θ' (selPhi D) ⟨q, hq⟩ hφd] at hφ
      rw [strictLabel_inactive fr k x θ hq, strictLabel_inactive fr k x θ' hq]
      exact eq_on_decomposition hT hS hstab hqS k χ θ θ' hθ.1 hθ'.1 hθ.2.1 hθ'.2.1 hτ hφ g.1 g.2
    · rw [strictLabel_other fr k x θ (not_or.mpr ⟨hv, hw⟩),
        strictLabel_other fr k x θ' (not_or.mpr ⟨hv, hw⟩)]
  have hfin : Finite ↥n := Finite.of_injective Φ hΦ
  refine ⟨Set.finite_coe_iff.mp hfin, ?_⟩
  have hsepc : fr.separators.card ≤ C₀ * (1 + fr.inactive.card) := (hC₀ fr.inactive).2
  have hLoc : ∏ v : ↥(oldPlaces D), Nat.card ↥(Loc v) ≤ P :=
    Finset.prod_le_prod fun v _ => by
      rw [Nat.card_coe_set_eq]
      exact (hLocf v).2.trans (Nat.le_succ _)
  have hcard : Nat.card Tgt = B ^ fr.separators.card * (B ^ Fintype.card (Position m) *
      ((∏ v : ↥(oldPlaces D), Nat.card ↥(Loc v)) * (B * B) ^ fr.inactive.card)) := by
    simp only [Tgt, Nat.card_prod, Nat.card_fun, Nat.card_pi, Nat.card_eq_fintype_card,
      Fintype.card_coe, hB]
  set r := fr.inactive.card
  have e1 : B ^ fr.separators.card ≤ (B ^ C₀) ^ (1 + r) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hB1 hsepc
  have e2 : B ^ Fintype.card (Position m) ≤ (B ^ Fintype.card (Position m)) ^ (1 + r) :=
    le_self_pow (Nat.one_le_pow _ _ hB1) (by omega)
  have e3 : ∏ v : ↥(oldPlaces D), Nat.card ↥(Loc v) ≤ P ^ (1 + r) :=
    hLoc.trans (le_self_pow hP1 (by omega))
  have e4 : (B * B) ^ r ≤ (B ^ 2) ^ (1 + r) := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (Nat.pow_pos hB1) (by omega)
  calc n.ncard = Nat.card ↥n := (Nat.card_coe_set_eq n).symm
    _ ≤ Nat.card Tgt := Nat.card_le_card_of_injective Φ hΦ
    _ ≤ (B ^ C₀) ^ (1 + r) * ((B ^ Fintype.card (Position m)) ^ (1 + r) *
        (P ^ (1 + r) * (B ^ 2) ^ (1 + r))) := by
      rw [hcard]
      exact Nat.mul_le_mul e1 (Nat.mul_le_mul e2 (Nat.mul_le_mul e3 e4))
    _ = (B ^ C₀ * B ^ Fintype.card (Position m) * P * B ^ 2) ^ (1 + r) := by
      rw [mul_pow, mul_pow, mul_pow]
      ring

end B0199.Moment.Cube
