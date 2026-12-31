module

public import B0198.Moment.Cube.StrictLabels
public import B0198.Moment.Cube.ResidueKernel
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Nat.Factors

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum} {T : Set (Space D.n)}

theorem scaled_antitone {j l : ℕ} (h : l ≤ j) : scaled D T j ≤ scaled D T l := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hx
  refine AddSubgroup.mem_map.mpr ⟨2 ^ (j - l) • w, AddSubgroup.nsmul_mem _ hw _, ?_⟩
  simp only [nsmulAddMonoidHom_apply]
  rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' h]

theorem toResidue_eq_of_le {j l : ℕ} (h : l ≤ j) {y z : Lat D T}
    (e : toResidue D T j y = toResidue D T j z) : toResidue D T l y = toResidue D T l z := by
  unfold toResidue at e ⊢
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at e ⊢
  exact scaled_antitone h e

theorem residueMap_spec (j l : ℕ) (x : Residue D T j) :
    ∃ z : Lat D T, x = toResidue D T j z ∧ residueMap D T j l x = toResidue D T l z := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact Classical.epsilon_spec (p := fun x' => ∃ z : Lat D T,
    (QuotientAddGroup.mk y : Residue D T j) = toResidue D T j z ∧ x' = toResidue D T l z)
    ⟨_, y, rfl, rfl⟩

theorem residueMap_mk {j l : ℕ} (h : l ≤ j) (y : Lat D T) :
    residueMap D T j l (toResidue D T j y) = toResidue D T l y := by
  obtain ⟨z, hz, e⟩ := residueMap_spec j l (toResidue D T j y)
  rw [e]
  exact (toResidue_eq_of_le h hz).symm

theorem residueMap_sub {j l : ℕ} (h : l ≤ j) (x x' : Residue D T j) :
    residueMap D T j l (x - x') = residueMap D T j l x - residueMap D T j l x' := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y', rfl⟩ := QuotientAddGroup.mk_surjective x'
  rw [← QuotientAddGroup.mk_sub]
  change residueMap D T j l (toResidue D T j (y - y')) =
    residueMap D T j l (toResidue D T j y) - residueMap D T j l (toResidue D T j y')
  rw [residueMap_mk h, residueMap_mk h, residueMap_mk h]
  exact QuotientAddGroup.mk_sub _ _ _

theorem residueMap_zero {j l : ℕ} (h : l ≤ j) : residueMap D T j l 0 = 0 := by
  have := residueMap_sub (T := T) h 0 0
  rwa [sub_self, sub_self] at this

theorem residueMap_add {j l : ℕ} (h : l ≤ j) (x x' : Residue D T j) :
    residueMap D T j l (x + x') = residueMap D T j l x + residueMap D T j l x' := by
  have e : x + x' = x - (0 - x') := by abel
  rw [e, residueMap_sub h, residueMap_sub h, residueMap_zero h]
  abel

theorem residueMap_injective {j l : ℕ} (h : j ≤ l) :
    Function.Injective (residueMap D T j l) := by
  intro x x' e
  obtain ⟨z, hz, ez⟩ := residueMap_spec (T := T) j l x
  obtain ⟨z', hz', ez'⟩ := residueMap_spec (T := T) j l x'
  rw [ez, ez'] at e
  rw [hz, hz']
  exact toResidue_eq_of_le h e

theorem residue_finite_succ (hT : IsStableLattice D.ρ T) :
    ∀ m : ℕ, Finite (Residue D T (m + 1))
  | 0 => residue_finite hT
  | m + 1 => by
    have := residue_finite_succ hT m
    have := residue_finite hT
    have hsurj : Function.Surjective (reduction (D := D) (T := T) (m + 1)) := by
      intro x
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨toResidue D T (m + 2) y, rfl⟩
    let s := Function.surjInv hsurj
    let φ : Residue D T (m + 2) → Residue D T 1 × Residue D T (m + 1) := fun x =>
      (reduction (m + 1) x, Function.invFun (doubling (m + 1)) (x - s (reduction (m + 1) x)))
    have hdec : ∀ x, doubling (m + 1) (Function.invFun (doubling (D := D) (T := T) (m + 1))
        (x - s (reduction (m + 1) x))) = x - s (reduction (m + 1) x) := by
      intro x
      apply Function.invFun_eq
      apply exists_doubling_of_reduction
      rw [map_sub, Function.surjInv_eq hsurj, sub_self]
    refine Finite.of_injective φ fun x x' h => ?_
    have h1 : reduction (m + 1) x = reduction (m + 1) x' := congrArg Prod.fst h
    have h2 := congrArg (doubling (m + 1)) (congrArg Prod.snd h)
    simp only [φ] at h2
    rw [hdec, hdec, h1] at h2
    exact sub_left_injective h2

theorem zero_mem_representatives (d : LowDatum D) (m : ℕ) (a : SquareClass D.F) :
    (0 : Gal(D.L/D.F) → Residue D d.lattice m) ∈ representatives d m a := by
  have hT := lowLattice_stable d
  refine ⟨IsLocallyConstant.const 0, fun g h => ?_, fun v => ?_⟩
  · simp only [Pi.zero_apply, zero_add]
    unfold twistedAction
    rw [← residueHom_apply hT, map_zero, smul_zero]
  · refine ⟨0, fun _ => ?_, fun _ => ?_, ⟨fun _ => zero_mem _, fun g => ?_⟩⟩
    · rw [Submodule.Quotient.mk_zero]
      exact zero_mem _
    · exact Submodule.Quotient.mk_zero _
    · exact (QuotientAddGroup.mk_zero _).symm

theorem sub_mem_representatives {d : LowDatum D} {m : ℕ} {a : SquareClass D.F}
    {θ θ' : Gal(D.L/D.F) → Residue D d.lattice m} (hθ : θ ∈ representatives d m a)
    (hθ' : θ' ∈ representatives d m a) : (fun g => θ g - θ' g) ∈ representatives d m a := by
  have hT := lowLattice_stable d
  refine ⟨hθ.1.sub hθ'.1, fun g h => ?_, fun v => ?_⟩
  · simp only [hθ.2.1, hθ'.2.1, twistedAction_sub hT]
    abel
  · obtain ⟨u, hu1, hu2, hu, hθu⟩ := hθ.2.2 v
    obtain ⟨u', hu1', hu2', hu', hθu'⟩ := hθ'.2.2 v
    refine ⟨u - u', fun ho => ?_, fun ho => ?_, fun g => sub_mem (hu g) (hu' g), fun g => ?_⟩
    · rw [Submodule.Quotient.mk_sub]
      exact sub_mem (hu1 ho) (hu1' ho)
    · rw [Submodule.Quotient.mk_sub, hu2 ho, hu2' ho, sub_self]
    · change θ g.1 - θ' g.1 = _
      rw [show θ g.1 = _ from hθu g, show θ' g.1 = _ from hθu' g]
      exact (QuotientAddGroup.mk_sub _ _ _).symm

theorem add_mem_representatives {d : LowDatum D} {m : ℕ} {a : SquareClass D.F}
    {θ θ' : Gal(D.L/D.F) → Residue D d.lattice m} (hθ : θ ∈ representatives d m a)
    (hθ' : θ' ∈ representatives d m a) : (fun g => θ g + θ' g) ∈ representatives d m a := by
  have e : (fun g => θ g + θ' g) = fun g => θ g - ((0 : Gal(D.L/D.F) → _) g - θ' g) := by
    funext g
    simp
  rw [e]
  exact sub_mem_representatives hθ (sub_mem_representatives (zero_mem_representatives d m a) hθ')

def liftKernel (d : LowDatum D) (m : ℕ) (hm : 3 ≤ m) (a : SquareClass D.F) :
    AddSubgroup (Gal(D.L/D.F) → Residue D d.lattice m) where
  carrier := {δ | δ ∈ representatives d m a ∧ ∀ g, residueMap D d.lattice m 3 (δ g) = 0}
  zero_mem' := ⟨zero_mem_representatives d m a, fun _ => residueMap_zero hm⟩
  add_mem' {x y} hx hy := ⟨add_mem_representatives hx.1 hy.1, fun g => by
    change residueMap D d.lattice m 3 (x g + y g) = 0
    rw [residueMap_add hm, hx.2 g, hy.2 g, add_zero]⟩
  neg_mem' {x} hx := by
    have e : -x = fun g => (0 : Gal(D.L/D.F) → Residue D d.lattice m) g - x g := by
      funext g
      simp
    refine ⟨by rw [e]; exact sub_mem_representatives (zero_mem_representatives d m a) hx.1,
      fun g => ?_⟩
    change residueMap D d.lattice m 3 (-x g) = 0
    rw [neg_eq_zero_sub, residueMap_sub hm, residueMap_zero hm, hx.2 g, sub_zero]

theorem card_eq_two_pow {A : Type} [AddGroup A] [Finite A] (j : ℕ)
    (h : ∀ x : A, 2 ^ j • x = 0) : ∃ e : ℕ, Nat.card A = 2 ^ e := by
  have := Fintype.ofFinite A
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {p} hp hdvd => ?_⟩
  have := Fact.mk hp
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hdvd
  have hd : addOrderOf x ∣ 2 ^ j := addOrderOf_dvd_of_nsmul_eq_zero (h x)
  rw [hx] at hd
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)

theorem representatives_finite (hdet : RepresentativesDetermined) (fr : CubeFrame D)
    (t : ActiveTuple fr.k D.F) (ht : fr.IsAdmissible t) (m : ℕ) (hm : 1 ≤ m) :
    (representatives fr.d m (fr.twistAt t)).Finite := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have := residue_finite_succ (lowLattice_isStable fr.d) k
  let ι : representatives fr.d (k + 1) (fr.twistAt t) →
      (↥(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) →
        Residue D fr.d.lattice (k + 1)) × (Fin fr.k → Residue D fr.d.lattice (k + 1)) ×
        Residue D fr.d.lattice (k + 1) × Residue D fr.d.lattice (k + 1) := fun θ =>
    (fun g => θ.1 g.1, fun i => θ.1 (selTau D.L (t.1 i)), θ.1 (selTau D.L t.2.1),
      θ.1 (selTau D.L t.2.2))
  have hι : Function.Injective ι := fun θ θ' h => Subtype.ext
    (hdet D fr t (k + 1) hm ht θ.1 θ.2 θ'.1 θ'.2
      (fun g hg => congrFun (congrArg Prod.fst h) ⟨g, hg⟩)
      (fun i => congrFun (congrArg (fun p => p.2.1) h) i) (congrArg (fun p => p.2.2.1) h)
      (congrArg (fun p => p.2.2.2) h))
  have := Finite.of_injective ι hι
  exact Set.toFinite _

theorem liftLabelCount_of (hdet : RepresentativesDetermined) (hinj : StrictLabelInjective) :
    LiftLabelCount := by
  intro D fr t ht c hc n
  let Lifts := {θ | θ ∈ representatives fr.d (fr.k + 1) (fr.twistAt t) ∧
    ∀ g, residueMap D fr.d.lattice (fr.k + 1) 3 (θ g) = c g}
  have hn : n = fr.strictLabel (fr.k + 1) t '' Lifts := by
    ext ℓ
    simp only [n, Lifts, Set.mem_ofPred_eq, Set.mem_image, and_assoc]
  have hinjOn : Set.InjOn (fr.strictLabel (fr.k + 1) t) Lifts := fun θ hθ θ' hθ' e =>
    hinj D fr t (fr.k + 1) (by omega) ht θ hθ.1 θ' hθ'.1 e
  have hfinL : Lifts.Finite :=
    (representatives_finite hdet fr t ht (fr.k + 1) (by omega)).subset fun θ h => h.1
  rw [hn]
  refine ⟨hfinL.image _, ?_⟩
  rw [hinjOn.ncard_image]
  by_cases hk : 2 ≤ fr.k
  · rcases Lifts.eq_empty_or_nonempty with he | ⟨θ₀, hθ₀⟩
    · left
      rw [he, Set.ncard_empty]
    · right
      have hm : 3 ≤ fr.k + 1 := by omega
      let K := liftKernel fr.d (fr.k + 1) hm (fr.twistAt t)
      have hL : Lifts = (fun δ => θ₀ + δ) '' (K : Set (Gal(D.L/D.F) → _)) := by
        ext θ
        constructor
        · intro hθ
          refine ⟨fun g => θ g - θ₀ g, ⟨sub_mem_representatives hθ.1 hθ₀.1, fun g => ?_⟩, ?_⟩
          · rw [residueMap_sub hm, hθ.2 g, hθ₀.2 g, sub_self]
          · funext g
            simp
        · rintro ⟨δ, hδ, rfl⟩
          refine ⟨add_mem_representatives hθ₀.1 hδ.1, fun g => ?_⟩
          change residueMap D fr.d.lattice (fr.k + 1) 3 (θ₀ g + δ g) = c g
          rw [residueMap_add hm, hθ₀.2 g, hδ.2 g, add_zero]
      have hKfin : (K : Set (Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1))).Finite :=
        (representatives_finite hdet fr t ht (fr.k + 1) (by omega)).subset fun δ h => h.1
      have : Finite K := Set.finite_coe_iff.mpr hKfin
      obtain ⟨e, he⟩ := card_eq_two_pow (A := K) (fr.k + 1) fun x => by
        apply Subtype.ext
        rw [AddSubgroup.coe_nsmul]
        funext g
        show 2 ^ (fr.k + 1) • (x : Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1)) g = 0
        rw [← Nat.cast_smul_eq_nsmul (ZMod (2 ^ (fr.k + 1))), ZMod.natCast_self, zero_smul]
      refine ⟨e, ?_⟩
      rw [hL, Set.ncard_image_of_injective _ (add_right_injective θ₀), ← he]
      exact (Nat.card_coe_set_eq _).symm
  · have hsub : Lifts.Subsingleton := fun θ hθ θ' hθ' =>
      funext fun g => residueMap_injective (by omega) ((hθ.2 g).trans (hθ'.2 g).symm)
    rcases hsub.eq_empty_or_singleton with he | ⟨θ, he⟩
    · left
      rw [he, Set.ncard_empty]
    · right
      exact ⟨0, by rw [he, Set.ncard_singleton, pow_zero]⟩

end B0198.Moment.Cube
