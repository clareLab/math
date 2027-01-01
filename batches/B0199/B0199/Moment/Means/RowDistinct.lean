module

public import B0199.Moment.Means.RowSeparation
public import B0199.Moment.Algebra.Conditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset
open B0198.Moment.Means (vertex flips)
open scoped Pointwise

theorem smul_eq_val_nsmul {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M] [Module (ZMod n) M]
    (c : ZMod n) (v : M) : c • v = c.val • v := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  exact Nat.cast_smul_eq_nsmul (ZMod n) c.val v

variable {D : Datum} {d : LowDatum D} {m : ℕ}

def residueLinear (hlat : Main.LowLatticesSpec) (d : LowDatum D)
    [Module (ZMod D.p) (Residue D d.lattice 1)] :
    Residue D d.lattice 1 →ₗ[ZMod D.p] Residue D d.lattice 1 →ₗ[ZMod D.p] ZMod D.p :=
  let β := residueBilin (formScaleSpec_of hlat) hlat (levelSignSpec_of hlat) d.1.1.2
  LinearMap.mk₂ (ZMod D.p) (fun u v => β u v)
    (fun u u' v => by rw [map_add, AddMonoidHom.add_apply])
    (fun c u v => by
      rw [smul_eq_val_nsmul c u, map_nsmul, AddMonoidHom.nsmul_apply, smul_eq_val_nsmul c (β u v)])
    (fun u v v' => map_add (β u) v v')
    (fun c u v => by rw [smul_eq_val_nsmul c v, map_nsmul, smul_eq_val_nsmul c (β u v)])

section Linear

variable [Module (ZMod D.p) (Residue D d.lattice 1)]

theorem residueLinear_apply (hlat : Main.LowLatticesSpec) (u v : Residue D d.lattice 1) :
    residueLinear hlat d u v = residueForm D d.lattice u v := rfl

theorem xiAction_eq_tauAct (hlat : Main.LowLatticesSpec) {t : ℕ} [Invertible (2 : ZMod D.p)]
    (η : Fin t → ZMod D.p) (X : Xi D d.lattice t) :
    B0199.Moment.Algebra.xiAction (B0199.Moment.Algebra.restrictedPair (residueLinear hlat d) univ)
      (B0199.Moment.Algebra.sqActLinear LinearMap.id η) 1 0 X = tauAct η X := by
  unfold B0199.Moment.Algebra.xiAction tauAct
  simp only [map_zero, LinearMap.zero_apply, mul_zero, sub_zero, one_mul, smul_zero, add_zero]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext J
  change ∑ I ∈ J.powerset, (∏ i ∈ I, η i) • LinearMap.id (X.2.1 (J \ I)) = _
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [LinearMap.id_apply, smul_eq_val_nsmul]

theorem xiForm_restrictedPair (hlat : Main.LowLatticesSpec) {t : ℕ} (X Y : Xi D d.lattice t) :
    B0199.Moment.Algebra.xiForm (B0199.Moment.Algebra.restrictedPair (residueLinear hlat d) univ)
      X Y = xiForm D d.lattice t X Y := by
  unfold B0199.Moment.Algebra.xiForm xiForm prefixForm
  congr 1

end Linear

variable {fr : Shape D d m} {x z y : Points fr.prefixAxes}

open scoped Classical in
theorem rowCharacter_ne (hsep : Algebra.SeparatingElement) (htame : Local.TameGeneratorP)
    (hζ : Main.ZetaSpec) (hbig : Arith.EnlargedSetSpec) (hlat : Main.LowLatticesSpec)
    (hcol : Main.LowColumnsSpec) (hunif : Main.UniformiserSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) (hm : 3 ≤ m)
    (spec : fr.Specification) {w : ZMod D.p} (hw : w ≠ 0) (hγ : ∀ s, fr.γ s ≠ 0)
    (hfirst : fr.IsFirstEligible spec.column)
    {Px Pz Py : Fin (m - 2) → PrimeIdeal D.F} (hPx : prefixPrimes fr x = some Px)
    (hPz : prefixPrimes fr z = some Pz) (hPy : prefixPrimes fr y = some Py)
    (hdist : ∀ i j, Px i ≠ Py j ∧ Px i ≠ Pz j ∧ (i ≠ j → Px i ≠ Px j))
    (hnorm : ∀ i, Ideal.absNorm (Px i).asIdeal ≡ 1 [MOD D.p] ∧
      Ideal.absNorm (Pz i).asIdeal ≡ 1 [MOD D.p] ∧ Ideal.absNorm (Py i).asIdeal ≡ 1 [MOD D.p])
    {a a' : fr.axisA.carrier} (ha : IsRow fr x z y a) (ha' : IsRow fr x z y a')
    {e e' : PrimeIdeal D.F} (hae : padding D m fr.H fr.recordA a = some e)
    (hae' : padding D m fr.H fr.recordA a' = some e') (hee : e ≠ e')
    (hnot : ∀ ε a'', basePoint fr (vertex fr.prefixAxes ε x z) y a'' ≠ some e)
    (hpts : e ∉ pointPrimes fr x ∪ pointPrimes fr z ∪ pointPrimes fr y) :
    rowCharacter hlat fr spec w x z y a ≠ rowCharacter hlat fr spec w x z y a' := by
  intro heq
  have hadd := residueFormAdditive_holds hlat
  have hV := isVertexFamily_of_row ha
  obtain ⟨P₀', P₁', e₁, -, -, hae₁, -, he⟩ := ha fun _ => false
  rw [Option.some_injective _ (hae₁.symm.trans hae)] at he
  have hpe : (D.p : 𝓞 D.F) ∉ e.asIdeal := fun h => he.1 ((hbig D).2.1 e h)
  have hτI := (htame D e hpe).1.1
  have hconjT : ∀ σ : Gal(D.L/D.F),
      σ * selTau D e * σ⁻¹ ∈ (prefixCompositum fr x z y).fixingSubgroup := by
    intro σ
    refine mem_fixingSubgroup_iSup _ fun ε => ?_
    obtain ⟨P₀, P₁, e₂, hx, hy, hae₂, hc, he₂⟩ := ha ε
    rw [Option.some_injective _ (hae₂.symm.trans hae)] at he₂
    rw [vertexField_eq hx hy]
    exact (controlField_normal hc).conj_mem _ (mem_fixing_of_split he₂ hτI) σ
  have hnotR : e ∉ rowPrimes fr x z y a' := by
    unfold rowPrimes
    rw [hae']
    intro h
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · exact hpts h
      · exact hee (by simpa using h)
    · obtain ⟨ε, -, hε⟩ := mem_biUnion.mp h
      apply hnot ε a'
      revert hε
      cases basePoint fr (vertex fr.prefixAxes ε x z) y a' with
      | none => simp
      | some e₃ =>
        simp only [Option.toFinset_some, mem_singleton]
        intro h
        rw [h]
  have hzero : ∀ σ : Gal(D.L/D.F), rowPhase fr spec w x z y a (σ * selTau D e * σ⁻¹) = 0 := by
    intro σ
    have h1 : rowPhase fr spec w x z y a (σ * selTau D e * σ⁻¹) =
        rowPhase fr spec w x z y a' (σ * selTau D e * σ⁻¹) := by
      have h := congrArg (fun ψ : Gal(D.L/prefixCompositum fr x z y) →* Multiplicative (ZMod D.p) =>
        ψ ((prefixCompositum fr x z y).fixingSubgroupEquiv ⟨_, hconjT σ⟩)) heq
      simp only [rowCharacter_apply hlat spec w ha, rowCharacter_apply hlat spec w ha'] at h
      exact Multiplicative.ofAdd.injective h
    rw [h1]
    have hP : (σ • primeAbove D.L e).IsPrime := Ideal.IsPrime.smul σ
    have hl : (σ • primeAbove D.L e).LiesOver e.asIdeal := smul_liesOver _ e σ
    have hI := conj_mem_inertia_smul hτI σ⁻¹
    rw [inv_inv] at hI
    exact rowPhase_eq_zero hlat spec w ha' he.1 hpe hnotR (σ • primeAbove D.L e) hI (hconjT σ)
  have hfam : ∀ ε, ∃ P₀ P₁, prefixPrimes fr (vertex fr.prefixAxes ε x z) = some P₀ ∧
      prefixPrimes fr y = some P₁ ∧ IsControlConfiguration fr P₀ P₁ := hV
  choose P₀ P₁ hx hy hc using hfam
  have hact : ∀ ε, vertexAct fr x z y ε = prefixXiAct fr (P₀ ε) (P₁ ε) :=
    fun ε => vertexAct_eq (hx ε) (hy ε)
  have hP₁ : ∀ ε, P₁ ε = Py := fun ε => Option.some_injective _ ((hy ε).symm.trans hPy)
  have hW : ∀ σ, ∑ ε, ((-1 : ℤ) ^ flips ε) • (w * xiForm D d.lattice (m - 2)
      (vertexAct fr x z y ε σ (endpointVector fr spec (posA m))) (fr.cubeZB spec)) = 0 := by
    intro σ
    exact (rowPhase_conj htame hbig hunif spec w ha hae (fun ε => hnot ε a) (vertexAct fr x z y)
      (fun ε P₀ P₁ hx hy => vertexAct_eq hx hy) σ).symm.trans (hzero σ)
  have hfold := sum_foldr_eq_zero (vertexAct fr x z y)
    (fun ε g h X => by rw [hact]; exact (hc ε).distrib.2.1 g h X)
    (fun ε X => by rw [hact]; exact (hc ε).distrib.1 X)
    (fun ε g X Y => by rw [hact]; exact act_sub' (hc ε).distrib g X Y)
    (fun ε X => ((-1 : ℤ) ^ flips ε) • (w * xiForm D d.lattice (m - 2) X (fr.cubeZB spec)))
    (fun ε X Y => by
      rw [xiForm_sub hadd d.1.1.2, mul_sub, smul_sub])
    (endpointVector fr spec (posA m)) hW (fun i => selTau D (Px i)) (List.finRange (m - 2))
  have h2 : (2 : ZMod D.p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod D.p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact D.odd ((Nat.prime_dvd_prime_iff_eq D.prime.out Nat.prime_two).mp h')
  let _ : Module (ZMod D.p) (Residue D d.lattice 1) := residueModule d
  let _ : Invertible (2 : ZMod D.p) := invertibleOfNonzero h2
  obtain ⟨-, hs2, hs3⟩ := hsep (ZMod D.p) (Residue D d.lattice 1) (Fin (m - 2))
    (residueLinear hlat d) (fun i => -fr.γ (.inl i)) (fr.γ (posA m)) (fr.γ (posB m))
    (fr.cubeLabel spec (posA m)) (fr.cubeLabel spec (posB m)) (List.finRange (m - 2))
    (List.ne_nil_of_length_pos (by rw [List.length_finRange]; omega))
    (List.nodup_finRange _) (List.mem_finRange)
  have hPxout : ∀ i, Px i ∉ enlargedSet D := by
    intro i
    have h := ((hc fun _ => false).outside i).1
    rwa [show P₀ (fun _ => false) = Px from
      Option.some_injective _ ((hx _).symm.trans (by rw [vertex_false]; exact hPx))] at h
  have hPxV : ∀ ε, prefixFlip fr ε = (fun _ => false) → P₀ ε = Px := by
    intro ε hε
    funext j
    rw [vertex_primes_eq hPx hPz (hx ε) j, hε]
    rfl
  have hzA : endpointVector fr spec (posA m) =
      (0, Pi.single ∅ (fr.γ (posA m) • fr.cubeLabel spec (posA m)), -fr.γ (posA m)) := by
    rw [smul_eq_val_nsmul]
    rfl
  have hzB : fr.cubeZB spec =
      (0, Pi.single ∅ (fr.γ (posB m) • fr.cubeLabel spec (posB m)), -fr.γ (posB m)) := by
    rw [smul_eq_val_nsmul]
    rfl
  rw [Finset.sum_eq_single (fun _ => false)] at hfold
  · have hf0 : prefixFlip fr (fun _ => false) = fun _ => false := rfl
    have hfun : (fun i Y => vertexAct fr x z y (fun _ => false) (selTau D (Px i)) Y - Y) =
        fun (i : Fin (m - 2)) Y => B0199.Moment.Algebra.xiAction
          (B0199.Moment.Algebra.restrictedPair (residueLinear hlat d) univ)
          (B0199.Moment.Algebra.sqActLinear LinearMap.id (Pi.single i (-fr.γ (.inl i)))) 1 0 Y -
            Y := by
      funext i Y
      rw [hact, hPxV _ hf0, hP₁, xiAction_eq_tauAct hlat]
      congr 1
      refine prefixXiAct_tau htame hζ hbig hlat hcol hsec ?_ (fun j => ⟨(hnorm j).1,
        (hnorm j).2.2⟩) i (fun hp => hPxout i ((hbig D).2.1 _ hp))
        (fun j hj => (hdist i j).2.2 (Ne.symm hj)) (fun j => (hdist i j).1) Y
      have h := hc fun _ => false
      rw [hPxV _ hf0, hP₁] at h
      exact h
    have key : B0199.Moment.Algebra.xiForm
        (B0199.Moment.Algebra.restrictedPair (residueLinear hlat d) univ)
        (List.foldr (fun (i : Fin (m - 2)) Y => B0199.Moment.Algebra.xiAction
          (B0199.Moment.Algebra.restrictedPair (residueLinear hlat d) univ)
          (B0199.Moment.Algebra.sqActLinear LinearMap.id (Pi.single i (-fr.γ (.inl i)))) 1 0 Y - Y)
          (0, Pi.single ∅ (fr.γ (posA m) • fr.cubeLabel spec (posA m)), -fr.γ (posA m))
          (List.finRange (m - 2)))
        (0, Pi.single ∅ (fr.γ (posB m) • fr.cubeLabel spec (posB m)), -fr.γ (posB m)) =
        (∏ i, -fr.γ (.inl i)) * fr.γ (posA m) * fr.γ (posB m) *
          residueLinear hlat d (fr.cubeLabel spec (posA m)) (fr.cubeLabel spec (posB m)) := hs2
    rw [hfun, hzA, hzB, ← xiForm_restrictedPair hlat, key] at hfold
    have hflip : flips (fun _ => false : Fin fr.prefixAxes.length → Bool) = 0 := by
      simp [flips]
    rw [hflip, pow_zero, one_smul] at hfold
    have hb : residueLinear hlat d (fr.cubeLabel spec (posA m)) (fr.cubeLabel spec (posB m)) ≠
        0 := by
      rw [residueLinear_apply]
      exact hfirst.2.1.2.2.2.2
    refine mul_ne_zero hw (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (hγ _)) (hγ _)) hb) hfold
    exact Finset.prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (hγ _)
  · intro ε _ hε
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hε
    have hk' : ε k = true := by simpa using hk
    have hflipk : prefixFlip fr ε (Fin.cast (length_prefixAxes fr) k) = true := by
      simpa [prefixFlip] using hk'
    have hfz : (fun i => vertexAct fr x z y ε (selTau D (Px i)))
        (Fin.cast (length_prefixAxes fr) k) = id := by
      funext Y
      rw [hact]
      refine prefixXiAct_tau_trivial htame (hc ε) (hPxout _)
        (fun hp => hPxout _ ((hbig D).2.1 _ hp)) (fun j => ?_) Y
      rw [hP₁, vertex_primes_eq hPx hPz (hx ε) j]
      refine ⟨?_, (hdist _ j).1⟩
      by_cases hj : j = Fin.cast (length_prefixAxes fr) k
      · rw [hj, ite_eq_left hflipk]
        exact (hdist _ _).2.1
      · by_cases hfj : prefixFlip fr ε j = true
        · rw [ite_eq_left hfj]
          exact (hdist _ j).2.1
        · rw [ite_eq_right hfj]
          exact (hdist _ j).2.2 (Ne.symm hj)
    have hz := hs3 (fun i => vertexAct fr x z y ε (selTau D (Px i)))
      (fun i => by rw [hact]; exact act_zero (hc ε).distrib _) (Fin.cast (length_prefixAxes fr) k)
      (List.mem_finRange _) hfz (endpointVector fr spec (posA m))
    beta_reduce at hz ⊢
    rw [hz, xiForm_zero_left hadd, mul_zero, smul_zero]
  · intro h
    exact absurd (mem_univ _) h

end B0199.Moment.Means
