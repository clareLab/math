module

public import B0199.Moment.Local.DecompositionFields
public import B0199.Moment.Local.PhaseConditions
public import B0199.Moment.Local.CupReciprocity
public import B0198.RamifiedCharacters.Arithmetic.InertiaDivisibility
public import B0198.Moment.Local.EnlargedGenerators

@[expose] public section

noncomputable section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField IsDedekindDomain
open scoped Pointwise

variable {D : Datum}

def IsSectionGenerator (d : LowDatum D) (q : PrimeIdeal D.F) (a : (decompositionField d q)ˣ) :
    Prop :=
  (∀ r : PrimeIdeal (decompositionField d q),
    (∀ s ∈ enlargedSet D, r.asIdeal.under (𝓞 D.F) ≠ s.asIdeal) →
      ord r a = if r.asIdeal = (primeAbove D.L q).under (𝓞 (decompositionField d q)) then 1
        else 0) ∧
  (IsSplitIn (K1 d) q → ∀ w : D.L, w ^ D.p = algebraMap (decompositionField d q) D.L a.val →
    ∀ v : Place D.F, IsOld (enlargedSet D) v → ∀ u ∈ decomposition D.L v, ∀ g : Gal(D.L/D.F),
      g⁻¹ * u * g ∈ (decompositionField d q).fixingSubgroup → (g⁻¹ * u * g) w = w)

variable (D) in
def SplitGeneratorP : Prop :=
  ∀ (d : LowDatum D) (q : PrimeIdeal D.F), q ∉ enlargedSet D →
    Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p] → IsSplitIn (K1 d) q → ∃ a, IsSectionGenerator d q a

def sectionGen (d : LowDatum D) (q : PrimeIdeal D.F) : (decompositionField d q)ˣ :=
  Classical.epsilon (IsSectionGenerator d q)

def sectionRoot (d : LowDatum D) (q : PrimeIdeal D.F) : D.L :=
  Classical.epsilon fun w : D.L =>
    w ^ D.p = algebraMap (decompositionField d q) D.L (sectionGen d q).val

def sectionScale (d : LowDatum D) (q : PrimeIdeal D.F) : ZMod D.p :=
  (kummerLog D.p (zetaL D : D.L) (sectionRoot d q) (selTau D q (sectionRoot d q)))⁻¹

def sectionFamily (d : LowDatum D) (U : Type) [AddCommGroup U] [DistribMulAction Gal(D.L/D.F) U]
    (q : PrimeIdeal D.F) : U →+ (Gal(D.L/D.F) → U) :=
  AddMonoidHom.mk' (fun t => kummerSection D.p (decompositionField d q) (zetaL D : D.L)
    (sectionRoot d q) (sectionScale d q) t)
    (fun t t' => funext fun g => kummerSection_add _ _ _ _ t t' g)

theorem sectionRoot_spec (d : LowDatum D) (q : PrimeIdeal D.F) :
    sectionRoot d q ^ D.p = algebraMap (decompositionField d q) D.L (sectionGen d q).val := by
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap (decompositionField d q) D.L (sectionGen d q).val) D.prime.out.pos
  exact Classical.epsilon_spec (p := fun w : D.L =>
    w ^ D.p = algebraMap (decompositionField d q) D.L (sectionGen d q).val) ⟨w, hw⟩

theorem sectionRoot_ne_zero (d : LowDatum D) (q : PrimeIdeal D.F) : sectionRoot d q ≠ 0 := by
  intro h
  have e := sectionRoot_spec d q
  rw [h, zero_pow D.prime.out.ne_zero] at e
  exact (sectionGen d q).ne_zero ((map_eq_zero_iff _ (algebraMap _ D.L).injective).mp e.symm)

theorem sectionGen_spec (hS : IsEnlargedSet D (enlargedSet D)) (hsplit : SplitGeneratorP D)
    (d : LowDatum D) {q : PrimeIdeal D.F} (out : q ∉ enlargedSet D)
    (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p]) : IsSectionGenerator d q (sectionGen d q) := by
  apply Classical.epsilon_spec (p := IsSectionGenerator d q)
  by_cases hs : IsSplitIn (K1 d) q
  · exact hsplit d q out hN hs
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hpr : (primeAbove D.L q).IsPrime := over.1
  have hli : (primeAbove D.L q).LiesOver q.asIdeal := over.2
  let qK : PrimeIdeal (decompositionField d q) := ⟨(primeAbove D.L q).under _, inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot _⟩
  obtain ⟨a, ha⟩ := B0198.Moment.Local.exists_outside_generator (decompositionField d q)
    (enlargedSet D) (hS.2.2.2 _ (decompositionField_mem_classFields d q)) qK
  exact ⟨a, ha, fun h => absurd h hs⟩

abbrev trivialAction (G U : Type) [Monoid G] [AddCommGroup U] : DistribMulAction G U where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

theorem zmod_nsmul_eq_zero (x : ZMod D.p) : D.p • x = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem sectionLog_ne_zero (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D)
    {q : PrimeIdeal D.F} (out : q ∉ enlargedSet D) (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p])
    (hgen : IsSectionGenerator d q (sectionGen d q)) :
    kummerLog D.p (zetaL D : D.L) (sectionRoot d q) (selTau D q (sectionRoot d q)) ≠ 0 := by
  classical
  intro h0
  have hp : (D.p : 𝓞 D.F) ∉ q.asIdeal := fun h => out (hS.2.1 q h)
  have hqS : q ∉ D.S := fun h => out (hS.1 h)
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hpr : (primeAbove D.L q).IsPrime := over.1
  have hli : (primeAbove D.L q).LiesOver q.asIdeal := over.2
  have hw := sectionRoot_spec d q
  have hw0 := sectionRoot_ne_zero d q
  have hζ := zeta_primitive D
  have hζK := zeta_fixed d hp hN
  have hD := stabilizer_le_decomposition d hqS hp
  have : NeZero D.p := ⟨D.prime.out.ne_zero⟩
  let : DistribMulAction Gal(D.L/D.F) (ZMod D.p) := trivialAction _ _
  obtain ⟨hlc, hcr, hτ, -, -⟩ := kummerSection_spec (decompositionField d q) (enlargedSet D)
    hS.2.1 q (primeAbove D.L q) over.1 over.2 out hD hζ hζK (sectionGen d q) hgen.1 hw0 hw 1
    zmod_nsmul_eq_zero (1 : ZMod D.p) (fun _ _ => rfl)
  set R := kummerSection D.p (decompositionField d q) (zetaL D : D.L) (sectionRoot d q) 1
    (1 : ZMod D.p)
  have hRI : ∀ u ∈ (primeAbove D.L q).inertia Gal(D.L/D.F),
      R u = kummerLog D.p (zetaL D : D.L) (sectionRoot d q) (u (sectionRoot d q)) := by
    intro u hu
    rw [hτ u hu (fun _ => rfl), mul_one, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hτ0 : R (selTau D q) = 0 := by rw [hRI _ (selTau_spec D q hp).1, h0]
  obtain ⟨-, -, -, L22⟩ := tameGeneratorP D q hp
  have hpg : IsAddPGroup D.p (ZMod D.p) := fun x => ⟨1, by rw [pow_one]; exact zmod_nsmul_eq_zero x⟩
  have van := (L22 (ZMod D.p) hpg (fun x => by
      have e : MulAction.stabilizer Gal(D.L/D.F) x = ⊤ := Subgroup.eq_top_iff' _ |>.mpr fun _ => rfl
      rw [e]
      exact isOpen_univ) (fun g _ => ⟨0, fun _ => rfl⟩) R hlc hcr hτ0).1
  have fixw : ∀ u ∈ (primeAbove D.L q).inertia Gal(D.L/D.F),
      u (sectionRoot d q) = sectionRoot d q := by
    intro u hu
    have hK : u ∈ (decompositionField d q).fixingSubgroup := hD (Ideal.inertia_le_stabilizer _ hu)
    rw [kummer_apply (decompositionField d q) hζ hw0 _ hw hK, ← hRI u hu, van u hu,
      ZMod.val_zero, pow_zero, one_mul]
  have : IsAlgClosure (decompositionField d q) D.L :=
    ⟨IsAlgClosure.isAlgClosed D.F, Algebra.IsAlgebraic.tower_top (K := D.F) _⟩
  let qK : PrimeIdeal (decompositionField d q) := ⟨(primeAbove D.L q).under _, inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot _⟩
  have hq : (primeAbove D.L q).LiesOver qK.asIdeal := ⟨rfl⟩
  have qp : qK.asIdeal.LiesOver q.asIdeal :=
    Ideal.LiesOver.tower_bot (primeAbove D.L q) qK.asIdeal _
  have hdiv := B0198.RamifiedCharacters.inertia_divisibility (decompositionField d q) D.L qK
    (primeAbove D.L q) over.1 hq D.p D.prime.out.pos (sectionGen d q) (sectionRoot d q) hw
    (fun g hg => fixw ((decompositionField d q).fixingSubgroupEquiv.symm g).val hg)
  have h1 := hgen.1 qK (B0198.Moment.Local.under_ne_of_liesOver _ qK q qp out)
  rw [ite_eq_left rfl] at h1
  rw [h1] at hdiv
  have e := Int.eq_one_of_dvd_one (by positivity) hdiv
  exact D.prime.out.one_lt.ne' (by exact_mod_cast e)

theorem isSectionFamily_of (hS : IsEnlargedSet D (enlargedSet D)) (hsplit : SplitGeneratorP D)
    (d : LowDatum D) (U : Type) [AddCommGroup U] [DistribMulAction Gal(D.L/D.F) U]
    (hU : ∀ x : U, D.p • x = 0)
    (triv : ∀ g ∈ (residualField D d.lattice).fixingSubgroup, ∀ x : U, g • x = x) :
    IsSectionFamilyP d (fun g x => g • x) (sectionFamily d U) := by
  classical
  intro q out hN t ht
  have hgen := sectionGen_spec hS hsplit d out hN
  have hp : (D.p : 𝓞 D.F) ∉ q.asIdeal := fun h => out (hS.2.1 q h)
  have hqS : q ∉ D.S := fun h => out (hS.1 h)
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hw := sectionRoot_spec d q
  have hw0 := sectionRoot_ne_zero d q
  have hζ := zeta_primitive D
  have hζK := zeta_fixed d hp hN
  have hD := stabilizer_le_decomposition d hqS hp
  have : Fact (1 < D.p) := ⟨D.prime.out.one_lt⟩
  have fixed : ∀ g ∈ (decompositionField d q).fixingSubgroup, g • t = t := by
    intro g hg
    rw [fixingSubgroup_decompositionField] at hg
    induction hg using Subgroup.closure_induction with
    | mem h hh =>
      rcases hh with rfl | hh
      · exact ht
      · exact triv h hh t
    | one => exact one_smul _ t
    | mul a b _ _ ha hb => rw [mul_smul, hb, ha]
    | inv a _ ha =>
      calc a⁻¹ • t = a⁻¹ • (a • t) := by rw [ha]
        _ = t := inv_smul_smul a t
  obtain ⟨hlc, hcr, hτ, hin, hV⟩ := kummerSection_spec (decompositionField d q) (enlargedSet D)
    hS.2.1 q (primeAbove D.L q) over.1 over.2 out hD hζ hζK (sectionGen d q) hgen.1 hw0 hw
    (sectionScale d q) hU t fixed
  have inertTriv (r : PrimeIdeal D.F) (hr : r ∉ enlargedSet D) (Q : Ideal (𝓞 D.L))
      (pr : Q.IsPrime) (lies : Q.LiesOver r.asIdeal) :
      ∀ g ∈ Q.inertia Gal(D.L/D.F), ∀ x : U, g • x = x := fun g hg x =>
    triv g (inertia_le_residual (fun h => hr (hS.1 h)) (fun h => hr (hS.2.1 r h)) d.lattice Q pr
      lies hg) x
  refine ⟨hlc, hcr, ?_, ?_, ?_⟩
  · change kummerSection D.p (decompositionField d q) (zetaL D : D.L) (sectionRoot d q)
      (sectionScale d q) t (selTau D q) = t
    rw [hτ _ (selTau_spec D q hp).1
      (inertTriv q out _ over.1 over.2 _ (selTau_spec D q hp).1), sectionScale,
      mul_inv_cancel₀ (sectionLog_ne_zero hS d out hN hgen), ZMod.val_one, one_nsmul]
  · intro r hr ne g hg
    have ov := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) r
    obtain ⟨b, hb⟩ := hin r hr ne _ ov.1 ov.2
    change kummerSection D.p (decompositionField d q) (zetaL D : D.L) (sectionRoot d q)
      (sectionScale d q) t g = 0
    rw [hb g hg, inertTriv r hr _ ov.1 ov.2 g hg b, sub_self]
  · intro hs v hv
    exact hV (decomposition D.L v) (hgen.2 hs _ hw v hv)

end B0199.Moment.Local
