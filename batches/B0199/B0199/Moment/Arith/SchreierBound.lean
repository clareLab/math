module

public import B0199.Moment.Arith.PrefixStructure
public import B0199.Moment.Arith.PowerClassCount
public import B0198.RamifiedCharacters.Descent.SeparatingEvaluations

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField
open B0198.RamifiedCharacters

variable (p : ℕ) [Fact p.Prime]

def pCharacterGroup {G : Type} [Group G] [TopologicalSpace G] (T : Set G) :
    AddSubgroup (G → ZMod p) where
  carrier := {z | IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + z h) ∧ ∀ g ∈ T, z g = 0}
  zero_mem' := ⟨IsLocallyConstant.const 0, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨ca, ha, ta⟩ ⟨cb, hb, tb⟩
    refine ⟨ca.add cb, fun g h => ?_, fun g hg => ?_⟩
    · simp only [Pi.add_apply, ha, hb]
      abel
    · simp [ta g hg, tb g hg]
  neg_mem' := by
    rintro a ⟨ca, ha, ta⟩
    exact ⟨ca.neg, fun g h => by simp [ha, add_comm], fun g hg => by simp [ta g hg]⟩

variable {p}

theorem pCharacter_one {G : Type} [Group G] (z : G → ZMod p)
    (hz : ∀ g h, z (g * h) = z g + z h) : z 1 = 0 := by
  have h := hz 1 1
  rw [mul_one] at h
  exact eq_zero_of_eq_add_self h

theorem invariant_character_p {G Q : Type} [Group G] [Group Q] [Finite Q] (π : G →* Q)
    (hp : IsPGroup p Q) (sur : Function.Surjective π) (c : G → Q → ZMod p)
    (cross : ∀ g h i, c (g * h) i = c g (π h * i) + c h i) (ne : c ≠ 0) :
    ∃ l : (Q → ZMod p) →+ ZMod p, (∃ g, l (c g) ≠ 0) ∧
      ∀ g h, l (c (g * h)) = l (c g) + l (c h) := by
  classical
  let V := Q → ZMod p
  let A : (V →+ ZMod p) →+ (G → ZMod p) :=
    { toFun := fun l g => l (c g)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let W := A.range
  have : Finite (V →+ ZMod p) :=
    Finite.of_injective (fun f : V →+ ZMod p => (f : V → ZMod p)) DFunLike.coe_injective
  have : Finite W := Finite.of_surjective (fun l => (⟨A l, l, rfl⟩ : W)) (by
    rintro ⟨_, l, rfl⟩
    exact ⟨l, rfl⟩)
  let R (q : Q) : V →+ V :=
    { toFun := fun v i => v (q * i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  choose r hr using sur
  have change (g h : G) : c (g * h) = R (π h) (c g) + c h := funext (cross g h)
  let shift (q : Q) (w : W) : W := ⟨fun g => w.val (g * r q) - w.val (r q), by
    obtain ⟨l, hl⟩ := w.property
    refine ⟨l.comp (R q), ?_⟩
    funext g
    rw [← hl]
    change l (R q (c g)) = l (c (g * r q)) - l (c (r q))
    rw [change, hr, map_add, add_sub_cancel_right]⟩
  have formula (q : Q) (l : V →+ ZMod p) (w : W) (h : A l = w.val) :
      A (l.comp (R q)) = (shift q w).val := by
    funext g
    change l (R q (c g)) = w.val (g * r q) - w.val (r q)
    rw [← h]
    change l (R q (c g)) = l (c (g * r q)) - l (c (r q))
    rw [change, hr, map_add, add_sub_cancel_right]
  let action : MulAction Q W :=
    { smul := shift
      one_smul := by
        intro w
        obtain ⟨l, hl⟩ := w.property
        apply Subtype.ext
        change (shift 1 w).val = w.val
        rw [← formula 1 l w hl, ← hl]
        have e : l.comp (R 1) = l := by
          ext v
          exact congrArg l (funext fun i => by simp [R])
        rw [e]
      mul_smul := by
        intro a b w
        obtain ⟨l, hl⟩ := w.property
        apply Subtype.ext
        change (shift (a * b) w).val = (shift a (shift b w)).val
        rw [← formula (a * b) l w hl, ← formula a _ _ (formula b l w hl)]
        have e : l.comp (R (a * b)) = (l.comp (R b)).comp (R a) := by
          ext v
          exact congrArg l (funext fun i => by simp [R, mul_assoc])
        rw [e] }
  have dvd : p ∣ Nat.card W := by
    have hw : IsAddPGroup p W := by
      intro w
      refine ⟨1, ?_⟩
      rw [pow_one]
      apply Subtype.ext
      funext g
      change p • w.val g = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    refine hw.card_eq_or_dvd.resolve_left ?_
    intro h
    have ss := (Nat.card_eq_one_iff_unique.mp h).1
    apply ne
    funext g i
    let l : V →+ ZMod p :=
      { toFun := fun v => v i, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have e : (⟨A l, l, rfl⟩ : W) = 0 := ss.elim _ _
    exact congrFun (congrArg Subtype.val e) g
  have zero : (0 : W) ∈ MulAction.fixedPoints Q W := by
    intro q
    apply Subtype.ext
    funext g
    exact sub_zero (0 : ZMod p)
  obtain ⟨w, hw, nw⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point W dvd zero
  obtain ⟨l, hl⟩ := w.property
  refine ⟨l, ?_, ?_⟩
  · by_contra! h
    exact nw (Subtype.ext (hl ▸ (show (0 : G → ZMod p) = A l from funext fun g => (h g).symm)))
  intro g h
  have e : l (R (π h) (c g)) = l (c g) := by
    have eq := formula (π h) l w hl
    have fix : shift (π h) w = w := hw (π h)
    rw [fix, ← hl] at eq
    exact congrFun eq g
  rw [change, map_add, e]

theorem permutation_separation_p {G : Type} [Group G] [TopologicalSpace G] (T : Set G)
    (hf : Finite (pCharacterGroup p T)) :
    ∃ D : Finset G, 2 ^ D.card ≤ Nat.card (pCharacterGroup p T) ∧
      ∀ (Q : Type) [Group Q] [Finite Q] (π : G →* Q), IsPGroup p Q →
        Function.Surjective π → ∀ c : G → Q → ZMod p, IsLocallyConstant c →
        (∀ g h i, c (g * h) i = c g (π h * i) + c h i) →
        (∀ g ∈ T, c g = 0) → (∀ g ∈ D, c g = 0) → c = 0 := by
  classical
  obtain ⟨D, hd, sep⟩ := separating_evaluations (pCharacterGroup p T) hf
  refine ⟨D, hd, ?_⟩
  intro Q _ _ π hp sur c con cross ht he
  by_contra ne
  obtain ⟨l, ⟨g, ng⟩, add⟩ := invariant_character_p π hp sur c cross ne
  have mem : (fun x => l (c x)) ∈ pCharacterGroup p T :=
    ⟨con.comp l, add, fun x hx => by simp only [ht x hx, map_zero]⟩
  exact ng (congrFun (sep _ mem (fun x hx => by simp only [he x hx, map_zero])) g)

theorem schreier_bound_p {G Q : Type} [Group G] [Group Q] [Finite Q] [TopologicalSpace G]
    [IsTopologicalGroup G] (π : G →* Q) (T : Set G) (hp : IsPGroup p Q)
    (sur : Function.Surjective π) (con : IsLocallyConstant π) (ht : T ⊆ π.ker)
    (hf : Finite (pCharacterGroup p T)) :
    Finite (pCharacterGroup p (Subtype.val ⁻¹' conjugates T : Set π.ker)) ∧
      Nat.card (pCharacterGroup p (Subtype.val ⁻¹' conjugates T : Set π.ker)) ≤
        p ^ (1 + Nat.card (pCharacterGroup p T) * Nat.card Q) := by
  classical
  obtain ⟨D, hd, sep⟩ := permutation_separation_p T hf
  choose r hr using sur
  let t (g : G) (i : Q) : π.ker :=
    ⟨(r (π g * i))⁻¹ * g * r i, by simp [MonoidHom.mem_ker, hr, mul_assoc]⟩
  have product (g h : G) (i : Q) : t (g * h) i = t g (π h * i) * t h i := by
    apply Subtype.ext
    simp [t, mul_assoc]
  set H := pCharacterGroup p (Subtype.val ⁻¹' conjugates T : Set π.ker) with hH
  let A := (Q → ZMod p) × H
  let c (a : A) (g : G) (i : Q) : ZMod p :=
    a.2.val (t g i) + (a.1 (π g * i) - a.1 i)
  have hc (a : A) : IsLocallyConstant (c a) := by
    refine isLocallyConstant_pi (fun i g => c a g i) fun i => ?_
    have hi : IsLocallyConstant (fun g => π g * i) := con.comp (· * i)
    have hri : Continuous (fun g => r (π g * i)) := (hi.comp r).continuous
    have hti : Continuous (fun g => t g i) :=
      ((hri.inv.mul continuous_id).mul continuous_const).subtype_mk _
    exact (a.2.property.1.comp_continuous hti).add
      ((hi.comp a.1).sub (IsLocallyConstant.const _))
  have cross (a : A) (g h : G) (i : Q) : c a (g * h) i = c a g (π h * i) + c a h i := by
    unfold c
    rw [product, a.2.property.2.1, map_mul, mul_assoc]
    abel
  have zero (a : A) (g : G) (hg : g ∈ T) : c a g = 0 := by
    have e : π g = 1 := ht hg
    funext i
    have mem : (t g i).val ∈ conjugates T :=
      ⟨(r i)⁻¹, g, hg, by simp [t, e]⟩
    simp [c, a.2.property.2.2 _ mem, e]
  let code (a : A) : ZMod p × (D → Q → ZMod p) := (a.1 1, fun g => c a g)
  have inj : Function.Injective code := by
    intro a b eq
    have d : c a - c b = 0 := by
      refine sep Q π hp (fun i => ⟨r i, hr i⟩) _ ((hc a).sub (hc b)) ?_ ?_ ?_
      · intro g h i
        simp only [Pi.sub_apply, cross]
        abel
      · intro g hg
        simp [zero a g hg, zero b g hg]
      · intro g hg
        exact sub_eq_zero.mpr (congrFun (congrArg Prod.snd eq) ⟨g, hg⟩)
    have h := sub_eq_zero.mp d
    have same : a.2 = b.2 := by
      apply Subtype.ext
      funext k
      let g := r 1 * k.val * (r 1)⁻¹
      have eg : π g = 1 := by simp [g, hr, show π k.val = 1 from k.property]
      have et : t g 1 = k := by
        apply Subtype.ext
        simp [t, g, hr, show π k.val = 1 from k.property, mul_assoc]
      simpa [c, eg, et] using congrFun (congrFun h g) 1
    refine Prod.ext ?_ same
    funext i
    have e1 : a.1 1 = b.1 1 := congrArg Prod.fst eq
    simpa [c, hr, same, e1] using congrFun (congrFun h (r i)) 1
  have : Finite A := Finite.of_injective code inj
  have hHA : Function.Injective (fun z : H => ((0, z) : A)) := fun _ _ h => congrArg Prod.snd h
  refine ⟨Finite.of_injective _ hHA, ?_⟩
  have h2 : Nat.card (ZMod p × (D → Q → ZMod p)) = p ^ (1 + D.card * Nat.card Q) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card (α := D), Fintype.card_coe, ← pow_mul, pow_add, pow_one,
      mul_comm (Nat.card Q)]
  have hD : D.card ≤ Nat.card (pCharacterGroup p T) := D.card.lt_two_pow_self.le.trans hd
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  calc Nat.card H ≤ Nat.card A := Nat.card_le_card_of_injective _ hHA
    _ ≤ _ := Nat.card_le_card_of_injective code inj
    _ = p ^ (1 + D.card * Nat.card Q) := h2
    _ ≤ p ^ (1 + Nat.card (pCharacterGroup p T) * Nat.card Q) :=
        Nat.pow_le_pow_right hp0 (by gcongr)

theorem absolute_pCharacters_le {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsAlgClosure K L] (hμ : ∃ ζ : K, IsPrimitiveRoot ζ p) (T₀ : Finset (PrimeIdeal K)) :
    Finite (pCharacterGroup p (absoluteInertia T₀ (primeAbove L))) ∧
      Nat.card (pCharacterGroup p (absoluteInertia T₀ (primeAbove L))) ≤
        (powerClassSet p K T₀).ncard := by
  set S := {ψ : PChar p K L | ∀ Q : PrimeIdeal K, Q ∉ T₀ →
    ∀ g ∈ (primeAbove L Q).inertia Gal(L/K), ψ.1 g = 1} with hSdef
  have hS := encard_unramified_le (L := L) hμ T₀
  have hSfin : S.Finite := Set.finite_of_encard_le_coe hS
  let m : pCharacterGroup p (absoluteInertia T₀ (primeAbove L)) → S := fun z =>
    ⟨⟨{ toFun := fun g => Multiplicative.ofAdd (z.val g)
        map_one' := by rw [pCharacter_one z.val z.2.2.1]; rfl
        map_mul' := fun g h => by rw [z.2.2.1]; rfl },
        by exact z.2.1.comp Multiplicative.ofAdd⟩,
     fun Q hQ g hg => by
      show Multiplicative.ofAdd (z.val g) = 1
      rw [z.2.2.2 g ⟨Q, hQ, hg⟩]
      rfl⟩
  have minj : Function.Injective m := by
    intro a b h
    apply Subtype.ext
    funext g
    have e := congrArg (fun ψ : S => Multiplicative.toAdd (ψ.1.1 g)) h
    exact e
  have : Finite S := hSfin.to_subtype
  refine ⟨Finite.of_injective m minj, ?_⟩
  have hc : (S.ncard : ℕ∞) ≤ ((powerClassSet p K T₀).ncard : ℕ∞) := by
    rw [hSfin.cast_ncard_eq]
    exact hS
  calc _ ≤ Nat.card S := Nat.card_le_card_of_injective m minj
    _ = S.ncard := Nat.card_coe_set_eq S
    _ ≤ _ := by exact_mod_cast hc

end B0199.Moment.Arith
