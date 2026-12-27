module

public import B0171.MalcevNeumann.Finite
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift

@[expose] public section

namespace B0171

noncomputable section

open Pointwise Function

theorem finsum_comm_of_subset {α β M : Type*} [AddCommMonoid M] (Φ : α → β → M) {s : Set α}
    {t : Set β} (hs : s.Finite) (ht : t.Finite) (h : ∀ a b, Φ a b ≠ 0 → a ∈ s ∧ b ∈ t) :
    ∑ᶠ a, ∑ᶠ b, Φ a b = ∑ᶠ b, ∑ᶠ a, Φ a b := by
  have h1 : ∀ a, ∑ᶠ b, Φ a b = ∑ b ∈ ht.toFinset, Φ a b := fun a =>
    finsum_eq_sum_of_support_subset _ fun b hb => by simpa using (h a b hb).2
  have h2 : ∀ b, ∑ᶠ a, Φ a b = ∑ a ∈ hs.toFinset, Φ a b := fun b =>
    finsum_eq_sum_of_support_subset _ fun a ha => by simpa using (h a b ha).1
  simp_rw [h1, h2]
  rw [finsum_eq_sum_of_support_subset _ (s := hs.toFinset) ?_,
    finsum_eq_sum_of_support_subset _ (s := ht.toFinset) ?_, Finset.sum_comm]
  · intro b hb
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    simpa using (h a b ha).2
  · intro a ha
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    simpa using (h a b hb).1

theorem finsum_nat_eq_zero_add {M : Type*} [AddCommMonoid M] (φ : ℕ → M)
    (hφ : (support φ).Finite) : ∑ᶠ k, φ k = φ 0 + ∑ᶠ k, φ (k + 1) := by
  obtain ⟨N, hN⟩ := hφ.bddAbove
  rw [finsum_eq_sum_of_support_subset φ (s := Finset.range (N + 1)) ?_,
    finsum_eq_sum_of_support_subset (fun k => φ (k + 1)) (s := Finset.range N) ?_,
    Finset.sum_range_succ']
  · exact add_comm _ _
  · intro k hk
    have := hN hk
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · intro k hk
    have := hN hk
    simp only [Finset.coe_range, Set.mem_Iio]
    omega

structure MalcevNeumannSeries (F G : Type*) [Zero F] [LinearOrder G] where
  coeff : G → F
  isWF_support : (support coeff).IsWF

namespace MalcevNeumannSeries

section Additive

variable {F G : Type*} [LinearOrder G]

theorem coeff_injective [Zero F] :
    Injective (coeff : MalcevNeumannSeries F G → G → F)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

@[ext]
theorem ext [Zero F] {f g : MalcevNeumannSeries F G} (h : ∀ x, f.coeff x = g.coeff x) : f = g :=
  coeff_injective (funext h)

variable [AddCommGroup F]

instance : Zero (MalcevNeumannSeries F G) :=
  ⟨⟨0, by rw [support_zero]; exact Set.isWF_empty⟩⟩

instance : Add (MalcevNeumannSeries F G) :=
  ⟨fun f g => ⟨f.coeff + g.coeff,
    (f.isWF_support.union g.isWF_support).mono (support_add f.coeff g.coeff)⟩⟩

instance : Neg (MalcevNeumannSeries F G) :=
  ⟨fun f => ⟨-f.coeff, f.isWF_support.mono fun x hx h0 => hx (by simp [h0])⟩⟩

instance : Sub (MalcevNeumannSeries F G) :=
  ⟨fun f g => ⟨f.coeff - g.coeff,
    (f.isWF_support.union g.isWF_support).mono (support_sub f.coeff g.coeff)⟩⟩

instance : SMul ℕ (MalcevNeumannSeries F G) :=
  ⟨fun n f => ⟨n • f.coeff, f.isWF_support.mono fun x hx h0 => hx (by simp [h0])⟩⟩

instance : SMul ℤ (MalcevNeumannSeries F G) :=
  ⟨fun n f => ⟨n • f.coeff, f.isWF_support.mono fun x hx h0 => hx (by simp [h0])⟩⟩

@[simp] theorem coeff_zero (x : G) : (0 : MalcevNeumannSeries F G).coeff x = 0 := rfl

@[simp] theorem coeff_add (f g : MalcevNeumannSeries F G) (x : G) :
    (f + g).coeff x = f.coeff x + g.coeff x := rfl

@[simp] theorem coeff_neg (f : MalcevNeumannSeries F G) (x : G) : (-f).coeff x = -f.coeff x := rfl

@[simp] theorem coeff_sub (f g : MalcevNeumannSeries F G) (x : G) :
    (f - g).coeff x = f.coeff x - g.coeff x := rfl

instance : AddCommGroup (MalcevNeumannSeries F G) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

def coeffAddMonoidHom (x : G) : MalcevNeumannSeries F G →+ F where
  toFun f := f.coeff x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → MalcevNeumannSeries F G) (x : G) :
    (∑ i ∈ s, f i).coeff x = ∑ i ∈ s, (f i).coeff x :=
  map_sum (coeffAddMonoidHom x) f s

end Additive

variable {F G : Type*} [DivisionRing F] [Group G] [LinearOrder G] [MulLeftStrictMono G]
  [MulRightStrictMono G]

theorem finite_support_mul_term (f g : MalcevNeumannSeries F G) (x : G) :
    (support fun y => f.coeff y * g.coeff (y⁻¹ * x)).Finite :=
  (finite_inv_mul_mem f.isWF_support g.isWF_support x).subset fun _ hy =>
    ⟨left_ne_zero_of_mul hy, right_ne_zero_of_mul hy⟩

def mulCoeff (f g : MalcevNeumannSeries F G) (x : G) : F :=
  ∑ᶠ y, f.coeff y * g.coeff (y⁻¹ * x)

omit [MulLeftStrictMono G] [MulRightStrictMono G] in
theorem support_mulCoeff_subset (f g : MalcevNeumannSeries F G) :
    support (mulCoeff f g) ⊆ support f.coeff * support g.coeff := by
  intro x hx
  obtain ⟨y, hy⟩ : ∃ y, f.coeff y * g.coeff (y⁻¹ * x) ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (finsum_eq_zero_of_forall_eq_zero h)
  exact ⟨y, left_ne_zero_of_mul hy, y⁻¹ * x, right_ne_zero_of_mul hy, mul_inv_cancel_left y x⟩

instance : Mul (MalcevNeumannSeries F G) :=
  ⟨fun f g => ⟨mulCoeff f g,
    (isWF_mul f.isWF_support g.isWF_support).mono (support_mulCoeff_subset f g)⟩⟩

theorem coeff_mul (f g : MalcevNeumannSeries F G) (x : G) :
    (f * g).coeff x = ∑ᶠ y, f.coeff y * g.coeff (y⁻¹ * x) := rfl

theorem support_mul_subset (f g : MalcevNeumannSeries F G) :
    support (f * g).coeff ⊆ support f.coeff * support g.coeff :=
  support_mulCoeff_subset f g

def single (a : G) (c : F) : MalcevNeumannSeries F G :=
  ⟨Pi.single a c, (Set.finite_singleton a).isWF.mono Pi.support_single_subset⟩

omit [Group G] [MulLeftStrictMono G] [MulRightStrictMono G] in
theorem coeff_single (a : G) (c : F) (x : G) :
    (single a c).coeff x = if x = a then c else 0 := by
  simp [single, Pi.single_apply]

instance : One (MalcevNeumannSeries F G) := ⟨single 1 1⟩

omit [MulLeftStrictMono G] [MulRightStrictMono G] in
theorem one_def : (1 : MalcevNeumannSeries F G) = single 1 1 := rfl

theorem coeff_single_mul (a : G) (c : F) (f : MalcevNeumannSeries F G) (x : G) :
    (single a c * f).coeff x = c * f.coeff (a⁻¹ * x) := by
  rw [coeff_mul, finsum_eq_single _ a]
  · simp [coeff_single]
  · intro y hy
    simp [coeff_single, hy]

theorem coeff_mul_single (f : MalcevNeumannSeries F G) (a : G) (c : F) (x : G) :
    (f * single a c).coeff x = f.coeff (x * a⁻¹) * c := by
  rw [coeff_mul, finsum_eq_single _ (x * a⁻¹)]
  · simp [coeff_single, mul_inv_rev]
  · intro y hy
    have : y⁻¹ * x ≠ a := by
      intro h
      apply hy
      rw [← h]
      simp [mul_inv_rev]
    simp [coeff_single, this]

theorem single_mul_single (a b : G) (c d : F) :
    single a c * single b d = (single (a * b) (c * d) : MalcevNeumannSeries F G) := by
  ext x
  rw [coeff_single_mul, coeff_single, coeff_single]
  by_cases h : x = a * b
  · subst h
    simp
  · have : a⁻¹ * x ≠ b := fun h' => h (by rw [← h', mul_inv_cancel_left])
    simp [h, this]

theorem mul_assoc' (f g h : MalcevNeumannSeries F G) : f * g * h = f * (g * h) := by
  ext x
  simp only [coeff_mul]
  simp_rw [finsum_mul, mul_finsum]
  set Y : Set G := {y | y ∈ support f.coeff * support g.coeff ∧ y⁻¹ * x ∈ support h.coeff}
  have hY : Y.Finite :=
    finite_inv_mul_mem (isWF_mul f.isWF_support g.isWF_support) h.isWF_support x
  set Z : Set G := ⋃ y ∈ Y, {z | z ∈ support f.coeff ∧ z⁻¹ * y ∈ support g.coeff}
  have hZ : Z.Finite := hY.biUnion fun y _ => finite_inv_mul_mem f.isWF_support g.isWF_support y
  rw [finsum_comm_of_subset _ hY hZ]
  · refine finsum_congr fun z => ?_
    calc ∑ᶠ y, f.coeff z * g.coeff (z⁻¹ * y) * h.coeff (y⁻¹ * x)
        = ∑ᶠ y, f.coeff z * (g.coeff (z⁻¹ * y) * h.coeff ((z⁻¹ * y)⁻¹ * (z⁻¹ * x))) :=
          finsum_congr fun y => by simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
      _ = ∑ᶠ w, f.coeff z * (g.coeff w * h.coeff (w⁻¹ * (z⁻¹ * x))) :=
          by
            have := finsum_comp_equiv (Equiv.mulLeft z⁻¹)
              (f := fun w => f.coeff z * (g.coeff w * h.coeff (w⁻¹ * (z⁻¹ * x))))
            simpa only [Equiv.coe_mulLeft] using this
  · intro y z hne
    have h1 := left_ne_zero_of_mul hne
    have hf := left_ne_zero_of_mul h1
    have hg := right_ne_zero_of_mul h1
    have hh := right_ne_zero_of_mul hne
    have hyY : y ∈ Y := ⟨⟨z, hf, z⁻¹ * y, hg, mul_inv_cancel_left z y⟩, hh⟩
    exact ⟨hyY, Set.mem_biUnion hyY ⟨hf, hg⟩⟩

theorem one_mul' (f : MalcevNeumannSeries F G) : 1 * f = f := by
  ext x
  rw [one_def, coeff_single_mul]
  simp

theorem mul_one' (f : MalcevNeumannSeries F G) : f * 1 = f := by
  ext x
  rw [one_def, coeff_mul_single]
  simp

theorem zero_mul' (f : MalcevNeumannSeries F G) : 0 * f = 0 := by
  ext x
  simp [coeff_mul]

theorem mul_zero' (f : MalcevNeumannSeries F G) : f * 0 = 0 := by
  ext x
  simp [coeff_mul]

theorem left_distrib' (f g h : MalcevNeumannSeries F G) :
    f * (g + h) = f * g + f * h := by
  ext x
  simp only [coeff_mul, coeff_add, mul_add]
  exact finsum_add_distrib (finite_support_mul_term f g x) (finite_support_mul_term f h x)

theorem right_distrib' (f g h : MalcevNeumannSeries F G) :
    (f + g) * h = f * h + g * h := by
  ext x
  simp only [coeff_mul, coeff_add, add_mul]
  exact finsum_add_distrib (finite_support_mul_term f h x) (finite_support_mul_term g h x)

instance : Ring (MalcevNeumannSeries F G) :=
  { (inferInstance : AddCommGroup (MalcevNeumannSeries F G)) with
    mul := (· * ·)
    one := 1
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := mul_one'
    zero_mul := zero_mul'
    mul_zero := mul_zero'
    left_distrib := left_distrib'
    right_distrib := right_distrib' }

instance : Nontrivial (MalcevNeumannSeries F G) :=
  ⟨⟨0, 1, fun h => by
    have := congrArg (fun f : MalcevNeumannSeries F G => f.coeff 1) h
    change (0 : F) = (single 1 1 : MalcevNeumannSeries F G).coeff 1 at this
    simp [coeff_single] at this⟩⟩

def constantMap : F →+* MalcevNeumannSeries F G where
  toFun := single 1
  map_one' := rfl
  map_mul' a b := by rw [single_mul_single]; simp only [one_mul]
  map_zero' := by
    ext x
    simp [coeff_single]
  map_add' a b := by
    ext x
    simp only [coeff_single, coeff_add]
    split_ifs <;> simp

def groupMap : G →* MalcevNeumannSeries F G where
  toFun g := single g 1
  map_one' := rfl
  map_mul' a b := by rw [single_mul_single]; simp only [one_mul]

theorem constantMap_commute (c : F) (g : G) :
    Commute (constantMap c) (groupMap g : MalcevNeumannSeries F G) := by
  show single 1 c * single g 1 = single g 1 * single 1 c
  rw [single_mul_single, single_mul_single]
  simp only [one_mul, mul_one]

variable (F G) in
def groupAlgebraMap : MonoidAlgebra F G →+* MalcevNeumannSeries F G :=
  MonoidAlgebra.liftNCRingHom constantMap groupMap constantMap_commute

theorem groupAlgebraMap_single (g : G) (c : F) :
    groupAlgebraMap F G (MonoidAlgebra.single g c) = single g c := by
  rw [groupAlgebraMap, MonoidAlgebra.liftNCRingHom_single]
  show single 1 c * single g 1 = single g c
  rw [single_mul_single]
  simp only [one_mul, mul_one]

theorem coeff_groupAlgebraMap (x : MonoidAlgebra F G) (g : G) :
    (groupAlgebraMap F G x).coeff g = x.coeff g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single h c =>
    rw [groupAlgebraMap_single, coeff_single]
    rcases eq_or_ne g h with rfl | hg
    · simp
    · simp [hg]

theorem groupAlgebraMap_injective : Injective (groupAlgebraMap F G) := by
  intro x y h
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [← coeff_groupAlgebraMap, h, coeff_groupAlgebraMap]

theorem groupAlgebraMap_of (g : G) :
    groupAlgebraMap F G (MonoidAlgebra.of F G g) = single g 1 :=
  groupAlgebraMap_single g 1

end MalcevNeumannSeries

end

end B0171
