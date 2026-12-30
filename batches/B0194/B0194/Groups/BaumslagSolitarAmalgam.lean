module

public import B0194.Groups.BaumslagSolitar
public import B0194.Groups.FreeFactors

@[expose] public noncomputable section

namespace B0194.BaumslagSolitar

open Monoid AmalgamatedProduct

def powers {G : Type*} [Group G] (x : G) : Multiplicative ℤ →* G where
  toFun k := x ^ k.toAdd
  map_one' := zpow_zero x
  map_mul' i j := zpow_add x i.toAdd j.toAdd

theorem powers_injective {G : Type*} [Group G] {x : G} (h : ¬ IsOfFinOrder x) :
    Function.Injective (powers x) := fun _ _ he =>
  Multiplicative.toAdd.injective ((injective_zpow_iff_not_isOfFinOrder.mpr h) he)

theorem exponent_powers_stable (n : ℕ) (k : Multiplicative ℤ) :
    exponent n (powers (stable n) k) = k := by
  change exponent n (stable n ^ k.toAdd) = k
  rw [map_zpow, exponent_stable, ← ofAdd_zsmul]
  simp

theorem exponent_powers_base (n : ℕ) (k : Multiplicative ℤ) :
    exponent n (powers (base n) k) = 1 := by
  change exponent n (base n ^ k.toAdd) = 1
  rw [map_zpow, exponent_base, one_zpow]

def cyclicMap (n : ℕ) (b : Bool) : Multiplicative ℤ →* BaumslagSolitar n :=
  if b then powers (stable n) else powers (base n)

abbrev Amalgam (n : ℕ) := GroupProduct (cyclicMap n)

def outer (n : ℕ) (b : Bool) : Multiplicative ℤ →* BaumslagSolitar n :=
  cyclicMap n (!b)

def endpoint (n : ℕ) (b : Bool) : Amalgam n :=
  factor (cyclicMap n) b (if b then base n else stable n)

def middle (n : ℕ) : Amalgam n := factor (cyclicMap n) false (base n)

theorem middle_eq (n : ℕ) : factor (cyclicMap n) true (stable n) = middle n := by
  have he (b : Bool) := PushoutI.of_apply_eq_base (cyclicMap n) b (Multiplicative.ofAdd 1)
  have ht := (he true).trans (he false).symm
  change factor (cyclicMap n) true (stable n ^ (1 : ℤ)) =
    factor (cyclicMap n) false (base n ^ (1 : ℤ)) at ht
  rwa [zpow_one, zpow_one] at ht

theorem first_relation (n : ℕ) :
    (endpoint n false)⁻¹ * middle n * endpoint n false = middle n ^ n := by
  let i := factor (cyclicMap n) false
  change (i (stable n))⁻¹ * i (base n) * i (stable n) = i (base n) ^ n
  rw [← map_inv, ← map_mul, ← map_mul, conjugate, map_pow]

theorem second_relation (n : ℕ) :
    (middle n)⁻¹ * endpoint n true * middle n = endpoint n true ^ n := by
  rw [← middle_eq]
  let i := factor (cyclicMap n) true
  change (i (stable n))⁻¹ * i (base n) * i (stable n) = i (base n) ^ n
  rw [← map_inv, ← map_mul, ← map_mul, conjugate, map_pow]

variable {n : ℕ} (hn : 0 < n)

include hn in
theorem cyclicMap_injective (b : Bool) : Function.Injective (cyclicMap n b) := by
  cases b
  · exact powers_injective (base_infinite_order hn)
  exact Function.LeftInverse.injective (exponent_powers_stable n)

include hn in
theorem outer_disjoint (b : Bool) (x : Multiplicative ℤ) (hx : x ≠ 1) :
    outer n b x ∉ (cyclicMap n b).range := by
  rintro ⟨y, hy⟩
  have he := congrArg (exponent n) hy
  cases b
  · change exponent n (powers (base n) y) = exponent n (powers (stable n) x) at he
    rw [exponent_powers_base, exponent_powers_stable] at he
    exact hx he.symm
  change exponent n (powers (stable n) y) = exponent n (powers (base n) x) at he
  rw [exponent_powers_base, exponent_powers_stable] at he
  subst y
  have hz : cyclicMap n false x = 1 := hy.symm.trans (map_one _)
  exact hx (cyclicMap_injective hn false (hz.trans (map_one _).symm))

abbrev Boundary := FreeProduct (Multiplicative ℤ)

def interchange : Boundary →* Boundary :=
  CoprodI.lift fun b => CoprodI.of (M := fun _ : Bool => Multiplicative ℤ) (i := !b)

theorem interchange_of (b : Bool) (x : Multiplicative ℤ) :
    interchange (CoprodI.of (i := b) x) = CoprodI.of (i := !b) x :=
  CoprodI.lift_of (M := fun _ : Bool => Multiplicative ℤ)
    (fun b => CoprodI.of (M := fun _ : Bool => Multiplicative ℤ) (i := !b)) (i := b) x

theorem interchange_injective : Function.Injective interchange := by
  have he : interchange.comp interchange = MonoidHom.id _ := by
    apply CoprodI.ext_hom
    intro b
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, interchange_of, interchange_of, Bool.not_not]
    rfl
  exact Function.LeftInverse.injective (show Function.LeftInverse interchange interchange from
    fun x => DFunLike.congr_fun he x)

def edgeMap (n : ℕ) (b : Bool) : Boundary →* Amalgam n :=
  let f := freeMap (cyclicMap n) (outer n)
  if b then f.comp interchange else f

theorem edgeMap_of (n : ℕ) (b i : Bool) (x : Multiplicative ℤ) :
    edgeMap n b (CoprodI.of (i := i) x) = endpoint n (if b then !i else i) ^ x.toAdd := by
  cases b <;> cases i <;>
    simp only [edgeMap, Bool.false_eq_true, ite_false, ite_true, MonoidHom.comp_apply,
      interchange_of, freeMap_of, endpoint, ← map_zpow] <;> rfl

abbrev Cycle (n : ℕ) := GroupProduct (edgeMap n)

include hn in
theorem cycle_classT : ClassT (Cycle n) ∧ IsTorsionFree (Cycle n) := by
  apply AmalgamatedProduct.classT_isTorsionFree
  · have hf := freeMap_injective _ _ (cyclicMap_injective hn) (outer_disjoint hn)
    intro b
    cases b
    · exact hf
    exact hf.comp interchange_injective
  exact AmalgamatedProduct.classT_isTorsionFree (cyclicMap_injective hn)
    (classT_isTorsionFree hn)

end B0194.BaumslagSolitar
