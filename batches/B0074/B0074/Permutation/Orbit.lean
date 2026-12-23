module

public import B0074.Shift
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0074

variable {Y : Type*} {m : ℕ} (S : Multiplicative (ZMod m) →* Equiv.Perm Y)

noncomputable def orbitRep (y : Y) : Y :=
  @Classical.epsilon Y ⟨y⟩ fun z => ∃ a, S a y = z

theorem exists_apply_eq_orbitRep (y : Y) : ∃ a, S a y = orbitRep S y :=
  Classical.epsilon_spec (p := fun z => ∃ a, S a y = z) ⟨y, 1, by simp⟩

theorem orbitRep_apply (a : Multiplicative (ZMod m)) (y : Y) :
    orbitRep S (S a y) = orbitRep S y := by
  unfold orbitRep
  congr 1
  funext z
  apply propext
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b * a, by rw [map_mul, Equiv.Perm.mul_apply, hb]⟩
  · rintro ⟨b, hb⟩
    exact ⟨b * a⁻¹, by rw [← hb, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right]⟩

theorem exists_apply_orbitRep_eq (y : Y) :
    ∃ a : ZMod m, S (Multiplicative.ofAdd a) (orbitRep S y) = y := by
  obtain ⟨a, ha⟩ := exists_apply_eq_orbitRep S y
  refine ⟨(a⁻¹).toAdd, ?_⟩
  rw [ofAdd_toAdd, ← ha, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Equiv.Perm.one_apply]

noncomputable def orbitCoord (y : Y) : ZMod m :=
  (exists_apply_orbitRep_eq S y).choose

theorem orbitCoord_spec (y : Y) :
    S (Multiplicative.ofAdd (orbitCoord S y)) (orbitRep S y) = y :=
  (exists_apply_orbitRep_eq S y).choose_spec

variable {S}

theorem orbitCoord_apply (hfree : ∀ a b y, S a y = S b y → a = b) (a : ZMod m) (y : Y) :
    orbitCoord S (S (Multiplicative.ofAdd a) y) = a + orbitCoord S y := by
  apply Multiplicative.ofAdd.injective
  apply hfree _ _ (orbitRep S y)
  have h1 := orbitCoord_spec S (S (Multiplicative.ofAdd a) y)
  rw [orbitRep_apply] at h1
  rw [h1, ofAdd_add, map_mul, Equiv.Perm.mul_apply, orbitCoord_spec]

variable (S)

def CommutesWith (Q : Subgroup (Equiv.Perm Y)) : Prop :=
  ∀ q ∈ Q, ∀ a, Commute q (S a)

variable {Q : Subgroup (Equiv.Perm Y)} (y₀ : Y)

noncomputable def orbitCocycle (q : Q) : ZMod m :=
  -orbitCoord S (((q : Equiv.Perm Y))⁻¹ y₀)

variable {S}

theorem apply_comm (hQ : CommutesWith S Q) {q : Equiv.Perm Y}
    (hq : q ∈ Q) (a : Multiplicative (ZMod m)) (y : Y) : q (S a y) = S a (q y) :=
  congrArg (fun π : Equiv.Perm Y => π y) (hQ q hq a).eq

theorem orbitCocycle_mul (hfree : ∀ a b y, S a y = S b y → a = b) (hQ : CommutesWith S Q)
    (g q : Q) (a : ZMod m) (hg : (g : Equiv.Perm Y) y₀ = S (Multiplicative.ofAdd a) y₀) :
    orbitCocycle S y₀ (g * q) = a + orbitCocycle S y₀ q := by
  have hg' : ((g : Equiv.Perm Y))⁻¹ y₀ = S (Multiplicative.ofAdd (-a)) y₀ := by
    rw [Equiv.Perm.inv_eq_iff_eq, apply_comm hQ g.2, hg, ← Equiv.Perm.mul_apply, ← map_mul,
      ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one, Equiv.Perm.one_apply]
  have hq := apply_comm hQ (inv_mem q.2) (Multiplicative.ofAdd (-a)) y₀
  unfold orbitCocycle
  rw [Subgroup.coe_mul, mul_inv_rev, Equiv.Perm.mul_apply, hg', hq, orbitCoord_apply hfree]
  ring

end B0074
