module

public import B0192.Rational.Value
public import B0192.Rational.Complexity
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Field.Subfield.Basic

@[expose] public section

namespace B0192

noncomputable section

section Inversion

variable {D : Type*} [DivisionRing D]

theorem extendedAdd_eq_some {x y : Option D} {d : D} (h : extendedAdd x y = some d) :
    ∃ a b, x = some a ∧ y = some b ∧ d = a + b := by
  cases x with
  | none => exact absurd h (by simp)
  | some a =>
    cases y with
    | none => exact absurd h (by simp)
    | some b =>
      rw [extendedAdd_some, Option.some.injEq] at h
      exact ⟨a, b, rfl, rfl, h.symm⟩

theorem extendedMul_eq_some {x y : Option D} {d : D} (h : extendedMul x y = some d) :
    ∃ a b, x = some a ∧ y = some b ∧ d = a * b := by
  cases x with
  | none => exact absurd h (by simp)
  | some a =>
    cases y with
    | none => exact absurd h (by simp)
    | some b =>
      rw [extendedMul_some, Option.some.injEq] at h
      exact ⟨a, b, rfl, rfl, h.symm⟩

theorem extendedInv_eq_some {x : Option D} {d : D} (h : extendedInv x = some d) :
    ∃ a, x = some a ∧ a ≠ 0 ∧ d = a⁻¹ := by
  cases x with
  | none => exact absurd h (by simp)
  | some a =>
    by_cases ha : a = 0
    · rw [ha, extendedInv_some_zero] at h
      exact absurd h (by simp)
    · rw [extendedInv_some_of_ne ha, Option.some.injEq] at h
      exact ⟨a, rfl, ha, h.symm⟩

end Inversion

variable {U U' : Type*} [Group U] [Group U']

mutual

def RationalTerm.mapUnits (ψ : U →* U') : RationalTerm U → RationalTerm U'
  | .mono m => .mono (m.mapUnits ψ)
  | .add m t => .add (m.mapUnits ψ) (t.mapUnits ψ)

def RationalMonomial.mapUnits (ψ : U →* U') : RationalMonomial U → RationalMonomial U'
  | .unit u => .unit (ψ u)
  | .atom f m => .atom (f.mapUnits ψ) (m.mapUnits ψ)

end

mutual

def RationalTerm.unitSet : RationalTerm U → Set U
  | .mono m => m.unitSet
  | .add m t => m.unitSet ∪ t.unitSet

def RationalMonomial.unitSet : RationalMonomial U → Set U
  | .unit u => {u}
  | .atom f m => f.unitSet ∪ m.unitSet

end

mutual

theorem RationalTerm.tree_mapUnits (ψ : U →* U') :
    ∀ t : RationalTerm U, (t.mapUnits ψ).tree = t.tree
  | .mono m => RationalMonomial.tree_mapUnits ψ m
  | .add m t => by
    change (m.mapUnits ψ).tree + (t.mapUnits ψ).tree = m.tree + t.tree
    rw [RationalMonomial.tree_mapUnits ψ m, RationalTerm.tree_mapUnits ψ t]

theorem RationalMonomial.tree_mapUnits (ψ : U →* U') :
    ∀ m : RationalMonomial U, (m.mapUnits ψ).tree = m.tree
  | .unit _ => rfl
  | .atom f m => by
    rw [RationalMonomial.mapUnits, RationalMonomial.tree_atom, RationalMonomial.tree_atom,
      RationalTerm.tree_mapUnits ψ f, RationalMonomial.tree_mapUnits ψ m]

end

section Value

variable {D : Type*} [DivisionRing D]

mutual

theorem RationalTerm.value_mapUnits (ψ : U →* U') (φ : U' →* Dˣ) :
    ∀ t : RationalTerm U, (t.mapUnits ψ).value φ = t.value (φ.comp ψ)
  | .mono m => RationalMonomial.value_mapUnits ψ φ m
  | .add m t => by
    rw [RationalTerm.mapUnits, RationalTerm.value_add, RationalTerm.value_add,
      RationalMonomial.value_mapUnits ψ φ m, RationalTerm.value_mapUnits ψ φ t]

theorem RationalMonomial.value_mapUnits (ψ : U →* U') (φ : U' →* Dˣ) :
    ∀ m : RationalMonomial U, (m.mapUnits ψ).value φ = m.value (φ.comp ψ)
  | .unit u => by
    rw [RationalMonomial.mapUnits, RationalMonomial.value_unit, RationalMonomial.value_unit,
      MonoidHom.comp_apply]
  | .atom f m => by
    rw [RationalMonomial.mapUnits, RationalMonomial.value_atom, RationalMonomial.value_atom,
      RationalTerm.value_mapUnits ψ φ f, RationalMonomial.value_mapUnits ψ φ m]

end

variable (φ : U →* Dˣ) (K : Subfield D)

mutual

theorem RationalTerm.value_mem :
    ∀ t : RationalTerm U, (∀ u ∈ t.unitSet, (φ u : D) ∈ K) → ∀ {d : D}, t.value φ = some d → d ∈ K
  | .mono m, hu, _, h => RationalMonomial.value_mem m hu h
  | .add m t, hu, _, h => by
    rw [RationalTerm.value_add] at h
    obtain ⟨a, b, ha, hb, rfl⟩ := extendedAdd_eq_some h
    exact K.add_mem (RationalMonomial.value_mem m (fun u hu' => hu u (Or.inl hu')) ha)
      (RationalTerm.value_mem t (fun u hu' => hu u (Or.inr hu')) hb)

theorem RationalMonomial.value_mem :
    ∀ m : RationalMonomial U, (∀ u ∈ m.unitSet, (φ u : D) ∈ K) → ∀ {d : D},
      m.value φ = some d → d ∈ K
  | .unit u, hu, _, h => by
    rw [RationalMonomial.value_unit, Option.some.injEq] at h
    rw [← h]
    exact hu u rfl
  | .atom f m, hu, _, h => by
    rw [RationalMonomial.value_atom] at h
    obtain ⟨a, b, ha, hb, rfl⟩ := extendedMul_eq_some h
    obtain ⟨c, hc, -, rfl⟩ := extendedInv_eq_some ha
    exact K.mul_mem (K.inv_mem (RationalTerm.value_mem f (fun u hu' => hu u (Or.inl hu')) hc))
      (RationalMonomial.value_mem m (fun u hu' => hu u (Or.inr hu')) hb)

end

end Value

section Subgroup

variable {H : Subgroup U}

theorem RationalMonomial.unitSet_mulRight_subset {v : U} (hv : v ∈ H) :
    ∀ m : RationalMonomial U, m.unitSet ⊆ H → (m.mulRight v).unitSet ⊆ H
  | .unit u, h => by
    show {u * v} ⊆ (H : Set U)
    rw [Set.singleton_subset_iff]
    exact H.mul_mem (h rfl) hv
  | .atom f m, h => by
    show f.unitSet ∪ (m.mulRight v).unitSet ⊆ (H : Set U)
    exact Set.union_subset (fun x hx => h (Or.inl hx))
      (unitSet_mulRight_subset hv m fun x hx => h (Or.inr hx))

omit [Group U] in
theorem RationalTerm.unitSet_map_subset {S : Set U}
    {φ : RationalMonomial U → RationalMonomial U} (hφ : ∀ m, m.unitSet ⊆ S → (φ m).unitSet ⊆ S) :
    ∀ t : RationalTerm U, t.unitSet ⊆ S → (t.map φ).unitSet ⊆ S
  | .mono m, h => hφ m h
  | .add m t, h => by
    show (φ m).unitSet ∪ (t.map φ).unitSet ⊆ S
    exact Set.union_subset (hφ m fun x hx => h (Or.inl hx))
      (unitSet_map_subset hφ t fun x hx => h (Or.inr hx))

theorem RationalTerm.unitSet_mulRight_subset {v : U} (hv : v ∈ H) (t : RationalTerm U)
    (h : t.unitSet ⊆ H) : (t.mulRight v).unitSet ⊆ H :=
  unitSet_map_subset (fun m => m.unitSet_mulRight_subset hv) t h

theorem RationalMonomial.unitSet_mulLeft_subset {u : U} (hu : u ∈ H) :
    ∀ m : RationalMonomial U, m.unitSet ⊆ H → (m.mulLeft u).unitSet ⊆ H
  | .unit u', h => by
    show {u * u'} ⊆ (H : Set U)
    rw [Set.singleton_subset_iff]
    exact H.mul_mem hu (h rfl)
  | .atom f m, h => by
    show (f.mulRight u⁻¹).unitSet ∪ m.unitSet ⊆ (H : Set U)
    exact Set.union_subset
      (f.unitSet_mulRight_subset (H.inv_mem hu) fun x hx => h (Or.inl hx))
      fun x hx => h (Or.inr hx)

theorem RationalTerm.unitSet_mulLeft_subset {u : U} (hu : u ∈ H) (t : RationalTerm U)
    (h : t.unitSet ⊆ H) : (t.mulLeft u).unitSet ⊆ H :=
  unitSet_map_subset (fun m => m.unitSet_mulLeft_subset hu) t h

omit [Group U] in
theorem RationalTerm.unitSet_append :
    ∀ t t' : RationalTerm U, (t.append t').unitSet = t.unitSet ∪ t'.unitSet
  | .mono _, _ => rfl
  | .add m t, t' => by
    show m.unitSet ∪ (t.append t').unitSet = (m.unitSet ∪ t.unitSet) ∪ t'.unitSet
    rw [unitSet_append t t', Set.union_assoc]

theorem RationalMonomial.unitSet_mul_subset :
    ∀ m m' : RationalMonomial U, m.unitSet ⊆ H → m'.unitSet ⊆ H → (m.mul m').unitSet ⊆ H
  | .unit u, m', h, h' => m'.unitSet_mulLeft_subset (h rfl) h'
  | .atom f m, m', h, h' => by
    show f.unitSet ∪ (m.mul m').unitSet ⊆ (H : Set U)
    exact Set.union_subset (fun x hx => h (Or.inl hx))
      (unitSet_mul_subset m m' (fun x hx => h (Or.inr hx)) h')

theorem RationalTerm.unitSet_mul_subset :
    ∀ t t' : RationalTerm U, t.unitSet ⊆ H → t'.unitSet ⊆ H → (t.mul t').unitSet ⊆ H
  | .mono m, t', h, h' =>
    unitSet_map_subset (fun m' hm' => RationalMonomial.unitSet_mul_subset m m' h hm') t' h'
  | .add m t, t', h, h' => by
    show ((t'.map (m.mul ·)).append (t.mul t')).unitSet ⊆ (H : Set U)
    rw [unitSet_append]
    exact Set.union_subset
      (unitSet_map_subset (fun m' hm' => RationalMonomial.unitSet_mul_subset m m'
        (fun x hx => h (Or.inl hx)) hm') t' h')
      (unitSet_mul_subset t t' (fun x hx => h (Or.inr hx)) h')

theorem RationalTerm.unitSet_star_subset (t : RationalTerm U) (h : t.unitSet ⊆ H) :
    t.star.unitSet ⊆ H := by
  show t.unitSet ∪ {1} ⊆ (H : Set U)
  exact Set.union_subset h (Set.singleton_subset_iff.2 H.one_mem)

omit [Group U] in
theorem RationalTerm.unitSet_ofUnit (u : U) : (ofUnit u).unitSet = {u} :=
  rfl

end Subgroup

end

end B0192
