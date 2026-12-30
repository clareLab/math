module

public import B0192.Propositions
public import B0192.Tree.Potential
public import Mathlib.Tactic.Group

@[expose] public section

namespace B0192

universe u

open MulAction

theorem nonempty_some_congr {α : Type*} {s t : Set α} (hs : s.Nonempty) (ht : t.Nonempty)
    (h : s = t) : hs.some = ht.some := by
  subst h
  rfl

section OrbitRepresentative

variable {α : Type*}

noncomputable def orbitRep (H : Type*) [Group H] [MulAction H α] (x : α) : α :=
  (nonempty_orbit (M := H) x).some

theorem orbitRep_smul {H : Type*} [Group H] [MulAction H α] (h : H) (x : α) :
    orbitRep H (h • x) = orbitRep H x :=
  nonempty_some_congr _ _ (orbit_smul h x)

theorem orbitRep_mem {H : Type*} [Group H] [MulAction H α] (x : α) :
    orbitRep H x ∈ orbit H x :=
  Set.Nonempty.some_mem _

noncomputable def transporter (H : Type*) [Group H] [MulAction H α] (x : α) : H :=
  (Classical.choose (mem_orbit_iff.1 (orbitRep_mem (H := H) x)))⁻¹

theorem transporter_smul {H : Type*} [Group H] [MulAction H α] (x : α) :
    transporter H x • orbitRep H x = x := by
  rw [transporter, inv_smul_eq_iff]
  exact (Classical.choose_spec (mem_orbit_iff.1 (orbitRep_mem (H := H) x))).symm

end OrbitRepresentative

namespace TreeAction

variable {H : Type u} [Group H] (T : TreeAction H) {A : Type*} [AddCommGroup A]

theorem adj_of_smul {h : H} {x y : T.V} (hxy : T.graph.Adj (h • x) (h • y)) :
    T.graph.Adj x y := by
  have := T.map_adj h⁻¹ hxy
  rwa [inv_smul_smul, inv_smul_smul] at this

noncomputable def edgeRep (x y : T.V) : T.V × T.V :=
  (show (orbit H (x, y) ∪ orbit H (y, x)).Nonempty from
    ⟨(x, y), Or.inl (mem_orbit_self _)⟩).some

def IsPositive (x y : T.V) : Prop :=
  T.edgeRep x y ∈ orbit H (x, y)

theorem edgeRep_comm (x y : T.V) : T.edgeRep x y = T.edgeRep y x :=
  nonempty_some_congr _ _ (Set.union_comm _ _)

theorem edgeRep_smul (h : H) (x y : T.V) : T.edgeRep (h • x) (h • y) = T.edgeRep x y := by
  refine nonempty_some_congr _ _ ?_
  rw [show ((h • x, h • y) : T.V × T.V) = h • (x, y) from rfl,
    show ((h • y, h • x) : T.V × T.V) = h • (y, x) from rfl, orbit_smul, orbit_smul]

theorem isPositive_smul (h : H) (x y : T.V) :
    T.IsPositive (h • x) (h • y) ↔ T.IsPositive x y := by
  unfold IsPositive
  rw [edgeRep_smul, show ((h • x, h • y) : T.V × T.V) = h • (x, y) from rfl, orbit_smul]

theorem isPositive_iff_not {x y : T.V} (hxy : T.graph.Adj x y) :
    T.IsPositive x y ↔ ¬ T.IsPositive y x := by
  unfold IsPositive
  rw [edgeRep_comm T y x]
  have hmem : T.edgeRep x y ∈ orbit H (x, y) ∪ orbit H (y, x) := Set.Nonempty.some_mem _
  constructor
  · intro h1 h2
    have e1 := orbit_eq_iff.2 h1
    have e2 := orbit_eq_iff.2 h2
    have hyx : (y, x) ∈ orbit H (x, y) := by
      rw [← orbit_eq_iff, ← e2, e1]
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 hyx
    exact T.no_inversion g hxy (congrArg Prod.fst hg) (congrArg Prod.snd hg)
  · intro h2
    exact hmem.resolve_right h2

theorem transporter_mem (h : H) (x : T.V) :
    (transporter H (h • x))⁻¹ * h * transporter H x ∈ stabilizer H (orbitRep H x) := by
  rw [mem_stabilizer_iff, mul_smul, mul_smul, transporter_smul, inv_smul_eq_iff,
    ← orbitRep_smul h x, transporter_smul]

noncomputable def cocycle (c : T.V → H → A) (h : H) (x : T.V) : A :=
  c (orbitRep H x) ((transporter H (h • x))⁻¹ * h * transporter H x)

noncomputable def edgeTerm (c : T.V → H → A) (x y : T.V) : A :=
  T.cocycle c (transporter H (x, y)) (orbitRep H (x, y)).1 -
    T.cocycle c (transporter H (x, y)) (orbitRep H (x, y)).2

variable {T} {c : T.V → H → A}
  (hmul : ∀ x s t, s ∈ stabilizer H x → t ∈ stabilizer H x → c x (s * t) = c x s + c x t)
  (hequiv : ∀ (h : H) (x : T.V) (s : H), s ∈ stabilizer H x → c (h • x) (h * s * h⁻¹) = c x s)
  (hedge : ∀ x y : T.V, T.graph.Adj x y → ∀ s, s ∈ stabilizer H x → s ∈ stabilizer H y →
    c x s = c y s)

include hmul in
theorem cocycle_mul (h h' : H) (x : T.V) :
    T.cocycle c (h * h') x = T.cocycle c h (h' • x) + T.cocycle c h' x := by
  have h1 := T.transporter_mem h (h' • x)
  have h2 := T.transporter_mem h' x
  rw [orbitRep_smul] at h1
  unfold cocycle
  rw [orbitRep_smul, ← hmul _ _ _ h1 h2, mul_smul]
  congr 1
  group

omit [AddCommGroup A] in
include hequiv in
theorem cocycle_of_mem {s : H} {x : T.V} (hs : s ∈ stabilizer H x) :
    T.cocycle c s x = c x s := by
  have hsx : s • x = x := hs
  have hm := T.transporter_mem s x
  rw [hsx] at hm
  have key := hequiv (transporter H x) (orbitRep H x) _ hm
  rw [transporter_smul, show transporter H x * ((transporter H x)⁻¹ * s * transporter H x) *
    (transporter H x)⁻¹ = s by group] at key
  unfold cocycle
  rw [hsx, key]

include hmul hequiv hedge in
theorem cocycle_sub_mul_mem {p q : T.V} (hpq : T.graph.Adj p q) (k m : H)
    (hm₁ : m ∈ stabilizer H p) (hm₂ : m ∈ stabilizer H q) :
    T.cocycle c (k * m) p - T.cocycle c (k * m) q = T.cocycle c k p - T.cocycle c k q := by
  have e₁ : m • p = p := hm₁
  have e₂ : m • q = q := hm₂
  rw [cocycle_mul hmul, cocycle_mul hmul, e₁, e₂, cocycle_of_mem hequiv hm₁,
    cocycle_of_mem hequiv hm₂, hedge p q hpq m hm₁ hm₂]
  abel

include hmul hequiv hedge in
theorem edgeTerm_smul (h : H) {x y : T.V} (hxy : T.graph.Adj x y) :
    T.edgeTerm c (h • x) (h • y) = T.cocycle c h x - T.cocycle c h y + T.edgeTerm c x y := by
  unfold edgeTerm
  have hk : transporter H (x, y) • orbitRep H (x, y) = (x, y) := transporter_smul _
  have hk' : transporter H (h • x, h • y) • orbitRep H (h • x, h • y) = (h • x, h • y) :=
    transporter_smul _
  have hp : orbitRep H (h • x, h • y) = orbitRep H (x, y) := orbitRep_smul h (x, y)
  rw [hp] at hk' ⊢
  generalize orbitRep H (x, y) = p at hk hk' ⊢
  generalize transporter H (x, y) = k at hk ⊢
  generalize transporter H (h • x, h • y) = k' at hk' ⊢
  obtain ⟨p₁, p₂⟩ := p
  have hk₁ : k • p₁ = x := congrArg Prod.fst hk
  have hk₂ : k • p₂ = y := congrArg Prod.snd hk
  have hk'₁ : k' • p₁ = h • x := congrArg Prod.fst hk'
  have hk'₂ : k' • p₂ = h • y := congrArg Prod.snd hk'
  have hadj : T.graph.Adj p₁ p₂ := T.adj_of_smul (h := k) (by rw [hk₁, hk₂]; exact hxy)
  have hm₁ : (h * k)⁻¹ * k' ∈ stabilizer H p₁ := by
    rw [mem_stabilizer_iff, mul_smul, hk'₁, mul_inv_rev, mul_smul, inv_smul_smul, ← hk₁,
      inv_smul_smul]
  have hm₂ : (h * k)⁻¹ * k' ∈ stabilizer H p₂ := by
    rw [mem_stabilizer_iff, mul_smul, hk'₂, mul_inv_rev, mul_smul, inv_smul_smul, ← hk₂,
      inv_smul_smul]
  have hsplit : k' = h * k * ((h * k)⁻¹ * k') := by group
  dsimp only
  rw [hsplit, cocycle_sub_mul_mem hmul hequiv hedge hadj _ _ hm₁ hm₂, cocycle_mul hmul,
    cocycle_mul hmul, hk₁, hk₂]
  abel

include hmul hequiv hedge in
theorem exists_monoidHom_extending :
    ∃ χ : H →* Multiplicative A, ∀ x s, s ∈ stabilizer H x →
      Multiplicative.toAdd (χ s) = c x s := by
  classical
  let E : T.V → T.V → A := fun x y =>
    if T.IsPositive x y then T.edgeTerm c x y else -T.edgeTerm c y x
  have hanti : ∀ x y, T.graph.Adj x y → E y x = -E x y := by
    intro x y hxy
    by_cases hp : T.IsPositive x y
    · have hn : ¬ T.IsPositive y x := (T.isPositive_iff_not hxy).1 hp
      simp only [E, hp, hn, ite_true, ite_false]
    · have hn : T.IsPositive y x := by
        by_contra hn
        exact hp ((T.isPositive_iff_not hxy).2 hn)
      simp only [E, hp, hn, ite_true, ite_false, neg_neg]
  have hlaw : ∀ (h : H) x y, T.graph.Adj x y →
      E (h • x) (h • y) = T.cocycle c h x - T.cocycle c h y + E x y := by
    intro h x y hxy
    by_cases hp : T.IsPositive x y
    · have hp' : T.IsPositive (h • x) (h • y) := (T.isPositive_smul h x y).2 hp
      simp only [E, hp, hp', ite_true]
      exact edgeTerm_smul hmul hequiv hedge h hxy
    · have hp' : ¬ T.IsPositive (h • x) (h • y) := fun h' => hp ((T.isPositive_smul h x y).1 h')
      simp only [E, hp, hp', ite_false]
      rw [edgeTerm_smul hmul hequiv hedge h hxy.symm]
      abel
  obtain ⟨P, hP⟩ := exists_potential_of_isTree T.isTree E hanti
  let α : H → T.V → A := fun h x => T.cocycle c h x + P (h • x) - P x
  have hedgeconst : ∀ h x y, T.graph.Adj x y → α h x = α h y := by
    intro h x y hxy
    have h1 := hP x y hxy
    have h2 := hP (h • x) (h • y) (T.map_adj h hxy)
    rw [hlaw h x y hxy] at h2
    rw [← sub_eq_zero]
    have key : α h x - α h y = (T.cocycle c h x - T.cocycle c h y + E x y) -
        (P (h • y) - P (h • x)) - (E x y - (P y - P x)) := by
      simp only [α]
      abel
    rw [key, ← h2, ← h1]
    abel
  have hconst : ∀ h x y, α h x = α h y := by
    intro h x y
    obtain ⟨q⟩ := T.isTree.connected.preconnected x y
    induction q with
    | nil => rfl
    | cons hadj q ih => exact (hedgeconst h _ _ hadj).trans ih
  obtain ⟨x₀⟩ := T.isTree.connected.nonempty
  refine ⟨MonoidHom.mk' (fun h => Multiplicative.ofAdd (α h x₀)) fun h h' => ?_,
    fun x s hs => ?_⟩
  · rw [← ofAdd_add]
    congr 1
    rw [hconst h x₀ (h' • x₀)]
    simp only [α]
    rw [cocycle_mul hmul, mul_smul]
    abel
  · show α s x₀ = c x s
    have hsx : s • x = x := hs
    rw [hconst s x₀ x]
    simp only [α]
    rw [hsx, cocycle_of_mem hequiv hs]
    abel

end TreeAction

end B0192
