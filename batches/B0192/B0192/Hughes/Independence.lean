module

public import B0192.Hughes.UnitClosure
public import B0192.Propositions

@[expose] public section

namespace B0192

noncomputable section

section Kernel

variable {G : Type*} [Group G]

def kernelSubgroup {P : Subgroup G} (β : P →* Multiplicative ℤ) : Subgroup G :=
  β.ker.map P.subtype

theorem mem_kernelSubgroup {P : Subgroup G} {β : P →* Multiplicative ℤ} {g : G} :
    g ∈ kernelSubgroup β ↔ ∃ hg : g ∈ P, β ⟨g, hg⟩ = 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩
  · rintro ⟨hg, h⟩
    exact ⟨⟨g, hg⟩, h, rfl⟩

theorem kernelSubgroup_le {P : Subgroup G} (β : P →* Multiplicative ℤ) : kernelSubgroup β ≤ P :=
  fun _ h => (mem_kernelSubgroup.1 h).1

theorem mem_kernelSubgroup_iff_conj {P : Subgroup G} (β : P →* Multiplicative ℤ) {s : G}
    (hs : s ∈ P) (h : G) : h ∈ kernelSubgroup β ↔ s * h * s⁻¹ ∈ kernelSubgroup β := by
  constructor
  · rintro hh
    obtain ⟨hP, h1⟩ := mem_kernelSubgroup.1 hh
    refine mem_kernelSubgroup.2 ⟨P.mul_mem (P.mul_mem hs hP) (P.inv_mem hs), ?_⟩
    have e : (⟨s * h * s⁻¹, P.mul_mem (P.mul_mem hs hP) (P.inv_mem hs)⟩ : P) =
        ⟨s, hs⟩ * ⟨h, hP⟩ * (⟨s, hs⟩ : P)⁻¹ := rfl
    rw [e, map_mul, map_mul, h1, mul_one, map_inv, mul_inv_cancel]
  · rintro hh
    obtain ⟨hP, h1⟩ := mem_kernelSubgroup.1 hh
    have hP' : h ∈ P := by
      have := P.mul_mem (P.mul_mem (P.inv_mem hs) hP) hs
      rwa [show s⁻¹ * (s * h * s⁻¹) * s = h by group] at this
    refine mem_kernelSubgroup.2 ⟨hP', ?_⟩
    have e : (⟨s * h * s⁻¹, hP⟩ : P) = ⟨s, hs⟩ * ⟨h, hP'⟩ * (⟨s, hs⟩ : P)⁻¹ := rfl
    rw [e, map_mul, map_mul, map_inv] at h1
    have h2 : β ⟨s, hs⟩ * β ⟨h, hP'⟩ * (β ⟨s, hs⟩)⁻¹ = β ⟨h, hP'⟩ := by
      rw [mul_comm (β ⟨s, hs⟩), mul_assoc, mul_inv_cancel, mul_one]
    rw [← h2]
    exact h1

theorem exists_mul_zpow_mem_kernelSubgroup {P : Subgroup G} (β : P →* Multiplicative ℤ) {s : G}
    (hs : s ∈ P) (hβ : β ⟨s, hs⟩ = Multiplicative.ofAdd 1) :
    ∀ l ∈ P, ∃ j : ℤ, l * s ^ (-j) ∈ kernelSubgroup β := by
  intro l hl
  refine ⟨Multiplicative.toAdd (β ⟨l, hl⟩), mem_kernelSubgroup.2
    ⟨P.mul_mem hl (P.zpow_mem hs _), ?_⟩⟩
  have e : (⟨l * s ^ (-Multiplicative.toAdd (β ⟨l, hl⟩)), P.mul_mem hl (P.zpow_mem hs _)⟩ : P) =
      ⟨l, hl⟩ * (⟨s, hs⟩ : P) ^ (-Multiplicative.toAdd (β ⟨l, hl⟩)) := rfl
  rw [e, map_mul, map_zpow, hβ, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_neg, ofAdd_toAdd,
    mul_inv_cancel]

theorem zpow_mem_kernelSubgroup_iff {P : Subgroup G} (β : P →* Multiplicative ℤ) {s : G}
    (hs : s ∈ P) (hβ : β ⟨s, hs⟩ = Multiplicative.ofAdd 1) (j : ℤ) :
    s ^ j ∈ kernelSubgroup β ↔ j = 0 := by
  constructor
  · intro h
    obtain ⟨_, h1⟩ := mem_kernelSubgroup.1 h
    have e : (⟨s ^ j, P.zpow_mem hs j⟩ : P) = (⟨s, hs⟩ : P) ^ j := rfl
    rw [e, map_zpow, hβ, ← ofAdd_zsmul, smul_eq_mul, mul_one] at h1
    exact h1
  · rintro rfl
    rw [zpow_zero]
    exact Subgroup.one_mem _

end Kernel

variable {U G : Type*} [Group U] [Group G] (deg : U →* G) {D : Type*} [DivisionRing D]
  (φ : U →* Dˣ)

def IsPowerIndependent {P : Subgroup G} (β : P →* Multiplicative ℤ) : Prop :=
  ∀ (t : U) (ht : deg t ∈ P), β ⟨deg t, ht⟩ = Multiplicative.ofAdd 1 →
    ∀ (S : Finset ℤ) (c : ℤ → D), (∀ j, c j ∈ unitClosure deg φ (kernelSubgroup β)) →
      ∑ j ∈ S, c j * (φ (t ^ j) : D) = 0 → ∀ j ∈ S, c j = 0

def IsFinitelyPowerIndependent : Prop :=
  ∀ H : Subgroup G, H ≠ ⊥ → H.FG → ∀ χ : H →* Multiplicative ℤ, Function.Surjective χ →
    IsPowerIndependent deg φ χ

def IsPowerIndependentAlong {G₀ : Subgroup G} (α : G₀ →* Multiplicative ℤ) : Prop :=
  ∀ (P : Subgroup G) (hP : P ≤ G₀) (β : P →* Multiplicative ℤ) (m : ℕ), 0 < m →
    (∀ g (hg : g ∈ P),
      Multiplicative.toAdd (α ⟨g, hP hg⟩) = m * Multiplicative.toAdd (β ⟨g, hg⟩)) →
    IsPowerIndependent deg φ β

def HasPowerIndependentCharacters : Prop :=
  ∀ G₀ : Subgroup G, G₀.FG → G₀ ≠ ⊥ → ∃ α : G₀ →* Multiplicative ℤ,
    Function.Surjective α ∧ IsPowerIndependentAlong deg φ α

variable {deg φ} {ε : U}

theorem isPowerIndependent_of_finitely (hε : deg ε = 1) (hφε : (φ ε : D) = -1)
    (hφ : IsFinitelyPowerIndependent deg φ) {P : Subgroup G} (β : P →* Multiplicative ℤ) :
    IsPowerIndependent deg φ β := by
  classical
  intro t ht hβ S c hc hsum
  choose r hr hval using fun j => exists_value_eq hε hφε (kernelSubgroup β) (hc j)
  set T : Set G := ⋃ j ∈ S, deg '' (r j).unitSet with hT
  have hTfin : T.Finite := Set.Finite.biUnion S.finite_toSet fun j _ =>
    ((r j).unitSet_finite).image _
  have hTker : T ⊆ kernelSubgroup β := by
    intro g hg
    rw [hT, Set.mem_iUnion₂] at hg
    obtain ⟨j, _, x, hx, rfl⟩ := hg
    exact hr j hx
  set L : Subgroup G := Subgroup.closure (insert (deg t) T) with hL
  have hLP : L ≤ P := (Subgroup.closure_le P).2 (Set.insert_subset ht
    (hTker.trans (kernelSubgroup_le β)))
  have htL : deg t ∈ L := Subgroup.subset_closure (Set.mem_insert _ T)
  let βL : L →* Multiplicative ℤ := β.comp (Subgroup.inclusion hLP)
  have hβL : βL ⟨deg t, htL⟩ = Multiplicative.ofAdd 1 := hβ
  have hLfg : L.FG := (Subgroup.fg_iff L).2 ⟨insert (deg t) T, rfl, hTfin.insert _⟩
  have hLne : L ≠ ⊥ := fun h => by
    have h1 : deg t ∈ (⊥ : Subgroup G) := h ▸ htL
    rw [Subgroup.mem_bot] at h1
    have h2 := hβ
    have e : (⟨deg t, ht⟩ : P) = 1 := Subtype.ext h1
    rw [e, map_one] at h2
    exact absurd (congrArg Multiplicative.toAdd h2) (by simp)
  have hsurj : Function.Surjective βL := fun z => ⟨⟨deg t, htL⟩ ^ Multiplicative.toAdd z, by
    rw [map_zpow, hβL, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
  have hcN : ∀ j ∈ S, c j ∈ unitClosure deg φ (kernelSubgroup βL) := fun j hj => by
    refine value_mem_unitClosure deg φ (r j) (fun x hx => ?_) (hval j)
    obtain ⟨hxP, hx1⟩ := mem_kernelSubgroup.1 (hr j hx)
    exact mem_kernelSubgroup.2 ⟨Subgroup.subset_closure
      (Set.mem_insert_of_mem _ (Set.mem_biUnion (Finset.mem_coe.2 hj) ⟨x, hx, rfl⟩)), hx1⟩
  have h0 := hφ L hLne hLfg βL hsurj t htL hβL S (fun j => if j ∈ S then c j else 0)
    (fun j => by
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj]
        exact hcN j hj
      · rw [ite_eq_right hj]
        exact Subfield.zero_mem _)
    (by
      rw [← hsum]
      exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left hj])
  intro j hj
  have h1 := h0 j hj
  rwa [ite_eq_left hj] at h1

theorem IsPowerIndependentAlong.self {G₀ : Subgroup G} {α : G₀ →* Multiplicative ℤ}
    (h : IsPowerIndependentAlong deg φ α) : IsPowerIndependent deg φ α :=
  h G₀ le_rfl α 1 one_pos fun _ _ => by rw [Nat.cast_one, one_mul]

theorem hasPowerIndependentCharacters (hε : deg ε = 1) (hφε : (φ ε : D) = -1)
    (hG : IsLocallyIndicable G) (hφ : IsFinitelyPowerIndependent deg φ) :
    HasPowerIndependentCharacters deg φ := fun G₀ hFG hne => by
  obtain ⟨α, hα⟩ := hG G₀ hne hFG
  exact ⟨α, hα, fun _ _ β _ _ _ => isPowerIndependent_of_finitely hε hφε hφ β⟩

end

end B0192
