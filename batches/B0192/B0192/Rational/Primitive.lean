module

public import B0192.Rational.Units
public import Mathlib.Tactic.Group

@[expose] public section

namespace B0192

noncomputable section

theorem rel_exists_mem_left {α β : Type*} {r : α → β → Prop} {s : Multiset α}
    {t : Multiset β} (h : Multiset.Rel r s t) {b : β} (hb : b ∈ t) : ∃ a ∈ s, r a b := by
  induction h with
  | zero => exact absurd hb (by simp)
  | cons hab _ ih =>
    rcases Multiset.mem_cons.1 hb with rfl | hb
    · exact ⟨_, Multiset.mem_cons.2 (Or.inl rfl), hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, Multiset.mem_cons.2 (Or.inr ha), h⟩

variable {U : Type*} [Group U]

mutual

def RationalTerm.length : RationalTerm U → ℕ
  | .mono m => m.length + 1
  | .add m t => m.length + t.length + 1

def RationalMonomial.length : RationalMonomial U → ℕ
  | .unit _ => 1
  | .atom f m => f.length + m.length + 1

end

def RationalMonomial.lastUnit : RationalMonomial U → U
  | .unit u => u
  | .atom _ m => m.lastUnit

def RationalTerm.HasPrimitiveWord (t : RationalTerm U) : Prop :=
  ∃ m ∈ t.toMultiset, m.lastUnit = 1

mutual

def RationalTerm.IsNormal : RationalTerm U → Prop
  | .mono m => m.IsNormal
  | .add m t => m.IsNormal ∧ t.IsNormal

def RationalMonomial.IsNormal : RationalMonomial U → Prop
  | .unit _ => True
  | .atom f m => f.IsNormal ∧ f.HasPrimitiveWord ∧ m.IsNormal

end

def RationalTerm.IsPrimitive (t : RationalTerm U) : Prop :=
  t.IsNormal ∧ t.HasPrimitiveWord

def RationalTerm.head : RationalTerm U → RationalMonomial U
  | .mono m => m
  | .add m _ => m

namespace RationalTerm

omit [Group U] in
theorem head_mem : ∀ t : RationalTerm U, t.head ∈ t.toMultiset
  | .mono _ => Multiset.mem_singleton_self _
  | .add _ _ => Multiset.mem_cons.2 (Or.inl rfl)

omit [Group U] in
theorem length_lt_of_mem : ∀ (t : RationalTerm U) {m : RationalMonomial U}, m ∈ t.toMultiset →
    m.length < t.length
  | .mono m', m, h => by
    rw [Multiset.mem_singleton.1 h]
    exact Nat.lt_succ_self _
  | .add m' t, m, h => by
    rcases Multiset.mem_cons.1 h with h | h
    · rw [h]
      show m'.length < m'.length + t.length + 1
      omega
    · have := length_lt_of_mem t h
      show m.length < m'.length + t.length + 1
      omega

omit [Group U] in
theorem unitSet_subset_of_mem : ∀ (t : RationalTerm U) {m : RationalMonomial U},
    m ∈ t.toMultiset → m.unitSet ⊆ t.unitSet
  | .mono _, m, h => by
    rw [Multiset.mem_singleton.1 h]
    exact le_rfl
  | .add m' t, m, h => by
    rcases Multiset.mem_cons.1 h with rfl | h
    · exact Set.subset_union_left
    · exact (unitSet_subset_of_mem t h).trans Set.subset_union_right

omit [Group U] in
theorem unitSet_subset_iff {S : Set U} : ∀ t : RationalTerm U,
    t.unitSet ⊆ S ↔ ∀ m ∈ t.toMultiset, m.unitSet ⊆ S
  | .mono m => by
    refine ⟨fun h m' hm' => ?_, fun h => h m (Multiset.mem_singleton_self m)⟩
    rw [Multiset.mem_singleton.1 hm']
    exact h
  | .add m t => by
    refine ⟨fun h m' hm' => (unitSet_subset_of_mem _ hm').trans h, fun h => ?_⟩
    show m.unitSet ∪ t.unitSet ⊆ S
    exact Set.union_subset (h m (Multiset.mem_cons.2 (Or.inl rfl)))
      ((unitSet_subset_iff t).2 fun m' hm' => h m' (Multiset.mem_cons.2 (Or.inr hm')))

theorem isNormal_iff : ∀ t : RationalTerm U, t.IsNormal ↔ ∀ m ∈ t.toMultiset, m.IsNormal
  | .mono m => by
    refine ⟨fun h m' hm' => ?_, fun h => h m (Multiset.mem_singleton_self m)⟩
    rw [Multiset.mem_singleton.1 hm']
    exact h
  | .add m t => by
    refine ⟨fun h m' hm' => ?_, fun h => ⟨h m (Multiset.mem_cons.2 (Or.inl rfl)),
      (isNormal_iff t).2 fun m' hm' => h m' (Multiset.mem_cons.2 (Or.inr hm'))⟩⟩
    rcases Multiset.mem_cons.1 hm' with rfl | hm'
    · exact h.1
    · exact (isNormal_iff t).1 h.2 m' hm'

end RationalTerm

namespace RationalMonomial

omit [Group U] in
theorem lastUnit_mem_unitSet : ∀ m : RationalMonomial U, m.lastUnit ∈ m.unitSet
  | .unit _ => rfl
  | .atom _ m => Or.inr (lastUnit_mem_unitSet m)

theorem lastUnit_mulRight (v : U) : ∀ m : RationalMonomial U,
    (m.mulRight v).lastUnit = m.lastUnit * v
  | .unit _ => rfl
  | .atom _ m => lastUnit_mulRight v m

theorem isNormal_mulRight (v : U) : ∀ {m : RationalMonomial U}, m.IsNormal →
    (m.mulRight v).IsNormal
  | .unit _, _ => trivial
  | .atom _ m, ⟨h1, h2, h3⟩ => ⟨h1, h2, isNormal_mulRight v (m := m) h3⟩

theorem mulRight_mulRight_inv (v : U) (m : RationalMonomial U) :
    (m.mulRight v⁻¹).mulRight v = m := by
  rw [mulRight_mulRight, inv_mul_cancel, mulRight_one]

theorem mulRight_inv_mulRight (v : U) (m : RationalMonomial U) :
    (m.mulRight v).mulRight v⁻¹ = m := by
  rw [mulRight_mulRight, mul_inv_cancel, mulRight_one]

end RationalMonomial

section MapUnits

variable {U' : Type*} [Group U']

theorem RationalMonomial.lastUnit_mapUnits (ψ : U →* U') : ∀ m : RationalMonomial U,
    (m.mapUnits ψ).lastUnit = ψ m.lastUnit
  | .unit _ => rfl
  | .atom _ m => lastUnit_mapUnits ψ m

theorem RationalTerm.toMultiset_mapUnits (ψ : U →* U') : ∀ t : RationalTerm U,
    (t.mapUnits ψ).toMultiset = t.toMultiset.map (RationalMonomial.mapUnits ψ)
  | .mono _ => rfl
  | .add m t => by
    change (m.mapUnits ψ) ::ₘ (t.mapUnits ψ).toMultiset = (m ::ₘ t.toMultiset).map _
    rw [toMultiset_mapUnits ψ t, Multiset.map_cons]

theorem RationalTerm.hasPrimitiveWord_mapUnits (ψ : U →* U') {t : RationalTerm U}
    (h : t.HasPrimitiveWord) : (t.mapUnits ψ).HasPrimitiveWord := by
  obtain ⟨m, hm, h1⟩ := h
  refine ⟨m.mapUnits ψ, ?_, ?_⟩
  · rw [toMultiset_mapUnits]
    exact Multiset.mem_map_of_mem _ hm
  · rw [RationalMonomial.lastUnit_mapUnits, h1, map_one]

mutual

theorem RationalTerm.isNormal_mapUnits (ψ : U →* U') :
    ∀ {t : RationalTerm U}, t.IsNormal → (t.mapUnits ψ).IsNormal
  | .mono m, h => RationalMonomial.isNormal_mapUnits ψ (m := m) h
  | .add m t, h => ⟨RationalMonomial.isNormal_mapUnits ψ (m := m) h.1,
      RationalTerm.isNormal_mapUnits ψ (t := t) h.2⟩

theorem RationalMonomial.isNormal_mapUnits (ψ : U →* U') :
    ∀ {m : RationalMonomial U}, m.IsNormal → (m.mapUnits ψ).IsNormal
  | .unit _, _ => trivial
  | .atom f m, ⟨h1, h2, h3⟩ => ⟨RationalTerm.isNormal_mapUnits ψ (t := f) h1,
      RationalTerm.hasPrimitiveWord_mapUnits ψ h2, RationalMonomial.isNormal_mapUnits ψ (m := m) h3⟩

end

theorem RationalTerm.isPrimitive_mapUnits (ψ : U →* U') {t : RationalTerm U}
    (h : t.IsPrimitive) : (t.mapUnits ψ).IsPrimitive :=
  ⟨isNormal_mapUnits ψ h.1, hasPrimitiveWord_mapUnits ψ h.2⟩

mutual

theorem RationalTerm.length_mapUnits (ψ : U →* U') :
    ∀ t : RationalTerm U, (t.mapUnits ψ).length = t.length
  | .mono m => congrArg (· + 1) (RationalMonomial.length_mapUnits ψ m)
  | .add m t => by
    change (m.mapUnits ψ).length + (t.mapUnits ψ).length + 1 = m.length + t.length + 1
    rw [RationalMonomial.length_mapUnits ψ m, RationalTerm.length_mapUnits ψ t]

theorem RationalMonomial.length_mapUnits (ψ : U →* U') :
    ∀ m : RationalMonomial U, (m.mapUnits ψ).length = m.length
  | .unit _ => rfl
  | .atom f m => by
    change (f.mapUnits ψ).length + (m.mapUnits ψ).length + 1 = f.length + m.length + 1
    rw [RationalTerm.length_mapUnits ψ f, RationalMonomial.length_mapUnits ψ m]

end

mutual

theorem RationalTerm.unitSet_mapUnits (ψ : U →* U') :
    ∀ t : RationalTerm U, (t.mapUnits ψ).unitSet = ψ '' t.unitSet
  | .mono m => RationalMonomial.unitSet_mapUnits ψ m
  | .add m t => by
    change (m.mapUnits ψ).unitSet ∪ (t.mapUnits ψ).unitSet = ψ '' (m.unitSet ∪ t.unitSet)
    rw [RationalMonomial.unitSet_mapUnits ψ m, RationalTerm.unitSet_mapUnits ψ t,
      Set.image_union]

theorem RationalMonomial.unitSet_mapUnits (ψ : U →* U') :
    ∀ m : RationalMonomial U, (m.mapUnits ψ).unitSet = ψ '' m.unitSet
  | .unit u => (Set.image_singleton).symm
  | .atom f m => by
    change (f.mapUnits ψ).unitSet ∪ (m.mapUnits ψ).unitSet = ψ '' (f.unitSet ∪ m.unitSet)
    rw [RationalTerm.unitSet_mapUnits ψ f, RationalMonomial.unitSet_mapUnits ψ m,
      Set.image_union]

end

end MapUnits

def conjHom (c : U) : U →* U := (MulAut.conj c).toMonoidHom

theorem conjHom_apply (c u : U) : conjHom c u = c * u * c⁻¹ :=
  MulAut.conj_apply c u

theorem closure_unitSet_conj_le {S : Subgroup U} {c : U} (hc : c ∈ S) {f : RationalTerm U}
    (hf : f.unitSet ⊆ S) : Subgroup.closure (f.mapUnits (conjHom c)).unitSet ≤ S := by
  refine (Subgroup.closure_le S).2 ?_
  rw [RationalTerm.unitSet_mapUnits]
  rintro _ ⟨y, hy, rfl⟩
  rw [conjHom_apply]
  exact S.mul_mem (S.mul_mem hc (hf hy)) (S.inv_mem hc)

open RationalTerm in
theorem equiv_mono {a b : RationalMonomial U} (h : RationalMonomial.RelOf Equiv a b) :
    Equiv (mono a) (mono b) :=
  equiv_iff_relOf.2 (Multiset.Rel.cons h Multiset.Rel.zero)

open RationalTerm in
theorem equiv_add {a b : RationalMonomial U} {s s' : RationalTerm U}
    (h : RationalMonomial.RelOf Equiv a b) (hs : Equiv s s') : Equiv (add a s) (add b s') :=
  equiv_iff_relOf.2 (Multiset.Rel.cons h (equiv_iff_relOf.1 hs))

mutual

theorem RationalTerm.equiv_conj (c : U) : ∀ t : RationalTerm U,
    RationalTerm.Equiv ((t.mulLeft c).mulRight c⁻¹) (t.mapUnits (conjHom c))
  | .mono m => equiv_mono (RationalMonomial.relOf_conj c m)
  | .add m t => equiv_add (RationalMonomial.relOf_conj c m) (RationalTerm.equiv_conj c t)

theorem RationalMonomial.relOf_conj (c : U) : ∀ m : RationalMonomial U,
    RationalMonomial.RelOf RationalTerm.Equiv ((m.mulLeft c).mulRight c⁻¹)
      (m.mapUnits (conjHom c))
  | .unit u => (conjHom_apply c u).symm
  | .atom f m => by
    refine ⟨c⁻¹, ?_, ?_⟩
    · show RationalTerm.Equiv ((f.mulRight c⁻¹).mulLeft c⁻¹⁻¹) (f.mapUnits (conjHom c))
      rw [inv_inv, RationalTerm.mulLeft_mulRight]
      exact RationalTerm.equiv_conj c f
    · show RationalMonomial.RelOf RationalTerm.Equiv ((m.mulRight c⁻¹).mulLeft c⁻¹⁻¹)
        (m.mapUnits (conjHom c))
      rw [inv_inv, RationalMonomial.mulLeft_mulRight]
      exact RationalMonomial.relOf_conj c m

end


namespace RationalTerm

theorem exists_isPrimitive_of_isNormal {t : RationalTerm U} (h : t.IsNormal) :
    ∃ (p : RationalTerm U) (u : U), p.IsPrimitive ∧ t = p.mulRight u ∧
      p.unitSet ⊆ (Subgroup.closure t.unitSet : Set U) ∧
      u ∈ Subgroup.closure t.unitSet := by
  have hu : t.head.lastUnit ∈ Subgroup.closure t.unitSet :=
    Subgroup.subset_closure (t.unitSet_subset_of_mem t.head_mem t.head.lastUnit_mem_unitSet)
  refine ⟨t.mulRight t.head.lastUnit⁻¹, t.head.lastUnit, ⟨?_, ?_⟩, ?_, ?_, hu⟩
  · refine (isNormal_iff _).2 fun m hm => ?_
    rw [mulRight, toMultiset_map, Multiset.mem_map] at hm
    obtain ⟨m₀, hm₀, rfl⟩ := hm
    exact RationalMonomial.isNormal_mulRight _ ((isNormal_iff t).1 h m₀ hm₀)
  · refine ⟨t.head.mulRight t.head.lastUnit⁻¹, ?_, ?_⟩
    · rw [mulRight, toMultiset_map]
      exact Multiset.mem_map_of_mem _ t.head_mem
    · rw [RationalMonomial.lastUnit_mulRight, mul_inv_cancel]
  · rw [mulRight_mulRight, inv_mul_cancel, mulRight_one]
  · exact t.unitSet_mulRight_subset (Subgroup.inv_mem _ hu) Subgroup.subset_closure

end RationalTerm

theorem closure_insert_le {S : Subgroup U} {c : U} {X : Set U} (hc : c ∈ S) (hX : X ⊆ S) :
    Subgroup.closure (insert c X) ≤ S :=
  (Subgroup.closure_le S).2 (Set.insert_subset hc hX)

mutual

theorem RationalTerm.exists_isNormal_equiv : ∀ t : RationalTerm U,
    ∃ t', t'.IsNormal ∧ RationalTerm.Equiv t t' ∧ t'.unitSet ⊆ Subgroup.closure t.unitSet
  | .mono m => by
    obtain ⟨n, hn, hrel, hsub⟩ := RationalMonomial.exists_isNormal_relOf m 1
    rw [RationalMonomial.mulLeft_one] at hrel
    exact ⟨.mono n, hn, equiv_mono hrel, hsub.trans (closure_insert_le (Subgroup.one_mem _)
      Subgroup.subset_closure)⟩
  | .add m t => by
    obtain ⟨n, hn, hrel, hsub⟩ := RationalMonomial.exists_isNormal_relOf m 1
    rw [RationalMonomial.mulLeft_one] at hrel
    obtain ⟨t', ht', heq, hsub'⟩ := RationalTerm.exists_isNormal_equiv t
    refine ⟨.add n t', ⟨hn, ht'⟩, equiv_add hrel heq, ?_⟩
    show n.unitSet ∪ t'.unitSet ⊆ Subgroup.closure (m.unitSet ∪ t.unitSet)
    exact Set.union_subset (hsub.trans (closure_insert_le (Subgroup.one_mem _)
      (Set.subset_union_left.trans Subgroup.subset_closure)))
      (hsub'.trans (Subgroup.closure_mono Set.subset_union_right))

theorem RationalMonomial.exists_isNormal_relOf : ∀ (m : RationalMonomial U) (c : U),
    ∃ n, n.IsNormal ∧ RationalMonomial.RelOf RationalTerm.Equiv (m.mulLeft c) n ∧
      n.unitSet ⊆ Subgroup.closure (insert c m.unitSet)
  | .unit u, c => ⟨.unit (c * u), trivial, rfl, by
      show {c * u} ⊆ (Subgroup.closure (insert c {u}) : Set U)
      exact Set.singleton_subset_iff.2 (Subgroup.mul_mem _
        (Subgroup.subset_closure (Set.mem_insert c _))
        (Subgroup.subset_closure (Set.mem_insert_of_mem c rfl)))⟩
  | .atom f m, c => by
    obtain ⟨f', hf', hff', hsubf⟩ := RationalTerm.exists_isNormal_equiv f
    obtain ⟨p, v, hp, rfl, hsubp, hv⟩ := RationalTerm.exists_isPrimitive_of_isNormal hf'
    obtain ⟨n₀, hn₀, hrel₀, hsub₀⟩ := RationalMonomial.exists_isNormal_relOf m (v * c⁻¹)⁻¹
    set T := Subgroup.closure (insert c (RationalMonomial.atom f m).unitSet) with hT
    have hcT : c ∈ T := Subgroup.subset_closure (Set.mem_insert c _)
    have hfT : Subgroup.closure f.unitSet ≤ T :=
      Subgroup.closure_mono fun x hx => Set.mem_insert_of_mem c (Or.inl hx)
    have hmT : m.unitSet ⊆ T := fun x hx => Subgroup.subset_closure (Set.mem_insert_of_mem c
      (Or.inr hx))
    have hf'T : Subgroup.closure (p.mulRight v).unitSet ≤ T :=
      ((Subgroup.closure_le _).2 hsubf).trans hfT
    have hvT : v * c⁻¹ ∈ T := T.mul_mem (hf'T hv) (T.inv_mem hcT)
    have hpT : p.unitSet ⊆ T := hsubp.trans hf'T
    refine ⟨.atom (p.mapUnits (conjHom (v * c⁻¹)⁻¹)) n₀,
      ⟨(RationalTerm.isPrimitive_mapUnits _ hp).1, (RationalTerm.isPrimitive_mapUnits _ hp).2,
        hn₀⟩, ⟨v * c⁻¹, ?_, hrel₀⟩, ?_⟩
    · have h1 : RationalTerm.Equiv (f.mulRight c⁻¹) (p.mulRight (v * c⁻¹)) := by
        have h0 := RationalTerm.isCompatible_equiv.mulRight c⁻¹ hff'
        rwa [RationalTerm.mulRight_mulRight] at h0
      refine RationalTerm.isCompatible_equiv.trans
        (RationalTerm.isCompatible_equiv.mulLeft (v * c⁻¹)⁻¹ h1) ?_
      rw [RationalTerm.mulLeft_mulRight]
      have h3 := RationalTerm.equiv_conj (v * c⁻¹)⁻¹ p
      rwa [inv_inv] at h3
    · show (p.mapUnits (conjHom (v * c⁻¹)⁻¹)).unitSet ∪ n₀.unitSet ⊆ (T : Set U)
      exact Set.union_subset
        ((Subgroup.subset_closure).trans (closure_unitSet_conj_le (T.inv_mem hvT) hpT))
        (hsub₀.trans (closure_insert_le (T.inv_mem hvT) hmT))

end

namespace RationalTerm

theorem exists_isPrimitive (t : RationalTerm U) :
    ∃ (p : RationalTerm U) (u : U), p.IsPrimitive ∧ Equiv t (p.mulRight u) ∧
      p.unitSet ⊆ (Subgroup.closure t.unitSet : Set U) ∧
      u ∈ Subgroup.closure t.unitSet := by
  obtain ⟨t', ht', heq, hsub⟩ := exists_isNormal_equiv t
  obtain ⟨p, u, hp, rfl, hsubp, hu⟩ := exists_isPrimitive_of_isNormal ht'
  have hle : Subgroup.closure (p.mulRight u).unitSet ≤ Subgroup.closure t.unitSet :=
    (Subgroup.closure_le _).2 hsub
  exact ⟨p, u, hp, heq, hsubp.trans hle, hle hu⟩

def RightStable (p : RationalTerm U) : Prop :=
  ∀ (p' : RationalTerm U) (u : U), p'.IsPrimitive → Equiv p' (p.mulRight u) →
    u ∈ Subgroup.closure p.unitSet ∧ p'.unitSet ⊆ Subgroup.closure p.unitSet

def LeftStable (p : RationalTerm U) : Prop :=
  ∀ (p' : RationalTerm U) (u : U), p'.IsPrimitive → Equiv p' (p.mulLeft u) →
    u ∈ Subgroup.closure p.unitSet ∧ p'.unitSet ⊆ Subgroup.closure p.unitSet

end RationalTerm

namespace RationalMonomial

open RationalTerm

theorem unitSet_subset_of_relOf {S : Subgroup U} {B : ℕ}
    (hIH : ∀ f : RationalTerm U, f.length < B → f.IsPrimitive → f.LeftStable) :
    ∀ m : RationalMonomial U, m.length ≤ B → m.IsNormal → m.unitSet ⊆ S → ∀ c ∈ S,
      ∀ m' : RationalMonomial U, m'.IsNormal → RelOf Equiv (m.mulLeft c) m' → m'.unitSet ⊆ S
  | .unit v, _, _, hS, c, hc, m', _, h => by
    cases m' with
    | unit u' =>
      have h' : c * v = u' := h
      show {u'} ⊆ (S : Set U)
      rw [Set.singleton_subset_iff, ← h']
      exact S.mul_mem hc (hS rfl)
    | atom _ _ => exact h.elim
  | .atom f m₀, hB, hm, hS, c, hc, m', hm', h => by
    cases m' with
    | unit _ => exact h.elim
    | atom f' m'₀ =>
      obtain ⟨w, h1, h2⟩ := h
      have hfS : f.unitSet ⊆ S := fun x hx => hS (Or.inl hx)
      have hm₀S : m₀.unitSet ⊆ S := fun x hx => hS (Or.inr hx)
      have hl : (RationalMonomial.atom f m₀).length = f.length + m₀.length + 1 := rfl
      have hlen : (f.mapUnits (conjHom c)).length < B := by
        rw [RationalTerm.length_mapUnits]
        omega
      have heq : Equiv f' ((f.mapUnits (conjHom c)).mulLeft (w⁻¹ * c⁻¹)) := by
        refine isCompatible_equiv.symm (isCompatible_equiv.trans (isCompatible_equiv.mulLeft
          (w⁻¹ * c⁻¹) (isCompatible_equiv.symm (equiv_conj c f))) ?_)
        rw [← RationalTerm.mulLeft_mulRight, RationalTerm.mulLeft_mulLeft, inv_mul_cancel_right]
        exact h1
      obtain ⟨hw, hf'⟩ := hIH _ hlen (isPrimitive_mapUnits _ ⟨hm.1, hm.2.1⟩) f' (w⁻¹ * c⁻¹)
        ⟨hm'.1, hm'.2.1⟩ heq
      have hle := closure_unitSet_conj_le hc hfS
      have hw' : w⁻¹ ∈ S := by
        have h3 := S.mul_mem (hle hw) hc
        rwa [inv_mul_cancel_right] at h3
      show f'.unitSet ∪ m'₀.unitSet ⊆ (S : Set U)
      exact Set.union_subset (hf'.trans hle)
        (unitSet_subset_of_relOf hIH m₀ (by omega) hm.2.2 hm₀S w⁻¹ hw' m'₀ hm'.2.2 h2)

theorem mem_of_relOf_lastUnit {S : Subgroup U} {B : ℕ}
    (hIH : ∀ f : RationalTerm U, f.length < B → f.IsPrimitive → f.RightStable) :
    ∀ m : RationalMonomial U, m.length ≤ B → m.IsNormal → m.unitSet ⊆ S → ∀ (c : U)
      (m' : RationalMonomial U), m'.IsNormal → m'.lastUnit = 1 → RelOf Equiv (m.mulLeft c) m' →
        c ∈ S
  | .unit v, _, _, hS, c, m', _, hl, h => by
    cases m' with
    | unit u' =>
      have h' : c * v = u' := h
      have hl' : u' = 1 := hl
      rw [hl'] at h'
      rw [eq_inv_of_mul_eq_one_left h']
      exact S.inv_mem (hS rfl)
    | atom _ _ => exact h.elim
  | .atom f m₀, hB, hm, hS, c, m', hm', hl, h => by
    cases m' with
    | unit _ => exact h.elim
    | atom f' m'₀ =>
      obtain ⟨w, h1, h2⟩ := h
      have hfS : f.unitSet ⊆ S := fun x hx => hS (Or.inl hx)
      have hm₀S : m₀.unitSet ⊆ S := fun x hx => hS (Or.inr hx)
      have hl0 : (RationalMonomial.atom f m₀).length = f.length + m₀.length + 1 := rfl
      have hw : w⁻¹ ∈ S :=
        mem_of_relOf_lastUnit hIH m₀ (by omega) hm.2.2 hm₀S w⁻¹ m'₀ hm'.2.2 hl h2
      have hlen : (f.mapUnits (conjHom w⁻¹)).length < B := by
        rw [RationalTerm.length_mapUnits]
        omega
      have heq : Equiv f' ((f.mapUnits (conjHom w⁻¹)).mulRight (w⁻¹ * c⁻¹)) := by
        refine isCompatible_equiv.symm (isCompatible_equiv.trans (isCompatible_equiv.mulRight
          (w⁻¹ * c⁻¹) (isCompatible_equiv.symm (equiv_conj w⁻¹ f))) ?_)
        rw [RationalTerm.mulRight_mulRight, inv_inv, mul_inv_cancel_left,
          ← RationalTerm.mulLeft_mulRight]
        exact h1
      obtain ⟨hx, -⟩ := hIH _ hlen (isPrimitive_mapUnits _ ⟨hm.1, hm.2.1⟩) f' (w⁻¹ * c⁻¹)
        ⟨hm'.1, hm'.2.1⟩ heq
      have h3 := S.mul_mem (S.inv_mem hw) (closure_unitSet_conj_le hw hfS hx)
      rw [inv_inv, mul_inv_cancel_left] at h3
      exact inv_mem_iff.1 h3

end RationalMonomial

namespace RationalTerm

theorem stable : ∀ (n : ℕ) (p : RationalTerm U), p.length = n → p.IsPrimitive →
    p.RightStable ∧ p.LeftStable := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hpn hp
  have hIHL : ∀ f : RationalTerm U, f.length < p.length → f.IsPrimitive → f.LeftStable :=
    fun f hf hfp => (ih _ (hpn ▸ hf) f rfl hfp).2
  have hIHR : ∀ f : RationalTerm U, f.length < p.length → f.IsPrimitive → f.RightStable :=
    fun f hf hfp => (ih _ (hpn ▸ hf) f rfl hfp).1
  have hmS : ∀ m ∈ p.toMultiset, m.unitSet ⊆ Subgroup.closure p.unitSet :=
    fun m hm => (p.unitSet_subset_of_mem hm).trans Subgroup.subset_closure
  have hmB : ∀ m ∈ p.toMultiset, m.length ≤ p.length := fun m hm => (p.length_lt_of_mem hm).le
  have hmN : ∀ m ∈ p.toMultiset, m.IsNormal := (isNormal_iff p).1 hp.1
  constructor
  · intro p' u hp' h
    have hrel : Multiset.Rel (RationalMonomial.RelOf Equiv)
        (p.toMultiset.map (RationalMonomial.mulRight u)) p'.toMultiset := by
      have h0 := equiv_iff_relOf.1 (isCompatible_equiv.symm h)
      change Multiset.Rel _ (p.mulRight u).toMultiset p'.toMultiset at h0
      rwa [mulRight, toMultiset_map] at h0
    have key : ∀ m'' ∈ p'.toMultiset,
        (m''.mulRight u⁻¹).unitSet ⊆ Subgroup.closure p.unitSet := by
      intro m'' hm''
      obtain ⟨x, hx, hxm⟩ := rel_exists_mem_left hrel hm''
      obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 hx
      have h3 := RationalMonomial.relOf_mulRight isCompatible_equiv u⁻¹ hxm
      rw [RationalMonomial.mulRight_inv_mulRight] at h3
      have h4 : RationalMonomial.RelOf Equiv (m.mulLeft 1) (m''.mulRight u⁻¹) := by
        rw [RationalMonomial.mulLeft_one]
        exact h3
      exact RationalMonomial.unitSet_subset_of_relOf hIHL m (hmB m hm) (hmN m hm) (hmS m hm) 1
        (Subgroup.one_mem _) _
        (RationalMonomial.isNormal_mulRight _ ((isNormal_iff p').1 hp'.1 m'' hm'')) h4
    obtain ⟨m', hm', hl⟩ := hp'.2
    have hu : u ∈ Subgroup.closure p.unitSet := by
      have h5 := key m' hm' (RationalMonomial.lastUnit_mem_unitSet _)
      rw [RationalMonomial.lastUnit_mulRight, hl, one_mul] at h5
      exact inv_mem_iff.1 h5
    refine ⟨hu, (unitSet_subset_iff p').2 fun m'' hm'' => ?_⟩
    rw [← RationalMonomial.mulRight_mulRight_inv u m'']
    exact RationalMonomial.unitSet_mulRight_subset hu _ (key m'' hm'')
  · intro p' u hp' h
    have hrel : Multiset.Rel (RationalMonomial.RelOf Equiv)
        (p.toMultiset.map (RationalMonomial.mulLeft u)) p'.toMultiset := by
      have h0 := equiv_iff_relOf.1 (isCompatible_equiv.symm h)
      change Multiset.Rel _ (p.mulLeft u).toMultiset p'.toMultiset at h0
      rwa [mulLeft, toMultiset_map] at h0
    obtain ⟨m', hm', hl⟩ := hp'.2
    obtain ⟨x, hx, hxm⟩ := rel_exists_mem_left hrel hm'
    obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 hx
    have hu : u ∈ Subgroup.closure p.unitSet :=
      RationalMonomial.mem_of_relOf_lastUnit hIHR m (hmB m hm) (hmN m hm) (hmS m hm) u m'
        ((isNormal_iff p').1 hp'.1 m' hm') hl hxm
    refine ⟨hu, (unitSet_subset_iff p').2 fun m'' hm'' => ?_⟩
    obtain ⟨y, hy, hym⟩ := rel_exists_mem_left hrel hm''
    obtain ⟨m₁, hm₁, rfl⟩ := Multiset.mem_map.1 hy
    exact RationalMonomial.unitSet_subset_of_relOf hIHL m₁ (hmB m₁ hm₁) (hmN m₁ hm₁)
      (hmS m₁ hm₁) u hu m'' ((isNormal_iff p').1 hp'.1 m'' hm'') hym

theorem isPrimitive_unitSet_subset {H : Subgroup U} {p q : RationalTerm U} {x : U}
    (hp : p.IsPrimitive) (hq : q.unitSet ⊆ H) (h : Equiv p (q.mulRight x)) :
    x ∈ H ∧ p.unitSet ⊆ H := by
  obtain ⟨q', hq', hqq', hsub⟩ := exists_isNormal_equiv q
  obtain ⟨p'', v, hp'', rfl, hsubp, hv⟩ := exists_isPrimitive_of_isNormal hq'
  have hle' : Subgroup.closure (p''.mulRight v).unitSet ≤ H :=
    (Subgroup.closure_le H).2 (hsub.trans ((Subgroup.closure_le H).2 hq))
  have hle'' : Subgroup.closure p''.unitSet ≤ H := (Subgroup.closure_le H).2 (hsubp.trans hle')
  have h2 : Equiv p (p''.mulRight (v * x)) := by
    refine isCompatible_equiv.trans h ?_
    rw [← mulRight_mulRight]
    exact isCompatible_equiv.mulRight x hqq'
  obtain ⟨h3, h4⟩ := (stable _ p'' rfl hp'').1 p (v * x) hp h2
  refine ⟨?_, h4.trans hle''⟩
  have h5 := H.mul_mem (H.inv_mem (hle' hv)) (hle'' h3)
  rwa [inv_mul_cancel_left] at h5

end RationalTerm

end

end B0192
