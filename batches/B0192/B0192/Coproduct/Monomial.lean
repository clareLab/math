module

public import B0192.Coproduct.NormalForm
public import Mathlib.Order.RelClasses

@[expose] public section

noncomputable section

namespace B0192

universe u

open Finsupp

structure MonomialBasis (E : Type u) [DivisionRing E] where
  I : Type u
  base : I
  D : I → Type u
  [divisionRing : ∀ i, DivisionRing (D i)]
  f : ∀ i, E →+* D i
  β : ∀ i, LeftBasis (f i)
  U : Type u
  r : U → U → Prop
  [isWellOrder : IsWellOrder U r]
  S : I → Type u
  σ : ∀ i, U ≃ S i × Option (β i).B
  deg : U → ℕ
  isEmpty_base : IsEmpty (β base).B
  deg_some : ∀ i s t, deg ((σ i).symm (s, some t)) = deg ((σ i).symm (s, none)) + 1
  r_of_deg_lt : ∀ u v, deg u < deg v → r u v
  r_some : ∀ i s s' t t', deg ((σ i).symm (s, none)) = deg ((σ i).symm (s', none)) →
    r ((σ i).symm (s, none)) ((σ i).symm (s', none)) →
    r ((σ i).symm (s, some t)) ((σ i).symm (s', some t'))
  eq_of_isSome : ∀ i j u, ((σ i) u).2.isSome → ((σ j) u).2.isSome → i = j

namespace MonomialBasis

attribute [instance] divisionRing isWellOrder

variable {E : Type u} [DivisionRing E] (M : MonomialBasis E)

instance : LinearOrder M.U := IsWellOrder.linearOrder M.r

theorem lt_iff (u v : M.U) : u < v ↔ M.r u v := Iff.rfl

instance : WellFoundedLT M.U := M.isWellOrder.wf

abbrev Space : Type u := M.U →₀ E

def act (i : M.I) : M.D i →+* Module.End ℤ M.Space := (M.β i).actHom (M.σ i)

def coeff (i : M.I) (x : M.Space) : M.S i →₀ M.D i := (M.β i).coordEquiv (M.σ i) x

def low (i : M.I) (s : M.S i) : M.U := (M.σ i).symm (s, none)

def high (i : M.I) (s : M.S i) (t : (M.β i).B) : M.U := (M.σ i).symm (s, some t)

def IsAssoc (i : M.I) (u : M.U) : Prop := ((M.σ i) u).2.isSome

def degree (x : M.Space) : ℕ := x.support.sup M.deg

def IsPure (i : M.I) (x : M.Space) : Prop :=
  ∀ u ∈ x.support, M.deg u = M.degree x → M.IsAssoc i u

def IsLeading (i : M.I) (x : M.Space) (u : M.U) : Prop :=
  u ∈ x.support ∧ M.deg u = M.degree x ∧ ¬M.IsAssoc i u ∧
    ∀ v ∈ x.support, M.deg v = M.degree x → ¬M.IsAssoc i v → v ≤ u

def IsTop (x : M.Space) (u : M.U) : Prop :=
  u ∈ x.support ∧ ∀ v ∈ x.support, v ≤ u

variable {M}

theorem isAssoc_iff {i : M.I} {u : M.U} : M.IsAssoc i u ↔ ((M.σ i) u).2 ≠ none := by
  rw [IsAssoc, Option.isSome_iff_ne_none]

theorem not_isAssoc_iff {i : M.I} {u : M.U} :
    ¬M.IsAssoc i u ↔ M.σ i u = (((M.σ i) u).1, none) := by
  rw [isAssoc_iff, not_not]
  constructor
  · intro h
    rw [← h]
  · intro h
    rw [h]

theorem low_of_not_isAssoc {i : M.I} {u : M.U} (h : ¬M.IsAssoc i u) :
    M.low i ((M.σ i) u).1 = u := by
  rw [low, ← not_isAssoc_iff.1 h, Equiv.symm_apply_apply]

theorem not_isAssoc_low (i : M.I) (s : M.S i) : ¬M.IsAssoc i (M.low i s) := by
  simp [IsAssoc, low]

theorem isAssoc_high (i : M.I) (s : M.S i) (t : (M.β i).B) : M.IsAssoc i (M.high i s t) := by
  simp [IsAssoc, high]

theorem not_isAssoc_base (u : M.U) : ¬M.IsAssoc M.base u := by
  have := M.isEmpty_base
  rw [isAssoc_iff, not_not]
  cases h : ((M.σ M.base) u).2 with
  | none => rfl
  | some t => exact isEmptyElim t

theorem not_isAssoc_of_isAssoc {i j : M.I} {u : M.U} (h : M.IsAssoc i u) (hij : i ≠ j) :
    ¬M.IsAssoc j u := fun h' => hij (M.eq_of_isSome i j u h h')

theorem low_injective (i : M.I) : Function.Injective (M.low i) := by
  intro s s' h
  have := congrArg (M.σ i) h
  simp only [low, Equiv.apply_symm_apply, Prod.mk.injEq] at this
  exact this.1

theorem deg_high (i : M.I) (s : M.S i) (t : (M.β i).B) :
    M.deg (M.high i s t) = M.deg (M.low i s) + 1 :=
  M.deg_some i s t

theorem lt_of_deg_lt {u v : M.U} (h : M.deg u < M.deg v) : u < v := M.r_of_deg_lt u v h

theorem high_lt_high {i : M.I} {s s' : M.S i} (t t' : (M.β i).B)
    (hd : M.deg (M.low i s) = M.deg (M.low i s')) (h : M.low i s < M.low i s') :
    M.high i s t < M.high i s' t' :=
  M.r_some i s s' t t' hd h

theorem high_injective {i : M.I} {s s' : M.S i} {t t' : (M.β i).B}
    (h : M.high i s t = M.high i s' t') : s = s' ∧ t = t' := by
  have := congrArg (M.σ i) h
  simp only [high, Equiv.apply_symm_apply, Prod.mk.injEq, Option.some.injEq] at this
  exact this

theorem eq_high_of_isAssoc {i : M.I} {u : M.U} (h : M.IsAssoc i u) :
    ∃ s t, u = M.high i s t := by
  rw [isAssoc_iff] at h
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h
  refine ⟨((M.σ i) u).1, t, ?_⟩
  rw [high, ← ht, Prod.mk.eta, Equiv.symm_apply_apply]

theorem coeff_repr (i : M.I) (x : M.Space) (s : M.S i) (o : Option (M.β i).B) :
    (M.β i).repr (M.coeff i x s) o = x ((M.σ i).symm (s, o)) := by
  simp [coeff, LeftBasis.coordEquiv, Finsupp.domCongr, Finsupp.equivMapDomain_apply]

theorem coeff_eq_zero_iff {i : M.I} {x : M.Space} {s : M.S i} :
    M.coeff i x s = 0 ↔ ∀ o, x ((M.σ i).symm (s, o)) = 0 := by
  rw [← (M.β i).repr.injective.eq_iff, map_zero, Finsupp.ext_iff]
  simp [coeff_repr]

theorem coeff_act (i : M.I) (d : M.D i) (x : M.Space) (s : M.S i) :
    M.coeff i (M.act i d x) s = d * M.coeff i x s := by
  rw [coeff, act, LeftBasis.actHom_apply, LeftBasis.act_apply, AddEquiv.apply_symm_apply,
    mapRange_apply]
  rfl

theorem coeff_smul (i : M.I) (e : E) (x : M.Space) (s : M.S i) :
    M.coeff i (e • x) s = M.f i e * M.coeff i x s := by
  rw [coeff, LeftBasis.coordEquiv_smul, mapRange_apply]
  rfl

theorem coeff_add (i : M.I) (x y : M.Space) : M.coeff i (x + y) = M.coeff i x + M.coeff i y :=
  map_add _ x y

theorem coeff_sub (i : M.I) (x y : M.Space) : M.coeff i (x - y) = M.coeff i x - M.coeff i y :=
  map_sub ((M.β i).coordEquiv (M.σ i)) x y

theorem coeff_zero (i : M.I) : M.coeff i 0 = 0 := map_zero ((M.β i).coordEquiv (M.σ i))

theorem act_apply (i : M.I) (d : M.D i) (x : M.Space) (w : M.U) :
    M.act i d x w = (M.β i).repr (d * M.coeff i x ((M.σ i) w).1) ((M.σ i) w).2 := by
  rw [← coeff_act, coeff_repr, Prod.mk.eta, Equiv.symm_apply_apply]

theorem act_scalar (i : M.I) (e : E) (x : M.Space) : M.act i (M.f i e) x = e • x :=
  LeftBasis.act_scalar _ _ e x

theorem mem_coeff_support_iff {i : M.I} {x : M.Space} {s : M.S i} :
    s ∈ (M.coeff i x).support ↔ ∃ o, (M.σ i).symm (s, o) ∈ x.support := by
  rw [Finsupp.mem_support_iff, Ne, coeff_eq_zero_iff]
  simp

theorem le_degree {x : M.Space} {u : M.U} (h : u ∈ x.support) : M.deg u ≤ M.degree x :=
  Finset.le_sup h

theorem exists_deg_eq_degree {x : M.Space} (hx : x ≠ 0) :
    ∃ u ∈ x.support, M.deg u = M.degree x := by
  obtain ⟨u, hu, h⟩ := Finset.exists_mem_eq_sup x.support (Finsupp.support_nonempty_iff.2 hx)
    M.deg
  exact ⟨u, hu, h.symm⟩

theorem degree_le {x : M.Space} {n : ℕ} (h : ∀ u ∈ x.support, M.deg u ≤ n) : M.degree x ≤ n :=
  Finset.sup_le h

theorem exists_isLeading {i : M.I} {x : M.Space} (h : ¬M.IsPure i x) :
    ∃ u, M.IsLeading i x u := by
  classical
  simp only [IsPure, not_forall] at h
  obtain ⟨u₀, hu₀, hd₀, ha₀⟩ := h
  let F := x.support.filter fun v => M.deg v = M.degree x ∧ ¬M.IsAssoc i v
  have hF : F.Nonempty := ⟨u₀, Finset.mem_filter.2 ⟨hu₀, hd₀, ha₀⟩⟩
  have hm := Finset.mem_filter.1 (F.max'_mem hF)
  exact ⟨F.max' hF, hm.1, hm.2.1, hm.2.2, fun v hv hd ha =>
    F.le_max' v (Finset.mem_filter.2 ⟨hv, hd, ha⟩)⟩

theorem IsLeading.unique {i : M.I} {x : M.Space} {u v : M.U} (hu : M.IsLeading i x u)
    (hv : M.IsLeading i x v) : u = v :=
  le_antisymm (hv.2.2.2 u hu.1 hu.2.1 hu.2.2.1) (hu.2.2.2 v hv.1 hv.2.1 hv.2.2.1)

theorem exists_isTop {x : M.Space} (hx : x ≠ 0) : ∃ u, M.IsTop x u := by
  have hs := Finsupp.support_nonempty_iff.2 hx
  exact ⟨x.support.max' hs, x.support.max'_mem hs, fun v hv => x.support.le_max' v hv⟩

theorem IsTop.unique {x : M.Space} {u v : M.U} (hu : M.IsTop x u) (hv : M.IsTop x v) : u = v :=
  le_antisymm (hv.2 u hu.1) (hu.2 v hv.1)

theorem IsTop.deg_eq {x : M.Space} {u : M.U} (h : M.IsTop x u) : M.deg u = M.degree x := by
  obtain ⟨v, hv, hdv⟩ := exists_deg_eq_degree (x := x) (by rintro rfl; simp [IsTop] at h)
  refine le_antisymm (le_degree h.1) ?_
  by_contra hlt
  rw [not_le, ← hdv] at hlt
  exact absurd (h.2 v hv) (not_le.2 (lt_of_deg_lt hlt))

theorem IsTop.ne_zero {x : M.Space} {u : M.U} (h : M.IsTop x u) : x ≠ 0 := by
  rintro rfl
  simp [IsTop] at h

theorem IsTop.isLeading {i : M.I} {x : M.Space} {u : M.U} (h : M.IsTop x u)
    (ha : ¬M.IsAssoc i u) : M.IsLeading i x u :=
  ⟨h.1, h.deg_eq, ha, fun v hv _ _ => h.2 v hv⟩

theorem IsTop.isLeading_of_isPure {i j : M.I} {x : M.Space} {u : M.U} (h : M.IsTop x u)
    (hp : M.IsPure j x) (hij : j ≠ i) : M.IsLeading i x u :=
  h.isLeading (not_isAssoc_of_isAssoc (hp u h.1 h.deg_eq) hij)

theorem IsTop.isLeading_base {x : M.Space} {u : M.U} (h : M.IsTop x u) :
    M.IsLeading M.base x u :=
  h.isLeading (not_isAssoc_base u)

theorem IsLeading.isTop_base {x : M.Space} {u : M.U} (h : M.IsLeading M.base x u) :
    M.IsTop x u := by
  refine ⟨h.1, fun v hv => ?_⟩
  rcases lt_or_eq_of_le (le_degree hv) with hlt | heq
  · exact (lt_of_deg_lt (h.2.1 ▸ hlt)).le
  · exact h.2.2.2 v hv heq (not_isAssoc_base v)

theorem IsLeading.ne_zero {i : M.I} {x : M.Space} {u : M.U} (h : M.IsLeading i x u) : x ≠ 0 := by
  rintro rfl
  simp [IsLeading] at h

theorem not_isPure_of_isLeading {i : M.I} {x : M.Space} {u : M.U} (h : M.IsLeading i x u) :
    ¬M.IsPure i x := fun hp => h.2.2.1 (hp u h.1 h.2.1)

theorem not_isPure_base {x : M.Space} (hx : x ≠ 0) : ¬M.IsPure M.base x := by
  obtain ⟨u, hu, hd⟩ := exists_deg_eq_degree hx
  exact fun hp => not_isAssoc_base u (hp u hu hd)

theorem deg_low_le_of_mem {i : M.I} {x : M.Space} {s : M.S i}
    (hs : s ∈ (M.coeff i x).support) : M.deg (M.low i s) ≤ M.degree x := by
  obtain ⟨o, ho⟩ := mem_coeff_support_iff.1 hs
  cases o with
  | none => exact le_degree ho
  | some t =>
    have h := le_degree ho
    have := M.deg_some i s t
    simp only [low] at *
    omega

theorem le_of_mem_coeff_support {i : M.I} {x : M.Space} {u : M.U} (h : M.IsLeading i x u)
    {s : M.S i} (hs : s ∈ (M.coeff i x).support) : M.low i s ≤ u := by
  rcases lt_or_eq_of_le (deg_low_le_of_mem hs) with hlt | heq
  · exact (lt_of_deg_lt (h.2.1 ▸ hlt)).le
  · obtain ⟨o, ho⟩ := mem_coeff_support_iff.1 hs
    cases o with
    | none => exact h.2.2.2 _ ho heq (not_isAssoc_low i s)
    | some t =>
      have h1 := le_degree ho
      have h2 := M.deg_some i s t
      simp only [low] at heq
      omega

theorem coeff_eq_of_isLeading {i : M.I} {x : M.Space} {u : M.U} (h : M.IsLeading i x u) :
    M.coeff i x ((M.σ i) u).1 = M.f i (x u) := by
  apply (M.β i).repr.injective
  ext o
  rw [coeff_repr, ← mul_one (M.f i (x u)), (M.β i).repr_mul, (M.β i).repr_one, smul_single,
    smul_eq_mul, mul_one]
  cases o with
  | none =>
    rw [← low, low_of_not_isAssoc h.2.2.1]
    simp
  | some t =>
    have hz : (single (none : Option (M.β i).B) (x u)) (some t) = 0 := by simp
    rw [hz]
    by_contra hne
    have h1 := le_degree (Finsupp.mem_support_iff.2 hne)
    have h2 := M.deg_some i ((M.σ i) u).1 t
    rw [← low, low_of_not_isAssoc h.2.2.1] at h2
    rw [h2, h.2.1] at h1
    omega

theorem act_apply_ne_zero {i : M.I} {d : M.D i} {x : M.Space} {w : M.U}
    (h : M.act i d x w ≠ 0) : ((M.σ i) w).1 ∈ (M.coeff i x).support := by
  rw [Finsupp.mem_support_iff]
  intro h0
  rw [act_apply, h0, mul_zero, map_zero] at h
  exact h rfl

theorem isTop_act_vec {i : M.I} {y : M.Space} {u : M.U} (h : M.IsLeading i y u) (hu : y u = 1)
    (t : (M.β i).B) :
    M.IsTop (M.act i ((M.β i).vec (some t)) y) (M.high i ((M.σ i) u).1 t) ∧
      M.act i ((M.β i).vec (some t)) y (M.high i ((M.σ i) u).1 t) = 1 ∧
      M.IsPure i (M.act i ((M.β i).vec (some t)) y) ∧
      M.degree (M.act i ((M.β i).vec (some t)) y) = M.degree y + 1 := by
  set s := ((M.σ i) u).1 with hs
  set y' := M.act i ((M.β i).vec (some t)) y with hy'
  have hlow : M.low i s = u := low_of_not_isAssoc h.2.2.1
  have hcs : M.coeff i y s = 1 := by
    rw [hs, coeff_eq_of_isLeading h, hu, map_one]
  have hval : ∀ o, y' ((M.σ i).symm (s, o)) = (single (some t) (1 : E)) o := by
    intro o
    rw [hy', act_apply, Equiv.apply_symm_apply, hcs, mul_one, LeftBasis.vec,
      AddEquiv.apply_symm_apply]
  have htop1 : y' (M.high i s t) = 1 := by
    rw [high, hval]
    simp
  have hdeg_high : M.deg (M.high i s t) = M.degree y + 1 := by
    rw [deg_high, hlow, h.2.1]
  have hbound : ∀ w ∈ y'.support, M.deg w ≤ M.degree y + 1 ∧
      (M.deg w = M.degree y + 1 → ∃ s' t', w = M.high i s' t' ∧ M.low i s' ≤ u ∧
        M.deg (M.low i s') = M.degree y) := by
    intro w hw
    have hmem := act_apply_ne_zero (Finsupp.mem_support_iff.1 hw)
    set s' := ((M.σ i) w).1
    have hd' := deg_low_le_of_mem hmem
    have hw' : w = (M.σ i).symm (s', ((M.σ i) w).2) := by rw [Prod.mk.eta, Equiv.symm_apply_apply]
    cases ho : ((M.σ i) w).2 with
    | none =>
      rw [ho] at hw'
      have : M.deg w = M.deg (M.low i s') := by rw [hw', low]
      refine ⟨by omega, fun heq => by omega⟩
    | some t' =>
      rw [ho] at hw'
      have hdw : M.deg w = M.deg (M.low i s') + 1 := by rw [hw']; exact M.deg_some i s' t'
      refine ⟨by omega, fun heq => ⟨s', t', hw', ?_, by omega⟩⟩
      exact le_of_mem_coeff_support h hmem
  have htop : M.IsTop y' (M.high i s t) := by
    refine ⟨Finsupp.mem_support_iff.2 (by rw [htop1]; exact one_ne_zero), fun w hw => ?_⟩
    obtain ⟨hle, heq⟩ := hbound w hw
    rcases lt_or_eq_of_le hle with hlt | he
    · exact (lt_of_deg_lt (hdeg_high ▸ hlt)).le
    · obtain ⟨s', t', rfl, hle', hd'⟩ := heq he
      rcases lt_or_eq_of_le hle' with hlt' | heq'
      · exact (high_lt_high t' t (by rw [hd', hlow, h.2.1]) (hlow ▸ hlt')).le
      · rw [← hlow] at heq'
        have hss := low_injective i heq'
        subst hss
        have hne := Finsupp.mem_support_iff.1 hw
        rw [high, hval] at hne
        by_cases htt : t' = t
        · rw [htt]
        · exfalso
          apply hne
          have hz : (single (some t) (1 : E)) (some t') = 0 := by
            simp [Ne.symm htt]
          exact hz
  have hdeg : M.degree y' = M.degree y + 1 := by
    rw [← htop.deg_eq, hdeg_high]
  refine ⟨htop, htop1, fun w hw hd => ?_, hdeg⟩
  rw [hdeg] at hd
  obtain ⟨s', t', rfl, -, -⟩ := (hbound w hw).2 hd
  exact isAssoc_high i s' t'

end MonomialBasis

end B0192
