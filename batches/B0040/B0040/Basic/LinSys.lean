module

public import B0040.Statements.Basic
public import B0040.Basic.Commutator

@[expose] public section

namespace B0040

open scoped commutatorElement

section Norm

variable {V : Type} [DecidableEq V] {q : ℕ}

theorem sum_filter_fst {l : List (V × ZMod q)} (h : (l.map Prod.fst).Nodup) {x : V × ZMod q}
    (hx : x ∈ l) : ((l.filter fun y => y.1 = x.1).map Prod.snd).sum = x.2 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    by_cases hy : y.1 = x.1
    · have hxy : x = y := by
        rcases List.mem_cons.mp hx with h' | h'
        · exact h'
        · exact absurd (hy ▸ List.mem_map_of_mem h' : y.1 ∈ l.map Prod.fst) h.1
      subst hxy
      have hnil : l.filter (fun y => y.1 = x.1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz hzx
        simp only [decide_eq_true_eq] at hzx
        exact h.1 (List.mem_map.mpr ⟨z, hz, hzx⟩)
      simp [hnil]
    · have hx' : x ∈ l := by
        rcases List.mem_cons.mp hx with h' | h'
        · exact absurd (h' ▸ rfl) hy
        · exact h'
      simp [hy, ih h.2 hx']

theorem normRow_eq {l : List (V × ZMod q)} (h1 : (l.map Prod.fst).Nodup)
    (h2 : ∀ x ∈ l, x.2 ≠ 0) : normRow l = l := by
  unfold normRow
  rw [List.Nodup.dedup h1, List.map_map]
  have e : List.map ((fun v => (v, ((l.filter fun x => x.1 = v).map Prod.snd).sum)) ∘
      Prod.fst) l = l := by
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply, id]
    rw [sum_filter_fst h1 hx]
  rw [e, List.filter_eq_self]
  intro x hx
  simpa using h2 x hx

theorem ofRaw_row {V R : Type} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]
    {raw : R → List (V × ZMod q)} {rhs : R → ZMod q} {r : R}
    (h1 : ((raw r).map Prod.fst).Nodup) (h2 : ∀ x ∈ raw r, x.2 ≠ 0) :
    (LinSys.ofRaw V R raw rhs).row r = raw r :=
  normRow_eq h1 h2

end Norm

namespace LinSys

variable {q : ℕ} (S : LinSys q) {H K : Type*} [Group H] [Group K]

def x (v : S.V) : S.Γ := PresentedGroup.of (some v)

def optFun (X : S.V → H) (j : H) : Option S.V → H := fun o => Option.elim o j X

theorem map_rowProd (f : H →* K) (X : S.V → H) (r : S.R) :
    f (S.rowProd X r) = S.rowProd (f ∘ X) r := by
  simp [rowProd, map_list_prod, List.map_map, Function.comp_def, map_pow]

theorem lift_rowProd (X : S.V → H) (j : H) (r : S.R) :
    FreeGroup.lift (S.optFun X j) (S.rowProd (fun v => FreeGroup.of (some v)) r) =
      S.rowProd X r := by
  rw [map_rowProd]
  congr 1
  funext v
  simp [optFun]

theorem lift_rels {X : S.V → H} {j : H} (h : S.IsSol X j) :
    ∀ r ∈ S.rels, FreeGroup.lift (S.optFun X j) r = 1 := by
  rintro g ((((⟨v, rfl⟩ | rfl) | ⟨v, rfl⟩) | ⟨r, a, ha, b, hb, rfl⟩) | ⟨r, rfl⟩)
  · simpa [optFun] using h.pow_X v
  · simpa [optFun] using h.pow_j
  · simpa [optFun, commutatorElement_eq_one_iff_commute] using h.comm_j v
  · simpa [optFun, commutatorElement_eq_one_iff_commute] using h.comm_row r a ha b hb
  · rw [map_mul, map_inv, lift_rowProd, mul_inv_eq_one, map_pow]
    simpa [optFun] using h.prod_row r

noncomputable def lift {X : S.V → H} {j : H} (h : S.IsSol X j) : S.Γ →* H :=
  PresentedGroup.toGroup (S.lift_rels h)

theorem lift_x {X : S.V → H} {j : H} (h : S.IsSol X j) (v : S.V) : S.lift h (S.x v) = X v := by
  simp [lift, x, PresentedGroup.toGroup.of, optFun]

theorem lift_J {X : S.V → H} {j : H} (h : S.IsSol X j) : S.lift h S.J = j := by
  simp [lift, J, PresentedGroup.toGroup.of, optFun]

theorem mk_eq_one {g : FreeGroup (Option S.V)} (hg : g ∈ S.rels) :
    PresentedGroup.mk S.rels g = 1 :=
  PresentedGroup.one_of_mem hg

theorem mk_rowProd (r : S.R) :
    PresentedGroup.mk S.rels (S.rowProd (fun v => FreeGroup.of (some v)) r) = S.rowProd S.x r :=
  S.map_rowProd _ _ r

theorem isSol_canonical : S.IsSol S.x S.J where
  pow_X v := by
    rw [x, PresentedGroup.of, ← map_pow]
    exact S.mk_eq_one (Or.inl (Or.inl (Or.inl (Or.inl ⟨v, rfl⟩))))
  pow_j := by
    rw [J, PresentedGroup.of, ← map_pow]
    exact S.mk_eq_one (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
  comm_j v := by
    rw [← commutatorElement_eq_one_iff_commute, x, J, PresentedGroup.of, PresentedGroup.of,
      ← map_commutatorElement]
    exact S.mk_eq_one (Or.inl (Or.inl (Or.inr ⟨v, rfl⟩)))
  comm_row r a ha b hb := by
    rw [← commutatorElement_eq_one_iff_commute, x, x, PresentedGroup.of, PresentedGroup.of,
      ← map_commutatorElement]
    exact S.mk_eq_one (Or.inl (Or.inr ⟨r, a, ha, b, hb, rfl⟩))
  prod_row r := by
    have h := S.mk_eq_one (Or.inr ⟨r, rfl⟩)
    rw [map_mul, map_inv, mk_rowProd, mul_inv_eq_one, map_pow] at h
    exact h

theorem IsSol.map {X : S.V → H} {j : H} (h : S.IsSol X j) (f : H →* K) :
    S.IsSol (f ∘ X) (f j) where
  pow_X v := by simp [← map_pow, h.pow_X v]
  pow_j := by rw [← map_pow, h.pow_j, map_one]
  comm_j v := (h.comm_j v).map f
  comm_row r a ha b hb := (h.comm_row r a ha b hb).map f
  prod_row r := by rw [← map_rowProd, h.prod_row r, map_pow]

theorem J_ne_one_iff : S.J ≠ 1 ↔
    ∃ (H : Type) (_ : Group H) (X : S.V → H) (j : H), S.IsSol X j ∧ j ≠ 1 := by
  constructor
  · intro hJ
    exact ⟨S.Γ, inferInstance, S.x, S.J, S.isSol_canonical, hJ⟩
  · rintro ⟨H, _, X, j, h, hj⟩ hJ
    apply hj
    rw [← S.lift_J h, hJ, map_one]

theorem survivesFin_J_iff : SurvivesFin S.J ↔
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (X : S.V → H) (j : H), S.IsSol X j ∧ j ≠ 1 := by
  constructor
  · rintro ⟨F, _, _, φ, hφ⟩
    exact ⟨F, inferInstance, inferInstance, φ ∘ S.x, φ S.J, S.isSol_canonical.map S φ, hφ⟩
  · rintro ⟨H, _, _, X, j, h, hj⟩
    exact ⟨H, inferInstance, inferInstance, S.lift h, by rwa [S.lift_J h]⟩

instance Γ_fg : Group.FG S.Γ := by
  rw [Group.fg_iff]
  exact ⟨Set.range PresentedGroup.of, PresentedGroup.closure_range_of _, Set.finite_range _⟩

end LinSys

end B0040
