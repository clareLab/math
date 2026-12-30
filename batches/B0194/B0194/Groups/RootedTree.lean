module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace B0194

open SimpleGraph Relation

variable {V : Type*} (Γ : SimpleGraph V) (h : V → ℤ)

def Descends (x y : V) : Prop := Γ.Adj x y ∧ h y < h x

theorem isBridge_of_unique_descent
    (step : ∀ {x y}, Γ.Adj x y → h x ≠ h y)
    (uniq : ∀ {x y z}, Descends Γ h x y → Descends Γ h x z → y = z)
    {x y : V} (e : Descends Γ h x y) : Γ.IsBridge s(x, y) := by
  let P (v : V) := ReflTransGen (Descends Γ h) v x
  have lower {v w : V} (hv : ReflTransGen (Descends Γ h) v w) : h w ≤ h v := by
    induction hv with
    | refl => exact le_rfl
    | tail _ hab ih => exact hab.2.le.trans ih
  let D := Γ.deleteEdges {s(x, y)}
  have down {a b : V} (hab : D.Adj a b) (hlt : h b < h a) : P a ↔ P b := by
    have d : Descends Γ h a b := ⟨hab.1, hlt⟩
    refine ⟨fun ha => ?_, fun hb => ReflTransGen.head d hb⟩
    rcases ReflTransGen.cases_head ha with he | ⟨c, hc, hp⟩
    · subst a
      obtain rfl := uniq d e
      exact False.elim (hab.2 ⟨rfl, hab.1.ne⟩)
    rw [uniq d hc]
    exact hp
  have eq {a b : V} (hab : D.Adj a b) : P a ↔ P b := by
    rcases lt_or_gt_of_ne (step hab.1) with hl | hl
    · exact (down hab.symm hl).symm
    exact down hab hl
  rw [isBridge_iff]
  intro hr
  change D.Reachable x y at hr
  have hp (v : V) (hv : D.Reachable x v) : P v := by
    rw [reachable_iff_reflTransGen] at hv
    induction hv with
    | refl => exact ReflTransGen.refl
    | tail _ hab ih => exact (eq hab).mp ih
  exact e.2.not_ge (lower (hp y hr))

theorem isTree_of_unique_descent (root : V)
    (nonneg : ∀ x, 0 ≤ h x)
    (step : ∀ {x y}, Γ.Adj x y → h x ≠ h y)
    (desc : ∀ x, x ≠ root → ∃ y, Descends Γ h x y)
    (uniq : ∀ {x y z}, Descends Γ h x y → Descends Γ h x z → y = z) :
    Γ.IsTree := by
  have : Nonempty V := ⟨root⟩
  have reach (x : V) : Γ.Reachable x root := by
    induction x using WellFounded.induction (measure (fun v => (h v).toNat)).wf with
    | h x ih =>
      by_cases he : x = root
      · subst x
        exact Reachable.rfl
      obtain ⟨y, hy⟩ := desc x he
      refine hy.1.reachable.trans (ih y ?_)
      change (h y).toNat < (h x).toNat
      have := nonneg y
      have := hy.2
      omega
  refine ⟨⟨fun x y => (reach x).trans (reach y).symm⟩,
    isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  intro x y he
  rcases lt_or_gt_of_ne (step he) with hl | hl
  · rw [Sym2.eq_swap]
    exact isBridge_of_unique_descent Γ h step uniq ⟨he.symm, hl⟩
  exact isBridge_of_unique_descent Γ h step uniq ⟨he, hl⟩

end B0194
