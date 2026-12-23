module

public import B0074.Gluing.Set
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0074

open Statements

namespace TriangleFreeGraph

variable {n k : ℕ} (B : TriangleFreeGraph n k) {m : ℕ} (c : Fin n → ZMod m)

open Classical in
noncomputable def edgeMap (e : Fin k) (i : ZMod m) (y : B.GluedSpace c) : B.GluedSpace c :=
  if hy : ∃ x, B.embed c (B.tail e) x = y then
    B.embed c (B.tail e) (hy.choose + i • B.edgeVector c (B.tail e) e)
  else if hy' : ∃ x, B.embed c (B.head e) x = y then
    B.embed c (B.head e) (hy'.choose + i • B.edgeVector c (B.head e) e)
  else y

theorem joins_tail_head (e : Fin k) : Joins B.tail B.head e (B.tail e) (B.head e) :=
  Or.inl ⟨rfl, rfl⟩

theorem edgeMap_embed {e : Fin k} {a b : Fin n} (hj : Joins B.tail B.head e a b) (i : ZMod m)
    (x : Coordinates k m) :
    B.edgeMap c e i (B.embed c a x) = B.embed c a (x + i • B.edgeVector c a e) := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hy : ∃ x', B.embed c (B.tail e) x' = B.embed c (B.tail e) x := ⟨x, rfl⟩
    rw [edgeMap, dite_eq_left hy, B.embed_injective c _ hy.choose_spec]
  · by_cases hy : ∃ x', B.embed c (B.tail e) x' = B.embed c (B.head e) x
    · rw [edgeMap, dite_eq_left hy]
      exact B.embed_add_smul c (B.joins_tail_head e) hy.choose_spec i
    · have hy' : ∃ x', B.embed c (B.head e) x' = B.embed c (B.head e) x := ⟨x, rfl⟩
      rw [edgeMap, dite_eq_right hy, dite_eq_left hy', B.embed_injective c _ hy'.choose_spec]

theorem edgeMap_eq_self {e : Fin k} {a b : Fin n} (hj : Joins B.tail B.head e a b)
    {i : ZMod m} {y : B.GluedSpace c} (ha : ¬ ∃ x, B.embed c a x = y)
    (hb : ¬ ∃ x, B.embed c b x = y) : B.edgeMap c e i y = y := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [edgeMap, dite_eq_right ha, dite_eq_right hb]
  · rw [edgeMap, dite_eq_right hb, dite_eq_right ha]

theorem edgeMap_add (e : Fin k) (i i' : ZMod m) (y : B.GluedSpace c) :
    B.edgeMap c e i (B.edgeMap c e i' y) = B.edgeMap c e (i' + i) y := by
  by_cases ha : ∃ x, B.embed c (B.tail e) x = y
  · obtain ⟨x, rfl⟩ := ha
    simp only [B.edgeMap_embed c (B.joins_tail_head e), add_assoc, add_smul]
  by_cases hb : ∃ x, B.embed c (B.head e) x = y
  · obtain ⟨x, rfl⟩ := hb
    simp only [B.edgeMap_embed c (B.joins_tail_head e).symm, add_assoc, add_smul]
  rw [B.edgeMap_eq_self c (B.joins_tail_head e) ha hb,
    B.edgeMap_eq_self c (B.joins_tail_head e) ha hb,
    B.edgeMap_eq_self c (B.joins_tail_head e) ha hb]

theorem edgeMap_zero (e : Fin k) (y : B.GluedSpace c) : B.edgeMap c e 0 y = y := by
  by_cases ha : ∃ x, B.embed c (B.tail e) x = y
  · obtain ⟨x, rfl⟩ := ha
    simp only [B.edgeMap_embed c (B.joins_tail_head e), zero_smul, add_zero]
  by_cases hb : ∃ x, B.embed c (B.head e) x = y
  · obtain ⟨x, rfl⟩ := hb
    simp only [B.edgeMap_embed c (B.joins_tail_head e).symm, zero_smul, add_zero]
  exact B.edgeMap_eq_self c (B.joins_tail_head e) ha hb

noncomputable def edgeHom (e : Fin k) : Multiplicative (ZMod m) →* Equiv.Perm (B.GluedSpace c) where
  toFun a :=
    { toFun := B.edgeMap c e a.toAdd
      invFun := B.edgeMap c e (-a.toAdd)
      left_inv := fun y => by rw [edgeMap_add, add_neg_cancel, edgeMap_zero]
      right_inv := fun y => by rw [edgeMap_add, neg_add_cancel, edgeMap_zero] }
  map_one' := Equiv.ext fun y => B.edgeMap_zero c e y
  map_mul' a b := Equiv.ext fun y => by
    simp only [Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply, edgeMap_add, toAdd_mul,
      add_comm]

theorem edgeHom_apply (e : Fin k) (a : Multiplicative (ZMod m)) (y : B.GluedSpace c) :
    B.edgeHom c e a y = B.edgeMap c e a.toAdd y :=
  rfl

noncomputable def edgePerm (e : Fin k) : Equiv.Perm (B.GluedSpace c) :=
  B.edgeHom c e (Multiplicative.ofAdd 1)

theorem edgePerm_zpow (e : Fin k) (z : ℤ) :
    B.edgePerm c e ^ z = B.edgeHom c e (Multiplicative.ofAdd (z : ZMod m)) := by
  rw [edgePerm, ← map_zpow, ← ofAdd_zsmul, zsmul_one]

theorem edgePerm_pow_self (e : Fin k) : B.edgePerm c e ^ m = 1 := by
  rw [edgePerm, ← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]

theorem edgeMap_translationMap (e : Fin k) (i a : ZMod m) (y : B.GluedSpace c) :
    B.edgeMap c e i (B.translationMap c a y) = B.translationMap c a (B.edgeMap c e i y) := by
  by_cases ha : ∃ x, B.embed c (B.tail e) x = y
  · obtain ⟨x, rfl⟩ := ha
    simp only [translationMap_embed, B.edgeMap_embed c (B.joins_tail_head e), add_right_comm]
  by_cases hb : ∃ x, B.embed c (B.head e) x = y
  · obtain ⟨x, rfl⟩ := hb
    simp only [translationMap_embed, B.edgeMap_embed c (B.joins_tail_head e).symm,
      add_right_comm]
  have key : ∀ v, (¬ ∃ x, B.embed c v x = y) → ¬ ∃ x, B.embed c v x = B.translationMap c a y := by
    rintro v hv ⟨x, hx⟩
    refine hv ⟨x + (-a, 0), ?_⟩
    rw [← translationMap_embed, hx, translationMap_translationMap, add_neg_cancel,
      translationMap_zero]
  rw [B.edgeMap_eq_self c (B.joins_tail_head e) (key _ ha) (key _ hb),
    B.edgeMap_eq_self c (B.joins_tail_head e) ha hb]

theorem edgePerm_commute_translation (e : Fin k) (a : Multiplicative (ZMod m)) :
    Commute (B.edgePerm c e) (B.translation c a) :=
  Equiv.ext fun y => B.edgeMap_translationMap c e 1 a.toAdd y

theorem mem_range_embed_edgeMap {e : Fin k} {w u : Fin n} (hj : Joins B.tail B.head e w u)
    (i : ZMod m) (x : Coordinates k m) :
    (∃ z, B.embed c u z = B.edgeMap c e i (B.embed c w x)) ↔
      ∃ z, B.embed c u z = B.embed c w x := by
  rw [B.edgeMap_embed c hj]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z + (-i) • B.edgeVector c u e, ?_⟩
    rw [B.embed_add_smul c hj.symm hz (-i), add_assoc, ← add_smul, add_neg_cancel, zero_smul,
      add_zero]
  · rintro ⟨z, hz⟩
    exact ⟨z + i • B.edgeVector c u e, B.embed_add_smul c hj.symm hz i⟩

theorem mem_range_embed_of_mem_of_mem {e f : Fin k} {u w w' : Fin n}
    (he : Joins B.tail B.head e u w) (hf : Joins B.tail B.head f u w') (hef : e ≠ f)
    {y : B.GluedSpace c} (hw : ∃ x, B.embed c w x = y) (hw' : ∃ x, B.embed c w' x = y) :
    ∃ x, B.embed c u x = y := by
  obtain ⟨x, rfl⟩ := hw
  obtain ⟨x', hx'⟩ := hw'
  have hww : w ≠ w' := by
    rintro rfl
    exact hef (he.eq_of_isSimple B.isSimple hf)
  have hg : B.Glued c (w', x') (w, x) := B.glued_of_embed_eq c hx'
  simp only [Glued, Prod.mk.injEq] at hg
  rcases hg with ⟨h, -⟩ | ⟨-, ⟨a, rfl, rfl⟩ | ⟨g, hg, -⟩⟩
  · exact absurd h.symm hww
  · exact ⟨(a, 0), B.embed_const c u w a⟩
  · exact (B.triangleFree u w w' ⟨e, he⟩ ⟨g, hg.symm⟩ ⟨f, hf.symm⟩).elim

theorem edgeMap_comm_of_mem {e f : Fin k} {v w w' : Fin n} (he : Joins B.tail B.head e v w)
    (hf : Joins B.tail B.head f v w') (hef : e ≠ f) (i i' : ZMod m) (y : B.GluedSpace c)
    (hv : ¬ ∃ x, B.embed c v x = y) (hw : ∃ x, B.embed c w x = y) :
    B.edgeMap c e i (B.edgeMap c f i' y) = B.edgeMap c f i' (B.edgeMap c e i y) := by
  have hw' : ¬ ∃ x, B.embed c w' x = y := fun h =>
    hv (B.mem_range_embed_of_mem_of_mem c he hf hef hw h)
  rw [B.edgeMap_eq_self c hf hv hw']
  obtain ⟨x, rfl⟩ := hw
  have h1 : ¬ ∃ z, B.embed c v z = B.edgeMap c e i (B.embed c w x) := by
    rw [B.mem_range_embed_edgeMap c he.symm]
    exact hv
  have h2 : ¬ ∃ z, B.embed c w' z = B.edgeMap c e i (B.embed c w x) := fun h =>
    h1 (B.mem_range_embed_of_mem_of_mem c he hf hef ⟨_, (B.edgeMap_embed c he.symm i x).symm⟩ h)
  rw [B.edgeMap_eq_self c hf h1 h2]

theorem edgeMap_comm {e f : Fin k} {v : Fin n} (hve : IsIncident B.tail B.head v e)
    (hvf : IsIncident B.tail B.head v f) (i i' : ZMod m) (y : B.GluedSpace c) :
    B.edgeMap c e i (B.edgeMap c f i' y) = B.edgeMap c f i' (B.edgeMap c e i y) := by
  by_cases hef : e = f
  · rw [hef, edgeMap_add, edgeMap_add, add_comm]
  obtain ⟨w, he⟩ := hve.exists_joins
  obtain ⟨w', hf⟩ := hvf.exists_joins
  by_cases hv : ∃ x, B.embed c v x = y
  · obtain ⟨x, rfl⟩ := hv
    simp only [B.edgeMap_embed c he, B.edgeMap_embed c hf]
    rw [add_right_comm]
  by_cases hw : ∃ x, B.embed c w x = y
  · exact B.edgeMap_comm_of_mem c he hf hef i i' y hv hw
  by_cases hw' : ∃ x, B.embed c w' x = y
  · exact (B.edgeMap_comm_of_mem c hf he (Ne.symm hef) i' i y hv hw').symm
  rw [B.edgeMap_eq_self c he hv hw, B.edgeMap_eq_self c hf hv hw', B.edgeMap_eq_self c he hv hw]

theorem edgePerm_commute {e f : Fin k} {v : Fin n} (hve : IsIncident B.tail B.head v e)
    (hvf : IsIncident B.tail B.head v f) : Commute (B.edgePerm c e) (B.edgePerm c f) :=
  Equiv.ext fun y => B.edgeMap_comm c hve hvf 1 1 y

theorem list_prod_edgePerm_embed (v : Fin n) (x : Coordinates k m) :
    ∀ l : List (Fin k),
      ((l.map fun e => B.edgePerm c e ^ incidence B.tail B.head v e).prod) (B.embed c v x) =
        B.embed c v (x + (l.map fun e => B.sign m v e • B.edgeVector c v e).sum)
  | [] => by simp
  | e :: l => by
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, list_prod_edgePerm_embed v x l,
      List.map_cons, List.sum_cons, edgePerm_zpow, edgeHom_apply, toAdd_ofAdd]
    by_cases he : IsIncident B.tail B.head v e
    · obtain ⟨w, hj⟩ := he.exists_joins
      rw [B.edgeMap_embed c hj]
      congr 1
      simp only [sign]
      abel
    · rw [incidence_eq_zero he, Int.cast_zero, edgeMap_zero]
      simp [sign, incidence_eq_zero he]

theorem vertexProduct_basePoint (v w : Fin n) :
    ((List.finRange k).map fun e => B.edgePerm c e ^ incidence B.tail B.head v e).prod
        (B.embed c w (0, 0)) =
      B.translation c (Multiplicative.ofAdd (c v)) (B.embed c w (0, 0)) := by
  rw [B.embed_const c w v 0, list_prod_edgePerm_embed, ← List.ofFn_eq_map, List.sum_ofFn,
    sum_sign_smul_edgeVector]
  rfl

end TriangleFreeGraph

end B0074
