module

public import B0074.Gluing.Vertex
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Quotient

@[expose] public section

namespace B0074

open Statements

namespace TriangleFreeGraph

variable {n k : ℕ} (B : TriangleFreeGraph n k) {m : ℕ} (c : Fin n → ZMod m)

def Glued (p q : Fin n × Coordinates k m) : Prop :=
  p = q ∨ p.1 ≠ q.1 ∧ ((∃ a, p.2 = (a, 0) ∧ q.2 = (a, 0)) ∨
    ∃ e, Joins B.tail B.head e p.1 q.1 ∧ ∃ a j : ZMod m, p.2 = (a, 0) + j • B.edgeVector c p.1 e ∧
      q.2 = (a, 0) + j • B.edgeVector c q.1 e)

theorem glued_symm {p q : Fin n × Coordinates k m} (h : B.Glued c p q) : B.Glued c q p := by
  rcases h with rfl | ⟨hne, ⟨a, h1, h2⟩ | ⟨e, he, a, j, h1, h2⟩⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨Ne.symm hne, Or.inl ⟨a, h2, h1⟩⟩
  · exact Or.inr ⟨Ne.symm hne, Or.inr ⟨e, he.symm, a, j, h2, h1⟩⟩

theorem glued_trans {p q r : Fin n × Coordinates k m} (hpq : B.Glued c p q)
    (hqr : B.Glued c q r) : B.Glued c p r := by
  rcases hpq with rfl | ⟨hne1, hpq⟩
  · exact hqr
  rcases hqr with rfl | ⟨hne2, hqr⟩
  · exact Or.inr ⟨hne1, hpq⟩
  obtain ⟨v, x⟩ := p
  obtain ⟨w, y⟩ := q
  obtain ⟨u, z⟩ := r
  simp only at hne1 hne2 hpq hqr ⊢
  by_cases hvu : v = u
  · subst hvu
    left
    refine Prod.ext rfl ?_
    simp only
    rcases hpq with ⟨a, rfl, rfl⟩ | ⟨e, he, a, j, rfl, rfl⟩ <;>
      rcases hqr with ⟨a', hy, rfl⟩ | ⟨f, hf, a', j', hy, rfl⟩
    · exact hy
    · obtain ⟨rfl, rfl⟩ := B.eq_zero_of_eq_add_smul c hy
      simp
    · obtain ⟨rfl, rfl⟩ := B.eq_zero_of_add_smul_eq c hy
      simp
    · have hef : e = f := he.eq_of_isSimple B.isSimple hf.symm
      subst hef
      obtain ⟨rfl, rfl⟩ := B.eq_of_add_smul_edgeVector c hy
      rfl
  · right
    refine ⟨hvu, ?_⟩
    left
    rcases hpq with ⟨a, rfl, rfl⟩ | ⟨e, he, a, j, rfl, rfl⟩ <;>
      rcases hqr with ⟨a', hy, rfl⟩ | ⟨f, hf, a', j', hy, rfl⟩
    · exact ⟨a, rfl, hy.symm⟩
    · obtain ⟨rfl, rfl⟩ := B.eq_zero_of_eq_add_smul c hy
      exact ⟨a, rfl, by simp⟩
    · obtain ⟨rfl, rfl⟩ := B.eq_zero_of_add_smul_eq c hy
      exact ⟨a, by simp, rfl⟩
    · have hef : e ≠ f := by
        rintro rfl
        exact hvu (Joins.eq_of_joins hne1 hne2 he hf)
      obtain ⟨rfl, rfl, rfl⟩ := B.eq_zero_of_ne c hef hy
      exact ⟨a, by simp, by simp⟩

def gluing : Setoid (Fin n × Coordinates k m) where
  r := B.Glued c
  iseqv := ⟨fun _ => Or.inl rfl, fun h => B.glued_symm c h, fun h1 h2 => B.glued_trans c h1 h2⟩

def GluedSpace : Type :=
  Quotient (B.gluing c)

instance [NeZero m] : Finite (B.GluedSpace c) :=
  Quotient.finite _

def embed (v : Fin n) (x : Coordinates k m) : B.GluedSpace c :=
  Quotient.mk (B.gluing c) (v, x)

theorem glued_of_embed_eq {v w : Fin n} {x y : Coordinates k m}
    (h : B.embed c v x = B.embed c w y) : B.Glued c (v, x) (w, y) :=
  Quotient.exact h

theorem embed_eq_of_glued {v w : Fin n} {x y : Coordinates k m}
    (h : B.Glued c (v, x) (w, y)) : B.embed c v x = B.embed c w y :=
  Quotient.sound h

theorem exists_embed (y : B.GluedSpace c) : ∃ v x, B.embed c v x = y :=
  Quotient.inductionOn y fun p => ⟨p.1, p.2, rfl⟩

theorem embed_injective (v : Fin n) : Function.Injective (B.embed c v) := by
  intro x y h
  rcases B.glued_of_embed_eq c h with h | ⟨hne, -⟩
  · exact (Prod.mk.inj h).2
  · exact absurd rfl hne

theorem embed_const (v w : Fin n) (a : ZMod m) : B.embed c v (a, 0) = B.embed c w (a, 0) := by
  by_cases hvw : v = w
  · rw [hvw]
  · exact B.embed_eq_of_glued c (Or.inr ⟨hvw, Or.inl ⟨a, rfl, rfl⟩⟩)

theorem embed_add_smul {e : Fin k} {a b : Fin n} (hj : Joins B.tail B.head e a b)
    {x y : Coordinates k m} (hx : B.embed c a x = B.embed c b y) (i : ZMod m) :
    B.embed c a (x + i • B.edgeVector c a e) = B.embed c b (y + i • B.edgeVector c b e) := by
  have hab := hj.ne B.loopless
  have hg : B.Glued c (a, x) (b, y) := B.glued_of_embed_eq c hx
  simp only [Glued, Prod.mk.injEq] at hg
  rcases hg with ⟨h, -⟩ | ⟨-, ⟨a', rfl, rfl⟩ | ⟨e', he', a', j, rfl, rfl⟩⟩
  · exact absurd h hab
  · exact B.embed_eq_of_glued c (Or.inr ⟨hab, Or.inr ⟨e, hj, a', i, rfl, rfl⟩⟩)
  · have hee : e' = e := he'.eq_of_isSimple B.isSimple hj
    subst hee
    refine B.embed_eq_of_glued c (Or.inr ⟨hab, Or.inr ⟨e', hj, a', j + i, ?_, ?_⟩⟩) <;>
      simp only [add_smul, add_assoc]

theorem glued_add_const {p q : Fin n × Coordinates k m} (h : B.Glued c p q) (a : ZMod m) :
    B.Glued c (p.1, p.2 + (a, 0)) (q.1, q.2 + (a, 0)) := by
  rcases h with rfl | ⟨hne, ⟨a', h1, h2⟩ | ⟨e, he, a', j, h1, h2⟩⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨hne, Or.inl ⟨a' + a, ?_, ?_⟩⟩ <;> simp [h1, h2]
  · refine Or.inr ⟨hne, Or.inr ⟨e, he, a' + a, j, ?_, ?_⟩⟩
    · rw [h1]
      ext <;> simp [add_right_comm]
    · rw [h2]
      ext <;> simp [add_right_comm]

def translationMap (a : ZMod m) : B.GluedSpace c → B.GluedSpace c :=
  Quotient.map (fun p => (p.1, p.2 + (a, 0))) fun _ _ h => B.glued_add_const c h a

theorem translationMap_embed (a : ZMod m) (v : Fin n) (x : Coordinates k m) :
    B.translationMap c a (B.embed c v x) = B.embed c v (x + (a, 0)) :=
  rfl

theorem translationMap_translationMap (a b : ZMod m) (y : B.GluedSpace c) :
    B.translationMap c a (B.translationMap c b y) = B.translationMap c (b + a) y := by
  obtain ⟨v, x, rfl⟩ := B.exists_embed c y
  simp only [translationMap_embed]
  congr 1
  ext <;> simp [add_assoc]

theorem translationMap_zero (y : B.GluedSpace c) : B.translationMap c 0 y = y := by
  obtain ⟨v, x, rfl⟩ := B.exists_embed c y
  simp only [translationMap_embed]
  congr 1
  ext <;> simp

def translation : Multiplicative (ZMod m) →* Equiv.Perm (B.GluedSpace c) where
  toFun a :=
    { toFun := B.translationMap c a.toAdd
      invFun := B.translationMap c (-a.toAdd)
      left_inv := fun y => by
        rw [translationMap_translationMap, add_neg_cancel, translationMap_zero]
      right_inv := fun y => by
        rw [translationMap_translationMap, neg_add_cancel, translationMap_zero] }
  map_one' := Equiv.ext fun y => B.translationMap_zero c y
  map_mul' a b := Equiv.ext fun y => by
    simp only [Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply,
      translationMap_translationMap, toAdd_mul, add_comm]

theorem translation_injective_of_apply_eq {a b : ZMod m} {y : B.GluedSpace c}
    (h : B.translationMap c a y = B.translationMap c b y) : a = b := by
  obtain ⟨v, x, rfl⟩ := B.exists_embed c y
  have h2 := B.embed_injective c v h
  have h3 := congrArg Prod.fst h2
  simpa using h3

end TriangleFreeGraph

end B0074
