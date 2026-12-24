module

public import B0096.Statements.Main

@[expose] public section

namespace B0096

namespace PrecubicalSet

variable (X : PrecubicalSet)

def vertexAt : ∀ {n : ℕ}, X.cube n → (Fin n → Bool) → X.cube 0
  | 0, x, _ => x
  | _ + 1, x, ε => vertexAt (X.face 0 (ε 0) x) (ε ∘ Fin.succ)

theorem vertexAt_zero (x : X.cube 0) (ε : Fin 0 → Bool) : X.vertexAt x ε = x :=
  rfl

theorem vertexAt_succ {n : ℕ} (x : X.cube (n + 1)) (ε : Fin (n + 1) → Bool) :
    X.vertexAt x ε = X.vertexAt (X.face 0 (ε 0) x) (ε ∘ Fin.succ) :=
  rfl

theorem face_zero_face_succ {n : ℕ} (i : Fin (n + 1)) (a b : Bool) (x : X.cube (n + 2)) :
    X.face 0 a (X.face i.succ b x) = X.face i b (X.face 0 a x) :=
  X.face_face 0 i a b x (Fin.zero_le _)

theorem vertexAt_face : ∀ {n : ℕ} (x : X.cube (n + 1)) (ε : Fin (n + 1) → Bool)
    (j : Fin (n + 1)), X.vertexAt (X.face j (ε j) x) (ε ∘ j.succAbove) = X.vertexAt x ε
  | 0, x, ε, j => by
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    rw [Fin.succAbove_zero]
    rfl
  | n + 1, x, ε, j => by
    induction j using Fin.cases with
    | zero =>
      rw [Fin.succAbove_zero]
      rfl
    | succ j =>
      have h := vertexAt_face (X.face 0 (ε 0) x) (ε ∘ Fin.succ) j
      rw [Function.comp_apply, ← X.face_zero_face_succ] at h
      rw [X.vertexAt_succ x ε, ← h]
      conv_lhs => rw [vertexAt_succ]
      rw [Function.comp_apply, Fin.succ_succAbove_zero]
      congr 1
      funext m
      simp [Fin.succ_succAbove_succ]

theorem germ_fst {n : ℕ} (x : X.cube (n + 1)) (ε : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    (X.germ x ε i).1 = X.edgeAt x ε i :=
  rfl

theorem germ_snd {n : ℕ} (x : X.cube (n + 1)) (ε : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    (X.germ x ε i).2 = ε i :=
  rfl

theorem edgeAt_succ_last {n : ℕ} (x : X.cube (n + 2)) (ε : Fin (n + 2) → Bool) :
    X.edgeAt x ε (Fin.last (n + 1)) =
      X.edgeAt (X.face 0 (ε 0) x) (ε ∘ Fin.succ) (Fin.last n) := by
  rw [edgeAt, dite_eq_left rfl]
  rfl

theorem edgeAt_succ_castSucc {n : ℕ} (x : X.cube (n + 2)) (ε : Fin (n + 2) → Bool)
    (i : Fin (n + 1)) :
    X.edgeAt x ε i.castSucc =
      X.edgeAt (X.face (Fin.last (n + 1)) (ε (Fin.last (n + 1))) x) (ε ∘ Fin.castSucc) i := by
  rw [edgeAt, dite_eq_right (Fin.castSucc_lt_last i).ne]
  rfl

theorem germVertex_germ : ∀ {n : ℕ} (x : X.cube (n + 1)) (ε : Fin (n + 1) → Bool)
    (i : Fin (n + 1)), X.germVertex (X.germ x ε i) = X.vertexAt x ε
  | 0, x, ε, i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl
  | n + 1, x, ε, i => by
    induction i using Fin.lastCases with
    | last =>
      have h := germVertex_germ (X.face 0 (ε 0) x) (ε ∘ Fin.succ) (Fin.last n)
      change X.face 0 (ε (Fin.last (n + 1))) (X.edgeAt x ε (Fin.last (n + 1))) = _
      rw [edgeAt_succ_last]
      exact h
    | cast i =>
      have h := germVertex_germ (X.face (Fin.last (n + 1)) (ε (Fin.last (n + 1))) x)
        (ε ∘ Fin.castSucc) i
      change X.face 0 (ε i.castSucc) (X.edgeAt x ε i.castSucc) = _
      rw [edgeAt_succ_castSucc]
      refine h.trans ?_
      have h' := X.vertexAt_face x ε (Fin.last (n + 1))
      rw [Fin.succAbove_last] at h'
      exact h'

theorem germVertex_germ_eq {n : ℕ} (x : X.cube (n + 1)) (ε : Fin (n + 1) → Bool)
    (i j : Fin (n + 1)) : X.germVertex (X.germ x ε i) = X.germVertex (X.germ x ε j) := by
  rw [germVertex_germ, germVertex_germ]

structure Hom (Z X : PrecubicalSet) where
  app : ∀ n, Z.cube n → X.cube n
  map_face : ∀ {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Z.cube (n + 1)),
    app n (Z.face i b x) = X.face i b (app (n + 1) x)

variable {X} {Z : PrecubicalSet}

namespace Hom

variable (f : Hom Z X)

theorem vertexAt_app : ∀ {n : ℕ} (x : Z.cube n) (ε : Fin n → Bool),
    f.app 0 (Z.vertexAt x ε) = X.vertexAt (f.app n x) ε
  | 0, _, _ => rfl
  | n + 1, x, ε => by
    rw [vertexAt_succ, vertexAt_succ, vertexAt_app, f.map_face]

theorem edgeAt_app : ∀ {n : ℕ} (x : Z.cube (n + 1)) (ε : Fin (n + 1) → Bool)
    (i : Fin (n + 1)), f.app 1 (Z.edgeAt x ε i) = X.edgeAt (f.app (n + 1) x) ε i
  | 0, _, _, _ => rfl
  | n + 1, x, ε, i => by
    induction i using Fin.lastCases with
    | last => rw [edgeAt_succ_last, edgeAt_succ_last, edgeAt_app, f.map_face]
    | cast i => rw [edgeAt_succ_castSucc, edgeAt_succ_castSucc, edgeAt_app, f.map_face]

def germMap (g : Z.cube 1 × Bool) : X.cube 1 × Bool :=
  (f.app 1 g.1, g.2)

theorem germMap_germ {n : ℕ} (x : Z.cube (n + 1)) (ε : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    f.germMap (Z.germ x ε i) = X.germ (f.app (n + 1) x) ε i := by
  simp only [germMap, germ, edgeAt_app]

theorem germVertex_germMap (g : Z.cube 1 × Bool) :
    X.germVertex (f.germMap g) = f.app 0 (Z.germVertex g) :=
  (f.map_face 0 g.2 g.1).symm

theorem range_germ_app {n : ℕ} (x : Z.cube (n + 1)) (ε : Fin (n + 1) → Bool) :
    Set.range (X.germ (f.app (n + 1) x) ε) = f.germMap '' Set.range (Z.germ x ε) := by
  rw [← Set.range_comp]
  congr 1
  funext i
  exact (f.germMap_germ x ε i).symm

end Hom

end PrecubicalSet

end B0096
