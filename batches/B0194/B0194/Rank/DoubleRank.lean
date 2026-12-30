module

public import B0194.Rank.FormulaIntersection

@[expose] public noncomputable section

namespace B0194.triangularSubring

open Matrix

universe u

variable {S T : Type u} [Ring S] [Ring T] (f : S →+* T) 
  (p : SylvesterRank S) (q : SylvesterRank T)

open PP

variable (hc : ∀ m n (A : Mat S m n), q.rank (A.map f) = p.rank A)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (A : Matrix ι κ T) (B : Matrix ι μ T)

def doubleStack :=
  let u := copyHom f Bool p q hc false
  let v := copyHom f Bool p q hc true
  stack (A.map u) (B.map u) (A.map v) (B.map v)

theorem rank_doubleStack :
    (cornerRank f Bool p q).rankOf (doubleStack f p q hc A B) =
      (system f Bool p q).value (doubleIncidence f A B) := by
  let r : ι ⊕ ι → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let c : μ ⊕ μ → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have he : doubleStack f p q hc A B =
      copies f Bool p q hc r (fromRows A A) (fromBlocks B 0 0 B) := by
    ext (i | i) (j | (j | j)) <;> simp [doubleStack, stack, copies, r]
  rw [he]
  apply rank_copies _ _ _ _ _ _ _ _ c
  rintro (i | i) (j | j) <;> simp [r, c]

theorem rankOf_copy (i : Bool) :
    (cornerRank f Bool p q).rankOf (B.map (copyHom f Bool p q hc i)) = q.rankOf B :=
  rank_copyHom f Bool p q hc i (B.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin μ).symm)

def doubleIntersection :=
  let u := copyHom f Bool p q hc false
  let v := copyHom f Bool p q hc true
  length (cornerRank f Bool p q) (PP.system (A.map u) (B.map u) ⊓ PP.system (A.map v) (B.map v))

theorem doubleIntersection_eq :
    doubleIntersection f p q hc A B =
      Fintype.card κ - (system f Bool p q).value (doubleIncidence f A B) + 2 * q.rankOf B := by
  unfold doubleIntersection
  dsimp only
  rw [length_intersection, rankOf_copy, rankOf_copy, ← two_mul]
  rw [← rank_doubleStack f p q hc]
  rfl

theorem doubleIntersection_le {t : ℝ} (h : ∀ (α β : Type) [Fintype α] [Fintype β]
    (C : Matrix α κ S) (D : Matrix α β S),
    2 * length q (PP.system (C.map f) (D.map f) ⊓ PP.system A B) -
      length p (PP.system C D) ≤ t) :
    doubleIntersection f p q hc A B ≤ t := by
  rw [doubleIntersection_eq]
  suffices hh : (Fintype.card κ : ℝ) + 2 * q.rankOf B - t ≤
      (system f Bool p q).value (doubleIncidence f A B) by linarith
  apply TriangularSystem.le_value
  intro b
  let P := sharedInput f p q A B b
  let Q := vertexOutput f p q A B b
  have hp : Definable P := Definable.proj (b.input_pp ())
  have hd : (Fintype.card κ : ℝ) - length p P + length q Q ≤ b.cost :=
    (add_le_add (codim_proj p (b.input_pp ())) le_rfl).trans_eq (double_cost f p q A B b).symm
  obtain ⟨a, d, _, _, C, D, he⟩ := hp
  have he' : PP.system (C.map f) (D.map f) = fun M x => P (scalars f M) x := by rw [he]; rfl
  have hl := double_output f p q A B b (definable_system _ _) he'
  rw [length_map f p q hc] at hl
  rw [he] at hd
  change _ ≤ length q Q at hl
  linarith [h a d C D]

theorem doubleIntersection_isLUB :
    IsLUB {t | ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β)
      (C : Matrix α κ S) (D : Matrix α β S),
      t = 2 * length q (PP.system (C.map f) (D.map f) ⊓ PP.system A B) -
        length p (PP.system C D)} (doubleIntersection f p q hc A B) := by
  constructor
  · rintro _ ⟨α, β, _, _, C, D, rfl⟩
    have he {ν : Type} (X : Matrix α ν S) :
        (X.map f).map (copyHom f Bool p q hc false) =
          (X.map f).map (copyHom f Bool p q hc true) :=
      Matrix.ext fun i j => DFunLike.congr_fun (agree f Bool p q hc false true) (X i j)
    have h := length_le_double _ _ q (cornerRank f Bool p q)
      (fun _ _ => rank_copyHom f Bool p q hc false)
      (fun _ _ => rank_copyHom f Bool p q hc true)
      A B (C.map f) (D.map f) (he C) (he D)
    rw [length_map f p q hc, add_comm] at h
    exact sub_le_iff_le_add.mpr h
  · intro t ht
    exact doubleIntersection_le f p q hc A B fun α β _ _ C D =>
      ht ⟨α, β, inferInstance, inferInstance, C, D, rfl⟩

end B0194.triangularSubring
