module

public import B0186.Classification
public import B0186.ResidualFiniteness

public section

namespace B0186

open Statements

universe u

theorem cross_finite (I J : Type) [Fintype I] [Fintype J] : (cross I J).Finite := by
  apply (Set.finite_range (fun x : I × J =>
    commutatorWord (Sum.inr x.2) (Sum.inl x.1))).subset
  rintro _ ⟨i, j, rfl⟩
  exact ⟨(i, j), rfl⟩

theorem commute_free {G : Type} [Group G] {I : Type} (f : FreeGroup I →* G)
    (g : G) (h : ∀ i, Commute (f (FreeGroup.of i)) g) (x : FreeGroup I) :
    Commute (f x) g := by
  induction x with
  | one => rw [map_one]; exact Commute.one_left _
  | of i => exact h i
  | inv_of i ih => rw [map_inv]; exact ih.inv_left
  | mul x y hx hy => rw [map_mul]; exact hx.mul_left hy

theorem cross_equiv (I J : Type) :
    Nonempty (PresentedGroup (cross I J) ≃* (FreeGroup I × FreeGroup J)) := by
  let G := PresentedGroup (cross I J)
  let a : I → G := fun i => PresentedGroup.of (Sum.inl i)
  let b : J → G := fun j => PresentedGroup.of (Sum.inr j)
  let f := FreeGroup.lift a
  let g := FreeGroup.lift b
  have hc (j : J) (i : I) : Commute (b j) (a i) := by
    have hr : commutatorWord (Sum.inr j) (Sum.inl i) ∈ cross I J := ⟨i, j, rfl⟩
    have h := PresentedGroup.one_of_mem hr
    rw [commutatorWord, map_mul, map_mul, map_mul, map_inv, map_inv] at h
    change b j * a i * (b j)⁻¹ * (a i)⁻¹ = 1 at h
    have h' := congrArg (fun z => z * (a i * b j)) h
    simpa [Commute, SemiconjBy, mul_assoc] using h'
  have he (y : FreeGroup J) (x : FreeGroup I) : Commute (g y) (f x) := by
    apply commute_free
    intro j
    apply Commute.symm
    apply commute_free
    intro i
    simpa [f, g] using (hc j i).symm
  let q : FreeGroup I × FreeGroup J →* G :=
    { toFun := fun x => f x.1 * g x.2
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        rw [mul_assoc, ← mul_assoc (f y.1), (he x.2 y.1).eq.symm]
        simp only [mul_assoc] }
  let u : I ⊕ J → FreeGroup I × FreeGroup J :=
    Sum.elim (fun i => (FreeGroup.of i, 1)) (fun j => (1, FreeGroup.of j))
  have hu : ∀ r ∈ cross I J, FreeGroup.lift u r = 1 := by
    rintro _ ⟨i, j, rfl⟩
    ext <;> simp [u]
  let p := PresentedGroup.toGroup hu
  have e : q.comp p = MonoidHom.id G := by
    apply PresentedGroup.ext
    intro x
    change q (p (PresentedGroup.of x)) = PresentedGroup.of x
    cases x <;> simp [q, p, f, g, u, a, b]
  have ef : p.comp f = MonoidHom.inl (FreeGroup I) (FreeGroup J) :=
    FreeGroup.ext_hom _ _ fun i => by simp [p, f, a, u]
  have eg : p.comp g = MonoidHom.inr (FreeGroup I) (FreeGroup J) :=
    FreeGroup.ext_hom _ _ fun j => by simp [p, g, b, u]
  refine ⟨{ toFun := p, invFun := q, map_mul' := map_mul p,
            left_inv := DFunLike.congr_fun e, right_inv := ?_ }⟩
  rintro ⟨x, y⟩
  change p (f x * g y) = (x, y)
  rw [map_mul, show p (f x) = (x, 1) from DFunLike.congr_fun ef x,
    show p (g y) = (1, y) from DFunLike.congr_fun eg y]
  simp

theorem path_examples (δ : ℝ) (hd : 0 < δ) (N : ℕ) :
    ∃ (n : ℕ) (A : Fin 2 ⊕ Unit → UnitMat ℚ n), N < n ∧
      ∀ (F : Type u) [Field F] [CharZero F],
        defectLt pathRels (mapped (algebraMap ℚ F) A) δ ∧
        separated pathRels (mapped (algebraMap ℚ F) A) rankGap := by
  let v : Fin 2 ⊕ Unit := Sum.inr ()
  let a : Fin 2 ⊕ Unit := Sum.inl 0
  let b : Fin 2 ⊕ Unit := Sum.inl 1
  let G : SimpleGraph (Fin 2 ⊕ Unit) := ⊤
  obtain ⟨n, A, hn, h⟩ := rational_examples.{u} (G := G) (v := v) (a := a) (b := b)
    (by simp [G, v, a]) (by simp [G, v, b]) (by simp [a, b]) δ hd N
  refine ⟨n, A, hn, ?_⟩
  intro F _ _
  constructor
  · rintro _ ⟨i, j, rfl⟩
    exact (h F).1 _ ⟨Sum.inr j, Sum.inl i, by simp [G], rfl⟩
  · intro m B hb
    have hc (i : Fin 2) : (B v).val * (B (Sum.inl i)).val =
        (B (Sum.inl i)).val * (B v).val := by
      have e := hb (commutatorWord v (Sum.inl i)) ⟨i, (), rfl⟩
      have e' := congrArg (fun z => z * (B (Sum.inl i) * B v)) e
      simp [commutatorWord, mul_assoc] at e'
      exact congrArg Units.val e'
    exact (h F).2 m (fun i => (B i).val) (hc 0) (hc 1)

theorem free_times_cyclic : FreeTimesCyclic.{u} := by
  let e : FreeGroup Unit ≃* Cyclic := FreeGroup.mulEquivIntOfUnique
  obtain ⟨p⟩ := cross_equiv (Fin 2) Unit
  refine ⟨cross_finite _ _, ⟨p.trans (MulEquiv.prodCongr (MulEquiv.refl _) e)⟩,
    ⟨e⟩, cyclic_residually_finite, path_examples, ?_⟩
  intro k _ _
  refine unstable_of_far rankGap_pos ?_ true
  intro δ hd
  obtain ⟨n, A, hn, hA⟩ := path_examples.{u} δ hd 0
  exact ⟨n, _, hn, hA k⟩

end B0186
