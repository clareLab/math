module

public import B0192.GraphRing.Generation
public import B0192.CrossedProduct.HomogeneousUnits

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}

theorem conjugate_mem_sub (g : G) {M N : Subgroup G}
    (h : ∀ x ∈ M, g * x * g⁻¹ ∈ N) {s : X.R} (hs : s ∈ X.sub M) :
    (X.unit g : X.R) * s * ((X.unit g)⁻¹ : X.Rˣ) ∈ X.sub N := by
  obtain ⟨f, rfl⟩ := X.sub_subset_termSet M hs
  rw [Finsupp.mul_sum, Finsupp.sum_mul]
  refine sum_mem fun x _ => ?_
  obtain ⟨a, ha⟩ := X.conj g (f x)
  obtain ⟨b, hb⟩ := X.mul g x
  obtain ⟨c, hc⟩ := X.exists_unit_inv g
  obtain ⟨d, hd⟩ := X.exists_term_mul_term (a * b) c (g * x) g⁻¹
  dsimp only
  rw [← mul_assoc, ha, mul_assoc (X.coeff a), hb, ← mul_assoc, ← map_mul, hc, hd]
  exact mul_mem (X.coeff_mem_sub N d) (X.unit_mem_sub (h x x.2))

theorem conjugate_mem_stabilizer (T : TreeAction G) (v : T.V) (g : G)
    (s : X.sub (stabilizer G v)) :
    (X.unit g : X.R) * s * ((X.unit g)⁻¹ : X.Rˣ) ∈ X.sub (stabilizer G (g • v)) := by
  refine X.conjugate_mem_sub g (fun x hx => ?_) s.2
  rw [mem_stabilizer_iff] at hx ⊢
  rw [mul_smul, inv_smul_smul, mul_smul, hx]

variable {S : Type*} [Ring S] (f : X.R →+* S) (p : ∀ v : T.V, (i v).D →+* S)
  (hp : ∀ v (s : X.sub (stabilizer G v)), p v ((i v).map s) = f s.val)
  (hi : ∀ v, (i v).IsEpic)

include hp hi in
theorem map_conjugate (g : G) (v : T.V) (φ : (i v).D ≃+* (i (g • v)).D)
    (hφ : ∀ (s : X.sub (stabilizer G v)) (t : X.sub (stabilizer G (g • v))),
      (t : X.R) = X.unit g * s * (X.unit g)⁻¹ → φ ((i v).map s) = (i (g • v)).map t)
    (a : (i v).D) :
    f (X.unit g) * p v a * f ((X.unit g)⁻¹ : X.Rˣ) = p (g • v) (φ a) := by
  let A := f (X.unit g)
  let B := f ((X.unit g)⁻¹ : X.Rˣ)
  have hAB : A * B = 1 := by unfold A B; rw [← map_mul, Units.mul_inv, map_one]
  have hBA : B * A = 1 := by unfold A B; rw [← map_mul, Units.inv_mul, map_one]
  let q : (i v).D →+* S :=
    { toFun := fun x => A * p v x * B
      map_zero' := by rw [map_zero, mul_zero, zero_mul]
      map_one' := by rw [map_one, mul_one, hAB]
      map_add' := fun x y => by rw [map_add, mul_add, add_mul]
      map_mul' := fun x y => by
        rw [map_mul]
        simp only [mul_assoc, ← mul_assoc B A, hBA, one_mul] }
  have eq : q = (p (g • v)).comp φ.toRingHom := by
    refine (hi v).ringHom_ext fun s => ?_
    let t := (⟨_, X.conjugate_mem_stabilizer T v g s⟩ : X.sub (stabilizer G (g • v)))
    change A * p v ((i v).map s) * B = p (g • v) (φ ((i v).map s))
    rw [hφ s t rfl, hp, hp]
    exact (by simp only [t, map_mul, A, B])
  exact DFunLike.congr_fun eq a

include hp hi in
theorem existsUnique_treeRingHom :
    ∃! q : X.treeRing T i →+* S, ∀ x, q (X.treeRingOf T i x) = f x := by
  let l : X.TreeGenerator T i → S := Sum.elim f (fun a => p a.1 a.2)
  have h : ∀ x y, X.TreeRel T i x y → FreeAlgebra.lift ℤ l x = FreeAlgebra.lift ℤ l y := by
    intro x y r
    cases r with
    | conj g v φ hφ a =>
      simpa [l] using X.map_conjugate f p hp hi g v φ hφ a
    | _ => simp [l, hp]
  let q := RingQuot.lift ⟨(FreeAlgebra.lift ℤ l).toRingHom, h⟩
  have hq : ∀ x, q (X.treeRingOf T i x) = f x := by
    intro x
    change RingQuot.lift _ (RingQuot.mkRingHom (X.TreeRel T i) (FreeAlgebra.ι ℤ (.inl x))) = _
    rw [RingQuot.lift_mkRingHom_apply]
    simp [l]
  exact ⟨q, hq, fun q' hq' => X.treeRing_ext T i hi fun x => (hq' x).trans (hq x).symm⟩

end B0192.CrossedProduct
