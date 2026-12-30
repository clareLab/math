module

public import B0194.Rank.GroupAlgebraWindow
public import B0194.Rank.FiniteWindow

@[expose] public noncomputable section

namespace B0194

open Module Submodule
open scoped Classical

variable {ι κ G Q E : Type*} [Group G] [Group Q] [DivisionRing E]
  (q : G →* Q) {S U : Finset G}

def extendWindow (U : Finset G) : (κ × U → E) →ₗ[E] (κ × Q → E) where
  toFun v p := ∑ y : U, if q y.val = p.2 then v (p.1, y) else 0
  map_add' v w := by
    funext p
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by split <;> simp
  map_smul' c v := by
    funext p
    simp [Finset.mul_sum, mul_ite]

theorem extendWindow_injective (hq : Set.InjOn q U) :
    Function.Injective (extendWindow (E := E) (κ := κ) q U) := by
  refine (injective_iff_map_eq_zero _).mpr fun v h => ?_
  funext ⟨j, y⟩
  have he := congrFun h (j, q y.val)
  change (∑ z : U, if q z.val = q y.val then v (j, z) else 0) = 0 at he
  rw [Finset.sum_eq_single y] at he
  · simpa using he
  · intro z _ hzy
    exact ite_eq_right (fun h => hzy (Subtype.ext (hq z.property y.property h)))
  · simp

theorem extendWindow_apply (v : κ × U → E) (j : κ) (y : Q) :
    extendWindow q U v (j, y) = (MonoidAlgebra.mapDomain q (windowRow U j v)).coeff y⁻¹ := by
  change _ = (MonoidAlgebra.mapDomainRingHom E q
    (∑ z : U, MonoidAlgebra.single z.val⁻¹ (v (j, z)))).coeff y⁻¹
  rw [map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [extendWindow, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]

def finiteImageMatrix (A : Matrix ι κ (MonoidAlgebra E G)) :
    Matrix (ι × Q) (κ × Q) E := fun p r =>
  (MonoidAlgebra.mapDomain q (A p.1 r.1)).coeff (p.2 * r.2⁻¹)

variable {A : Matrix ι κ (MonoidAlgebra E G)}
  (hs : ∀ i j g, g ∈ (A i j).coeff.support → ∀ x ∈ S, g⁻¹ * x ∈ U)

include hs in
theorem extendWindow_row (i : ι) (x : S) :
    extendWindow q U (windowMatrix A S U (i, x)) = finiteImageMatrix q A (i, q x.val) := by
  funext ⟨j, y⟩
  rw [extendWindow_apply, windowRow_eq hs]
  change (MonoidAlgebra.mapDomainRingHom E q _).coeff _ = _
  rw [map_mul, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_single,
    Finsupp.sum_single_index, one_mul, map_inv, inv_inv]
  · rfl
  · exact zero_mul _

include hs in
theorem rowsOn_image (hq : Set.InjOn q U) :
    finrank E (rowsOn (finiteImageMatrix q A) (S.image q)) = rowRank (windowMatrix A S U) := by
  let V := span E (Set.range (windowMatrix A S U))
  have he : rowsOn (finiteImageMatrix q A) (S.image q) = V.map (extendWindow q U) := by
    unfold V rowsOn
    rw [Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨i, x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨_, ⟨(i, ⟨y, hy⟩), rfl⟩, extendWindow_row q hs i ⟨y, hy⟩⟩
    · rintro ⟨_, ⟨⟨i, x⟩, rfl⟩, rfl⟩
      exact ⟨i, q x.val, Finset.mem_image_of_mem q x.property, (extendWindow_row q hs i x).symm⟩
  rw [he]
  exact (Submodule.equivMapOfInjective _ (extendWindow_injective q hq) V).finrank_eq.symm

include hs in
theorem finiteImage_window_bounds [Fintype κ] [Fintype Q] (hsu : S ⊆ U)
    (hq : Set.InjOn q U) :
    S.card * rowRank (finiteImageMatrix q A) ≤ Fintype.card Q * rowRank (windowMatrix A S U) ∧
    Fintype.card Q * rowRank (windowMatrix A S U) ≤ U.card * rowRank (finiteImageMatrix q A) := by
  have he (i j x y g) : finiteImageMatrix q A (i, x * g) (j, y * g) =
      finiteImageMatrix q A (i, x) (j, y) := by simp [finiteImageMatrix, mul_assoc]
  have hz (i j x y) (hx : x ∈ S.image q) (hy : y ∉ U.image q) :
      finiteImageMatrix q A (i, x) (j, y) = 0 := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    rw [← extendWindow_row q hs i ⟨z, hz⟩]
    refine Finset.sum_eq_zero fun w _ => ite_eq_right ?_
    exact fun hw => hy (Finset.mem_image.mpr ⟨w.val, w.property, hw⟩)
  have h := finite_window_bounds _ he _ _ hz
  rwa [rowsOn_image q hs hq, Finset.card_image_of_injOn hq,
    Finset.card_image_of_injOn (hq.mono (show (S : Set G) ⊆ U from hsu))] at h

end B0194
