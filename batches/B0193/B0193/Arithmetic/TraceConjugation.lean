module

public import B0193.Arithmetic.OrdinaryTrace
public import B0193.Arithmetic.OrdinaryConjugation

public section

namespace B0193

private theorem conjugation_eq {p : ℕ} [Fact p.Prime] {K Ω : Type}
    [Field K] [Field Ω] [Algebra K Ω] (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p))
    (g h : Ω ≃ₐ[K] Ω) (he : π g = π h) (x : π.ker) :
    let j := fun y : π.ker =>
      (Additive.ofMul (QuotientGroup.mk y) : unramifiedModule K Ω p π.ker)
    j (MulAut.conjNormal g x) = j (MulAut.conjNormal h x) := by
  intro j
  let t : π.ker := ⟨g * h⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩
  have ht : MulAut.conjNormal g x = t * MulAut.conjNormal h x * t⁻¹ := by
    apply Subtype.ext
    change g * x.val * g⁻¹ = g * h⁻¹ * (h * x.val * h⁻¹) * (g * h⁻¹)⁻¹
    group
  let q := QuotientGroup.mk' (unramifiedKernel K Ω p π.ker)
  apply congrArg Additive.ofMul
  change q (MulAut.conjNormal g x) = q (MulAut.conjNormal h x)
  rw [ht, map_mul, map_mul, map_inv, mul_comm (q t), mul_inv_cancel_right]

theorem trace_conjugation {p r : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω]
    [Algebra K Ω] (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p))
    (α : (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[K] Ω)) (hα : ∀ g, π (α g) = π g) :
    let Y := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : Y)
    ∀ P : Y →+ Y, (∀ x : π.ker, ∃ y : ℕ → π.ker,
      (∀ i, (y i).val = α^[i] x.val) ∧ P (j x) = ∑ i ∈ Finset.range r, j (y i)) →
      ∀ g : Ω ≃ₐ[K] Ω, ∀ x : π.ker, j x ∈ P.range → j (MulAut.conjNormal g x) ∈ P.range := by
  intro Y j P hP g x hx
  obtain ⟨z, hz⟩ := hx
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective z.toMul
  have haz : j a = z := congrArg Additive.ofMul ha
  let β : π.ker →* π.ker := (MulAut.conjNormal g).toMonoidHom
  let S := π.ker.subtype ⁻¹' ordinaryRelations K Ω
  have cb : Continuous β :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  obtain ⟨f, ⟨_, hf⟩, _⟩ := (abelian_pro_p_map p π.ker π.ker S S β cb
    (fun y hy => ordinary_conjugation K Ω y.val g hy)).2
  let F : Y →+ Y := f.toAdditive
  have hF (y : π.ker) : F (j y) = j (β y) := congrArg Additive.ofMul (hf y)
  obtain ⟨y, hy, ey⟩ := hP a
  obtain ⟨w, hw, ew⟩ := hP (β a)
  refine ⟨j (β a), ?_⟩
  change P (j (β a)) = j (β x)
  rw [← hF x, ← hz, ← haz, ey, ew, map_sum]
  refine Finset.sum_congr rfl fun i hmem => ?_
  clear hmem
  rw [hF]
  have hi : π (α^[i] g) = π g := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hα, ih]
  have he : w i = MulAut.conjNormal (α^[i] g) (y i) := by
    apply Subtype.ext
    rw [hw]
    change α^[i] (g * a.val * g⁻¹) = α^[i] g * (y i).val * (α^[i] g)⁻¹
    rw [hy]
    clear hi
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [Function.iterate_succ_apply', ih, map_mul, map_inv]
  rw [he]
  exact conjugation_eq π _ _ hi _

end B0193
