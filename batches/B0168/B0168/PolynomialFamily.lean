module

public import B0090.Selection

@[expose] public section

namespace B0168

open Module Polynomial

variable {K : Type*} [Field K]
variable {V Z : Type*} [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]

def IsPolynomialFamily (e : ℕ → K) (L : ℕ → V →ₗ[K] Z) : Prop :=
  ∀ (x : V) (φ : Module.Dual K Z), ∃ P : K[X], ∀ n : ℕ, φ (L n x) = P.eval (e n)

theorem IsPolynomialFamily.comp_right {e : ℕ → K} {V' : Type*} [AddCommGroup V'] [Module K V']
    {L : ℕ → V →ₗ[K] Z} (hL : IsPolynomialFamily e L) (G : V' →ₗ[K] V) :
    IsPolynomialFamily e fun n => (L n).comp G :=
  fun x φ => hL (G x) φ

theorem IsPolynomialFamily.pi {e : ℕ → K} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ι → ℕ → V →ₗ[K] Z} (hL : ∀ j, IsPolynomialFamily e (L j)) :
    IsPolynomialFamily e fun n => LinearMap.pi fun j => L j n := by
  intro x φ
  choose P hP using fun j => hL j x (φ.comp (LinearMap.single K (fun _ : ι => Z) j))
  refine ⟨∑ j, P j, fun n => ?_⟩
  have hsum : (LinearMap.pi fun j => L j n) x = ∑ j, Pi.single j (L j n x) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum, map_sum, eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ => hP j n

theorem isPolynomialFamily_of_coord {e : ℕ → K} {ι : Type*} [Fintype ι]
    {L : ℕ → V →ₗ[K] (ι → K)} (h : ∀ x j, ∃ P : K[X], ∀ n, L n x j = P.eval (e n)) :
    IsPolynomialFamily e L := by
  classical
  intro x φ
  choose P hP using h x
  refine ⟨∑ j, P j * C (φ (Pi.single j 1)), fun n => ?_⟩
  have hx : L n x = ∑ j, L n x j • (Pi.single j 1 : ι → K) := by
    funext j'
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, eval_mul, eval_C, hP]

theorem IsPolynomialFamily.finite_setOf_not_surjective {e : ℕ → K} (he : Function.Injective e)
    [FiniteDimensional K Z] {L : ℕ → V →ₗ[K] Z} (hL : IsPolynomialFamily e L) {n₀ : ℕ}
    (h₀ : Function.Surjective (L n₀)) : {n : ℕ | ¬ Function.Surjective (L n)}.Finite := by
  classical
  obtain ⟨G, hG⟩ := (L n₀).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 h₀)
  let b := Module.finBasis K Z
  have hE : ∀ i j, ∃ P : K[X], ∀ n : ℕ,
      LinearMap.toMatrix b b ((L n).comp G) i j = P.eval (e n) := by
    intro i j
    obtain ⟨P, hP⟩ := hL (G (b j)) (b.coord i)
    exact ⟨P, fun n => by
      rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, ← Basis.coord_apply]
      exact hP n⟩
  choose P hP using hE
  have hD : ∀ n : ℕ, (Matrix.of P).det.eval (e n) = LinearMap.det ((L n).comp G) := by
    intro n
    have h := RingHom.map_det (evalRingHom (e n)) (Matrix.of P)
    rw [coe_evalRingHom] at h
    rw [h, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    rw [hP]
    simp
  have hne : (Matrix.of P).det ≠ 0 := by
    intro h
    have h' := hD n₀
    rw [h, eval_zero, hG, LinearMap.det_id] at h'
    exact zero_ne_one h'
  refine ((finite_setOfPred_isRoot hne).preimage
    (fun _ _ _ _ h => he h)).subset fun n hn => ?_
  show (Matrix.of P).det.eval (e n) = 0
  by_contra hD0
  apply hn
  have hdet : IsUnit (LinearMap.det ((L n).comp G)) := by
    rw [← hD n]
    exact Ne.isUnit hD0
  have hs := ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 hdet)).2
  intro z
  obtain ⟨y, hy⟩ := hs z
  exact ⟨G y, hy⟩

variable {Y : Type*} [AddCommGroup Y] [Module K Y]

def IsPolynomialPathConnected (e : ℕ → K) {Θ : Type*} (P : Θ → Y →ₗ[K] Z) : Prop :=
  ∀ a b : Θ, ∃ γ : ℕ → Θ, γ 0 = a ∧ γ 1 = b ∧ IsPolynomialFamily e fun n => P (γ n)

theorem exists_common_surjective {e : ℕ → K} (he : Function.Injective e) [FiniteDimensional K Z]
    {Θ : Type*} {P : Θ → Y →ₗ[K] Z} (hP : IsPolynomialPathConnected e P) {V' : Type*}
    [AddCommGroup V'] [Module K V'] {n : ℕ} (G : Fin n → V' →ₗ[K] Y)
    (H : V →ₗ[K] Y) {a b : Θ}
    (ha : Function.Surjective (LinearMap.pi fun j => (P a).comp (G j)))
    (hb : Function.Surjective ((P b).comp H)) :
    ∃ c, Function.Surjective (LinearMap.pi fun j => (P c).comp (G j)) ∧
      Function.Surjective ((P c).comp H) := by
  obtain ⟨γ, h0, h1, hγ⟩ := hP a b
  have h₁ : IsPolynomialFamily e fun m => LinearMap.pi fun j => (P (γ m)).comp (G j) :=
    IsPolynomialFamily.pi (L := fun j m => (P (γ m)).comp (G j)) fun j => hγ.comp_right (G j)
  have h₂ : IsPolynomialFamily e fun m => (P (γ m)).comp H := hγ.comp_right H
  have f₁ := h₁.finite_setOf_not_surjective he (n₀ := 0) (by simpa only [h0] using ha)
  have f₂ := h₂.finite_setOf_not_surjective he (n₀ := 1) (by simpa only [h1] using hb)
  obtain ⟨m, hm⟩ := (f₁.union f₂).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hm
  exact ⟨γ m, hm.1, hm.2⟩

theorem existsSurjectiveTuple_succ {e : ℕ → K} (he : Function.Injective e)
    [FiniteDimensional K Z] {ι : Type*} {F : ι → V →ₗ[K] Y} {Θ : Type*} {P : Θ → Y →ₗ[K] Z}
    (hP : IsPolynomialPathConnected e P) {i : ι} {n : ℕ}
    (h : B0090.ExistsSurjectiveTuple (B0090.restrictToKer F i) P n) {b : Θ}
    (hb : ∀ z, ∃ y ∈ LinearMap.range (F i), P b y = z) :
    B0090.ExistsSurjectiveTuple F P (n + 1) := by
  obtain ⟨s, a, hs⟩ := h
  have hb' : Function.Surjective ((P b).comp (F i)) := fun z => by
    obtain ⟨y, ⟨x, rfl⟩, hy⟩ := hb z
    exact ⟨x, hy⟩
  obtain ⟨c, hc₁, hc₂⟩ :=
    exists_common_surjective he hP (fun j => B0090.restrictToKer F i (s j)) (F i) hs hb'
  refine ⟨Fin.cons i s, c, fun z => ?_⟩
  obtain ⟨x, hx⟩ := hc₂ (z 0)
  obtain ⟨y, hy⟩ := hc₁ fun j => z j.succ - P c (F (s j) x)
  refine ⟨x + y.1, funext fun j => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) j
  · have hy0 : F i y.1 = 0 := LinearMap.mem_ker.1 y.2
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, Fin.cons_zero, map_add, hy0,
      map_zero, add_zero]
    exact hx
  · have hyj := congrFun hy j
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, B0090.restrictToKer,
      Submodule.subtype_apply] at hyj
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, Fin.cons_succ, map_add]
    rw [hyj]
    abel

end B0168
