module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

open Module Matrix MvPolynomial

namespace B0078.Algebras

noncomputable section

variable {ι κ ρ : Type*} [Fintype κ]

def kerAt (L : ρ → κ → MvPolynomial ι ℂ) (x : ι → ℂ) : Submodule ℂ (κ → ℂ) where
  carrier := {f | ∀ i, ∑ c, eval x (L i c) * f c = 0}
  add_mem' {f g} hf hg i := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hf i, hg i,
      add_zero]
  zero_mem' i := by simp
  smul_mem' c f hf i := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hf ⊢
    calc ∑ k, eval x (L i k) * (c * f k) = c * ∑ k, eval x (L i k) * f k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hf i, mul_zero]

structure KerFamily (L : ρ → κ → MvPolynomial ι ℂ) (x₀ : ι → ℂ) where
  w : ℕ
  h : MvPolynomial ι ℂ
  u : Fin w → κ → MvPolynomial ι ℂ
  π : Matrix (Fin w) κ ℂ
  hw : finrank ℂ (kerAt L x₀) = w
  h₀ : eval x₀ h ≠ 0
  proj : ∀ x n, π *ᵥ (fun c => eval x (u n c)) = Pi.single n (eval x h)
  inj : ∀ x, eval x h ≠ 0 → ∀ v ∈ kerAt L x, π *ᵥ v = 0 → v = 0
  mem : ∀ x, eval x h ≠ 0 → finrank ℂ (kerAt L x) = w →
    ∀ n, (fun c => eval x (u n c)) ∈ kerAt L x

namespace KerFamily

variable {L : ρ → κ → MvPolynomial ι ℂ} {x₀ : ι → ℂ}

lemma repr (F : KerFamily L x₀) {x : ι → ℂ} (hx : eval x F.h ≠ 0)
    (hd : finrank ℂ (kerAt L x) = F.w) {v : κ → ℂ} (hv : v ∈ kerAt L x) :
    v = ∑ n, ((F.π *ᵥ v) n / eval x F.h) • fun c => eval x (F.u n c) := by
  have hmem : ∑ n, ((F.π *ᵥ v) n / eval x F.h) • (fun c => eval x (F.u n c)) ∈ kerAt L x :=
    Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (F.mem x hx hd n)
  have h0 := F.inj x hx _ (Submodule.sub_mem _ hv hmem) (by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, F.proj]
    funext m
    simp [Pi.single_apply, Finset.sum_ite_eq, div_mul_cancel₀ _ hx])
  exact sub_eq_zero.mp h0

lemma linearIndependent (F : KerFamily L x₀) {x : ι → ℂ} (hx : eval x F.h ≠ 0) :
    LinearIndependent ℂ fun n c => eval x (F.u n c) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg n
  have h1 := congrArg (fun v => (F.π *ᵥ v) n) hg
  simpa [Matrix.mulVec_sum, Matrix.mulVec_smul, F.proj, Pi.single_apply, Finset.sum_ite_eq, hx]
    using h1

end KerFamily

lemma comp_mulVec {R S : Type*} [CommRing R] [CommRing S] {m n : Type*} [Fintype n] (f : R →+* S)
    (M : Matrix m n R) (v : n → R) : f ∘ (M *ᵥ v) = M.map f *ᵥ (f ∘ v) :=
  funext fun i => RingHom.map_mulVec f M v i

section Construction

variable (L : ρ → κ → MvPolynomial ι ℂ) {r w : ℕ} (row : Fin r → ρ) (B₀ : Matrix κ (Fin r) ℂ)
  (e' : Fin w → κ → ℂ)

def rowsPoly : Matrix (Fin r) κ (MvPolynomial ι ℂ) := fun i c => L (row i) c

def rowsAt (x : ι → ℂ) : Matrix (Fin r) κ ℂ := fun i c => eval x (L (row i) c)

def detPoly : MvPolynomial ι ℂ := (rowsPoly L row * B₀.map C).det

def vecPoly (n : Fin w) : κ → MvPolynomial ι ℂ :=
  detPoly L row B₀ • (fun c => C (e' n c)) - B₀.map C *ᵥ
    ((rowsPoly L row * B₀.map C).adjugate *ᵥ (rowsPoly L row *ᵥ fun c => C (e' n c)))

omit [Fintype κ] in
lemma map_B (x : ι → ℂ) : (B₀.map C).map (eval x) = B₀ := by ext; simp

lemma map_SB (x : ι → ℂ) :
    (rowsPoly L row * B₀.map C).map (eval x) = rowsAt L row x * B₀ := by
  rw [Matrix.map_mul, map_B]; rfl

lemma eval_detPoly (x : ι → ℂ) : eval x (detPoly L row B₀) = (rowsAt L row x * B₀).det := by
  rw [detPoly, ← map_SB]; exact (eval x).map_det _

lemma eval_vecPoly (x : ι → ℂ) (n : Fin w) :
    (fun c => eval x (vecPoly L row B₀ e' n c)) = eval x (detPoly L row B₀) • e' n -
      B₀ *ᵥ ((rowsAt L row x * B₀).adjugate *ᵥ (rowsAt L row x *ᵥ e' n)) := by
  funext c
  have h1 := RingHom.map_mulVec (eval x) (B₀.map C)
    ((rowsPoly L row * B₀.map C).adjugate *ᵥ (rowsPoly L row *ᵥ fun c => C (e' n c))) c
  have h2 : (eval x : MvPolynomial ι ℂ →+* ℂ) ∘ (fun c => C (e' n c)) = e' n :=
    funext fun c => eval_C _
  have h3 : (rowsPoly L row * B₀.map C).adjugate.map (eval x) =
      (rowsAt L row x * B₀).adjugate := by
    rw [← map_SB]; exact RingHom.map_adjugate (eval x) _
  rw [comp_mulVec, comp_mulVec, map_B, h3, h2] at h1
  simp only [vecPoly, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, eval_C, h1]
  rfl

def kerFamily_of (x₀ : ι → ℂ) (hAB : rowsAt L row x₀ * B₀ = 1) (πm : Matrix (Fin w) κ ℂ)
    (hπe : ∀ n, πm *ᵥ e' n = Pi.single n 1) (hπB : ∀ y, πm *ᵥ (B₀ *ᵥ y) = 0)
    (hπker : ∀ v, πm *ᵥ v = 0 → v = B₀ *ᵥ (rowsAt L row x₀ *ᵥ v))
    (hw : finrank ℂ (kerAt L x₀) = w) : KerFamily L x₀ := by
  have hSv : ∀ x, ∀ v ∈ kerAt L x, rowsAt L row x *ᵥ v = 0 :=
    fun x v hv => funext fun i => hv (row i)
  have hinjS : ∀ x, eval x (detPoly L row B₀) ≠ 0 → ∀ v, rowsAt L row x *ᵥ v = 0 →
      πm *ᵥ v = 0 → v = 0 := by
    intro x hx v hv hπv
    have h1 := hπker v hπv
    have h2 : (rowsAt L row x * B₀) *ᵥ (rowsAt L row x₀ *ᵥ v) = 0 := by
      rw [← Matrix.mulVec_mulVec, ← h1, hv]
    have h3 := Matrix.eq_zero_of_mulVec_eq_zero (by rwa [← eval_detPoly]) h2
    rw [h1, h3, Matrix.mulVec_zero]
  refine ⟨w, detPoly L row B₀, vecPoly L row B₀ e', πm, hw, ?_, ?_, ?_, ?_⟩
  · rw [eval_detPoly, hAB, Matrix.det_one]; exact one_ne_zero
  · intro x n
    rw [eval_vecPoly, Matrix.mulVec_sub, Matrix.mulVec_smul, hπe, hπB, sub_zero]
    funext m
    simp [Pi.single_apply]
  · intro x hx v hv hπv
    exact hinjS x hx v (hSv x v hv) hπv
  · intro x hx hd n
    have hle : kerAt L x ≤ LinearMap.ker (rowsAt L row x).mulVecLin := fun v hv => hSv x v hv
    have hfin : finrank ℂ (LinearMap.ker (rowsAt L row x).mulVecLin) ≤ w := by
      have hi : Function.Injective
          (πm.mulVecLin ∘ₗ (LinearMap.ker (rowsAt L row x).mulVecLin).subtype) := by
        intro v v' hvv
        have := hinjS x hx (v.1 - v'.1) (by
          have h1 : rowsAt L row x *ᵥ v.1 = 0 := v.2
          have h2 : rowsAt L row x *ᵥ v'.1 = 0 := v'.2
          rw [Matrix.mulVec_sub, h1, h2, sub_self]) (by
          rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hvv)
        exact Subtype.ext (sub_eq_zero.mp this)
      have := LinearMap.finrank_le_finrank_of_injective hi
      rwa [Module.finrank_fin_fun] at this
    have heq := Submodule.eq_of_le_of_finrank_le hle (hfin.trans hd.ge)
    rw [heq, LinearMap.mem_ker, Matrix.mulVecLin_apply, eval_vecPoly, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      ← eval_detPoly, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]

end Construction

set_option maxHeartbeats 2000000 in
theorem exists_kerFamily (L : ρ → κ → MvPolynomial ι ℂ) (x₀ : ι → ℂ) :
    Nonempty (KerFamily L x₀) := by
  classical
  let ℓ : ρ → κ → ℂ := fun i c => eval x₀ (L i c)
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range ℓ)
  have : Finite b := hli.finite
  let r := Nat.card b
  let e : Fin r ≃ b := (Finite.equivFin b).symm
  have hrow : ∀ i : Fin r, ∃ j, ℓ j = (e i).1 := fun i => hb (e i).2
  let row : Fin r → ρ := fun i => (hrow i).choose
  have hrow' : ∀ i, ℓ (row i) = (e i).1 := fun i => (hrow i).choose_spec
  let A₀ : Matrix (Fin r) κ ℂ := rowsAt L row x₀
  have hA₀ : A₀ = fun i => (e i).1 := funext hrow'
  have hli' : LinearIndependent ℂ A₀ := by
    rw [hA₀]; exact hli.comp e e.injective
  have hrank : A₀.rank = r := by
    rw [rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hli').trans (Fintype.card_fin r)
  have hsurj : LinearMap.range A₀.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]; exact hrank
  obtain ⟨g, hg⟩ := A₀.mulVecLin.exists_rightInverse_of_surjective hsurj
  let B₀ : Matrix κ (Fin r) ℂ := LinearMap.toMatrix' g
  have hAB : A₀ * B₀ = 1 := by
    have h1 := congrArg LinearMap.toMatrix' hg
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at h1
    have h2 : LinearMap.toMatrix' A₀.mulVecLin = A₀ := LinearMap.toMatrix'_toLin' A₀
    rwa [h2] at h1
  let K₀ := kerAt L x₀
  have hK : ∀ v, v ∈ K₀ ↔ A₀ *ᵥ v = 0 := by
    intro v
    constructor
    · intro hv; funext i; exact hv (row i)
    · intro hv j
      let D : (κ → ℂ) →ₗ[ℂ] ℂ :=
        { toFun := fun y => ∑ c, y c * v c
          map_add' := fun y y' => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun a y => by simp [Finset.mul_sum, mul_assoc] }
      have hbD : b ⊆ LinearMap.ker D := by
        intro y hy
        obtain ⟨i, rfl⟩ : ∃ i, (e i).1 = y := ⟨e.symm ⟨y, hy⟩, by simp⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        show ∑ c, (e i).1 c * v c = 0
        rw [← hrow' i]
        exact congrFun hv i
      have h1 : ℓ j ∈ Submodule.span ℂ b := hspan ▸ Submodule.subset_span ⟨j, rfl⟩
      exact LinearMap.mem_ker.mp (Submodule.span_le.mpr hbD h1)
  let bK := Module.finBasis ℂ K₀
  let e' : Fin (finrank ℂ K₀) → κ → ℂ := fun n => (bK n : κ → ℂ)
  have he' : ∀ n, A₀ *ᵥ e' n = 0 := fun n => (hK _).1 (bK n).2
  have hPmem : ∀ v, v - B₀ *ᵥ (A₀ *ᵥ v) ∈ K₀ := fun v => by
    rw [hK, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec, sub_self]
  let P : (κ → ℂ) →ₗ[ℂ] K₀ := LinearMap.codRestrict K₀
    (LinearMap.id - B₀.mulVecLin ∘ₗ A₀.mulVecLin) fun v => hPmem v
  let πl : (κ → ℂ) →ₗ[ℂ] (Fin (finrank ℂ K₀) → ℂ) := bK.equivFun.toLinearMap ∘ₗ P
  have hπ : ∀ v, LinearMap.toMatrix' πl *ᵥ v = πl v := fun v => LinearMap.toMatrix'_mulVec πl v
  refine ⟨kerFamily_of L row B₀ e' x₀ hAB (LinearMap.toMatrix' πl) (fun n => ?_) (fun y => ?_)
    (fun v hv => ?_) rfl⟩
  · have hP : P (e' n) = bK n := Subtype.ext (by
      show e' n - B₀ *ᵥ (A₀ *ᵥ e' n) = e' n
      rw [he', Matrix.mulVec_zero, sub_zero])
    rw [hπ]
    funext m
    simp only [πl, LinearMap.comp_apply, LinearEquiv.coe_coe, hP, Basis.equivFun_self,
      Pi.single_apply]
    by_cases hmn : n = m
    · subst hmn; simp
    · simp [hmn, Ne.symm hmn]
  · have hP : P (B₀ *ᵥ y) = 0 := Subtype.ext (by
      show B₀ *ᵥ y - B₀ *ᵥ (A₀ *ᵥ (B₀ *ᵥ y)) = 0
      rw [Matrix.mulVec_mulVec y A₀ B₀, hAB, Matrix.one_mulVec, sub_self])
    rw [hπ]
    simp only [πl, LinearMap.comp_apply, hP, map_zero]
  · rw [hπ] at hv
    have h1 : P v = 0 := bK.equivFun.injective (by simpa [πl] using hv)
    exact sub_eq_zero.mp (congrArg Subtype.val h1)

end

end B0078.Algebras
