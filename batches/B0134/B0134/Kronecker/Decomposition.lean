module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import B0134.Kronecker.SquareZero
public import B0134.Linear.Independence
public import B0134.Statements.Main

@[expose] public section

namespace B0134

open Module B0038

universe u

noncomputable section

variable {K : Type u} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem coe_pow_restrict {f : Module.End K V} {C : Submodule K V} (h : ∀ x ∈ C, f x ∈ C)
    (n : ℕ) (x : C) : ((f.restrict h ^ n) x : V) = (f ^ n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, mul_apply_eq_comp]
    rfl

theorem coe_monomial_restrict {a y z : Module.End K V} {C : Submodule K V}
    (ha : ∀ x ∈ C, a x ∈ C) (hy : ∀ x ∈ C, y x ∈ C) (hz : ∀ x ∈ C, z x ∈ C)
    (e : ℕ × ℕ × ℕ) (x : C) :
    (((a.restrict ha ^ e.1 * y.restrict hy ^ e.2.1 * z.restrict hz ^ e.2.2) x : C) : V) =
      (a ^ e.1 * y ^ e.2.1 * z ^ e.2.2) x := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coe_pow_restrict, coe_pow_restrict,
    coe_pow_restrict]
  rfl

theorem commute_restrict {f g : Module.End K V} {C : Submodule K V} (hf : ∀ x ∈ C, f x ∈ C)
    (hg : ∀ x ∈ C, g x ∈ C) (h : Commute f g) : Commute (f.restrict hf) (g.restrict hg) := by
  show f.restrict hf * g.restrict hg = g.restrict hg * f.restrict hf
  exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun h.eq x)

theorem map_range_restrict {f : Module.End K V} {C : Submodule K V} (h : ∀ x ∈ C, f x ∈ C) :
    (LinearMap.range (f.restrict h)).map C.subtype = C.map f := by
  rw [LinearMap.range_eq_map, ← Submodule.map_comp,
    show C.subtype ∘ₗ f.restrict h = f ∘ₗ C.subtype from LinearMap.ext fun _ => rfl,
    Submodule.map_comp, Submodule.map_subtype_top]

theorem map_ker_inf_restrict {f g : Module.End K V} {C : Submodule K V} (hf : ∀ x ∈ C, f x ∈ C)
    (hg : ∀ x ∈ C, g x ∈ C) :
    (LinearMap.ker (f.restrict hf) ⊓ LinearMap.ker (g.restrict hg)).map C.subtype =
      C ⊓ (LinearMap.ker f ⊓ LinearMap.ker g) := by
  ext x
  constructor
  · rintro ⟨c, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨c.2, congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
  · rintro ⟨hx, h₁, h₂⟩
    exact ⟨⟨x, hx⟩, ⟨Subtype.ext h₁, Subtype.ext h₂⟩, rfl⟩

theorem mem_ker_of_commute {f g : Module.End K V} (h : Commute f g) {x : V}
    (hx : x ∈ LinearMap.ker g) : f x ∈ LinearMap.ker g := by
  rw [LinearMap.mem_ker] at hx ⊢
  show (g * f) x = 0
  rw [← h.eq, mul_apply_eq_comp, hx, map_zero]

variable [FiniteDimensional K V]

theorem cyclic_summand_bounds {a y z : Module.End K V} (hay : Commute a y) (haz : Commute a z)
    (hyz : Commute y z) (v : V) (C : Submodule K V)
    (hC : C = Submodule.span K
      (Set.range fun e : ℕ × ℕ × ℕ => (a ^ e.1 * y ^ e.2.1 * z ^ e.2.2) v)) :
    (∀ x ∈ C, a x ∈ C) ∧ (∀ x ∈ C, y x ∈ C) ∧ (∀ x ∈ C, z x ∈ C) ∧
      finrank K C ≤ finrank K ↥(C.map y ⊔ C.map z) +
        finrank K ↥(C ⊓ (LinearMap.ker y ⊓ LinearMap.ker z)) +
        finrank K ↥(C.map (y * y) ⊔ C.map (y * z) ⊔ C.map (z * z)) ∧
      finrank K ↥((C.prod (C.prod C)).map (toeplitzMap y z)) ≤ finrank K C +
        finrank K ↥(C.map (y * y) ⊔ C.map (y * z) ⊔ C.map (z * z)) := by
  have hinv : ∀ f : Module.End K V, (∀ i j k, f * (a ^ i * y ^ j * z ^ k) =
      a ^ (i + 1) * y ^ j * z ^ k ∨ f * (a ^ i * y ^ j * z ^ k) = a ^ i * y ^ (j + 1) * z ^ k ∨
      f * (a ^ i * y ^ j * z ^ k) = a ^ i * y ^ j * z ^ (k + 1)) → ∀ x ∈ C, f x ∈ C := by
    intro f hf
    have h : C ≤ C.comap f := by
      rw [hC, Submodule.span_le]
      rintro _ ⟨⟨i, j, k⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      dsimp only
      rw [← mul_apply_eq_comp]
      rcases hf i j k with e | e | e <;> rw [e]
      · exact Submodule.subset_span ⟨(i + 1, j, k), rfl⟩
      · exact Submodule.subset_span ⟨(i, j + 1, k), rfl⟩
      · exact Submodule.subset_span ⟨(i, j, k + 1), rfl⟩
    exact fun x hx => h hx
  have ha := hinv a fun i j k => Or.inl (left_mul_monomial a y z i j k)
  have hy := hinv y fun i j k => Or.inr (Or.inl (middle_mul_monomial z hay i j k))
  have hz := hinv z fun i j k => Or.inr (Or.inr (right_mul_monomial haz hyz i j k))
  refine ⟨ha, hy, hz, ?_⟩
  have hv : v ∈ C := by
    rw [hC]
    exact Submodule.subset_span ⟨(0, 0, 0), by simp⟩
  have hv' : Submodule.span K (Set.range fun e : ℕ × ℕ × ℕ =>
      (a.restrict ha ^ e.1 * y.restrict hy ^ e.2.1 * z.restrict hz ^ e.2.2) ⟨v, hv⟩) = ⊤ := by
    apply Submodule.map_injective_of_injective C.injective_subtype
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
    refine Eq.trans ?_ hC.symm
    exact congrArg (Submodule.span K) (congrArg Set.range (funext fun e =>
      coe_monomial_restrict ha hy hz e ⟨v, hv⟩))
  have h := finrank_le_of_cyclic (commute_restrict ha hy hay) (commute_restrict ha hz haz)
    (commute_restrict hy hz hyz) hv'
  have hsub : ∀ S : Submodule K C, finrank K ↥(S.map C.subtype) = finrank K S := fun S =>
    finrank_map_of_injective C.subtype C.injective_subtype S
  have hyy : ∀ x ∈ C, (y * y) x ∈ C := fun x hx => hy _ (hy x hx)
  have hyz₁ : ∀ x ∈ C, (y * z) x ∈ C := fun x hx => hy _ (hz x hx)
  have hzz : ∀ x ∈ C, (z * z) x ∈ C := fun x hx => hz _ (hz x hx)
  have e₁ : y.restrict hy * y.restrict hy = (y * y).restrict hyy := LinearMap.ext fun _ => rfl
  have e₂ : y.restrict hy * z.restrict hz = (y * z).restrict hyz₁ := LinearMap.ext fun _ => rfl
  have e₃ : z.restrict hz * z.restrict hz = (z * z).restrict hzz := LinearMap.ext fun _ => rfl
  have hN : finrank K ↥(LinearMap.range (y.restrict hy * y.restrict hy) ⊔
      LinearMap.range (y.restrict hy * z.restrict hz) ⊔
      LinearMap.range (z.restrict hz * z.restrict hz)) =
      finrank K ↥(C.map (y * y) ⊔ C.map (y * z) ⊔ C.map (z * z)) := by
    rw [← hsub, Submodule.map_sup, Submodule.map_sup, e₁, e₂, e₃, map_range_restrict,
      map_range_restrict, map_range_restrict]
  have hB : finrank K ↥(LinearMap.range (y.restrict hy) ⊔ LinearMap.range (z.restrict hz)) =
      finrank K ↥(C.map y ⊔ C.map z) := by
    rw [← hsub, Submodule.map_sup, map_range_restrict, map_range_restrict]
  have hS : finrank K ↥(LinearMap.ker (y.restrict hy) ⊓ LinearMap.ker (z.restrict hz)) =
      finrank K ↥(C ⊓ (LinearMap.ker y ⊓ LinearMap.ker z)) := by
    rw [← hsub, map_ker_inf_restrict]
  let S₂ := C.subtype.prodMap C.subtype
  let S₃ := C.subtype.prodMap S₂
  have hS₂ : Function.Injective S₂ := fun p q hpq =>
    Prod.ext (C.injective_subtype (congrArg Prod.fst hpq))
      (C.injective_subtype (congrArg Prod.snd hpq))
  have hT : finrank K ↥((C.prod (C.prod C)).map (toeplitzMap y z)) =
      rk (toeplitzMap (y.restrict hy) (z.restrict hz)) := by
    have e : toeplitzMap y z ∘ₗ S₃ = S₂ ∘ₗ toeplitzMap (y.restrict hy) (z.restrict hz) :=
      LinearMap.ext fun _ => rfl
    have hr : C.prod (C.prod C) = LinearMap.range S₃ := by
      show C.prod (C.prod C) = LinearMap.range (C.subtype.prodMap (C.subtype.prodMap C.subtype))
      rw [LinearMap.range_prodMap, LinearMap.range_prodMap, Submodule.range_subtype]
    rw [hr, ← LinearMap.range_comp, e, LinearMap.range_comp]
    exact finrank_map_of_injective S₂ hS₂ _
  rw [hN, hB, hS] at h
  rw [hT]
  exact h

theorem cocyclic_summand_bounds {a y z : Module.End K V} (hay : Commute a y)
    (haz : Commute a z) (hyz : Commute y z) (C : Submodule K V) (ha : ∀ x ∈ C, a x ∈ C)
    (hy : ∀ x ∈ C, y x ∈ C) (hz : ∀ x ∈ C, z x ∈ C) (l : Module.Dual K V)
    (hl : ∀ x ∈ C, (∀ e : ℕ × ℕ × ℕ, l ((a ^ e.1 * y ^ e.2.1 * z ^ e.2.2) x) = 0) → x = 0)
    (N : Submodule K V) (hN : N = C ⊓ (LinearMap.ker (y * y) ⊓
      (LinearMap.ker (y * z) ⊓ LinearMap.ker (z * z)))) :
    N ≤ C ∧ (∀ x ∈ N, a x ∈ N) ∧ (∀ x ∈ N, y x ∈ N) ∧ (∀ x ∈ N, z x ∈ N) ∧
      finrank K C ≤ finrank K N + (finrank K ↥(C.map (y * y)) +
        (finrank K ↥(C.map (y * z)) + finrank K ↥(C.map (z * z)))) ∧
      finrank K ↥(N.map y ⊔ N.map z) + finrank K ↥(N ⊓ (LinearMap.ker y ⊓ LinearMap.ker z)) ≤
        finrank K N := by
  have hmem : ∀ x, x ∈ N ↔ x ∈ C ∧ (y * y) x = 0 ∧ (y * z) x = 0 ∧ (z * z) x = 0 := by
    intro x
    rw [hN]
    exact Iff.rfl
  have hinv : ∀ f : Module.End K V, (∀ x ∈ C, f x ∈ C) → Commute f (y * y) →
      Commute f (y * z) → Commute f (z * z) → ∀ x ∈ N, f x ∈ N := by
    intro f hf h₁ h₂ h₃ x hx
    obtain ⟨hxC, hx₁, hx₂, hx₃⟩ := (hmem x).1 hx
    exact (hmem _).2 ⟨hf x hxC, mem_ker_of_commute h₁ hx₁, mem_ker_of_commute h₂ hx₂,
      mem_ker_of_commute h₃ hx₃⟩
  have haN := hinv a ha (hay.mul_right hay) (hay.mul_right haz) (haz.mul_right haz)
  have hyN := hinv y hy ((Commute.refl y).mul_right (Commute.refl y))
    ((Commute.refl y).mul_right hyz) (hyz.mul_right hyz)
  have hzN := hinv z hz (hyz.symm.mul_right hyz.symm) (hyz.symm.mul_right (Commute.refl z))
    ((Commute.refl z).mul_right (Commute.refl z))
  have hNC : N ≤ C := fun x hx => ((hmem x).1 hx).1
  refine ⟨hNC, haN, hyN, hzN, ?_, ?_⟩
  · have h := finrank_le_finrank_inf_ker_add ((y * y).prod ((y * z).prod (z * z))) C
      ((C.map (y * y)).prod ((C.map (y * z)).prod (C.map (z * z)))) (by
        rintro _ ⟨x, hx, rfl⟩
        exact Submodule.mem_prod.2 ⟨⟨x, hx, rfl⟩, Submodule.mem_prod.2 ⟨⟨x, hx, rfl⟩,
          ⟨x, hx, rfl⟩⟩⟩)
    rw [LinearMap.ker_prod, LinearMap.ker_prod, ← hN, finrank_prod_eq, finrank_prod_eq] at h
    exact h
  · have hsub : ∀ S : Submodule K N, finrank K ↥(S.map N.subtype) = finrank K S := fun S =>
      finrank_map_of_injective N.subtype N.injective_subtype S
    have hzero : ∀ f g : Module.End K V, (∀ x ∈ N, f x ∈ N) → (∀ x ∈ N, g x ∈ N) →
        (∀ x ∈ N, (f * g) x = 0) → ∀ (hf : ∀ x ∈ N, f x ∈ N) (hg : ∀ x ∈ N, g x ∈ N),
        f.restrict hf * g.restrict hg = 0 := fun f g _ _ h hf hg =>
      LinearMap.ext fun x => Subtype.ext (h x x.2)
    have h := finrank_add_finrank_le_of_cocyclic (commute_restrict haN hyN hay)
      (commute_restrict haN hzN haz) (commute_restrict hyN hzN hyz)
      (hzero y y hyN hyN (fun x hx => ((hmem x).1 hx).2.1) hyN hyN)
      (hzero y z hyN hzN (fun x hx => ((hmem x).1 hx).2.2.1) hyN hzN)
      (hzero z z hzN hzN (fun x hx => ((hmem x).1 hx).2.2.2) hzN hzN)
      (l ∘ₗ N.subtype) (fun c hc => Subtype.ext (hl c (hNC c.2) fun e => by
        rw [← coe_monomial_restrict haN hyN hzN e c]
        exact hc e))
    rw [← hsub, ← hsub, Submodule.map_sup, map_range_restrict, map_range_restrict,
      map_ker_inf_restrict] at h
    exact h

theorem rk_le_finrank_map_add {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (S : Submodule K V) :
    rk f + finrank K S ≤ finrank K ↥(S.map f) + finrank K V := by
  have h₁ := finrank_map_add_finrank_inf_ker f S
  have h₂ := LinearMap.finrank_range_add_finrank_ker f
  have h₃ := Submodule.finrank_mono (inf_le_right : S ⊓ LinearMap.ker f ≤ LinearMap.ker f)
  unfold rk
  omega

theorem rk_le_rk_add_rk_sub {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f g : V →ₗ[K] W) : rk f ≤ rk g + rk (f - g) := by
  have h := rk_add_le g (f - g)
  have e : g + (f - g) = f := by abel
  rwa [e] at h

theorem rk_toeplitzMap_le (d e : Module.End K V) : rk (toeplitzMap d e) ≤ 2 * (rk d + rk e) := by
  have hR : LinearMap.range (toeplitzMap d e) ≤ (LinearMap.range d ⊔ LinearMap.range e).prod
      (LinearMap.range d ⊔ LinearMap.range e) := by
    rintro _ ⟨⟨c₀, c₁, c₂⟩, rfl⟩
    exact Submodule.mem_prod.2
      ⟨Submodule.add_mem_sup (LinearMap.mem_range_self d c₀) (LinearMap.mem_range_self e c₁),
        Submodule.add_mem_sup (LinearMap.mem_range_self d c₁) (LinearMap.mem_range_self e c₂)⟩
  have h₁ := Submodule.finrank_mono hR
  rw [finrank_prod_eq] at h₁
  have h₂ := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range d) (LinearMap.range e)
  unfold rk
  omega

omit [FiniteDimensional K V] in
theorem toeplitzMap_sub (y z y₀ z₀ : Module.End K V) :
    toeplitzMap y z - toeplitzMap y₀ z₀ = toeplitzMap (y - y₀) (z - z₀) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨c₀, c₁, c₂⟩ := x
  simp only [LinearMap.sub_apply, toeplitzMap_apply, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor <;> abel

omit [FiniteDimensional K V] in
theorem coprod_sub (y z y₀ z₀ : Module.End K V) :
    y.coprod z - y₀.coprod z₀ = (y - y₀).coprod (z - z₀) := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.sub_apply, LinearMap.coprod_apply]
  abel

omit [FiniteDimensional K V] in
theorem prod_sub (y z y₀ z₀ : Module.End K V) :
    y.prod z - y₀.prod z₀ = (y - y₀).prod (z - z₀) :=
  LinearMap.ext fun _ => rfl

theorem rk_coprod_le (d e : Module.End K V) : rk (d.coprod e) ≤ rk d + rk e := by
  unfold rk
  rw [LinearMap.range_coprod]
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

theorem rk_prod_le (d e : Module.End K V) : rk (d.prod e) ≤ rk d + rk e := by
  have h := Submodule.finrank_mono (LinearMap.range_prod_le d e)
  rw [finrank_prod_eq] at h
  exact h

theorem rk_sq_add_le {y z y₀ z₀ : Module.End K V} (hy₀ : y₀ * y₀ = 0) (hyz₀ : y₀ * z₀ = 0)
    (hz₀ : z₀ * z₀ = 0) :
    rk (y * y) + rk (y * z) + rk (z * z) ≤ 3 * (rk (y - y₀) + rk (z - z₀)) := by
  have e₁ : y * y = y * (y - y₀) + (y - y₀) * y₀ := by
    rw [mul_sub, sub_mul, hy₀]
    abel
  have e₂ : y * z = y * (z - z₀) + (y - y₀) * z₀ := by
    rw [mul_sub, sub_mul, hyz₀]
    abel
  have e₃ : z * z = z * (z - z₀) + (z - z₀) * z₀ := by
    rw [mul_sub, sub_mul, hz₀]
    abel
  have h₁ := rk_add_le (y * (y - y₀)) ((y - y₀) * y₀)
  have h₂ := rk_add_le (y * (z - z₀)) ((y - y₀) * z₀)
  have h₃ := rk_add_le (z * (z - z₀)) ((z - z₀) * z₀)
  rw [← e₁] at h₁
  rw [← e₂] at h₂
  rw [← e₃] at h₃
  have h₄ := rk_mul_le_right y (y - y₀)
  have h₅ := rk_mul_le_left (y - y₀) y₀
  have h₆ := rk_mul_le_right y (z - z₀)
  have h₇ := rk_mul_le_left (y - y₀) z₀
  have h₈ := rk_mul_le_right z (z - z₀)
  have h₉ := rk_mul_le_left (z - z₀) z₀
  omega

theorem sum_finrank_map_sq_le {y z y₀ z₀ : Module.End K V} (hy₀ : y₀ * y₀ = 0)
    (hyz₀ : y₀ * z₀ = 0) (hz₀ : z₀ * z₀ = 0) {k : ℕ} {C : Fin k → Submodule K V}
    (hC : iSupIndep C) (hy : ∀ i, ∀ x ∈ C i, y x ∈ C i) (hz : ∀ i, ∀ x ∈ C i, z x ∈ C i) :
    ∑ i, (finrank K ↥((C i).map (y * y)) + (finrank K ↥((C i).map (y * z)) +
      finrank K ↥((C i).map (z * z)))) ≤ 3 * (rk (y - y₀) + rk (z - z₀)) := by
  have h₁ : ∑ i, finrank K ↥((C i).map (y * y)) ≤ rk (y * y) :=
    sum_finrank_le (LinearMap.range (y * y)) hC
      (fun i => by
        rintro _ ⟨x, hx, rfl⟩
        exact hy i _ (hy i x hx))
      fun i => LinearMap.map_le_range
  have h₂ : ∑ i, finrank K ↥((C i).map (y * z)) ≤ rk (y * z) :=
    sum_finrank_le (LinearMap.range (y * z)) hC
      (fun i => by
        rintro _ ⟨x, hx, rfl⟩
        exact hy i _ (hz i x hx))
      fun i => LinearMap.map_le_range
  have h₃ : ∑ i, finrank K ↥((C i).map (z * z)) ≤ rk (z * z) :=
    sum_finrank_le (LinearMap.range (z * z)) hC
      (fun i => by
        rintro _ ⟨x, hx, rfl⟩
        exact hz i _ (hz i x hx))
      fun i => LinearMap.map_le_range
  have h₄ := rk_sq_add_le (y := y) (z := z) hy₀ hyz₀ hz₀
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  omega

omit [FiniteDimensional K V] in
theorem eq_zero_of_sum_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → Submodule K V}
    (h : iSupIndep N) {g : ι → V} (hg : ∀ i, g i ∈ N i) (hs : ∑ i, g i = 0) (j : ι) :
    g j = 0 := by
  have hj : g j ∈ ⨆ (i) (_ : i ≠ j), N i := by
    have e : g j = -∑ i ∈ Finset.univ.erase j, g i := by
      rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ j), hs]
    rw [e]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
    exact Submodule.mem_iSup_of_mem i
      (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hi) (hg i))
  exact (Submodule.mem_bot K).1 ((h j).le_bot (Submodule.mem_inf.2 ⟨hg j, hj⟩))

omit [FiniteDimensional K V] in
theorem iSup_inf_le_iSup_inf {ι : Type*} [Fintype ι] {N : ι → Submodule K V}
    (h : iSupIndep N) (y z : Module.End K V) (hy : ∀ i, ∀ x ∈ N i, y x ∈ N i)
    (hz : ∀ i, ∀ x ∈ N i, z x ∈ N i) :
    (⨆ i, N i) ⊓ (LinearMap.ker y ⊓ LinearMap.ker z) ≤
      ⨆ i, (N i ⊓ (LinearMap.ker y ⊓ LinearMap.ker z)) := by
  classical
  rintro x ⟨hx, hxy, hxz⟩
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp N x).1 hx
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hxy hxz ⊢
  refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨hf i, ?_, ?_⟩
  · exact eq_zero_of_sum_eq_zero h (fun i => hy i _ (hf i)) (by rw [← map_sum]; exact hxy) i
  · exact eq_zero_of_sum_eq_zero h (fun i => hz i _ (hf i)) (by rw [← map_sum]; exact hxz) i

omit [FiniteDimensional K V] in
theorem prod_le_iSup_prod {ι : Type*} (C : ι → Submodule K V) :
    (⨆ i, C i).prod ((⨆ i, C i).prod (⨆ i, C i)) ≤ ⨆ i, (C i).prod ((C i).prod (C i)) := by
  have h₀ : (⨆ i, C i).map (LinearMap.inl K V (V × V)) ≤ ⨆ i, (C i).prod ((C i).prod (C i)) := by
    rw [Submodule.map_iSup]
    refine iSup_mono fun i => ?_
    rintro _ ⟨c, hc, rfl⟩
    exact Submodule.mem_prod.2 ⟨hc, Submodule.mem_prod.2 ⟨Submodule.zero_mem _,
      Submodule.zero_mem _⟩⟩
  have h₁ : (⨆ i, C i).map (LinearMap.inr K V (V × V) ∘ₗ LinearMap.inl K V V) ≤
      ⨆ i, (C i).prod ((C i).prod (C i)) := by
    rw [Submodule.map_iSup]
    refine iSup_mono fun i => ?_
    rintro _ ⟨c, hc, rfl⟩
    exact Submodule.mem_prod.2 ⟨Submodule.zero_mem _, Submodule.mem_prod.2 ⟨hc,
      Submodule.zero_mem _⟩⟩
  have h₂ : (⨆ i, C i).map (LinearMap.inr K V (V × V) ∘ₗ LinearMap.inr K V V) ≤
      ⨆ i, (C i).prod ((C i).prod (C i)) := by
    rw [Submodule.map_iSup]
    refine iSup_mono fun i => ?_
    rintro _ ⟨c, hc, rfl⟩
    exact Submodule.mem_prod.2 ⟨Submodule.zero_mem _, Submodule.mem_prod.2
      ⟨Submodule.zero_mem _, hc⟩⟩
  rintro ⟨u₀, u₁, u₂⟩ hu
  obtain ⟨hu₀, hu₁₂⟩ := Submodule.mem_prod.1 hu
  obtain ⟨hu₁, hu₂⟩ := Submodule.mem_prod.1 hu₁₂
  have e : ((u₀, u₁, u₂) : V × V × V) = LinearMap.inl K V (V × V) u₀ +
      ((LinearMap.inr K V (V × V) ∘ₗ LinearMap.inl K V V) u₁ +
        (LinearMap.inr K V (V × V) ∘ₗ LinearMap.inr K V V) u₂) := by
    simp
  rw [e]
  exact Submodule.add_mem _ (h₀ ⟨u₀, hu₀, rfl⟩)
    (Submodule.add_mem _ (h₁ ⟨u₁, hu₁, rfl⟩) (h₂ ⟨u₂, hu₂, rfl⟩))

theorem cyclic_decomposition_bound {y₀ z₀ a y z : Module.End K V} (hy₀ : y₀ * y₀ = 0)
    (hyz₀ : y₀ * z₀ = 0) (hz₀ : z₀ * z₀ = 0) (hay : Commute a y) (haz : Commute a z)
    (hyz : Commute y z) {k : ℕ} (C : Fin k → Submodule K V) (hC : iSupIndep C)
    (hcyc : ∀ i, ∃ v : V, C i = Submodule.span K
      (Set.range fun e : ℕ × ℕ × ℕ => (a ^ e.1 * y ^ e.2.1 * z ^ e.2.2) v)) :
    rk (toeplitzMap y₀ z₀) + 2 * finrank K ↥(⨆ i, C i) ≤
        3 * finrank K V + 5 * (rk (y - y₀) + rk (z - z₀)) ∧
      rk (y₀.prod z₀) + finrank K ↥(⨆ i, C i) ≤
        finrank K V + rk (y₀.coprod z₀) + 5 * (rk (y - y₀) + rk (z - z₀)) := by
  choose v hv using hcyc
  have hs := fun i => cyclic_summand_bounds hay haz hyz (v i) (C i) (hv i)
  have hu := sum_finrank_map_sq_le hy₀ hyz₀ hz₀ hC (fun i => (hs i).2.1) (fun i => (hs i).2.2.1)
  have hu' : ∀ i, finrank K ↥((C i).map (y * y) ⊔ (C i).map (y * z) ⊔ (C i).map (z * z)) ≤
      finrank K ↥((C i).map (y * y)) + (finrank K ↥((C i).map (y * z)) +
        finrank K ↥((C i).map (z * z))) := fun i => by
    have h₁ := Submodule.finrank_add_le_finrank_add_finrank ((C i).map (y * y) ⊔
      (C i).map (y * z)) ((C i).map (z * z))
    have h₂ := Submodule.finrank_add_le_finrank_add_finrank ((C i).map (y * y))
      ((C i).map (y * z))
    omega
  have hu₂ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hu' i
  have hdU : finrank K ↥(⨆ i, C i) = ∑ i, finrank K (C i) :=
    finrank_iSup_eq_sum hC fun _ => le_rfl
  have hsub := rk_sub_comm (k := K) y y₀
  have hsub' := rk_sub_comm (k := K) z z₀
  refine ⟨?_, ?_⟩
  · have hT₀ := rk_le_rk_add_rk_sub (toeplitzMap y₀ z₀) (toeplitzMap y z)
    rw [toeplitzMap_sub] at hT₀
    have hT₁ := rk_toeplitzMap_le (y₀ - y) (z₀ - z)
    have hmap := rk_le_finrank_map_add (toeplitzMap y z) ((⨆ i, C i).prod
      ((⨆ i, C i).prod (⨆ i, C i)))
    rw [finrank_prod_eq, finrank_prod_eq, Module.finrank_prod, Module.finrank_prod] at hmap
    have hle : ((⨆ i, C i).prod ((⨆ i, C i).prod (⨆ i, C i))).map (toeplitzMap y z) ≤
        ⨆ i, ((C i).prod ((C i).prod (C i))).map (toeplitzMap y z) := by
      rw [← Submodule.map_iSup]
      exact Submodule.map_mono (prod_le_iSup_prod C)
    have hfin := (Submodule.finrank_mono hle).trans (finrank_iSup_le_sum _)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hs i).2.2.2.2
    rw [Finset.sum_add_distrib] at hsum
    omega
  · have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hs i).2.2.2.1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hB : ∑ i, finrank K ↥((C i).map y ⊔ (C i).map z) ≤ rk (y.coprod z) :=
      sum_finrank_le (LinearMap.range (y.coprod z)) hC
        (fun i => sup_le (fun _ ⟨x, hx, e⟩ => e ▸ (hs i).2.1 x hx)
          (fun _ ⟨x, hx, e⟩ => e ▸ (hs i).2.2.1 x hx))
        fun i => by
          rw [LinearMap.range_coprod]
          exact sup_le_sup LinearMap.map_le_range LinearMap.map_le_range
    have hS : ∑ i, finrank K ↥(C i ⊓ (LinearMap.ker y ⊓ LinearMap.ker z)) ≤
        finrank K ↥(LinearMap.ker y ⊓ LinearMap.ker z) :=
      sum_finrank_le _ hC (fun _ => inf_le_left) fun _ => inf_le_right
    have hker : rk (y.prod z) + finrank K ↥(LinearMap.ker y ⊓ LinearMap.ker z) = finrank K V := by
      rw [← LinearMap.ker_prod]
      exact LinearMap.finrank_range_add_finrank_ker _
    have hc := rk_le_rk_add_rk_sub (y.coprod z) (y₀.coprod z₀)
    rw [coprod_sub] at hc
    have hc' := rk_coprod_le (y - y₀) (z - z₀)
    have hp := rk_le_rk_add_rk_sub (y₀.prod z₀) (y.prod z)
    rw [prod_sub] at hp
    have hp' := rk_prod_le (y₀ - y) (z₀ - z)
    omega

theorem cocyclic_decomposition_bound {y₀ z₀ a y z : Module.End K V} (hy₀ : y₀ * y₀ = 0)
    (hyz₀ : y₀ * z₀ = 0) (hz₀ : z₀ * z₀ = 0) (hay : Commute a y) (haz : Commute a z)
    (hyz : Commute y z) {k : ℕ} (C : Fin k → Submodule K V) (hC : iSupIndep C)
    (hcoc : ∀ i, (∀ x ∈ C i, a x ∈ C i ∧ y x ∈ C i ∧ z x ∈ C i) ∧
      ∃ l : Module.Dual K V, ∀ x ∈ C i,
        (∀ e : ℕ × ℕ × ℕ, l ((a ^ e.1 * y ^ e.2.1 * z ^ e.2.2) x) = 0) → x = 0) :
    rk (y₀.coprod z₀) + 2 * finrank K ↥(⨆ i, C i) ≤
      rk (y₀.prod z₀) + 2 * finrank K V + 8 * (rk (y - y₀) + rk (z - z₀)) := by
  choose hinv l hl using hcoc
  let N : Fin k → Submodule K V := fun i => C i ⊓ (LinearMap.ker (y * y) ⊓
    (LinearMap.ker (y * z) ⊓ LinearMap.ker (z * z)))
  have hs := fun i => cocyclic_summand_bounds hay haz hyz (C i) (fun x hx => (hinv i x hx).1)
    (fun x hx => (hinv i x hx).2.1) (fun x hx => (hinv i x hx).2.2) (l i) (hl i) (N i) rfl
  have hu := sum_finrank_map_sq_le hy₀ hyz₀ hz₀ hC (fun i x hx => (hinv i x hx).2.1)
    (fun i x hx => (hinv i x hx).2.2)
  have hNind : iSupIndep N := hC.mono fun i => (hs i).1
  have hdN : finrank K ↥(⨆ i, N i) = ∑ i, finrank K (N i) :=
    finrank_iSup_eq_sum hC fun i => (hs i).1
  have hdU : finrank K ↥(⨆ i, C i) = ∑ i, finrank K (C i) :=
    finrank_iSup_eq_sum hC fun _ => le_rfl
  have hb := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hs i).2.2.2.2.1
  rw [Finset.sum_add_distrib] at hb
  have hc := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hs i).2.2.2.2.2
  rw [Finset.sum_add_distrib] at hc
  have hlow := rk_le_finrank_map_add (y.coprod z) ((⨆ i, N i).prod (⨆ i, N i))
  rw [finrank_prod_eq, Module.finrank_prod, LinearMap.map_coprod_prod] at hlow
  have hle : (⨆ i, N i).map y ⊔ (⨆ i, N i).map z ≤ ⨆ i, ((N i).map y ⊔ (N i).map z) := by
    refine sup_le ?_ ?_ <;> rw [Submodule.map_iSup] <;> refine iSup_mono fun i => ?_
    · exact le_sup_left
    · exact le_sup_right
  have hfin := (Submodule.finrank_mono hle).trans (finrank_iSup_le_sum _)
  have hinf := iSup_inf_le_iSup_inf hNind y z (fun i => (hs i).2.2.1) fun i => (hs i).2.2.2.1
  have hfin' := (Submodule.finrank_mono hinf).trans (finrank_iSup_le_sum _)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (⨆ i, N i)
    (LinearMap.ker y ⊓ LinearMap.ker z)
  have hsup' := Submodule.finrank_le ((⨆ i, N i) ⊔ (LinearMap.ker y ⊓ LinearMap.ker z))
  have hker : rk (y.prod z) + finrank K ↥(LinearMap.ker y ⊓ LinearMap.ker z) = finrank K V := by
    rw [← LinearMap.ker_prod]
    exact LinearMap.finrank_range_add_finrank_ker _
  have hp := rk_le_rk_add_rk_sub (y.prod z) (y₀.prod z₀)
  rw [prod_sub] at hp
  have hp' := rk_prod_le (y - y₀) (z - z₀)
  have hcp := rk_le_rk_add_rk_sub (y₀.coprod z₀) (y.coprod z)
  rw [coprod_sub] at hcp
  have hcp' := rk_coprod_le (y₀ - y) (z₀ - z)
  have hsub := rk_sub_comm (k := K) y y₀
  have hsub' := rk_sub_comm (k := K) z z₀
  omega

end

end B0134
