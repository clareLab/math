module

public import B0063.Translation.Basic
public import B0063.Filtered.Exponent
public import B0058.Homogeneity.Main

@[expose] public section

namespace B0063

open Finset Function B0058

theorem isDegreeLT_two_parallelepiped_apply_fintype {ι κ : Type*} [Fintype ι] (x : κ → ℤ)
    (h : ι → κ → ℤ) (j : κ) : IsDegreeLT ι 2 (fun v => parallelepiped x h v j) := by
  classical
  have h1 : IsDegreeLT ι 2 (fun v => x j + ∑ l, h l j • ((v l : ℕ) : ℤ)) :=
    ((IsDegreeLT.const (x j)).mono (by omega)).add
      (IsDegreeLT.sum _ fun l _ => (IsDegreeLT.coord l).zsmul (h l j))
  convert h1 using 1
  funext v
  simp [parallelepiped, Finset.sum_apply, mul_comm]

theorem val_natCast_fin_two {p : ℕ} [Fact (1 < p)] (b : Fin 2) :
    (((((b : ℕ) : ℤ) : ZMod p).val : ℕ) : ℤ) = ((b : ℕ) : ℤ) := by
  rcases fin_two_cases b with rfl | rfl <;> simp [ZMod.val_one]

namespace Nilspace

open B0058.Nilspace

variable {X : Type*} {N : Nilspace X}

theorem zpow_monomialSum_mem [Finite X] {σ : Equiv.Perm X} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {c : (ι → Fin 2) → X} (hc : c ∈ N.cubeOn ι) (m : Finset ι → ℤ)
    (hm : ∀ S, IsTranslationOfHeight N S.card ⇑(σ ^ m S)) :
    (fun v => (σ ^ monomialSum m v) (c v)) ∈ N.cubeOn ι := by
  have key : ∀ T : Finset (Finset ι),
      (fun v => (σ ^ ∑ S ∈ T, (if ∀ i ∈ S, v i = 1 then m S else 0)) (c v)) ∈ N.cubeOn ι := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using hc
    | insert S₀ T hS₀ ih =>
      have h := (hm S₀).ite_mem ih (S := S₀) le_rfl
      convert h using 1
      funext v
      beta_reduce
      rw [Finset.sum_insert hS₀]
      by_cases hv : ∀ i ∈ S₀, v i = 1
      · rw [ite_eq_left hv, ite_eq_left hv, zpow_add, Equiv.Perm.mul_apply]
      · rw [ite_eq_right hv, ite_eq_right hv, zero_add]
  have e : (fun v => (σ ^ monomialSum m v) (c v)) =
      fun v => (σ ^ ∑ S, (if ∀ i ∈ S, v i = 1 then m S else 0)) (c v) := by
    funext v
    rw [show monomialSum m v = ∑ S, (if ∀ i ∈ S, v i = 1 then m S else 0) from
      Finset.sum_congr rfl fun S _ => ite_eq_ite_of_iff Iff.rfl]
  rw [e]
  exact key univ

theorem isPolynomialMap_zpow [Finite X] {i : ℕ} {σ : Equiv.Perm X}
    (hσ : IsTranslationOfHeight N i ⇑σ) {G : Type*} [AddCommGroup G] {F : G → X}
    (hF : N.IsPolynomialMap F) {e : G → ℤ}
    (he : ∀ (m : ℕ) (x : G) (h : Fin m → G),
      IsDegreeLT (Fin m) (i + 1) (fun v => e (parallelepiped x h v))) :
    N.IsPolynomialMap (fun x => (σ ^ e x) (F x)) := by
  classical
  intro m x h
  rw [← mem_cubeOn_fin]
  have hm : ∀ S : Finset (Fin m), IsTranslationOfHeight N S.card
      ⇑(σ ^ mobius (fun v => e (parallelepiped x h v)) S) := by
    intro S
    by_cases hS : S.card ≤ i
    · exact (hσ.zpow _).mono hS
    · rw [isDegreeLT_iff.1 (he m x h) S (by omega), zpow_zero]
      exact isTranslationOfHeight_id _
  have := zpow_monomialSum_mem (hF.mem_cubeOn x h) _ hm
  convert this using 1
  funext v
  simp only [sum_mobius]

theorem isPolynomialMap_periodize_fintype {p : ℕ} [NeZero p] (hX : N.IsHomogeneous p)
    {κ : Type*} [Fintype κ] {f : (κ → ℤ) → X} (hf : N.IsPolynomialMap f) :
    N.IsPolynomialMap (fun z : κ → ℤ => f (fun c => (((z c : ℤ) : ZMod p).val : ℤ))) := by
  let e := Fintype.equivFin κ
  let L : (Fin (Fintype.card κ) → ℤ) →+ (κ → ℤ) :=
    AddMonoidHom.mk' (fun y c => y (e c)) (fun _ _ => rfl)
  let L' : (κ → ℤ) →+ (Fin (Fintype.card κ) → ℤ) :=
    AddMonoidHom.mk' (fun z l => z (e.symm l)) (fun _ _ => rfl)
  have h1 := (isHomogeneous_iff.1 hX) _ _ (hf.comp_addMonoidHom L)
  have h2 := h1.comp_addMonoidHom L'
  convert h2 using 1
  funext z
  simp [L, L', e]

theorem arrow_mem_of_equiv {α α' β : Type*} [Fintype α] [Fintype α'] [Fintype β] (e : α' ≃ α)
    {f₀ f₁ : (β → Fin 2) → X} (h : arrow (α := α) f₀ f₁ ∈ N.cubeOn (α ⊕ β)) :
    arrow (α := α') f₀ f₁ ∈ N.cubeOn (α' ⊕ β) := by
  have hψ : IsDiscreteCubeMorphism (fun v : α' ⊕ β → Fin 2 =>
      Sum.elim (fun a => v (Sum.inl (e.symm a))) (fun b => v (Sum.inr b))) :=
    IsDiscreteCubeMorphism.of_forall fun l => by
      rcases l with a | b
      · exact Or.inr ⟨Sum.inl (e.symm a), fun x => x, fun _ => rfl⟩
      · exact Or.inr ⟨Sum.inr b, fun x => x, fun _ => rfl⟩
  convert comp_mem_cubeOn h hψ using 1
  funext v
  have hc : (∀ a, v (Sum.inl (e.symm a)) = 1) ↔ ∀ a', v (Sum.inl a') = 1 :=
    ⟨fun h a' => by simpa using h (e a'), fun h a => h _⟩
  simp only [arrow, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  exact ite_eq_ite_of_iff hc.symm

theorem IsTranslationOfHeight.pow_prime [Finite X] {k : ℕ} (hk : N.IsStep k) {p : ℕ}
    (hp : p.Prime) (hX : N.IsHomogeneous p) {i : ℕ} {σ : Equiv.Perm X}
    (hσ : IsTranslationOfHeight N (i + 1) ⇑σ) : IsTranslationOfHeight N (i + p) ⇑(σ ^ p) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 := hp.two_le
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have key : ∀ (m : ℕ) (d : (Fin m → Fin 2) → X), d ∈ N.cube m →
      arrow (α := Fin (i + p)) d (fun y => (σ ^ (-(p : ℤ))) (d y)) ∈
        N.cubeOn (Fin (i + p) ⊕ Fin m) := by
    intro m d hd
    obtain ⟨D, hD, hDd⟩ := exists_isPolynomialMap_eq k N hk hd
    let prodE : ((Fin i ⊕ Unit) ⊕ Fin m → ℤ) → ℤ :=
      fun z => (∏ j, z (Sum.inl (Sum.inl j))) * z (Sum.inl (Sum.inr ()))
    let proj : ((Fin i ⊕ Unit) ⊕ Fin m → ℤ) →+ (Fin m → ℤ) :=
      AddMonoidHom.mk' (fun z l => z (Sum.inr l)) (fun _ _ => rfl)
    have hdeg : ∀ (m' : ℕ) (x : (Fin i ⊕ Unit) ⊕ Fin m → ℤ)
        (h : Fin m' → (Fin i ⊕ Unit) ⊕ Fin m → ℤ),
        IsDegreeLT (Fin m') (i + 1 + 1) (fun v => prodE (parallelepiped x h v)) := by
      intro m' x h
      have h1 := IsDegreeLT.prod (univ : Finset (Fin i)) fun j _ =>
        isDegreeLT_two_parallelepiped_apply_fintype x h (Sum.inl (Sum.inl j))
      have h3 := h1.smul (isDegreeLT_two_parallelepiped_apply_fintype x h
        (Sum.inl (Sum.inr ())))
      rw [card_univ, Fintype.card_fin, show i + 1 + 2 - 1 = i + 1 + 1 by omega] at h3
      convert h3 using 1
    have hF₀ : N.IsPolynomialMap (fun z => (σ ^ prodE z) (D (proj z))) :=
      isPolynomialMap_zpow hσ (hD.comp_addMonoidHom proj) hdeg
    have hF₁ := isPolynomialMap_periodize_fintype hX hF₀
    have hF₂ := isPolynomialMap_zpow hσ hF₁ (e := fun z => -prodE z)
      (fun m' x h => (hdeg m' x h).neg)
    let hdir : (Fin i ⊕ Fin p) ⊕ Fin m → (Fin i ⊕ Unit) ⊕ Fin m → ℤ :=
      Sum.elim (Sum.elim (fun j => Pi.single (Sum.inl (Sum.inl j)) 1)
        (fun _ => Pi.single (Sum.inl (Sum.inr ())) 1)) (fun l => Pi.single (Sum.inr l) 1)
    have hcube := hF₂.mem_cubeOn 0 hdir
    have hc1 : ∀ (v : (Fin i ⊕ Fin p) ⊕ Fin m → Fin 2) (j : Fin i),
        parallelepiped 0 hdir v (Sum.inl (Sum.inl j)) = ((v (Sum.inl (Sum.inl j)) : ℕ) : ℤ) := by
      intro v j
      simp [parallelepiped, hdir, Finset.sum_apply, Fintype.sum_sum_type, Pi.single_apply]
    have hc2 : ∀ v : (Fin i ⊕ Fin p) ⊕ Fin m → Fin 2,
        parallelepiped 0 hdir v (Sum.inl (Sum.inr ())) =
          ∑ q, ((v (Sum.inl (Sum.inr q)) : ℕ) : ℤ) := by
      intro v
      simp [parallelepiped, hdir, Finset.sum_apply, Fintype.sum_sum_type]
    have hc3 : ∀ (v : (Fin i ⊕ Fin p) ⊕ Fin m → Fin 2) (l : Fin m),
        parallelepiped 0 hdir v (Sum.inr l) = ((v (Sum.inr l) : ℕ) : ℤ) := by
      intro v l
      simp [parallelepiped, hdir, Finset.sum_apply, Fintype.sum_sum_type, Pi.single_apply]
    have harrow : (fun v : (Fin i ⊕ Fin p) ⊕ Fin m → Fin 2 =>
        (fun z => (σ ^ (-prodE z)) ((fun z => (σ ^ prodE z) (D (proj z)))
          (fun c => (((z c : ℤ) : ZMod p).val : ℤ)))) (parallelepiped 0 hdir v)) =
        arrow (α := Fin i ⊕ Fin p) d (fun y => (σ ^ (-(p : ℤ))) (d y)) := by
      funext v
      simp only [prodE, proj, AddMonoidHom.mk'_apply]
      simp only [hc1, hc2, hc3, val_natCast_fin_two]
      rw [hDd (fun l => v (Sum.inr l)), ← Equiv.Perm.mul_apply, ← zpow_add]
      set u : ℤ := ∏ j : Fin i, ((v (Sum.inl (Sum.inl j)) : ℕ) : ℤ) with hu
      set w : ℤ := ∑ q : Fin p, ((v (Sum.inl (Sum.inr q)) : ℕ) : ℤ) with hw
      by_cases hall : ∀ a, v (Sum.inl a) = 1
      · rw [arrow_of_forall hall]
        have hu1 : u = 1 := Finset.prod_eq_one fun j _ => by simp [hall (Sum.inl j)]
        have hw1 : w = p := by simp [hw, fun q => hall (Sum.inr q)]
        rw [hu1, hw1]
        simp
      · rw [arrow_of_not hall]
        have hzero : -(u * w) + u * ((((w : ℤ) : ZMod p).val : ℕ) : ℤ) = 0 := by
          by_cases hu0 : ∀ j, v (Sum.inl (Sum.inl j)) = 1
          · obtain ⟨q, hq⟩ : ∃ q, v (Sum.inl (Sum.inr q)) ≠ 1 :=
              not_forall.1 fun h => hall fun a => by
                rcases a with j | q
                · exact hu0 j
                · exact h q
            have hlt : w < p :=
              sum_val_lt_of_ne_one (w := fun q' => v (Sum.inl (Sum.inr q'))) hq
            have hnn : 0 ≤ w := Finset.sum_nonneg fun q' _ => Int.natCast_nonneg _
            rw [ZMod.val_intCast, Int.emod_eq_of_lt hnn hlt]
            ring
          · obtain ⟨j, hj⟩ := not_forall.1 hu0
            have : u = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by
              rw [(fin_two_cases _).resolve_right hj]
              simp)
            rw [this]
            ring
        rw [hzero, zpow_zero, Equiv.Perm.one_apply]
    have hcube' : arrow (α := Fin i ⊕ Fin p) d (fun y => (σ ^ (-(p : ℤ))) (d y)) ∈
        N.cubeOn ((Fin i ⊕ Fin p) ⊕ Fin m) := by
      rw [← harrow]
      exact hcube
    exact arrow_mem_of_equiv finSumFinEquiv.symm hcube'
  intro m d hd
  have hd' : (fun y => (σ ^ p) (d y)) ∈ N.cube m :=
    mem_cubeOn_fin.1 ((hσ.pow p).mem_cubeOn (mem_cubeOn_fin.2 hd))
  have he : (fun y => (σ ^ (-(p : ℤ))) ((σ ^ p) (d y))) = d := by
    funext y
    rw [← Equiv.Perm.mul_apply, zpow_neg, zpow_natCast, inv_mul_cancel, Equiv.Perm.one_apply]
  have h : arrow (α := Fin (i + p)) (fun y => (σ ^ p) (d y)) d ∈
      N.cubeOn (Fin (i + p) ⊕ Fin m) := by
    convert key m _ hd' using 2
    exact he.symm
  have : Nonempty (Fin (i + p)) := ⟨⟨0, by omega⟩⟩
  exact arrow_symm h

theorem IsTranslationOfHeight.pow_prime_pow [Finite X] {k : ℕ} (hk : N.IsStep k) {p : ℕ}
    (hp : p.Prime) (hX : N.IsHomogeneous p) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {σ : Equiv.Perm X}
    (hσ : IsTranslationOfHeight N ℓ ⇑σ) :
    ∀ e : ℕ, IsTranslationOfHeight N (ℓ + e * (p - 1)) ⇑(σ ^ (p ^ e))
  | 0 => by simpa using hσ
  | e + 1 => by
    have h := IsTranslationOfHeight.pow_prime_pow hk hp hX hℓ hσ e
    obtain ⟨i, hi⟩ : ∃ i, ℓ + e * (p - 1) = i + 1 := ⟨ℓ + e * (p - 1) - 1, by omega⟩
    rw [hi] at h
    have h2 := h.pow_prime hk hp hX
    rw [← pow_mul, ← pow_succ] at h2
    have hp2 := hp.two_le
    have : i + p = ℓ + (e + 1) * (p - 1) := by
      rw [add_one_mul]
      generalize e * (p - 1) = M at hi
      omega
    rwa [this] at h2

theorem IsTranslationOfHeight.zpow_of_dvd [Finite X] {k : ℕ} (hk : N.IsStep k) {p : ℕ}
    (hp : p.Prime) (hX : N.IsHomogeneous p) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {σ : Equiv.Perm X}
    (hσ : IsTranslationOfHeight N ℓ ⇑σ) {j : ℕ} {n : ℤ}
    (hn : (p : ℤ) ^ ceilExponent p ℓ j ∣ n) : IsTranslationOfHeight N j ⇑(σ ^ n) := by
  obtain ⟨q, rfl⟩ := hn
  have h := (hσ.pow_prime_pow hk hp hX hℓ (ceilExponent p ℓ j)).zpow q
  rw [← zpow_natCast, ← zpow_mul] at h
  push_cast at h
  exact h.mono (le_add_ceilExponent_mul hp.two_le ℓ j)

theorem IsTranslationOfHeight.zpow_eq_one [Finite X] {k : ℕ} (hk : N.IsStep k) {p : ℕ}
    (hp : p.Prime) (hX : N.IsHomogeneous p) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {σ : Equiv.Perm X}
    (hσ : IsTranslationOfHeight N ℓ ⇑σ) {n : ℤ}
    (hn : (p : ℤ) ^ ceilExponent p ℓ (k + 1) ∣ n) : σ ^ n = 1 :=
  Equiv.ext fun x => (hσ.zpow_of_dvd hk hp hX hℓ hn).eq_of_isStep hk x

end Nilspace

end B0063
