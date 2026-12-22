module

public import B0037.JointImage
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

namespace B0037

open Module Statements

noncomputable section

universe u v w w₂

variable {K : Type u} {R : Type v} [Field K] [Ring R] [Algebra K R]
variable {t : ℕ} (A : Fin t → FinMod.{u, v, w} K R) {ι : Type*} [Fintype ι] (τ : ι → Fin t)
variable (Y : FinMod.{u, v, w₂} K R)

abbrev Bs := ∀ i : ι, (A (τ i)).carrier

abbrev Theta := ∀ i : ι, ((A (τ i)).carrier →ₗ[R] Y.carrier)

def sigmaU (U : ∀ c, Submodule K (A c).carrier) : ℕ := ∑ i, finrank K (U (τ i))

theorem sigmaU_sigma (m : Fin t → ℕ) (U : ∀ c, Submodule K (A c).carrier) :
    sigmaU A (Sigma.fst : (Σ c, Fin (m c)) → Fin t) U = ∑ c, m c * finrank K (U c) := by
  unfold sigmaU
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  show ∑ _j : Fin (m c), finrank K ↥(U c) = m c * finrank K ↥(U c)
  simp

def sumHom (θ : Theta A τ Y) : Bs A τ →ₗ[R] Y.carrier := ∑ i, θ i ∘ₗ LinearMap.proj i

theorem sumHom_apply (θ : Theta A τ Y) (x : Bs A τ) : sumHom A τ Y θ x = ∑ i, θ i (x i) := by
  simp [sumHom]

def evx (x : Bs A τ) : Theta A τ Y →ₗ[K] Y.carrier where
  toFun θ := ∑ i, θ i (x i)
  map_add' θ θ' := by simp [Finset.sum_add_distrib]
  map_smul' c θ := by simp [Finset.smul_sum]

theorem evx_apply (x : Bs A τ) (θ : Theta A τ Y) : evx A τ Y x θ = sumHom A τ Y θ x := by
  rw [sumHom_apply]
  rfl

def spanOf (x : Bs A τ) : ∀ c, Submodule K (A c).carrier := fun c =>
  Submodule.span K (Set.range fun i : {i // τ i = c} =>
    cast (congrArg (fun c => (A c).carrier) i.2) (x i.1))

omit [Fintype ι] in
theorem mem_spanOf (x : Bs A τ) (i : ι) : x i ∈ spanOf A τ x (τ i) :=
  Submodule.subset_span ⟨⟨i, rfl⟩, rfl⟩

theorem range_evx (x : Bs A τ) :
    LinearMap.range (evx A τ Y x) = jointImage A (spanOf A τ x) Y := by
  classical
  apply le_antisymm
  · rintro _ ⟨θ, rfl⟩
    change ∑ i, θ i (x i) ∈ _
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.mem_iSup_of_mem (τ i) (Submodule.mem_iSup_of_mem (θ i)
      ⟨x i, mem_spanOf A τ x i, rfl⟩)
  · refine iSup_le fun c => iSup_le fun f => ?_
    rw [spanOf, Submodule.map_span_le]
    rintro _ ⟨⟨i, h⟩, rfl⟩
    subst h
    refine ⟨Pi.single i f, ?_⟩
    change ∑ j, (Pi.single i f : Theta A τ Y) j (x j) = f (x i)
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; rfl)
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]

def piU (U : ∀ c, Submodule K (A c).carrier) : Submodule K (Bs A τ) :=
  Submodule.pi Set.univ (fun i => U (τ i))

theorem finrank_piU (U : ∀ c, Submodule K (A c).carrier) :
    finrank K (piU A τ U) = sigmaU A τ U := by
  rw [piU, finrank_pi_submodule]
  rfl

omit [Fintype ι] in
theorem finrank_ker_restrictScalars {X : Type*} [AddCommGroup X] [Module R X] [Module K X]
    [IsScalarTower K R X] (F : X →ₗ[R] Y.carrier) :
    finrank K ↥(LinearMap.ker (F.restrictScalars K)) = finrank K ↥(LinearMap.ker F) :=
  rfl

theorem sigmaU_le_finrank_ker_add (F : Bs A τ →ₗ[R] Y.carrier)
    (U : ∀ c, Submodule K (A c).carrier) :
    sigmaU A τ U ≤ finrank K (LinearMap.ker F) + finrank K (jointImage A U Y) := by
  classical
  rw [← finrank_piU]
  have hmap : (piU A τ U).map (F.restrictScalars K) ≤ jointImage A U Y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.restrictScalars_apply, ← Finset.univ_sum_single x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.mem_iSup_of_mem (τ i) (Submodule.mem_iSup_of_mem
      (F ∘ₗ LinearMap.single R (fun j : ι => (A (τ j)).carrier) i) ⟨x i, hx i trivial, rfl⟩)
  have h := finrank_map_add_finrank_inf_ker (F.restrictScalars K) (piU A τ U)
  have h1 := Submodule.finrank_mono hmap
  have h2 : finrank K ↥(piU A τ U ⊓ LinearMap.ker (F.restrictScalars K)) ≤
      finrank K (LinearMap.ker F) := by
    rw [← finrank_ker_restrictScalars]
    exact Submodule.finrank_mono inf_le_right
  omega

section Count

variable [Finite K]

instance finite_hom (X : FinMod.{u, v, w} K R) (Z : FinMod.{u, v, w₂} K R) :
    Finite (X.carrier →ₗ[R] Z.carrier) :=
  Finite.of_injective (fun f => (f : X.carrier → Z.carrier)) DFunLike.coe_injective

instance finite_submodule (X : FinMod.{u, v, w} K R) : Finite (Submodule K X.carrier) :=
  Finite.of_injective (fun p : Submodule K X.carrier => (p : Set X.carrier)) SetLike.coe_injective

theorem card_ker_evx (x : Bs A τ) :
    Nat.card (LinearMap.ker (evx A τ Y x)) *
      Nat.card K ^ finrank K (jointImage A (spanOf A τ x) Y) = Nat.card (Theta A τ Y) := by
  rw [← range_evx, Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker (evx A τ Y x)),
    Module.natCard_eq_pow_finrank (K := K) (V := Theta A τ Y), ← pow_add,
    ← LinearMap.finrank_range_add_finrank_ker (evx A τ Y x), add_comm]

omit [Finite K] [Fintype ι] in
theorem mem_piU_of_spanOf_eq {x : Bs A τ} {U : ∀ c, Submodule K (A c).carrier}
    (h : spanOf A τ x = U) : x ∈ piU A τ U := by
  intro i _
  rw [← h]
  exact mem_spanOf A τ x i

omit [Finite K] in
theorem card_fiber_le (U : ∀ c, Submodule K (A c).carrier) [Fintype (Bs A τ)]
    [DecidablePred fun x : Bs A τ => spanOf A τ x = U] :
    (Finset.univ.filter fun x : Bs A τ => spanOf A τ x = U).card ≤
      Nat.card K ^ sigmaU A τ U := by
  classical
  rw [← finrank_piU, ← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  exact Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact mem_piU_of_spanOf_eq A τ hx

theorem exists_small_kernel (β : ℕ)
    (h : ∀ U : ∀ c, Submodule K (A c).carrier,
      sigmaU A τ U ≤ finrank K (jointImage A U Y) + β) :
    ∃ θ : Theta A τ Y, Nat.card K ^ finrank K (LinearMap.ker (sumHom A τ Y θ)) ≤
      Nat.card (∀ c, Submodule K (A c).carrier) * Nat.card K ^ β := by
  classical
  let _ : Fintype (Theta A τ Y) := Fintype.ofFinite _
  let _ : Fintype (Bs A τ) := Fintype.ofFinite _
  let _ : Fintype (∀ c, Submodule K (A c).carrier) := Fintype.ofFinite _
  have hq1 : 0 < Nat.card K := Nat.card_pos
  have hcount : ∑ θ : Theta A τ Y, Nat.card (LinearMap.ker (sumHom A τ Y θ)) =
      ∑ x : Bs A τ, Nat.card (LinearMap.ker (evx A τ Y x)) := by
    have e1 : ∀ θ, Nat.card (LinearMap.ker (sumHom A τ Y θ)) =
        ∑ x : Bs A τ, if sumHom A τ Y θ x = 0 then 1 else 0 := by
      intro θ
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      simp only [LinearMap.mem_ker]
    have e2 : ∀ x, Nat.card (LinearMap.ker (evx A τ Y x)) =
        ∑ θ : Theta A τ Y, if sumHom A τ Y θ x = 0 then 1 else 0 := by
      intro x
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      simp only [LinearMap.mem_ker, evx_apply]
    simp only [e1, e2]
    exact Finset.sum_comm
  have hpt : ∀ x : Bs A τ, Nat.card (LinearMap.ker (evx A τ Y x)) *
      Nat.card K ^ sigmaU A τ (spanOf A τ x) ≤ Nat.card (Theta A τ Y) * Nat.card K ^ β := by
    intro x
    have h1 := card_ker_evx A τ Y x
    have h2 : Nat.card K ^ sigmaU A τ (spanOf A τ x) ≤
        Nat.card K ^ finrank K (jointImage A (spanOf A τ x) Y) * Nat.card K ^ β := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right hq1 (h _)
    calc Nat.card (LinearMap.ker (evx A τ Y x)) * Nat.card K ^ sigmaU A τ (spanOf A τ x)
        ≤ Nat.card (LinearMap.ker (evx A τ Y x)) *
            (Nat.card K ^ finrank K (jointImage A (spanOf A τ x) Y) * Nat.card K ^ β) :=
          Nat.mul_le_mul_left _ h2
      _ = Nat.card (Theta A τ Y) * Nat.card K ^ β := by rw [← mul_assoc, h1]
  have hfib : ∀ U : ∀ c, Submodule K (A c).carrier,
      ∑ x ∈ Finset.univ.filter (fun x : Bs A τ => spanOf A τ x = U),
        Nat.card (LinearMap.ker (evx A τ Y x)) ≤ Nat.card (Theta A τ Y) * Nat.card K ^ β := by
    intro U
    have hpos : 0 < Nat.card K ^ sigmaU A τ U := pow_pos hq1 _
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc (∑ x ∈ Finset.univ.filter (fun x : Bs A τ => spanOf A τ x = U),
          Nat.card (LinearMap.ker (evx A τ Y x))) * Nat.card K ^ sigmaU A τ U
        = ∑ x ∈ Finset.univ.filter (fun x : Bs A τ => spanOf A τ x = U),
            Nat.card (LinearMap.ker (evx A τ Y x)) * Nat.card K ^ sigmaU A τ (spanOf A τ x) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2]
      _ ≤ ∑ _x ∈ Finset.univ.filter (fun x : Bs A τ => spanOf A τ x = U),
            Nat.card (Theta A τ Y) * Nat.card K ^ β :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = (Finset.univ.filter (fun x : Bs A τ => spanOf A τ x = U)).card *
            (Nat.card (Theta A τ Y) * Nat.card K ^ β) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Nat.card K ^ sigmaU A τ U * (Nat.card (Theta A τ Y) * Nat.card K ^ β) :=
          Nat.mul_le_mul_right _ (card_fiber_le A τ U)
      _ = Nat.card (Theta A τ Y) * Nat.card K ^ β * Nat.card K ^ sigmaU A τ U := by ring
  have htotal : ∑ θ : Theta A τ Y, Nat.card (LinearMap.ker (sumHom A τ Y θ)) ≤
      ∑ _θ : Theta A τ Y, Nat.card (∀ c, Submodule K (A c).carrier) * Nat.card K ^ β := by
    rw [hcount, ← Finset.sum_fiberwise Finset.univ (fun x : Bs A τ => spanOf A τ x)]
    calc ∑ U : (∀ c, Submodule K (A c).carrier), ∑ x ∈ Finset.univ.filter
          (fun x : Bs A τ => spanOf A τ x = U), Nat.card (LinearMap.ker (evx A τ Y x))
        ≤ ∑ _U : (∀ c, Submodule K (A c).carrier), Nat.card (Theta A τ Y) * Nat.card K ^ β :=
          Finset.sum_le_sum fun U _ => hfib U
      _ = ∑ _θ : Theta A τ Y, Nat.card (∀ c, Submodule K (A c).carrier) * Nat.card K ^ β := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
            smul_eq_mul, smul_eq_mul, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
          ring
  by_contra hne
  push Not at hne
  have hlt : ∑ _θ : Theta A τ Y, Nat.card (∀ c, Submodule K (A c).carrier) * Nat.card K ^ β <
      ∑ θ : Theta A τ Y, Nat.card (LinearMap.ker (sumHom A τ Y θ)) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun θ _ => ?_
    rw [Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker (sumHom A τ Y θ))]
    exact hne θ
  omega

end Count

section Drop

def supported (S : Finset ι) : Submodule R (Bs A τ) where
  carrier := {x | ∀ i ∉ S, x i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

omit [Fintype ι] in
theorem mem_supported {S : Finset ι} {x : Bs A τ} : x ∈ supported A τ S ↔ ∀ i ∉ S, x i = 0 :=
  Iff.rfl

omit [Fintype ι] in
theorem supported_mono {S T : Finset ι} (h : S ⊆ T) : supported A τ S ≤ supported A τ T :=
  fun _ hx i hi => hx i (fun hiS => hi (h hiS))

theorem exists_supported_injective (F : Bs A τ →ₗ[R] Y.carrier) :
    ∃ S : Finset ι, Fintype.card ι - S.card ≤ finrank K (LinearMap.ker F) ∧
      ∀ x ∈ supported A τ S, F x = 0 → x = 0 := by
  classical
  have key : ∀ k : ℕ, ∀ S : Finset ι,
      finrank K ↥(LinearMap.ker (F.restrictScalars K) ⊓ (supported A τ S).restrictScalars K)
        ≤ k →
      ∃ S' ⊆ S, S.card - S'.card ≤ k ∧ ∀ x ∈ supported A τ S', F x = 0 → x = 0 := by
    intro k
    induction k with
    | zero =>
      intro S hS
      refine ⟨S, subset_rfl, by simp, fun x hx hFx => ?_⟩
      have hbot : LinearMap.ker (F.restrictScalars K) ⊓ (supported A τ S).restrictScalars K = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hS)
      have hmem : x ∈ LinearMap.ker (F.restrictScalars K) ⊓ (supported A τ S).restrictScalars K :=
        Submodule.mem_inf.mpr ⟨hFx, hx⟩
      rw [hbot] at hmem
      exact (Submodule.mem_bot K).mp hmem
    | succ k ih =>
      intro S hS
      by_cases hbot :
          LinearMap.ker (F.restrictScalars K) ⊓ (supported A τ S).restrictScalars K = ⊥
      · refine ⟨S, subset_rfl, by simp, fun x hx hFx => ?_⟩
        have hmem :
            x ∈ LinearMap.ker (F.restrictScalars K) ⊓ (supported A τ S).restrictScalars K :=
          Submodule.mem_inf.mpr ⟨hFx, hx⟩
        rw [hbot] at hmem
        exact (Submodule.mem_bot K).mp hmem
      · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hvS : v ∈ supported A τ S := (Submodule.mem_inf.mp hv).2
        obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hv0 (funext hcon)
        have hiS : i ∈ S := by
          by_contra hiS
          exact hi ((mem_supported A τ).mp hvS i hiS)
        have hlt :
            LinearMap.ker (F.restrictScalars K) ⊓ (supported A τ (S.erase i)).restrictScalars K <
              LinearMap.ker (F.restrictScalars K) ⊓ (supported A τ S).restrictScalars K := by
          refine lt_of_le_of_ne (inf_le_inf_left _ ?_) ?_
          · exact fun x hx => supported_mono A τ (S.erase_subset i) hx
          · intro heq
            have hv' : v ∈ LinearMap.ker (F.restrictScalars K) ⊓
                (supported A τ (S.erase i)).restrictScalars K := heq ▸ hv
            exact hi ((mem_supported A τ).mp (Submodule.mem_inf.mp hv').2 i
              (Finset.notMem_erase i S))
        have hk := Submodule.finrank_lt_finrank_of_lt hlt
        obtain ⟨S', hS'sub, hS'card, hS'inj⟩ := ih (S.erase i) (by omega)
        refine ⟨S', hS'sub.trans (S.erase_subset i), ?_, hS'inj⟩
        have h1 := Finset.card_erase_of_mem hiS
        have h2 := Finset.card_le_card hS'sub
        have h3 := Finset.card_pos.mpr ⟨i, hiS⟩
        omega
  obtain ⟨S, -, hcard, hinj⟩ := key (finrank K (LinearMap.ker F)) Finset.univ (by
    rw [← finrank_ker_restrictScalars]
    exact Submodule.finrank_mono inf_le_left)
  exact ⟨S, by rwa [Finset.card_univ] at hcard, hinj⟩

theorem exists_map_supported_injective [Finite K] (β c₀ : ℕ)
    (hc₀ : Nat.card (∀ c, Submodule K (A c).carrier) ≤ Nat.card K ^ c₀)
    (h : ∀ U : ∀ c, Submodule K (A c).carrier,
      sigmaU A τ U ≤ finrank K (jointImage A U Y) + β) :
    ∃ (S : Finset ι) (F : Bs A τ →ₗ[R] Y.carrier), Fintype.card ι - S.card ≤ β + c₀ ∧
      ∀ x ∈ supported A τ S, F x = 0 → x = 0 := by
  obtain ⟨θ, hθ⟩ := exists_small_kernel A τ Y β h
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hle : Nat.card K ^ finrank K (LinearMap.ker (sumHom A τ Y θ)) ≤ Nat.card K ^ (β + c₀) := by
    calc _ ≤ Nat.card (∀ c, Submodule K (A c).carrier) * Nat.card K ^ β := hθ
      _ ≤ Nat.card K ^ c₀ * Nat.card K ^ β := Nat.mul_le_mul_right _ hc₀
      _ = Nat.card K ^ (β + c₀) := by rw [← pow_add, add_comm]
  have hdim := (Nat.pow_le_pow_iff_right hq).mp hle
  obtain ⟨S, hS, hinj⟩ := exists_supported_injective A τ Y (sumHom A τ Y θ)
  exact ⟨S, sumHom A τ Y θ, hS.trans hdim, hinj⟩

end Drop

end

end B0037
