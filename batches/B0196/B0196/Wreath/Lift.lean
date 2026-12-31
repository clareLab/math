module

public import B0196.Wreath.Restricted
public import Mathlib.Tactic.Group

@[expose] public section

namespace B0196

open Statements

noncomputable section

theorem Finset.noncommProd_map_equiv {ι M : Type*} [Monoid M] (S : Finset ι) (e : ι ≃ ι)
    (F : ι → M) (comm : ((S.map e.toEmbedding : Finset ι) : Set ι).Pairwise
      (fun k l => Commute (F k) (F l)))
    (comm' : (S : Set ι).Pairwise (fun k l => Commute ((F ∘ e) k) ((F ∘ e) l))) :
    (S.map e.toEmbedding).noncommProd F comm = S.noncommProd (F ∘ e) comm' := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.map_empty, Finset.noncommProd_empty]
  | insert a S ha ih =>
    have hm : (insert a S).map e.toEmbedding = insert (e a) (S.map e.toEmbedding) := by
      simp [Finset.map_insert]
    have ha' : e a ∉ S.map e.toEmbedding := by simpa using ha
    refine (Finset.noncommProd_congr hm (fun _ _ => rfl) _).trans
      ((Finset.noncommProd_insert_of_notMem _ _ _ _ ha').trans ?_)
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    exact congrArg₂ (· * ·) rfl (ih _ _)

theorem Finset.noncommProd_eq_of_subset {ι M : Type*} [Monoid M] [DecidableEq ι]
    {S T : Finset ι} (hST : S ⊆ T) (F : ι → M) (hF : ∀ k ∈ T, k ∉ S → F k = 1)
    (cT : (T : Set ι).Pairwise (fun k l => Commute (F k) (F l)))
    (cS : (S : Set ι).Pairwise (fun k l => Commute (F k) (F l))) :
    T.noncommProd F cT = S.noncommProd F cS := by
  have hT : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset hST
  have cU : ((S ∪ (T \ S) : Finset ι) : Set ι).Pairwise (fun k l => Commute (F k) (F l)) :=
    cT.mono (Finset.coe_subset.mpr hT.subset)
  have hD : (T \ S).noncommProd F (cT.mono (Finset.coe_subset.mpr Finset.sdiff_subset)) = 1 :=
    (Finset.noncommProd_eq_pow_card _ _ _ 1 fun k hk =>
      hF k (Finset.mem_sdiff.mp hk).1 (Finset.mem_sdiff.mp hk).2).trans (one_pow _)
  calc T.noncommProd F cT = (S ∪ (T \ S)).noncommProd F cU :=
        Finset.noncommProd_congr hT.symm (fun _ _ => rfl) _
    _ = S.noncommProd F cS * (T \ S).noncommProd F
          (cT.mono (Finset.coe_subset.mpr Finset.sdiff_subset)) :=
        Finset.noncommProd_union_of_disjoint Finset.disjoint_sdiff _ _
    _ = S.noncommProd F cS := by rw [hD, mul_one]

namespace restrictedWreath

variable {A H : Type*} [Group A] [Group H]

def conjugates (φ : A →* H) (τ : H) (k : Multiplicative ℤ) : A →* H :=
  (MulAut.conj (τ ^ Multiplicative.toAdd k)).toMonoidHom.comp φ

theorem conjugates_apply (φ : A →* H) (τ : H) (k : Multiplicative ℤ) (a : A) :
    conjugates φ τ k a = τ ^ Multiplicative.toAdd k * φ a * (τ ^ Multiplicative.toAdd k)⁻¹ :=
  rfl

theorem conj_conjugates (φ : A →* H) (τ : H) (q k : Multiplicative ℤ) (a : A) :
    τ ^ Multiplicative.toAdd q * conjugates φ τ k a * (τ ^ Multiplicative.toAdd q)⁻¹ =
      conjugates φ τ (q * k) a := by
  simp only [conjugates_apply, toAdd_mul, zpow_add]
  group

variable {φ : A →* H} {τ : H}

theorem commute_conjugates
    (hφ : ∀ (a b : A) (m : ℤ), m ≠ 0 → Commute (φ a) (τ ^ m * φ b * (τ ^ m)⁻¹))
    {k l : Multiplicative ℤ} (h : k ≠ l) (a b : A) :
    Commute (conjugates φ τ k a) (conjugates φ τ l b) := by
  have hm : Multiplicative.toAdd l - Multiplicative.toAdd k ≠ 0 :=
    sub_ne_zero.mpr fun e => h (Multiplicative.toAdd.injective e).symm
  have hc := (hφ a b _ hm).map (MulAut.conj (τ ^ Multiplicative.toAdd k)).toMonoidHom
  have hl : conjugates φ τ l b = (MulAut.conj (τ ^ Multiplicative.toAdd k)).toMonoidHom
      (τ ^ (Multiplicative.toAdd l - Multiplicative.toAdd k) * φ b *
        (τ ^ (Multiplicative.toAdd l - Multiplicative.toAdd k))⁻¹) := by
    simp only [conjugates_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, zpow_sub]
    group
  rw [hl]
  exact hc

theorem pairwise_commute_conjugates
    (hφ : ∀ (a b : A) (m : ℤ), m ≠ 0 → Commute (φ a) (τ ^ m * φ b * (τ ^ m)⁻¹))
    (S : Finset (Multiplicative ℤ)) (f g : Multiplicative ℤ → A) :
    (S : Set (Multiplicative ℤ)).Pairwise
      (fun k l => Commute (conjugates φ τ k (f k)) (conjugates φ τ l (g l))) :=
  fun _ _ _ _ h => commute_conjugates hφ h _ _

def baseLift (hφ : ∀ (a b : A) (m : ℤ), m ≠ 0 → Commute (φ a) (τ ^ m * φ b * (τ ^ m)⁻¹))
    (S : Finset (Multiplicative ℤ)) (f : Multiplicative ℤ → A) : H :=
  S.noncommProd (fun k => conjugates φ τ k (f k)) (pairwise_commute_conjugates hφ S f f)

variable (hφ : ∀ (a b : A) (m : ℤ), m ≠ 0 → Commute (φ a) (τ ^ m * φ b * (τ ^ m)⁻¹))

include hφ in
theorem baseLift_eq_of_subset {S T : Finset (Multiplicative ℤ)} (hST : S ⊆ T)
    (f : Multiplicative ℤ → A) (hf : ∀ k ∈ T, k ∉ S → f k = 1) :
    baseLift hφ T f = baseLift hφ S f := by
  classical
  exact Finset.noncommProd_eq_of_subset hST _ (fun k hk hk' => by rw [hf k hk hk', map_one]) _ _

include hφ in
theorem baseLift_mul (S : Finset (Multiplicative ℤ)) (f g : Multiplicative ℤ → A) :
    baseLift hφ S (f * g) = baseLift hφ S f * baseLift hφ S g := by
  unfold baseLift
  rw [Finset.noncommProd_congr rfl (g := (fun k => conjugates φ τ k (f k)) *
      (fun k => conjugates φ τ k (g k))) (fun k _ => by simp)]
  exact Finset.noncommProd_mul_distrib _ _ _ _ (pairwise_commute_conjugates hφ S g f)

include hφ in
theorem baseLift_translate (S : Finset (Multiplicative ℤ)) (q : Multiplicative ℤ)
    (f : Multiplicative ℤ → A) :
    baseLift hφ S (fun k => f (q⁻¹ * k)) =
      τ ^ Multiplicative.toAdd q * baseLift hφ (S.map (Equiv.mulLeft q⁻¹).toEmbedding) f *
        (τ ^ Multiplicative.toAdd q)⁻¹ := by
  have hc := Finset.map_noncommProd (S.map (Equiv.mulLeft q⁻¹).toEmbedding)
    (fun k => conjugates φ τ k (f k)) (pairwise_commute_conjugates hφ _ f f)
    (MulAut.conj (τ ^ Multiplicative.toAdd q))
  unfold baseLift
  simp only [MulAut.conj_apply] at hc
  rw [hc]
  have hS : S = (S.map (Equiv.mulLeft q⁻¹).toEmbedding).map (Equiv.mulLeft q).toEmbedding := by
    rw [Finset.map_map]
    ext k
    simp
  refine (Finset.noncommProd_congr hS (fun _ _ => rfl) _).trans ?_
  refine (Finset.noncommProd_map_equiv _ (Equiv.mulLeft q) _ _ ?_).trans ?_
  · intro k _ l _ hkl
    simp only [Function.comp_apply, Equiv.coe_mulLeft, inv_mul_cancel_left]
    exact commute_conjugates hφ (fun e => hkl (mul_left_cancel e)) _ _
  · refine Finset.noncommProd_congr rfl (fun k _ => ?_) _
    simp only [Function.comp_apply, Equiv.coe_mulLeft, inv_mul_cancel_left]
    exact (conj_conjugates φ τ q k (f k)).symm

def liftFun (g : restrictedWreath A) : H :=
  baseLift hφ (support g) (g : A ≀ᵣ Multiplicative ℤ).left *
    τ ^ Multiplicative.toAdd (g : A ≀ᵣ Multiplicative ℤ).right

theorem liftFun_eq (g : restrictedWreath A) (S : Finset (Multiplicative ℤ))
    (hS : support g ⊆ S) :
    liftFun hφ g = baseLift hφ S (g : A ≀ᵣ Multiplicative ℤ).left *
      τ ^ Multiplicative.toAdd (g : A ≀ᵣ Multiplicative ℤ).right := by
  rw [liftFun, baseLift_eq_of_subset hφ hS]
  intro k _ hk
  by_contra hne
  exact hk ((mem_support g k).mpr hne)

theorem liftFun_mul (g h : restrictedWreath A) :
    liftFun hφ (g * h) = liftFun hφ g * liftFun hφ h := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, (g : A ≀ᵣ Multiplicative ℤ).right = q := ⟨_, rfl⟩
  set S := support g ∪ (support h).map (Equiv.mulLeft q).toEmbedding
  have hm : (g * h : restrictedWreath A).1.left =
      (g : A ≀ᵣ Multiplicative ℤ).left * fun x => (h : A ≀ᵣ Multiplicative ℤ).left (q⁻¹ * x) := by
    rw [← hq]
    rfl
  have hg : support g ⊆ S := Finset.subset_union_left
  have hgh : support (g * h) ⊆ S := by
    intro x hx
    rw [mem_support, hm] at hx
    simp only [Pi.mul_apply] at hx
    by_cases h1 : (g : A ≀ᵣ Multiplicative ℤ).left x = 1
    · rw [h1, one_mul] at hx
      refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨q⁻¹ * x, ?_, by simp⟩)
      exact (mem_support h _).mpr hx
    · exact Finset.mem_union_left _ ((mem_support g x).mpr h1)
  have hh : support h ⊆ S.map (Equiv.mulLeft q⁻¹).toEmbedding := by
    intro x hx
    refine Finset.mem_map.mpr ⟨q * x, Finset.mem_union_right _ ?_, by simp⟩
    exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  rw [liftFun_eq hφ _ S hgh, liftFun_eq hφ _ S hg,
    liftFun_eq hφ _ (S.map (Equiv.mulLeft q⁻¹).toEmbedding) hh]
  rw [hm, baseLift_mul hφ, baseLift_translate hφ, mul_right, hq, toAdd_mul, zpow_add]
  group

def lift : restrictedWreath A →* H where
  toFun := liftFun hφ
  map_one' := by
    rw [liftFun_eq hφ 1 ∅ (by intro x hx; simp [mem_support] at hx)]
    simp only [baseLift, one_right, toAdd_one, zpow_zero, mul_one]
    exact Finset.noncommProd_empty _ _
  map_mul' := liftFun_mul hφ

theorem lift_single (k : Multiplicative ℤ) (a : A) :
    lift hφ (single k a) = conjugates φ τ k a := by
  change liftFun hφ (single k a) = _
  rw [liftFun_eq hφ _ {k}]
  · simp [baseLift]
  · intro x hx
    rw [mem_support, single_left] at hx
    by_contra hne
    apply hx
    rw [Pi.mulSingle_eq_of_ne]
    simpa using hne

theorem lift_single_one (a : A) : lift hφ (single 1 a) = φ a := by
  rw [lift_single]
  simp [conjugates_apply]

theorem lift_shiftHom (q : Multiplicative ℤ) :
    lift hφ (shiftHom q) = τ ^ Multiplicative.toAdd q := by
  change liftFun hφ (shiftHom q) = _
  rw [liftFun_eq hφ _ ∅ (by intro x hx; simp [mem_support] at hx)]
  simp [baseLift]

theorem lift_shift : lift hφ shift = τ := by
  rw [shift, lift_shiftHom]
  simp

theorem hom_ext {f g : restrictedWreath A →* H} (h1 : ∀ a, f (single 1 a) = g (single 1 a))
    (h2 : f shift = g shift) : f = g := by
  refine MonoidHom.eq_of_eqOn_dense closure_single_shift ?_
  rintro x (⟨a, rfl⟩ | hx)
  · exact h1 a
  · rw [Set.mem_singleton_iff.mp hx]
    exact h2

end restrictedWreath

end

end B0196
