module

public import B0078.Pairs.Encode

@[expose] public section

open Module

namespace B0078

noncomputable section

namespace KMod

variable {Y Y' Y'' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Y'] [Module ℂ Y']
  [AddCommGroup Y''] [Module ℂ Y'']

def dg (Y : Type) [AddCommGroup Y] [Module ℂ Y] : (Fin 3 → Y) →ₗ[ℂ] (Fin 3 → Y) :=
  LinearMap.pi fun i => ((i : ℕ) : ℂ) • LinearMap.proj i

def qm (Q : Matrix (Fin 3) (Fin 3) ℂ) (Y : Type) [AddCommGroup Y] [Module ℂ Y] :
    (Fin 3 → Y) →ₗ[ℂ] (Fin 3 → Y) :=
  LinearMap.pi fun i => ∑ j, Q i j • LinearMap.proj j

def pmap (f : Y →ₗ[ℂ] Y') : (Fin 3 → Y) →ₗ[ℂ] (Fin 3 → Y') :=
  LinearMap.pi fun i => f ∘ₗ LinearMap.proj i

def nm (a : Fin 3 → Y →ₗ[ℂ] Y') : (Fin 3 → Y) →ₗ[ℂ] (Fin 3 → Y') :=
  LinearMap.pi fun i => a i ∘ₗ LinearMap.proj i

lemma dg_apply (u : Fin 3 → Y) (i : Fin 3) : dg Y u i = ((i : ℕ) : ℂ) • u i := rfl

lemma qm_apply (Q : Matrix (Fin 3) (Fin 3) ℂ) (u : Fin 3 → Y) (i : Fin 3) :
    qm Q Y u i = ∑ j, Q i j • u j := by
  simp [qm]

lemma pmap_apply (f : Y →ₗ[ℂ] Y') (u : Fin 3 → Y) (i : Fin 3) : pmap f u i = f (u i) := rfl

lemma nm_apply (a : Fin 3 → Y →ₗ[ℂ] Y') (u : Fin 3 → Y) (i : Fin 3) : nm a u i = a i (u i) := rfl

lemma pmap_dg (f : Y →ₗ[ℂ] Y') : pmap f ∘ₗ dg Y = dg Y' ∘ₗ pmap f :=
  LinearMap.ext fun u => funext fun i => by simp [pmap_apply, dg_apply]

lemma pmap_qm (Q : Matrix (Fin 3) (Fin 3) ℂ) (f : Y →ₗ[ℂ] Y') :
    pmap f ∘ₗ qm Q Y = qm Q Y' ∘ₗ pmap f :=
  LinearMap.ext fun u => funext fun i => by simp [pmap_apply, qm_apply, map_sum]

lemma qm_add (Q Q' : Matrix (Fin 3) (Fin 3) ℂ) : qm (Q + Q') Y = qm Q Y + qm Q' Y :=
  LinearMap.ext fun u => funext fun i => by
    simp [qm_apply, add_smul, Finset.sum_add_distrib]

lemma qm_smul (c : ℂ) (Q : Matrix (Fin 3) (Fin 3) ℂ) : qm (c • Q) Y = c • qm Q Y :=
  LinearMap.ext fun u => funext fun i => by
    simp [qm_apply, Finset.smul_sum, smul_smul]

lemma qm_single_apply (i : Fin 3) (u : Fin 3 → Y) (k : Fin 3) :
    qm (Matrix.single i i 1) Y u k = if k = i then u k else 0 := by
  rw [qm_apply]
  by_cases h : k = i
  · subst h
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj])
      (by simp)]
    simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm h]

lemma nm_eq_sum (a : Fin 3 → Y →ₗ[ℂ] Y') :
    nm a = ∑ i, pmap (a i) ∘ₗ qm (Matrix.single i i 1) Y :=
  LinearMap.ext fun u => funext fun k => by
    rw [nm_apply, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single k]
    · simp [pmap_apply, qm_single_apply]
    · intro b _ hb
      simp [pmap_apply, qm_single_apply, Ne.symm hb]
    · simp

lemma pmap_injective {f : Y →ₗ[ℂ] Y'} (hf : Function.Injective f) :
    Function.Injective (pmap f) :=
  fun _x _y h => funext fun i => hf (congrFun h i)

lemma pmap_surjective {f : Y →ₗ[ℂ] Y'} (hf : Function.Surjective f) :
    Function.Surjective (pmap f) :=
  fun y => ⟨fun i => (hf (y i)).choose, funext fun i => (hf (y i)).choose_spec⟩

lemma pmap_exact {f : Y →ₗ[ℂ] Y'} {g : Y' →ₗ[ℂ] Y''} (h : Function.Exact f g) :
    Function.Exact (pmap f) (pmap g) := by
  intro y
  constructor
  · intro hy
    have hi : ∀ i, ∃ x, f x = y i := fun i => (h (y i)).mp (congrFun hy i)
    exact ⟨fun i => (hi i).choose, funext fun i => (hi i).choose_spec⟩
  · rintro ⟨x, rfl⟩
    exact funext fun i => (h (f (x i))).mpr ⟨x i, rfl⟩

lemma exact_prodMap {A B C A' B' C' : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] [AddCommGroup C] [Module ℂ C] [AddCommGroup A'] [Module ℂ A'] [AddCommGroup B']
    [Module ℂ B'] [AddCommGroup C'] [Module ℂ C'] {f : A →ₗ[ℂ] B} {g : B →ₗ[ℂ] C}
    {f' : A' →ₗ[ℂ] B'} {g' : B' →ₗ[ℂ] C'} (h : Function.Exact f g) (h' : Function.Exact f' g') :
    Function.Exact (f.prodMap f') (g.prodMap g') := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (h y.1).mp (congrArg Prod.fst hy)
    obtain ⟨x', hx'⟩ := (h' y.2).mp (congrArg Prod.snd hy)
    exact ⟨(x, x'), Prod.ext hx hx'⟩
  · rintro ⟨x, rfl⟩
    exact Prod.ext ((h _).mpr ⟨x.1, rfl⟩) ((h' _).mpr ⟨x.2, rfl⟩)

def twistArr (Q : Matrix (Fin 3) (Fin 3) ℂ) (V : KMod) :
    Fin 3 → ((Fin 3 → V.V₀) × (Fin 3 → V.V₁)) →ₗ[ℂ] ((Fin 3 → V.V₀) × (Fin 3 → V.V₁)) :=
  ![LinearMap.id, (dg V.V₀).prodMap (dg V.V₁),
    LinearMap.prod (qm Q V.V₀ ∘ₗ LinearMap.fst ℂ _ _)
      (qm Q V.V₁ ∘ₗ LinearMap.snd ℂ _ _ + nm V.arr ∘ₗ LinearMap.fst ℂ _ _)]

abbrev twist (Q : Matrix (Fin 3) (Fin 3) ℂ) (V : KMod) : KMod where
  V₀ := (Fin 3 → V.V₀) × (Fin 3 → V.V₁)
  V₁ := (Fin 3 → V.V₀) × (Fin 3 → V.V₁)
  arr := twistArr Q V

variable (Q : Matrix (Fin 3) (Fin 3) ℂ)

lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j <;> simp

def twistMor {V W : KMod} (f : Mor V W) : Mor (twist Q V) (twist Q W) where
  f₀ := (pmap f.f₀).prodMap (pmap f.f₁)
  f₁ := (pmap f.f₀).prodMap (pmap f.f₁)
  comm j := by
    refine LinearMap.ext fun x => ?_
    rcases fin3_cases j with rfl | rfl | rfl
    · rfl
    · change (pmap f.f₀ (dg V.V₀ x.1), pmap f.f₁ (dg V.V₁ x.2)) =
        (dg W.V₀ (pmap f.f₀ x.1), dg W.V₁ (pmap f.f₁ x.2))
      exact Prod.ext (LinearMap.congr_fun (pmap_dg f.f₀) x.1)
        (LinearMap.congr_fun (pmap_dg f.f₁) x.2)
    · change (pmap f.f₀ (qm Q V.V₀ x.1), pmap f.f₁ (qm Q V.V₁ x.2 + nm V.arr x.1)) =
        (qm Q W.V₀ (pmap f.f₀ x.1), qm Q W.V₁ (pmap f.f₁ x.2) + nm W.arr (pmap f.f₀ x.1))
      refine Prod.ext (LinearMap.congr_fun (pmap_qm Q f.f₀) x.1) ?_
      change pmap f.f₁ (qm Q V.V₁ x.2 + nm V.arr x.1) = _
      rw [map_add]
      congr 1
      · exact LinearMap.congr_fun (pmap_qm Q f.f₁) x.2
      · funext i
        simp only [pmap_apply, nm_apply]
        exact LinearMap.congr_fun (f.comm i) (x.1 i)

def twistSES {U V W : KMod} (s : SES U V W) : SES (twist Q U) (twist Q V) (twist Q W) where
  i := twistMor Q s.i
  p := twistMor Q s.p
  inj₀ := by
    simp only [twistMor, LinearMap.coe_prodMap]
    exact (pmap_injective s.inj₀).prodMap (pmap_injective s.inj₁)
  inj₁ := by
    simp only [twistMor, LinearMap.coe_prodMap]
    exact (pmap_injective s.inj₀).prodMap (pmap_injective s.inj₁)
  surj₀ := by
    simp only [twistMor, LinearMap.coe_prodMap]
    exact (pmap_surjective s.surj₀).prodMap (pmap_surjective s.surj₁)
  surj₁ := by
    simp only [twistMor, LinearMap.coe_prodMap]
    exact (pmap_surjective s.surj₀).prodMap (pmap_surjective s.surj₁)
  exact₀ := exact_prodMap (pmap_exact s.exact₀) (pmap_exact s.exact₁)
  exact₁ := exact_prodMap (pmap_exact s.exact₀) (pmap_exact s.exact₁)

def twistSumEquiv (A B C D : Type) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D] :
    ((Fin 3 → A × B) × (Fin 3 → C × D)) ≃ₗ[ℂ]
      ((Fin 3 → A) × (Fin 3 → C)) × ((Fin 3 → B) × (Fin 3 → D)) where
  toFun x := ((fun i => (x.1 i).1, fun i => (x.2 i).1), (fun i => (x.1 i).2, fun i => (x.2 i).2))
  invFun y := (fun i => (y.1.1 i, y.2.1 i), fun i => (y.1.2 i, y.2.2 i))
  map_add' _x _y := rfl
  map_smul' _c _x := rfl
  left_inv _x := rfl
  right_inv _y := rfl

def twistSum (V W : KMod) : Iso (twist Q (sum V W)) (sum (twist Q V) (twist Q W)) where
  e₀ := twistSumEquiv V.V₀ W.V₀ V.V₁ W.V₁
  e₁ := twistSumEquiv V.V₀ W.V₀ V.V₁ W.V₁
  comm j := by
    refine LinearMap.ext fun x => ?_
    rcases fin3_cases j with rfl | rfl | rfl
    · rfl
    · rfl
    · change ((fun i => (qm Q (V.V₀ × W.V₀) x.1 i).1,
          fun i => ((qm Q (V.V₁ × W.V₁) x.2 + nm (sum V W).arr x.1) i).1),
        (fun i => (qm Q (V.V₀ × W.V₀) x.1 i).2,
          fun i => ((qm Q (V.V₁ × W.V₁) x.2 + nm (sum V W).arr x.1) i).2)) =
        ((qm Q V.V₀ (fun i => (x.1 i).1),
          qm Q V.V₁ (fun i => (x.2 i).1) + nm V.arr (fun i => (x.1 i).1)),
        (qm Q W.V₀ (fun i => (x.1 i).2),
          qm Q W.V₁ (fun i => (x.2 i).2) + nm W.arr (fun i => (x.1 i).2)))
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext i <;>
        simp [qm_apply, nm_apply, Prod.fst_sum, Prod.snd_sum]

def twistIso {V W : KMod} (e : Iso V W) : Iso (twist Q V) (twist Q W) where
  e₀ := (LinearEquiv.piCongrRight fun _ => e.e₀).prodCongr
    (LinearEquiv.piCongrRight fun _ => e.e₁)
  e₁ := (LinearEquiv.piCongrRight fun _ => e.e₀).prodCongr
    (LinearEquiv.piCongrRight fun _ => e.e₁)
  comm j := LinearMap.ext fun x => LinearMap.congr_fun ((twistMor Q e.toMor).comm j) x

lemma finrank_pi3 (Y : Type) [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] :
    finrank ℂ (Fin 3 → Y) = 3 * finrank ℂ Y := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

lemma finrank_twist (V : KMod) :
    finrank ℂ (twist Q V).V₀ = 3 * finrank ℂ V.V₀ + 3 * finrank ℂ V.V₁ := by
  show finrank ℂ ((Fin 3 → V.V₀) × (Fin 3 → V.V₁)) = _
  rw [finrank_prod, finrank_pi3, finrank_pi3]

end KMod

namespace Curve

open KMod

lemma finrank_twist_chain (Q : Matrix (Fin 3) (Fin 3) ℂ) (i : ℕ) :
    finrank ℂ (twist Q (F (divChain vp i))).V₀ = 51 := by
  rw [finrank_twist, finrank_chain₀, finrank_chain₁]

theorem twist_hom_order_in (Q : Matrix (Fin 3) (Fin 3) ℂ) (X : KMod) :
    hdim X (twist Q Mk) ≤ hdim X (twist Q Nk) :=
  order_of_ses_chain (fun V => hdim X (twist Q V)) (fun s => hdim_le_of_ses X (twistSES Q s))
    (fun V W => by rw [(twistSum Q V W).hdim_right, hdim_sum_right])
    (finrank ℂ X.V₀ * 51 + finrank ℂ X.V₁ * 51) (fun i => by
      have := hdim_le X (twist Q (F (divChain vp i)))
      rwa [finrank_twist_chain] at this)

theorem twist_hom_order_out (Q : Matrix (Fin 3) (Fin 3) ℂ) (X : KMod) :
    hdim (twist Q Mk) X ≤ hdim (twist Q Nk) X :=
  order_of_ses_chain (fun V => hdim (twist Q V) X) (fun s => hdim_le_of_ses' X (twistSES Q s))
    (fun V W => by rw [(twistSum Q V W).hdim_left, hdim_sum_left])
    (51 * finrank ℂ X.V₀ + 51 * finrank ℂ X.V₁) (fun i => by
      have := hdim_le (twist Q (F (divChain vp i))) X
      rwa [finrank_twist_chain] at this)

end Curve

end

end B0078
