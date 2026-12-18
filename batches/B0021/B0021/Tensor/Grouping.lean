module

public import B0021.Tensor.Flag

@[expose] public section

namespace B0021

open Statements Finset

noncomputable section

variable {K ι F κ : Type*}

def pairApply (u w : Fin 4) (σ : Equiv.Perm (ι × ι)) (τ : Fin 4 → Equiv.Perm ι)
    (x : Fin 4 → ι) : Fin 4 → ι :=
  fun i => if i = u then (σ (x u, x w)).1 else if i = w then (σ (x u, x w)).2 else τ i (x i)

def PairEquivalent (u w : Fin 4) (S T : Tensor ι K) : Prop :=
  ∃ (σ : Equiv.Perm (ι × ι)) (τ : Fin 4 → Equiv.Perm ι), ∀ x, T x = S (pairApply u w σ τ x)

private def pairFun {J : Type*} [DecidableEq J] (a b : J) (σ : Equiv.Perm (ι × ι))
    (τ : J → Equiv.Perm ι) (v : J → ι) : J → ι :=
  fun j => if j = a then (σ (v a, v b)).1 else if j = b then (σ (v a, v b)).2 else τ j (v j)

private theorem pairFun_inv {J : Type*} [DecidableEq J] {a b : J} (hab : a ≠ b)
    (σ : Equiv.Perm (ι × ι)) (τ : J → Equiv.Perm ι) (v : J → ι) :
    pairFun a b σ.symm (fun j => (τ j).symm) (pairFun a b σ τ v) = v := by
  funext j
  by_cases ha : j = a
  · subst ha
    simp [pairFun, hab.symm]
  · by_cases hb : j = b
    · subst hb
      simp [pairFun, hab.symm]
    · simp [pairFun, ha, hb]

private def pairEquiv {J : Type*} [DecidableEq J] {a b : J} (hab : a ≠ b)
    (σ : Equiv.Perm (ι × ι)) (τ : J → Equiv.Perm ι) : Equiv.Perm (J → ι) where
  toFun := pairFun a b σ τ
  invFun := pairFun a b σ.symm fun j => (τ j).symm
  left_inv := pairFun_inv hab σ τ
  right_inv := pairFun_inv hab σ.symm fun j => (τ j).symm

private theorem pairFun_subtype {P : Fin 4 → Prop} {u w : Fin 4} (hu : P u) (hw : P w)
    (σ : Equiv.Perm (ι × ι)) (τ : Fin 4 → Equiv.Perm ι) (x : Fin 4 → ι) {i : Fin 4}
    (hi : P i) :
    pairFun (⟨u, hu⟩ : {j // P j}) ⟨w, hw⟩ σ (fun j => τ j.1) (fun j => x j.1) ⟨i, hi⟩ =
      pairApply u w σ τ x i := by
  simp only [pairFun, pairApply, Subtype.mk.injEq]

theorem exists_merge_of_not_injective {c : Fin 4 → Fin 4} (h : ¬ Function.Injective c) :
    ∃ u w, u ≠ w ∧ c u = c w := by
  obtain ⟨u, w, hc, huw⟩ := Function.not_injective_iff.mp h
  exact ⟨u, w, huw, hc⟩

theorem groupedEquivalent_of_pairEquivalent {u w : Fin 4} (huw : u ≠ w) {c : Fin 4 → Fin 4}
    (hc : c u = c w) {S T : Tensor ι K} (h : PairEquivalent u w S T) :
    GroupedEquivalent c S T := by
  obtain ⟨σ, τ, h⟩ := h
  refine ⟨fun b => if hb : c u = b then
      pairEquiv (a := (⟨u, hb⟩ : {j // c j = b})) (b := ⟨w, hc.symm.trans hb⟩)
        (fun e => huw (congrArg Subtype.val e)) σ (fun j => τ j.1)
    else Equiv.piCongrRight fun j => τ j.1, fun x => ?_⟩
  rw [h x]
  congr 1
  funext i
  dsimp only
  by_cases hi : c u = c i
  · rw [dite_eq_left hi]
    exact (pairFun_subtype (P := fun j => c j = c i) hi (hc.symm.trans hi) σ τ x rfl).symm
  · rw [dite_eq_right hi]
    have hiu : i ≠ u := fun e => hi (congrArg c e.symm)
    have hiw : i ≠ w := fun e => hi (hc.trans (congrArg c e.symm))
    simp only [pairApply, ite_eq_right hiu, ite_eq_right hiw]
    rfl

private theorem flagSum_const' [CommSemiring K] [DecidableEq F] (B : F → Tensor κ K) (f : F)
    (z : Fin 4 → κ) : flagSum B (fun i => (f, z i)) = B f z := by
  simp [flagSum]

theorem pairEquivalent_flagSum [CommSemiring K] [DecidableEq F] {u w : Fin 4} (huw : u ≠ w)
    {B B' : F → Tensor κ K} (β : F ≃ F) (h : ∀ f, PairEquivalent u w (B f) (B' (β f))) :
    PairEquivalent u w (flagSum B) (flagSum B') := by
  choose σ τ hB using h
  let M : F × F → Equiv.Perm (κ × κ) := fun p =>
    if p.1 = p.2 then σ (β.symm p.1) else Equiv.refl _
  let P : Equiv.Perm ((F × κ) × (F × κ)) := (Equiv.prodProdProdComm F κ F κ).trans
    ((Equiv.prodShear (β.symm.prodCongr β.symm) M).trans (Equiv.prodProdProdComm F F κ κ))
  let T' : Fin 4 → Equiv.Perm (F × κ) := fun i => Equiv.prodShear β.symm fun g => τ (β.symm g) i
  refine ⟨P, T', fun x => ?_⟩
  have hflag : ∀ i, (pairApply u w P T' x i).1 = β.symm (x i).1 := by
    intro i
    unfold pairApply
    split_ifs with h1 h2
    · subst h1
      rfl
    · subst h2
      rfl
    · rfl
  by_cases hx : ∀ i, (x i).1 = (x 0).1
  · obtain ⟨g, z, rfl⟩ : ∃ g z, x = fun i => (g, z i) :=
      ⟨(x 0).1, fun i => (x i).2, funext fun i => Prod.ext (hx i) rfl⟩
    have hy : pairApply u w P T' (fun i => (g, z i)) =
        fun i => (β.symm g, pairApply u w (σ (β.symm g)) (τ (β.symm g)) z i) := by
      funext i
      refine Prod.ext (hflag i) ?_
      unfold pairApply
      split_ifs <;> simp [P, T', M]
    have hz := hB (β.symm g) z
    rw [β.apply_symm_apply] at hz
    rw [hy, flagSum_const', flagSum_const', hz]
  · have h1 : flagSum B' x = 0 := ite_eq_right hx
    have h2 : flagSum B (pairApply u w P T' x) = 0 := by
      refine ite_eq_right fun hy => hx fun i => β.symm.injective ?_
      rw [← hflag i, ← hflag 0]
      exact hy i
    rw [h1, h2]

theorem exists_perm_of_map_eq {α γ : Type*} [Fintype α] [DecidableEq γ] {f g : α → γ}
    (h : univ.val.map f = univ.val.map g) : ∃ β : α ≃ α, ∀ a, g (β a) = f a := by
  have key : ∀ (k : α → γ) (v : γ),
      Fintype.card {a // k a = v} = Multiset.count v (univ.val.map k) := by
    intro k v
    rw [Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun a _ => eq_comm
  have hcard : ∀ v, Fintype.card {a // f a = v} = Fintype.card {a // g a = v} := by
    intro v
    rw [key, key, h]
  exact ⟨Equiv.ofFiberEquiv fun v => Fintype.equivOfCardEq (hcard v),
    Equiv.ofFiberEquiv_map _⟩

end

end B0021
