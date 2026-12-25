module

public import B0119.Twisted.Step
public import B0119.Cube.Pairs

@[expose] public section

namespace B0119

open Finset Function B0058 B0063

attribute [local instance] neZero_of_prime

section Degree

variable {ι A : Type*} [Fintype ι] [AddCommGroup A]

theorem isDegreeLT_one_apply_eq_mobius_empty [DecidableEq ι] {f : (ι → Fin 2) → A}
    (hf : IsDegreeLT ι 1 f) (v : ι → Fin 2) : f v = mobius f ∅ := by
  rw [← sum_mobius f v]
  unfold monomialSum
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    rw [isDegreeLT_iff.1 hf S (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS)), ite_self]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem isDegreeLT_one_apply_eq {f : (ι → Fin 2) → A} (hf : IsDegreeLT ι 1 f)
    (v w : ι → Fin 2) : f v = f w := by
  classical
  rw [isDegreeLT_one_apply_eq_mobius_empty hf v, isDegreeLT_one_apply_eq_mobius_empty hf w]

theorem isDegreeLT_sub_of_ite {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β]
    [DecidableEq β] {r : ℕ} {g₁ g₀ : (β → Fin 2) → A}
    (h : IsDegreeLT (α ⊕ β) r (fun v => if ∀ a, v (Sum.inl a) = 1
      then g₁ (fun b => v (Sum.inr b)) else g₀ (fun b => v (Sum.inr b)))) :
    IsDegreeLT β (r - Fintype.card α) (fun y => g₁ y - g₀ y) := by
  have hd := IsDegreeLT.blockDerivative h
  have e : blockDerivative (fun v : α ⊕ β → Fin 2 => if ∀ a, v (Sum.inl a) = 1
      then g₁ (fun b => v (Sum.inr b)) else g₀ (fun b => v (Sum.inr b))) =
      fun y => g₁ y - g₀ y :=
    funext (blockDerivative_ite_forall g₁ g₀)
  rwa [e] at hd

end Degree

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem isHostKraCube_pairSum (m : ℕ) : IsHostKraCube (zmodSquareFiltration p)
    (fun v : Pairs m → Fin 2 => ((pairSum m v : ℕ) : ZMod (p ^ 2))) := by
  induction m with
  | zero =>
    have e : (fun v : Pairs 0 → Fin 2 => ((pairSum 0 v : ℕ) : ZMod (p ^ 2))) = fun _ => 0 := by
      funext v
      simp [pairSum]
    rw [e]
    exact IsHostKraCube.zero
  | succ m ih =>
    have h1 := isHostKraCube_ite (ι := Fin 2 ⊕ Pairs m)
      (isFiltration_zmodSquareFiltration (p := p)).antitone (Sum.inl : Fin 2 → Fin 2 ⊕ Pairs m)
      (g := (1 : ZMod (p ^ 2))) (by
        rw [Fintype.card_fin, zmodSquareFiltration_of_le_two le_rfl]
        exact AddSubgroup.mem_top _)
    have h2 : IsHostKraCube (ι := Fin 2 ⊕ Pairs m) (zmodSquareFiltration p)
        (fun v => ((pairSum m (fun x => v (Sum.inr x)) : ℕ) : ZMod (p ^ 2))) :=
      ih.comp isFiltration_zmodSquareFiltration.antitone (IsDiscreteCubeMorphism.reindex Sum.inr)
    have h3 := h1.add h2
    show IsHostKraCube (ι := Fin 2 ⊕ Pairs m) (zmodSquareFiltration p)
      (fun v => ((pairSum (m + 1) v : ℕ) : ZMod (p ^ 2)))
    convert h3 using 1
    funext v
    show (((v (Sum.inl 0) : ℕ) * (v (Sum.inl 1) : ℕ) + pairSum m (fun x => v (Sum.inr x)) : ℕ) :
      ZMod (p ^ 2)) = _
    rw [Nat.cast_add]
    congr 1
    by_cases h : ∀ a, v (Sum.inl a) = 1
    · rw [ite_eq_left h, h 0, h 1]
      simp
    · rw [ite_eq_right h]
      rw [Fin.forall_fin_two] at h
      rcases fin_two_cases (v (Sum.inl 0)) with h0 | h0
      · rw [h0]
        simp
      · rcases fin_two_cases (v (Sum.inl 1)) with h1' | h1'
        · rw [h1']
          simp
        · exact absurd ⟨h0, h1'⟩ h

theorem isTwistedCube_zero_of_card_le {b : ℕ} {ι : Type*} [Fintype ι] (h : Fintype.card ι ≤ 2)
    (u : (ι → Fin 2) → ZMod p) :
    IsTwistedCube p b (fun v => ((0 : ZMod p), u v, (0 : ZMod p))) := by
  have hc := isTwistedCube_zero_reduction (b := b)
    (isHostKraCube_zmodSquareFiltration_of_card_le h (fun v => liftDigit p (u v)))
  simpa only [reduction_liftDigit] using hc

section Isomorphism

variable {A : Type*} [AddCommGroup A] {G : ℕ → AddSubgroup A}
  {e : ZMod p × ZMod p × ZMod p ≃ A}

omit hp in
theorem isHostKraCube_of_isIsomorphism (hG : IsFiltration G)
    (he : CubeStructure.IsIsomorphism (twistedCubes p 1) (CubeStructure.filtered G) e)
    {ι : Type*} [Fintype ι] {c : (ι → Fin 2) → ZMod p × ZMod p × ZMod p}
    (hc : IsTwistedCube p 1 c) : IsHostKraCube G (fun v => e (c v)) :=
  (isHostKraCube_iff_equivFin hG.antitone).2 (mem_filtered_iff.1
    (he.1 _ _ (mem_twistedCubes_iff.2 ((isTwistedCube_iff_equivFin le_rfl).1 hc))))

omit hp in
theorem isTwistedCube_of_isIsomorphism (hG : IsFiltration G)
    (he : CubeStructure.IsIsomorphism (twistedCubes p 1) (CubeStructure.filtered G) e)
    {ι : Type*} [Fintype ι] {d : (ι → Fin 2) → A} (hd : IsHostKraCube G d) :
    IsTwistedCube p 1 (fun v => e.symm (d v)) :=
  (isTwistedCube_iff_equivFin le_rfl).2 (mem_twistedCubes_iff.1
    (he.2 _ _ (mem_filtered_iff.2 ((isHostKraCube_iff_equivFin hG.antitone).1 hd))))

omit hp in
theorem isTwistedCube_shift (hG : IsFiltration G)
    (he : CubeStructure.IsIsomorphism (twistedCubes p 1) (CubeStructure.filtered G) e) (g : A)
    {β : Type*} [Fintype β] [DecidableEq β] {c : (β → Fin 2) → ZMod p × ZMod p × ZMod p}
    (hc : IsTwistedCube p 1 c) :
    IsTwistedCube p 1 (fun v : Unit ⊕ β → Fin 2 => if ∀ a, v (Sum.inl a) = 1
      then e.symm (e (c (fun b => v (Sum.inr b))) + g) else c (fun b => v (Sum.inr b))) := by
  have h1 : IsHostKraCube G (fun v : Unit ⊕ β → Fin 2 => e (c (fun b => v (Sum.inr b)))) :=
    isHostKraCube_of_isIsomorphism hG he (hc.comp le_rfl (IsDiscreteCubeMorphism.reindex Sum.inr))
  have h2 := isHostKraCube_ite (ι := Unit ⊕ β) hG.antitone (Sum.inl : Unit → Unit ⊕ β) (g := g)
    (by
      rw [Fintype.card_unit, hG.2.1]
      exact AddSubgroup.mem_top _)
  have h3 := isTwistedCube_of_isIsomorphism hG he (h1.add h2)
  convert h3 using 1
  funext v
  split_ifs
  · rfl
  · rw [add_zero, Equiv.symm_apply_apply]

theorem isDegreeLT_shift (hG : IsFiltration G)
    (he : CubeStructure.IsIsomorphism (twistedCubes p 1) (CubeStructure.filtered G) e) (g : A)
    {β : Type*} [Fintype β] [DecidableEq β] {u : (β → Fin 2) → ZMod p}
    (hu : IsTwistedCube p 1 (fun y => ((0 : ZMod p), u y, (0 : ZMod p)))) :
    IsDegreeLT β 1 (fun y => (e.symm (e (0, u y, 0) + g)).1) ∧
      IsDegreeLT β 2 (fun y => (e.symm (e (0, u y, 0) + g)).2.1 - u y) := by
  have hC := isTwistedCube_shift hG he g hu
  have h1 := isDegreeLT_sub_of_ite (α := Unit) (r := 1 + 1)
    (g₁ := fun y => (e.symm (e (0, u y, 0) + g)).1) (g₀ := fun _ => (0 : ZMod p)) (by
      convert hC.isDegreeLT_fst using 1
      funext v
      split_ifs <;> rfl)
  have h2 := isDegreeLT_sub_of_ite (α := Unit) (r := 3)
    (g₁ := fun y => (e.symm (e (0, u y, 0) + g)).2.1) (g₀ := u) (by
      convert hC.isDegreeLT_snd using 1
      funext v
      split_ifs <;> rfl)
  rw [Fintype.card_unit] at h1 h2
  exact ⟨by simpa only [sub_zero] using h1, h2⟩

theorem not_isIsomorphism_twistedCubes (hG : IsFiltration G) :
    ¬ CubeStructure.IsIsomorphism (twistedCubes p 1) (CubeStructure.filtered G) e := by
  intro he
  have h2p := hp.out.two_le
  obtain ⟨g, hg⟩ : ∃ g : A, g = e (1, 0, 0) - e (0, 0, 0) := ⟨_, rfl⟩
  have hT0 : e.symm (e (0, 0, 0) + g) = (1, 0, 0) := by
    have h : e (0, 0, 0) + g = e (1, 0, 0) := by
      rw [hg]
      abel
    rw [h, Equiv.symm_apply_apply]
  have h1 : ∀ s : ZMod p, (e.symm (e (0, s, 0) + g)).1 = 1 := by
    intro s
    have hD := (isDegreeLT_shift hG he g (isTwistedCube_zero_of_card_le (b := 1) (by simp)
      (fun y : Unit → Fin 2 => if ∀ a, y a = 1 then s else 0))).1
    have key : (e.symm (e (0, (if ∀ _ : Unit, (1 : Fin 2) = 1 then s else 0), 0) + g)).1 =
        (e.symm (e (0, (if ∀ _ : Unit, (0 : Fin 2) = 1 then s else 0), 0) + g)).1 :=
      isDegreeLT_one_apply_eq hD _ _
    rw [ite_eq_left (show ∀ _ : Unit, (1 : Fin 2) = 1 from fun _ => rfl),
      ite_eq_right (show ¬ ∀ _ : Unit, (0 : Fin 2) = 1 from fun h => absurd (h ()) (by decide)),
      hT0] at key
    exact key
  have h2 : ∀ s : ZMod p, (e.symm (e (0, s, 0) + g)).2.1 = s := by
    intro s
    have hD := (isDegreeLT_shift hG he g (isTwistedCube_zero_of_card_le (b := 1) (by simp)
      (fun w : Fin 2 → Fin 2 => if ∀ a, w a = 1 then s else 0))).2
    have hz : mobius (fun w : Fin 2 → Fin 2 =>
        (e.symm (e (0, (if ∀ a, w a = 1 then s else 0), 0) + g)).2.1 -
          (if ∀ a, w a = 1 then s else 0)) univ = 0 :=
      mobius_univ_eq_zero hD (by simp)
    have hfun : (fun w : Fin 2 → Fin 2 =>
        (e.symm (e (0, (if ∀ a, w a = 1 then s else 0), 0) + g)).2.1 -
          (if ∀ a, w a = 1 then s else 0)) = fun w => if ∀ a, w a = 1
        then (e.symm (e (0, s, 0) + g)).2.1 - s else (e.symm (e (0, 0, 0) + g)).2.1 - 0 := by
      funext w
      split_ifs <;> rfl
    have hm : mobius (fun w : Fin 2 → Fin 2 => if ∀ a, w a = 1
        then (e.symm (e (0, s, 0) + g)).2.1 - s else (e.symm (e (0, 0, 0) + g)).2.1 - 0) univ =
        ((e.symm (e (0, s, 0) + g)).2.1 - s) - ((e.symm (e (0, 0, 0) + g)).2.1 - 0) := by
      convert mobius_univ_ite_forall (κ := Fin 2) ((e.symm (e (0, s, 0) + g)).2.1 - s)
        ((e.symm (e (0, 0, 0) + g)).2.1 - 0)
    rw [hfun, hm, hT0,
      show ((1 : ZMod p), (0 : ZMod p), (0 : ZMod p)).2.1 - 0 = 0 from sub_zero _, sub_zero,
      sub_eq_zero] at hz
    exact hz
  have hB := isTwistedCube_zero_reduction (b := 1) (isHostKraCube_pairSum (p := p) p)
  have hC := isTwistedCube_shift hG he g hB
  have hy : IsHostKraCube (zmodSquareFiltration p) (fun v : Unit ⊕ Pairs p → Fin 2 =>
      ((pairSum p (fun x => v (Sum.inr x)) : ℕ) : ZMod (p ^ 2))) :=
    (isHostKraCube_pairSum p).comp isFiltration_zmodSquareFiltration.antitone
      (IsDiscreteCubeMorphism.reindex Sum.inr)
  have hW := hC.isDegreeLT_correction hy fun v => by
    split_ifs
    · simp only [h2]
    · rfl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ZMod p, ∀ n : ℕ, Φ n =
      (e.symm (e (0, reduction p (n : ZMod (p ^ 2)), 0) + g)).2.2 +
        secondDigit p (n : ZMod (p ^ 2)) := ⟨_, fun _ => rfl⟩
  have hD := isDegreeLT_sub_of_ite (α := Unit) (β := Pairs p) (r := p + 1 + 1 + 1)
    (g₁ := fun y => Φ (pairSum p y)) (g₀ := fun _ => 0) (by
      convert hW using 1
      funext v
      split_ifs
      · simp only [hΦ, h1, one_mul]
      · simp only [zero_mul, add_zero])
  have hz : mobius (fun y : Pairs p → Fin 2 => Φ (pairSum p y) - 0) univ = 0 :=
    mobius_univ_eq_zero hD (by rw [card_pairs, Fintype.card_unit]; omega)
  rw [show (fun y : Pairs p → Fin 2 => Φ (pairSum p y) - 0) = fun y => Φ (pairSum p y) from
    funext fun y => sub_zero _, mobius_pairSum_zero, fwdDiff_iter_prime_apply_zero, hΦ, hΦ] at hz
  simp only [reduction_natCast, ZMod.natCast_self, Nat.cast_zero, map_zero,
    secondDigit_natCast_self, secondDigit_zero, add_zero, add_sub_cancel_left] at hz
  exact one_ne_zero hz

end Isomorphism

end B0119
