module

public import B0115.Counting

@[expose] public section

namespace B0115

open B0057 B0057.Statements Finset Statements
open scoped BigOperators Classical

def reduceVector {q n : ℕ} (p : ℕ) (hpq : p ∣ q) (v : Fin n → ZMod q) : Fin n → ZMod p :=
  fun j => ZMod.castHom hpq (ZMod p) (v j)

theorem eq_of_coe_toCircle_eq {u v : UnitAddCircle}
    (h : (AddCircle.toCircle u : ℂ) = (AddCircle.toCircle v : ℂ)) : u = v :=
  AddCircle.injective_toCircle one_ne_zero (Circle.ext h)

section Recovery

variable {q n M : ℕ}

theorem translateRecovery_of_injective {f : (Fin n → ZMod q) → ℂ} {h : Fin M → Fin n → ZMod q}
    (hf : Function.Injective (translateTable f h)) : TranslateRecovery f h := by
  intro P
  refine ⟨fun o => (AddCircle.toCircle (P (Function.invFun (translateTable f h) o)) : ℂ),
    fun x => ?_⟩
  simp only
  rw [Function.leftInverse_invFun hf x]

theorem sum_extend_smul {M₀ : ℕ} (hM : M₀ ≤ M) (h : Fin M → Fin n → ZMod q)
    (a : Fin M₀ → ZMod q) :
    ∑ i, (∑ j, if Fin.castLE hM j = i then a j else 0) • h i =
      ∑ j, a j • h (Fin.castLE hM j) := by
  simp only [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)]

theorem injective_translateTable_of_prefix {f : (Fin n → ZMod q) → ℂ} {M₀ : ℕ} (hM : M₀ ≤ M)
    (h : Fin M → Fin n → ZMod q)
    (hf : Function.Injective (translateTable f fun j : Fin M₀ => h (Fin.castLE hM j))) :
    Function.Injective (translateTable f h) := by
  intro x y hxy
  apply hf
  funext a
  have := congrFun hxy (fun i => ∑ j, if Fin.castLE hM j = i then a j else 0)
  simp only [translateTable, sum_extend_smul] at this ⊢
  exact this

end Recovery

section Coordinates

variable {p q : ℕ} [hp : Fact p.Prime] [NeZero q]

theorem exists_coordinates {e n M : ℕ} (hq : q = p ^ e) (hpq : p ∣ q)
    {h : Fin M → Fin n → ZMod q}
    (hh : LinearIndependent (ZMod p) fun i => reduceVector p hpq (h i))
    {d : Fin n → ZMod q} (hd : reduceVector p hpq d ≠ 0) :
    ∃ N, ∃ L : (Fin n → ZMod q) →ₗ[ZMod q] (Fin N → ZMod q), ∃ ι : Fin M → Fin N,
      ∃ σ : Fin N, ∃ I : Finset (Fin M), M ≤ I.card + 1 ∧ Set.InjOn ι I ∧
        (∀ i ∈ I, ι i ≠ σ) ∧ (∀ i ∈ I, L (h i) = Pi.single (ι i) 1) ∧
          L d = Pi.single σ 1 := by
  by_cases hspan : reduceVector p hpq d ∈
      Submodule.span (ZMod p) (Set.range fun i => reduceVector p hpq (h i))
  · obtain ⟨i₀, hi₀⟩ := linearIndependent_update_of_mem_span hh hspan hd
    have hred : (fun i => reduceVector p hpq (Function.update h i₀ d i)) =
        Function.update (fun i => reduceVector p hpq (h i)) i₀ (reduceVector p hpq d) := by
      funext i
      by_cases hi : i = i₀
      · subst hi
        simp
      · simp [Function.update_of_ne hi]
    obtain ⟨L, hL⟩ := hasLeftInverse_of_linearIndependent hq hpq
      (y := Function.update h i₀ d) (by
        have := hi₀
        rw [← hred] at this
        exact this)
    refine ⟨M, L, id, i₀, univ.erase i₀, ?_, Set.injOn_id _,
      fun i hi => ne_of_mem_erase hi, fun i hi => ?_, ?_⟩
    · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    · have := hL i
      rwa [Function.update_of_ne (ne_of_mem_erase hi)] at this
    · have := hL i₀
      rwa [Function.update_self] at this
  · have hli : LinearIndependent (ZMod p)
        (Fin.snoc (fun i => reduceVector p hpq (h i)) (reduceVector p hpq d) :
          Fin (M + 1) → Fin n → ZMod p) :=
      linearIndependent_finSnoc.2 ⟨hh, hspan⟩
    have hred : (fun i => reduceVector p hpq
        ((Fin.snoc h d : Fin (M + 1) → Fin n → ZMod q) i)) =
        (Fin.snoc (fun i => reduceVector p hpq (h i)) (reduceVector p hpq d) :
          Fin (M + 1) → Fin n → ZMod p) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    obtain ⟨L, hL⟩ := hasLeftInverse_of_linearIndependent hq hpq
      (y := (Fin.snoc h d : Fin (M + 1) → Fin n → ZMod q)) (by
        have := hli
        rw [← hred] at this
        exact this)
    refine ⟨M + 1, L, Fin.castSucc, Fin.last M, univ, by simp,
      fun _ _ _ _ he => Fin.castSucc_injective M he, fun i _ => (Fin.castSucc_lt_last i).ne,
      fun i _ => ?_, ?_⟩
    · have := hL (Fin.castSucc i)
      rwa [Fin.snoc_castSucc] at this
    · have := hL (Fin.last M)
      rwa [Fin.snoc_last] at this

end Coordinates

def EqOnTranslates {p q n M : ℕ} (V : (Fin n → ZMod q) → ResidueTriple p)
    (h : Fin M → Fin n → ZMod q) (x y : Fin n → ZMod q) : Prop :=
  ∀ a : Fin M → ZMod q, phase p (V (x + ∑ i, a i • h i)) = phase p (V (y + ∑ i, a i • h i))

section Collision

variable {p q : ℕ} [hp : Fact p.Prime] [NeZero q] (R : AffineInvariantFamily q (ResidueTriple p))

noncomputable def thirdComponentDifference {M n : ℕ} (h : Fin M → Fin n → ZMod q)
    (x y : Fin n → ZMod q) : R.carrier n →+ ((Fin M → ZMod q) → UnitAddCircle) where
  toFun V a :=
    toCircle (p ^ 2) ((V : (Fin n → ZMod q) → ResidueTriple p) (y + ∑ i, a i • h i)).2.2 -
      toCircle (p ^ 2) ((V : (Fin n → ZMod q) → ResidueTriple p) (x + ∑ i, a i • h i)).2.2
  map_zero' := by
    funext a
    simp [toCircle_zero]
  map_add' V V' := by
    funext a
    simp only [AddSubgroup.coe_add, Pi.add_apply, Prod.snd_add, toCircle_add]
    abel

noncomputable def productDifference {M n : ℕ} (h : Fin M → Fin n → ZMod q)
    (x y : Fin n → ZMod q) (V : R.carrier n) : (Fin M → ZMod q) → UnitAddCircle :=
  fun a =>
    toCircle p (secondDigit p ((V : (Fin n → ZMod q) → ResidueTriple p) (x + ∑ i, a i • h i)).1 *
      ((V : (Fin n → ZMod q) → ResidueTriple p) (x + ∑ i, a i • h i)).2.1) -
    toCircle p (secondDigit p ((V : (Fin n → ZMod q) → ResidueTriple p) (y + ∑ i, a i • h i)).1 *
      ((V : (Fin n → ZMod q) → ResidueTriple p) (y + ∑ i, a i • h i)).2.1)

def firstComponents (n : ℕ) :
    R.carrier n →+ ((Fin n → ZMod q) → ZMod (p ^ 2) × ZMod p) where
  toFun V z := (((V : (Fin n → ZMod q) → ResidueTriple p) z).1,
    ((V : (Fin n → ZMod q) → ResidueTriple p) z).2.1)
  map_zero' := by
    funext z
    simp
  map_add' V V' := by
    funext z
    simp

omit [NeZero q] in
theorem productDifference_add {M n : ℕ} (h : Fin M → Fin n → ZMod q) (x y : Fin n → ZMod q)
    (V : R.carrier n) (κ : R.carrier n) (hκ : κ ∈ (firstComponents R n).ker) :
    productDifference R h x y (V + κ) = productDifference R h x y V := by
  have h0 : ∀ z, ((κ : (Fin n → ZMod q) → ResidueTriple p) z).1 = 0 ∧
      ((κ : (Fin n → ZMod q) → ResidueTriple p) z).2.1 = 0 := by
    intro z
    have := congrFun (AddMonoidHom.mem_ker.1 hκ) z
    simpa [firstComponents, Prod.ext_iff] using this
  have h1 : ∀ z, ((κ : (Fin n → ZMod q) → ResidueTriple p) z).1 = 0 := fun z => (h0 z).1
  have h2 : ∀ z, ((κ : (Fin n → ZMod q) → ResidueTriple p) z).2.1 = 0 := fun z => (h0 z).2
  funext a
  simp only [productDifference, AddSubgroup.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add,
    h1, h2, add_zero]

theorem image_subset_image_iff_of_injOn {M N : ℕ} {ι : Fin M → Fin N} {I J J₀ : Finset (Fin M)}
    (hinj : Set.InjOn ι I) (hJ : J ⊆ I) (hJ₀ : J₀ ⊆ I) :
    J.image ι ⊆ J₀.image ι ↔ J ⊆ J₀ := by
  constructor
  · intro hs i hi
    obtain ⟨i', hi', he⟩ := mem_image.1 (hs (mem_image_of_mem ι hi))
    rw [hinj (hJ₀ hi') (hJ hi) he] at hi'
    exact hi'
  · exact image_subset_image

theorem card_phase_eq_mul_le {e k : ℕ} (hq : q = p ^ e) (hpq : p ∣ q) (hk : 1 ≤ k)
    (Λ : Set (ZMod q)) {n : ℕ}
    (hnorm : ∀ d : Fin n → ZMod q, d ≠ 0 → ∃ c ∈ Λ, ∃ d' : Fin n → ZMod q,
      reduceVector p hpq d' ≠ 0 ∧ d = c • d')
    (htest : ∀ (N : ℕ) (σ : Fin N) (S : Finset (Fin N)), σ ∉ S → S.card + 1 = k → ∀ c ∈ Λ,
      ∃ G : (Fin N → ZMod q) → ZMod (p ^ 2),
        (fun t => ((0, 0, G t) : ResidueTriple p)) ∈ R.carrier N ∧
        ∀ T : Finset (Fin N), σ ∉ T →
          G (c • Pi.single σ 1 + ∑ j ∈ T, Pi.single j 1) - G (∑ j ∈ T, Pi.single j 1) =
            if S ⊆ T then (p : ZMod (p ^ 2)) else 0)
    {M : ℕ} (h : Fin M → Fin n → ZMod q)
    (hh : LinearIndependent (ZMod p) fun i => reduceVector p hpq (h i))
    {x y : Fin n → ZMod q} (hxy : x ≠ y) :
    (univ.filter fun V : R.carrier n =>
      EqOnTranslates (V : (Fin n → ZMod q) → ResidueTriple p) h x y).card *
      p ^ ((M - 1).choose (k - 1)) ≤ Fintype.card (R.carrier n) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨c, hc, d', hd', hd⟩ := hnorm (y - x) (sub_ne_zero.2 hxy.symm)
  obtain ⟨N, L, ι, σ, I, hI, hinj, hσ, hLh, hLd⟩ := exists_coordinates hq hpq hh hd'
  have hy : y = x + c • d' := by
    rw [← hd]
    abel
  have hsub : (univ.filter fun V : R.carrier n =>
      EqOnTranslates (V : (Fin n → ZMod q) → ResidueTriple p) h x y) ⊆
      univ.filter fun V => thirdComponentDifference R h x y V = productDifference R h x y V := by
    intro V hV
    simp only [mem_filter, mem_univ, true_and] at hV ⊢
    funext a
    have := hV a
    simp only [phase] at this
    simp only [thirdComponentDifference, productDifference, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [sub_eq_sub_iff_add_eq_add]
    exact this.symm.trans (add_comm _ _)
  have hmain := card_filter_eq_mul_card_image_le (firstComponents R n).ker
    (thirdComponentDifference R h x y) (productDifference R h x y)
    (fun V κ hκ => productDifference_add R h x y V κ hκ)
  have hG : ∀ J : {J // J ∈ I.powersetCard (k - 1)}, ∃ G : (Fin N → ZMod q) → ZMod (p ^ 2),
      (fun t => ((0, 0, G t) : ResidueTriple p)) ∈ R.carrier N ∧
      ∀ T : Finset (Fin N), σ ∉ T →
        G (c • Pi.single σ 1 + ∑ j ∈ T, Pi.single j 1) - G (∑ j ∈ T, Pi.single j 1) =
          if J.1.image ι ⊆ T then (p : ZMod (p ^ 2)) else 0 := by
    intro J
    obtain ⟨hJI, hJc⟩ := mem_powersetCard.1 J.2
    refine htest N σ (J.1.image ι) (fun hm => ?_) ?_ c hc
    · obtain ⟨i, hi, he⟩ := mem_image.1 hm
      exact hσ i (hJI hi) he
    · rw [card_image_of_injOn (hinj.mono (coe_subset.2 hJI)), hJc]
      omega
  choose G hGmem hGval using hG
  let Q : {J // J ∈ I.powersetCard (k - 1)} → R.carrier n := fun J =>
    ⟨fun z => ((0, 0, G J (L.toAddMonoidHom z + -L x)) : ResidueTriple p),
      R.comp_mem L.toAddMonoidHom (-L x) (hGmem J)⟩
  have hQ : ∀ J, Q J ∈ (firstComponents R n).ker := fun J =>
    AddMonoidHom.mem_ker.2 (funext fun z => rfl)
  have hsum : ∀ J₀ : Finset (Fin M), J₀ ⊆ I →
      L (∑ i ∈ J₀, h i) = ∑ j ∈ J₀.image ι, Pi.single j 1 := by
    intro J₀ hJ₀
    rw [map_sum, sum_image (fun i hi i' hi' he => hinj (hJ₀ hi) (hJ₀ hi') he)]
    exact sum_congr rfl fun i hi => hLh i (hJ₀ hi)
  have hD : ∀ J J₀ : {J // J ∈ I.powersetCard (k - 1)},
      thirdComponentDifference R h x y (Q J) (fun i => if i ∈ J₀.1 then 1 else 0) =
        if J = J₀ then toCircle (p ^ 2) ((p : ℕ) : ZMod (p ^ 2)) else 0 := by
    intro J J₀
    obtain ⟨hJI, hJc⟩ := mem_powersetCard.1 J.2
    obtain ⟨hJ₀I, hJ₀c⟩ := mem_powersetCard.1 J₀.2
    have hσT : σ ∉ J₀.1.image ι := fun hm => by
      obtain ⟨i, hi, he⟩ := mem_image.1 hm
      exact hσ i (hJ₀I hi) he
    have hs : ∑ i, (if i ∈ J₀.1 then (1 : ZMod q) else 0) • h i = ∑ i ∈ J₀.1, h i := by
      simp only [ite_smul, one_smul, zero_smul]
      rw [sum_ite_mem, univ_inter]
    have e1 : L.toAddMonoidHom (y + ∑ i ∈ J₀.1, h i) + -L x =
        c • Pi.single σ 1 + ∑ j ∈ J₀.1.image ι, Pi.single j 1 := by
      rw [hy, ← hsum J₀.1 hJ₀I, ← hLd]
      simp only [LinearMap.toAddMonoidHom_coe, map_add, map_smul]
      abel
    have e2 : L.toAddMonoidHom (x + ∑ i ∈ J₀.1, h i) + -L x =
        ∑ j ∈ J₀.1.image ι, Pi.single j 1 := by
      rw [← hsum J₀.1 hJ₀I]
      simp only [LinearMap.toAddMonoidHom_coe, map_add]
      abel
    have hval := hGval J (J₀.1.image ι) hσT
    have hiff : J.1.image ι ⊆ J₀.1.image ι ↔ J = J₀ := by
      rw [image_subset_image_iff_of_injOn hinj hJI hJ₀I]
      constructor
      · intro hsub
        exact Subtype.ext (eq_of_subset_of_card_le hsub (by rw [hJc, hJ₀c]))
      · intro he
        rw [he]
    simp only [thirdComponentDifference, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Q]
    rw [hs, e1, e2, ← toCircle_sub, hval]
    by_cases hJ : J = J₀
    · rw [ite_eq_left (hiff.2 hJ), ite_eq_left hJ]
    · rw [ite_eq_right (fun h' => hJ (hiff.1 h')), ite_eq_right hJ, toCircle_zero]
  have himage := pow_card_le_card_image (p := p) (firstComponents R n).ker
    (thirdComponentDifference R h x y) (fun J => Q J) hQ
    (fun J₀ (i : Fin M) => if i ∈ J₀.1 then (1 : ZMod q) else 0)
    (toCircle (p ^ 2) ((p : ℕ) : ZMod (p ^ 2)))
    (nsmul_toCircle_sq_injective hp.out.one_lt.le le_rfl)
    (fun J J₀ => by convert hD J J₀)
  rw [Fintype.card_coe, card_powersetCard] at himage
  have hpow : p ^ ((M - 1).choose (k - 1)) ≤ p ^ (I.card.choose (k - 1)) :=
    Nat.pow_le_pow_right hp.out.pos (Nat.choose_le_choose _ (by omega))
  exact (Nat.mul_le_mul (card_le_card hsub) (hpow.trans himage)).trans (by convert hmain)

end Collision

end B0115
