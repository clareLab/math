module

public import B0115.TranslateBound

@[expose] public section

namespace B0115

open B0057 B0057.Statements Finset Statements
open scoped BigOperators Classical

theorem card_filter_eq_mul_card_image_le {G B : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup B] (K : AddSubgroup G) [Fintype K] (D : G →+ B) (T : G → B)
    (hT : ∀ g, ∀ κ ∈ K, T (g + κ) = T g) :
    (univ.filter fun g => D g = T g).card * ((univ : Finset K).image fun κ : K => D κ).card ≤
      Fintype.card G := by
  set D' : K →+ B := D.comp K.subtype with hD'
  set f0 := (univ.filter fun κ : K => D' κ = 0).card with hf0
  have hfib : ∀ b, (univ.filter fun κ : K => D' κ = b).card ≤ f0 := by
    intro b
    by_cases hb : b ∈ Set.range D'
    · exact le_of_eq (AddMonoidHom.card_fiber_eq_of_mem_range D' hb ⟨0, map_zero D'⟩)
    · have : (univ.filter fun κ : K => D' κ = b) = ∅ := by
        refine filter_eq_empty_iff.2 fun κ _ hκ => hb ⟨κ, hκ⟩
      rw [this, card_empty]
      exact Nat.zero_le _
  have hfib' : ∀ b ∈ (univ : Finset K).image (fun κ : K => D κ),
      (univ.filter fun κ : K => D κ = b).card = f0 := by
    intro b hb
    obtain ⟨κ, -, rfl⟩ := mem_image.1 hb
    exact AddMonoidHom.card_fiber_eq_of_mem_range D' ⟨κ, rfl⟩ ⟨0, map_zero D'⟩
  have hK : Fintype.card K = ((univ : Finset K).image fun κ : K => D κ).card * f0 := by
    calc Fintype.card K = (univ : Finset K).card := card_univ.symm
      _ = ∑ b ∈ (univ : Finset K).image (fun κ : K => D κ),
          (univ.filter fun κ : K => D κ = b).card := card_eq_sum_card_image _ _
      _ = ∑ _b ∈ (univ : Finset K).image (fun κ : K => D κ), f0 := sum_congr rfl hfib'
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hf0pos : 0 < f0 := card_pos.2 ⟨0, by simp⟩
  set S := univ.filter fun g => D g = T g with hS
  have hdouble : ∑ g : G, (univ.filter fun κ : K => g + (κ : G) ∈ S).card =
      Fintype.card K * S.card := by
    simp only [card_filter]
    rw [sum_comm]
    have : ∀ κ : K, ∑ g : G, (if g + (κ : G) ∈ S then 1 else 0) = S.card := by
      intro κ
      rw [Fintype.sum_equiv (Equiv.addRight (κ : G)) (fun g => if g + (κ : G) ∈ S then 1 else 0)
        (fun g => if g ∈ S then 1 else 0) (fun g => rfl), sum_boole]
      simp
    rw [sum_congr rfl fun κ _ => this κ, sum_const, card_univ, smul_eq_mul]
  have hle : ∀ g : G, (univ.filter fun κ : K => g + (κ : G) ∈ S).card ≤ f0 := by
    intro g
    refine le_trans (le_of_eq ?_) (hfib (T g - D g))
    congr 1
    ext κ
    simp only [hS, mem_filter, mem_univ, true_and, hD', AddMonoidHom.coe_comp,
      AddSubgroup.coe_subtype, Function.comp_apply, map_add]
    rw [hT g κ κ.2]
    constructor
    · intro h
      rw [← h]
      abel
    · intro h
      rw [h]
      abel
  have hsum : Fintype.card K * S.card ≤ Fintype.card G * f0 := by
    rw [← hdouble]
    calc ∑ g : G, (univ.filter fun κ : K => g + (κ : G) ∈ S).card ≤ ∑ _g : G, f0 :=
          sum_le_sum fun g _ => hle g
      _ = Fintype.card G * f0 := by rw [sum_const, card_univ, smul_eq_mul]
  rw [hK] at hsum
  have : S.card * ((univ : Finset K).image fun κ : K => D κ).card * f0 ≤ Fintype.card G * f0 := by
    calc S.card * ((univ : Finset K).image fun κ : K => D κ).card * f0
        = ((univ : Finset K).image fun κ : K => D κ).card * f0 * S.card := by ring
      _ ≤ Fintype.card G * f0 := hsum
  exact Nat.le_of_mul_le_mul_right this hf0pos

theorem pow_card_le_card_image {G B X ι : Type*} [AddCommGroup G] [AddCommGroup B] [Fintype ι]
    (K : AddSubgroup G) [Fintype K] (D : G →+ (X → B)) (Q : ι → G) (hQ : ∀ i, Q i ∈ K)
    (pt : ι → X) {p : ℕ} [NeZero p] (μ : B) (hμ : ∀ c c' : ZMod p, c.val • μ = c'.val • μ → c = c')
    (hD : ∀ i j, D (Q i) (pt j) = if i = j then μ else 0) :
    p ^ Fintype.card ι ≤ ((univ : Finset K).image fun κ : K => D κ).card := by
  have hmem : ∀ c : ι → ZMod p, ∑ i, (c i).val • Q i ∈ K := fun c =>
    AddSubgroup.sum_mem _ fun i _ => AddSubgroup.nsmul_mem _ (hQ i) _
  have hcard : Fintype.card (ι → ZMod p) = p ^ Fintype.card ι := by
    rw [Fintype.card_fun, ZMod.card]
  rw [← hcard, ← card_univ]
  refine card_le_card_of_injOn (fun c => D (∑ i, (c i).val • Q i)) (fun c _ => ?_) ?_
  · exact mem_image.2 ⟨⟨_, hmem c⟩, mem_univ _, rfl⟩
  · intro c _ c' _ hcc
    funext j
    have hj := congrFun hcc (pt j)
    simp only [map_sum, map_nsmul, Finset.sum_apply, Pi.smul_apply, hD, smul_ite,
      smul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at hj
    exact hμ _ _ hj

theorem linearIndependent_update_of_mem_span {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Fintype ι] [DecidableEq ι] {v : ι → V} (hv : LinearIndependent K v) {w : V}
    (hw : w ∈ Submodule.span K (Set.range v)) (hw0 : w ≠ 0) :
    ∃ i₀, LinearIndependent K (Function.update v i₀ w) := by
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, μ i₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hw0
    rw [← hμ]
    simp [hcon]
  refine ⟨i₀, Fintype.linearIndependent_iff.2 fun g hg => ?_⟩
  have hL : ∑ i, g i • Function.update v i₀ w i = g i₀ • w + ∑ i ∈ univ.erase i₀, g i • v i := by
    rw [← add_sum_erase _ _ (mem_univ i₀), Function.update_self]
    congr 1
    exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  have hR : ∑ i, ((if i = i₀ then 0 else g i) + g i₀ * μ i) • v i =
      g i₀ • w + ∑ i ∈ univ.erase i₀, g i • v i := by
    simp only [add_smul, sum_add_distrib, mul_smul]
    rw [← smul_sum, hμ, ← add_sum_erase _ _ (mem_univ i₀), ite_eq_left rfl, zero_smul, zero_add,
      add_comm]
    congr 1
    exact sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)]
  rw [hL, ← hR] at hg
  have hz := Fintype.linearIndependent_iff.1 hv _ hg
  have hgi₀ : g i₀ = 0 := by
    have := hz i₀
    rw [ite_eq_left rfl, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_right hi₀
  intro i
  by_cases hi : i = i₀
  · rw [hi, hgi₀]
  · have := hz i
    rw [ite_eq_right hi, hgi₀, zero_mul, add_zero] at this
    exact this

theorem nsmul_toCircle_sq_injective {p : ℕ} [hp : Fact p.Prime] {m : ℕ} (hm1 : 1 ≤ m)
    (hmp : m ≤ p) (c c' : ZMod p)
    (h : c.val • toCircle (p ^ 2) (m : ZMod (p ^ 2)) =
      c'.val • toCircle (p ^ 2) (m : ZMod (p ^ 2))) :
    c = c' := by
  have hp0 := hp.out.pos
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have e : ∀ d : ZMod p, d.val • toCircle (p ^ 2) (m : ZMod (p ^ 2)) =
      toCircle (p ^ 2) ((d.val * m : ℕ) : ZMod (p ^ 2)) := by
    intro d
    rw [← toCircleHom_apply, ← toCircleHom_apply, ← map_nsmul, nsmul_eq_mul, Nat.cast_mul]
  rw [e, e] at h
  have h2 := congrArg ZMod.val (toCircle_injective h)
  have hlt : ∀ d : ZMod p, d.val * m < p ^ 2 := by
    intro d
    have := ZMod.val_lt d
    calc d.val * m ≤ d.val * p := Nat.mul_le_mul_left _ hmp
      _ < p * p := by nlinarith
      _ = p ^ 2 := (sq p).symm
  rw [ZMod.val_cast_of_lt (hlt c), ZMod.val_cast_of_lt (hlt c')] at h2
  exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_right (by omega) h2)

section Coordinates

variable {q n M N : ℕ}

theorem sum_indicator_smul (h : Fin M → Fin n → ZMod q) (J : Finset (Fin M)) :
    ∑ i, (fun i => if i ∈ J then (1 : ZMod q) else 0) i • h i = ∑ i ∈ J, h i := by
  simp only [ite_smul, one_smul, zero_smul]
  rw [← sum_filter]
  congr 1
  ext i
  simp

theorem coord_add_sum_single {ι : Fin M → Fin N} {σ : Fin N} {I J : Finset (Fin M)}
    (hinj : Set.InjOn ι I) (hσ : ∀ i ∈ I, ι i ≠ σ) (hJ : J ⊆ I) (c : ZMod q) :
    (c • Pi.single σ 1 + ∑ i ∈ J, Pi.single (ι i) 1 : Fin N → ZMod q) σ = c ∧
      ∀ i₁ ∈ I, (c • Pi.single σ 1 + ∑ i ∈ J, Pi.single (ι i) 1 : Fin N → ZMod q) (ι i₁) =
        if i₁ ∈ J then 1 else 0 := by
  constructor
  · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.single_apply]
    rw [sum_eq_zero fun i hi => ite_eq_right (hσ i (hJ hi)).symm]
    simp
  · intro i₁ hi₁
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.single_apply,
      ite_eq_right (hσ i₁ hi₁), smul_zero, zero_add]
    by_cases hi : i₁ ∈ J
    · rw [ite_eq_left hi, sum_eq_single_of_mem i₁ hi
        (fun i hiJ hne => ite_eq_right fun e => hne (hinj (hJ hiJ) hi₁ e.symm)), ite_eq_left rfl]
    · rw [ite_eq_right hi]
      exact sum_eq_zero fun i hiJ =>
        ite_eq_right fun e => hi (by rw [hinj hi₁ (hJ hiJ) e]; exact hiJ)

end Coordinates

end B0115
