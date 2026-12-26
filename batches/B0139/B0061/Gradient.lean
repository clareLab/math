module

public import B0061.Submodular
public import B0061.Bernoulli.Union
public import B0061.Bernoulli.Deriv

@[expose] public section

namespace B0061

open Finset

section Pointwise

variable {α : Type*} [DecidableEq α]

theorem sum_max_grad_sub_le {f g : Finset α → ℝ} (hf : Submodular f) (hg : Submodular g)
    (hgf : ∀ S, g S ≤ f S) (S Q : Finset α) :
    ∑ x ∈ Q \ S, max (grad g x S - grad f x S) 0 ≤
      (f S - g S) + ∑ x ∈ Q \ S, (grad g x S - grad g x (S ∪ Q)) := by
  have hD : ∀ x, 0 ≤ grad g x S - grad g x (S ∪ Q) := fun x =>
    sub_nonneg.mpr (hg.grad_antitone x Finset.subset_union_left)
  have hsum : ∀ P ⊆ Q \ S,
      ∑ x ∈ P, (grad g x S - grad f x S - (grad g x S - grad g x (S ∪ Q))) ≤
        (g (S ∪ P) - f (S ∪ P)) - (g S - f S) := by
    intro P hP
    induction P using Finset.induction_on with
    | empty => simp
    | insert x P hx ih =>
      have hP' : P ⊆ Q \ S := (Finset.subset_insert x P).trans hP
      have hxQS := hP (Finset.mem_insert_self x P)
      have hxS : x ∉ S := (Finset.mem_sdiff.mp hxQS).2
      have hxSP : x ∉ S ∪ P := fun h => (Finset.mem_union.mp h).elim hxS hx
      have hgx : grad g x (S ∪ P) = g (insert x (S ∪ P)) - g (S ∪ P) := by
        rw [grad, Finset.erase_eq_of_notMem hxSP]
      have hfx : grad f x (S ∪ P) = f (insert x (S ∪ P)) - f (S ∪ P) := by
        rw [grad, Finset.erase_eq_of_notMem hxSP]
      have h1 : grad g x (S ∪ Q) ≤ grad g x (S ∪ P) :=
        hg.grad_antitone x (Finset.union_subset_union (Finset.Subset.refl S)
          (hP'.trans Finset.sdiff_subset))
      have h2 : grad f x (S ∪ P) ≤ grad f x S := hf.grad_antitone x Finset.subset_union_left
      have h3 := ih hP'
      rw [Finset.sum_insert hx, Finset.union_insert]
      linarith
  obtain ⟨P, hP⟩ : ∃ P : Finset α, P = (Q \ S).filter (fun x => 0 < grad g x S - grad f x S) :=
    ⟨_, rfl⟩
  have hPsub : P ⊆ Q \ S := by
    rw [hP]
    exact Finset.filter_subset _ _
  have h1 := hsum P hPsub
  have h2 : g (S ∪ P) - f (S ∪ P) ≤ 0 := sub_nonpos.mpr (hgf _)
  have h3 : ∑ x ∈ Q \ S, max (grad g x S - grad f x S) 0 =
      ∑ x ∈ P, (grad g x S - grad f x S) := by
    rw [hP, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · exact max_eq_left h.le
    · exact max_eq_right (not_lt.mp h)
  have h4 : ∑ x ∈ P, (grad g x S - grad g x (S ∪ Q)) ≤
      ∑ x ∈ Q \ S, (grad g x S - grad g x (S ∪ Q)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hPsub fun x _ _ => hD x
  have h5 : ∑ x ∈ P, (grad g x S - grad f x S - (grad g x S - grad g x (S ∪ Q))) =
      ∑ x ∈ P, (grad g x S - grad f x S) - ∑ x ∈ P, (grad g x S - grad g x (S ∪ Q)) := by
    rw [Finset.sum_sub_distrib]
  rw [h3]
  linarith

private theorem grad_union_erase_left (φ : Finset α → ℝ) (x : α) (S Q : Finset α) :
    grad φ x (S.erase x ∪ Q) = grad φ x (S ∪ Q) := by
  rw [← grad_erase φ x (S.erase x ∪ Q), ← grad_erase φ x (S ∪ Q)]
  congr 1
  ext a
  simp only [Finset.mem_erase, Finset.mem_union]
  tauto

private theorem grad_union_erase_right (φ : Finset α → ℝ) (x : α) (S Q : Finset α) :
    grad φ x (S ∪ Q.erase x) = grad φ x (S ∪ Q) := by
  rw [← grad_erase φ x (S ∪ Q.erase x), ← grad_erase φ x (S ∪ Q)]
  congr 1
  ext a
  simp only [Finset.mem_erase, Finset.mem_union]
  tauto

end Pointwise

section Averaged

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem bern_bern_sum_sdiff {s δ : ℝ} (φ : α → Finset α → Finset α → ℝ) :
    bern s univ (fun S => bern δ univ (fun Q => ∑ x ∈ Q \ S, φ x S Q)) =
      ∑ x, bern s univ (fun S => bern δ univ (fun Q => if x ∈ Q \ S then φ x S Q else 0)) := by
  have e : ∀ S Q : Finset α, ∑ x ∈ Q \ S, φ x S Q = ∑ x, if x ∈ Q \ S then φ x S Q else 0 :=
    fun S Q => by rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp only [e, bern_sum]

private theorem bern_bern_ite_sdiff {x : α} {s δ : ℝ} {ψ : Finset α → Finset α → ℝ}
    (h1 : ∀ S Q, ψ (S.erase x) Q = ψ S Q) (h2 : ∀ S Q, ψ S (Q.erase x) = ψ S Q) :
    bern s univ (fun S => bern δ univ (fun Q => if x ∈ Q \ S then ψ S Q else 0)) =
      δ * (1 - s) * bern s univ (fun S => bern δ univ (fun Q => ψ S Q)) := by
  have hx : x ∈ (univ : Finset α) := Finset.mem_univ x
  have e1 : ∀ S, bern δ univ (fun Q => if x ∈ Q \ S then ψ S Q else 0) =
      if x ∈ S then 0 else δ * bern δ univ (fun Q => ψ S Q) := fun S => by
    by_cases hS : x ∈ S
    · rw [ite_eq_left hS]
      have h0 : ∀ Q ⊆ univ, (if x ∈ Q \ S then ψ S Q else 0) = 0 := fun Q _ =>
        ite_eq_right fun h => (Finset.mem_sdiff.mp h).2 hS
      rw [bern_congr h0, bern_const]
    · rw [ite_eq_right hS]
      have h0 : ∀ Q ⊆ univ, (if x ∈ Q \ S then ψ S Q else 0) =
          if x ∈ Q then ψ S Q else 0 := fun Q _ => by
        by_cases hQ : x ∈ Q
        · rw [ite_eq_left (Finset.mem_sdiff.mpr ⟨hQ, hS⟩), ite_eq_left hQ]
        · rw [ite_eq_right fun h => hQ (Finset.mem_sdiff.mp h).1, ite_eq_right hQ]
      rw [bern_congr h0]
      exact (bern_of_erase_eq hx (φ := fun Q => ψ S Q) (fun Q => h2 S Q) δ).2.2
  simp only [e1]
  have h3 := (bern_of_erase_eq hx (φ := fun S => δ * bern δ univ (fun Q => ψ S Q))
    (fun S => by simp only [h1]) s).2.1
  rw [h3, bern_const_mul]
  ring

theorem bern_sum_max_grad_sub_le {f g : Finset α → ℝ} (hf : Submodular f) (hg : Submodular g)
    (hgf : ∀ S, g S ≤ f S) {s δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) :
    δ * (1 - s) * ∑ x, bern s univ (fun S => max (grad g x S - grad f x S) 0) ≤
      bern s univ (fun S => f S - g S) + δ * (1 - s) *
        ∑ x, (bern s univ (grad g x) - bern (δ + (1 - δ) * s) univ (grad g x)) := by
  have key : bern s univ (fun S => bern δ univ (fun Q =>
        ∑ x ∈ Q \ S, max (grad g x S - grad f x S) 0)) ≤
      bern s univ (fun S => bern δ univ (fun Q =>
        (f S - g S) + ∑ x ∈ Q \ S, (grad g x S - grad g x (S ∪ Q)))) :=
    bern_mono hs0 hs1 fun S _ => bern_mono hδ0 hδ1 fun Q _ => sum_max_grad_sub_le hf hg hgf S Q
  have hL : bern s univ (fun S => bern δ univ (fun Q =>
        ∑ x ∈ Q \ S, max (grad g x S - grad f x S) 0)) =
      δ * (1 - s) * ∑ x, bern s univ (fun S => max (grad g x S - grad f x S) 0) := by
    rw [bern_bern_sum_sdiff (fun x S _ => max (grad g x S - grad f x S) 0), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [bern_bern_ite_sdiff (ψ := fun S _ => max (grad g x S - grad f x S) 0)
      (fun S Q => by simp only [grad_erase]) (fun S Q => rfl)]
    simp only [bern_const]
  have hR : bern s univ (fun S => bern δ univ (fun Q =>
        (f S - g S) + ∑ x ∈ Q \ S, (grad g x S - grad g x (S ∪ Q)))) =
      bern s univ (fun S => f S - g S) + δ * (1 - s) *
        ∑ x, (bern s univ (grad g x) - bern (δ + (1 - δ) * s) univ (grad g x)) := by
    simp only [bern_add, bern_const]
    rw [bern_bern_sum_sdiff (fun x S Q => grad g x S - grad g x (S ∪ Q)), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [bern_bern_ite_sdiff (ψ := fun S Q => grad g x S - grad g x (S ∪ Q))
      (fun S Q => by simp only [grad_erase, grad_union_erase_left])
      (fun S Q => by simp only [grad_union_erase_right])]
    congr 1
    simp only [bern_sub, bern_const]
    rw [bern_union s δ univ (grad g x), show s + δ - s * δ = δ + (1 - δ) * s by ring]
  rw [hL, hR] at key
  exact key

theorem integral_grad_diff_le [Nonempty α] {f g : Finset α → ℝ} (hf : Submodular f)
    (hfm : Monotone f) (hg : Submodular g) (hgf : ∀ S, g S ≤ f S)
    (hg0 : ∀ x S, 0 ≤ grad g x S) (hg1 : ∀ x S, grad g x S ≤ 1) {η δ : ℝ} (hη : 0 < η)
    (hη1 : η < 1) (hδ : 0 < δ) (hδη : δ ≤ 1 - η) :
    ∫ s in (0 : ℝ)..1, (∑ x, bern s univ (fun S => |grad f x S - grad g x S|)) /
        Fintype.card α ≤
      ((f univ - g univ) - (f ∅ - g ∅)) / Fintype.card α + 2 * η + 2 * δ +
        2 / (δ * η) * ∫ s in (0 : ℝ)..1, bern s univ (fun S => f S - g S) / Fintype.card α := by
  have hM : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hδ1 : δ < 1 := by linarith
  have hcpos : 0 < δ * η := mul_pos hδ hη
  have hf0 : ∀ x S, 0 ≤ grad f x S := fun x S =>
    sub_nonneg.mpr (hfm fun a ha => Finset.mem_insert_of_mem (Finset.mem_of_mem_erase ha))
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, ∀ s, H s =
      (∑ x, bern s univ (fun S => max (grad g x S - grad f x S) 0)) / Fintype.card α :=
    ⟨fun s => (∑ x, bern s univ (fun S => max (grad g x S - grad f x S) 0)) / Fintype.card α,
      fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, ∀ s, A s = bern s univ (fun S => f S - g S) / Fintype.card α :=
    ⟨fun s => bern s univ (fun S => f S - g S) / Fintype.card α, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, ∀ u, b u = (∑ x, bern u univ (grad g x)) / Fintype.card α :=
    ⟨fun u => (∑ x, bern u univ (grad g x)) / Fintype.card α, fun _ => rfl⟩
  have hHc : Continuous H := by
    rw [show H = _ from funext hH]
    exact (continuous_finsetSum _ fun x _ => continuous_bern univ _).div_const _
  have hAc : Continuous A := by
    rw [show A = _ from funext hA]
    exact (continuous_bern univ _).div_const _
  have hbc : Continuous b := by
    rw [show b = _ from funext hb]
    exact (continuous_finsetSum _ fun x _ => continuous_bern univ _).div_const _
  have hbs : Continuous fun s => b (δ + (1 - δ) * s) :=
    hbc.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hA0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ A s := fun s hs => by
    rw [hA]
    exact div_nonneg (bern_nonneg hs.1 hs.2 fun S _ => sub_nonneg.mpr (hgf S)) hM.le
  have hb0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b u := fun u hu => by
    rw [hb]
    exact div_nonneg (Finset.sum_nonneg fun x _ => bern_nonneg hu.1 hu.2 fun S _ => hg0 x S)
      hM.le
  have hb1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, b u ≤ 1 := fun u hu => by
    rw [hb]
    refine div_le_of_le_mul₀ hM.le zero_le_one ?_
    calc ∑ x, bern u univ (grad g x) ≤ ∑ _x : α, (1 : ℝ) := Finset.sum_le_sum fun x _ =>
          (bern_mono hu.1 hu.2 fun S _ => hg1 x S).trans_eq (bern_const u univ 1)
      _ = 1 * Fintype.card α := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hH1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, H s ≤ 1 := fun s hs => by
    rw [hH]
    refine div_le_of_le_mul₀ hM.le zero_le_one ?_
    calc ∑ x, bern s univ (fun S => max (grad g x S - grad f x S) 0) ≤ ∑ _x : α, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => (bern_mono hs.1 hs.2 fun S _ =>
            max_le (by linarith [hg1 x S, hf0 x S]) zero_le_one).trans_eq (bern_const s univ 1)
      _ = 1 * Fintype.card α := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hHle : ∀ s ∈ Set.Icc (0 : ℝ) (1 - η),
      H s ≤ A s / (δ * η) + (b s - b (δ + (1 - δ) * s)) := by
    intro s hs
    have hs1 : s ≤ 1 := by linarith [hs.2]
    have key := bern_sum_max_grad_sub_le hf hg hgf hs.1 hs1 hδ.le hδ1.le
    have hc : δ * η ≤ δ * (1 - s) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hδ.le
    have hkey : δ * (1 - s) * H s ≤ A s + δ * (1 - s) * (b s - b (δ + (1 - δ) * s)) := by
      have e1 : δ * (1 - s) * H s = (δ * (1 - s) *
          ∑ x, bern s univ (fun S => max (grad g x S - grad f x S) 0)) / Fintype.card α := by
        rw [hH]
        ring
      have e2 : A s + δ * (1 - s) * (b s - b (δ + (1 - δ) * s)) =
          (bern s univ (fun S => f S - g S) + δ * (1 - s) *
            ∑ x, (bern s univ (grad g x) - bern (δ + (1 - δ) * s) univ (grad g x))) /
              Fintype.card α := by
        rw [hA, hb, hb, Finset.sum_sub_distrib]
        ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right key hM.le
    have hX : (H s - (b s - b (δ + (1 - δ) * s))) * (δ * η) ≤ A s := by
      rcases le_or_gt (H s - (b s - b (δ + (1 - δ) * s))) 0 with hneg | hpos
      · nlinarith [hA0 s ⟨hs.1, hs1⟩]
      · nlinarith [hkey, hc, hpos]
    have h5 := (le_div_iff₀ hcpos).mpr hX
    linarith
  have hint : ∀ {φ : ℝ → ℝ}, Continuous φ → ∀ a c : ℝ,
      IntervalIntegrable φ MeasureTheory.volume a c := fun hφ a c => hφ.intervalIntegrable a c
  have h1η : (0 : ℝ) ≤ 1 - η := by linarith
  have hHint : ∫ s in (0 : ℝ)..1, H s ≤ η + δ + (∫ s in (0 : ℝ)..1, A s) / (δ * η) := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint hHc 0 (1 - η))
      (hint hHc (1 - η) 1)
    have htail : ∫ s in (1 - η)..1, H s ≤ η := by
      have h := intervalIntegral.integral_mono_on (by linarith : 1 - η ≤ 1) (hint hHc _ _)
        (hint (continuous_const : Continuous fun _ : ℝ => (1 : ℝ)) _ _)
        fun s hs => hH1 s ⟨by linarith [hs.1], hs.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
      linarith
    have hg3 : Continuous fun s => b s - b (δ + (1 - δ) * s) := hbc.sub hbs
    have hg2 : Continuous fun s => A s / (δ * η) + (b s - b (δ + (1 - δ) * s)) :=
      (hAc.div_const _).add hg3
    have hhead := intervalIntegral.integral_mono_on h1η (hint hHc _ _)
      (hint hg2 _ _) hHle
    rw [intervalIntegral.integral_add (hint (hAc.div_const _) _ _) (hint hg3 _ _),
      intervalIntegral.integral_sub (hint hbc _ _) (hint hbs _ _),
      intervalIntegral.integral_div] at hhead
    have hshift : ∫ s in (0 : ℝ)..(1 - η), b (δ + (1 - δ) * s) =
        (1 - δ)⁻¹ * ∫ u in δ..((1 - δ) * (1 - η) + δ), b u := by
      have h := intervalIntegral.integral_comp_mul_add (f := b) (a := 0) (b := 1 - η)
        (by linarith : (1 - δ) ≠ 0) δ
      rw [mul_zero, zero_add, smul_eq_mul] at h
      rw [← h]
      congr 1
      funext s
      rw [add_comm]
    have hc1 : 1 - η ≤ (1 - δ) * (1 - η) + δ := by nlinarith
    have hc2 : (1 - δ) * (1 - η) + δ ≤ 1 := by nlinarith
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint hbc δ (1 - η))
      (hint hbc (1 - η) ((1 - δ) * (1 - η) + δ))
    have hnn1 : 0 ≤ ∫ u in (1 - η)..((1 - δ) * (1 - η) + δ), b u :=
      intervalIntegral.integral_nonneg hc1 fun u hu => hb0 u ⟨by linarith [hu.1], hu.2.trans hc2⟩
    have hnn2 : 0 ≤ ∫ u in δ..(1 - η), b u :=
      intervalIntegral.integral_nonneg hδη fun u hu => hb0 u ⟨by linarith [hu.1],
        by linarith [hu.2]⟩
    have hinv : 1 ≤ (1 - δ)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
    have hge : ∫ u in δ..(1 - η), b u ≤ (1 - δ)⁻¹ * ∫ u in δ..((1 - δ) * (1 - η) + δ), b u := by
      rw [← hsplit2]
      exact (by linarith : ∫ u in δ..(1 - η), b u ≤
        (∫ u in δ..(1 - η), b u) + ∫ u in (1 - η)..((1 - δ) * (1 - η) + δ), b u).trans
          (le_mul_of_one_le_left (by linarith) hinv)
    have hsplit3 := intervalIntegral.integral_add_adjacent_intervals (hint hbc 0 δ)
      (hint hbc δ (1 - η))
    have hδint : ∫ u in (0 : ℝ)..δ, b u ≤ δ := by
      have h := intervalIntegral.integral_mono_on hδ.le (hint hbc _ _)
        (hint (continuous_const : Continuous fun _ : ℝ => (1 : ℝ)) _ _)
        fun u hu => hb1 u ⟨hu.1, by linarith [hu.2]⟩
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
      exact h
    have hsplit4 := intervalIntegral.integral_add_adjacent_intervals (hint hAc 0 (1 - η))
      (hint hAc (1 - η) 1)
    have hnn3 : 0 ≤ ∫ s in (1 - η)..1, A s :=
      intervalIntegral.integral_nonneg (by linarith) fun s hs => hA0 s ⟨by linarith [hs.1], hs.2⟩
    have hAle : (∫ s in (0 : ℝ)..(1 - η), A s) / (δ * η) ≤ (∫ s in (0 : ℝ)..1, A s) / (δ * η) :=
      div_le_div_of_nonneg_right (by linarith) hcpos.le
    rw [hshift] at hhead
    linarith
  have habs : ∀ s, (∑ x, bern s univ (fun S => |grad f x S - grad g x S|)) / Fintype.card α =
      (∑ x, bern s univ (grad (fun S => f S - g S) x)) / Fintype.card α + 2 * H s := by
    intro s
    rw [hH]
    have e : ∀ x, bern s univ (fun S => |grad f x S - grad g x S|) =
        bern s univ (grad (fun S => f S - g S) x) +
          2 * bern s univ (fun S => max (grad g x S - grad f x S) 0) := fun x => by
      rw [← bern_const_mul, ← bern_add]
      refine bern_congr fun S _ => ?_
      have hgr : grad (fun S => f S - g S) x S = grad f x S - grad g x S := by
        simp only [grad]
        ring
      rw [hgr]
      rcases le_or_gt 0 (grad f x S - grad g x S) with h | h
      · rw [abs_of_nonneg h, max_eq_right (by linarith)]
        ring
      · rw [abs_of_neg h, max_eq_left (by linarith)]
        ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hgradc : Continuous fun s =>
      (∑ x, bern s univ (grad (fun S => f S - g S) x)) / Fintype.card α :=
    (continuous_finsetSum _ fun x _ => continuous_bern univ _).div_const _
  have hgrad : ∫ s in (0 : ℝ)..1, (∑ x, bern s univ (grad (fun S => f S - g S) x)) /
      Fintype.card α = ((f univ - g univ) - (f ∅ - g ∅)) / Fintype.card α := by
    rw [intervalIntegral.integral_div, integral_sum_bern_grad, bern_one, bern_zero]
  have hHc2 : Continuous fun s => (2 : ℝ) * H s := continuous_const.mul hHc
  have hAint : ∫ s in (0 : ℝ)..1, A s =
      ∫ s in (0 : ℝ)..1, bern s univ (fun S => f S - g S) / Fintype.card α := by
    simp only [hA]
  calc ∫ s in (0 : ℝ)..1, (∑ x, bern s univ (fun S => |grad f x S - grad g x S|)) /
        Fintype.card α
      = (∫ s in (0 : ℝ)..1, (∑ x, bern s univ (grad (fun S => f S - g S) x)) /
          Fintype.card α) + 2 * ∫ s in (0 : ℝ)..1, H s := by
        simp only [habs]
        rw [intervalIntegral.integral_add (hint hgradc _ _) (hint hHc2 _ _),
          intervalIntegral.integral_const_mul]
    _ ≤ ((f univ - g univ) - (f ∅ - g ∅)) / Fintype.card α + 2 * η + 2 * δ +
        2 / (δ * η) * ∫ s in (0 : ℝ)..1, bern s univ (fun S => f S - g S) / Fintype.card α := by
        rw [hgrad, ← hAint]
        have h2 : 2 / (δ * η) * ∫ s in (0 : ℝ)..1, A s =
            2 * ((∫ s in (0 : ℝ)..1, A s) / (δ * η)) := by ring
        rw [h2]
        linarith

end Averaged

end B0061
