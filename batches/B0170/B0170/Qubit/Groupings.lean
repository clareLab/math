module

public import B0047.Five.Main
public import B0170.Qubit.Interior
public import B0170.Qubit.RobustBoundary

@[expose] public section

namespace B0170

open B0047

theorem robustNat_compl : ∀ U : Finset Site5, robustNat Uᶜ = robustNat U := by
  decide +kernel

theorem robustNat_empty : robustNat ∅ = 0 := by
  decide +kernel

def partyIndex : Party5 ≃ Fin 6 where
  toFun
    | .A => 0
    | .B => 1
    | .C => 2
    | .D => 3
    | .E => 4
    | .F => 5
  invFun := ![.A, .B, .C, .D, .E, .F]
  left_inv p := by cases p <;> rfl
  right_inv k := by fin_cases k <;> rfl

theorem sum_party5 (f : Party5 → ℕ) : ∑ p, f p = f .A + f .B + f .C + f .D + f .E + f .F := by
  rw [show (Finset.univ : Finset Party5) = {.A, .B, .C, .D, .E, .F} from rfl]
  simp [Finset.sum_insert]
  ring

theorem exists_double_fiber (φ : Site5 → Party5) (hφ : Function.Surjective φ) :
    ∃ p₀ : Party5, ∀ S : Finset Party5,
      (Finset.univ.filter fun v => φ v ∈ S).card = S.card + if p₀ ∈ S then 1 else 0 := by
  set f : Party5 → ℕ := fun p => (Finset.univ.filter fun v => φ v = p).card with hf
  have hsum : ∑ p, f p = 7 := by
    rw [← (show (Finset.univ : Finset Site5).card = 7 by decide),
      Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ) fun x _ => Finset.mem_univ _]
  have hpos : ∀ p, 1 ≤ f p := by
    intro p
    obtain ⟨v, hv⟩ := hφ p
    have : 0 < f p := Finset.card_pos.mpr ⟨v, by simp [hv]⟩
    omega
  have hex : ∃ p₀, ∀ p, f p = if p = p₀ then 2 else 1 := by
    rw [sum_party5] at hsum
    have hA := hpos .A
    have hB := hpos .B
    have hC := hpos .C
    have hD := hpos .D
    have hE := hpos .E
    have hF := hpos .F
    by_cases a2 : f .A = 2
    · refine ⟨.A, fun p => ?_⟩
      cases p <;> simp <;> omega
    by_cases b2 : f .B = 2
    · refine ⟨.B, fun p => ?_⟩
      cases p <;> simp <;> omega
    by_cases c2 : f .C = 2
    · refine ⟨.C, fun p => ?_⟩
      cases p <;> simp <;> omega
    by_cases d2 : f .D = 2
    · refine ⟨.D, fun p => ?_⟩
      cases p <;> simp <;> omega
    by_cases e2 : f .E = 2
    · refine ⟨.E, fun p => ?_⟩
      cases p <;> simp <;> omega
    · refine ⟨.F, fun p => ?_⟩
      cases p <;> simp <;> omega
  obtain ⟨p₀, hp₀⟩ := hex
  refine ⟨p₀, fun S => ?_⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := S) fun x hx => by simpa using hx]
  have e : ∀ p ∈ S, ((Finset.univ.filter fun v => φ v ∈ S).filter fun v => φ v = p).card =
      1 + if p = p₀ then 1 else 0 := by
    intro p hp
    have h1 : ((Finset.univ.filter fun v => φ v ∈ S).filter fun v => φ v = p) =
        Finset.univ.filter fun v => φ v = p := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ hp, h⟩
    rw [h1]
    have := hp₀ p
    simp only [hf] at this
    rw [this]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_ite_eq']

theorem grouped_product (φ : Site5 → Party5) (S : Finset Party5) :
    grouped (bulkBase4 productPlace productState) φ S =
      160 * bulk5 (Finset.univ.filter fun v => φ v ∈ S) +
        RByCard (Finset.univ.filter fun v => φ v ∈ S).card := by
  rw [grouped, bulkBase4_productState_eq, robustNat, bulk5_eq]
  push_cast
  ring

theorem isSymTable_grouped_product (φ : Site5 → Party5) :
    IsSymTable (grouped (bulkBase4 productPlace productState) φ) := by
  refine ⟨?_, fun S => ?_⟩
  · have e : (Finset.univ.filter fun v => φ v ∈ (∅ : Finset Party5)) = ∅ := by
      ext v
      simp
    rw [grouped, e, bulkBase4_productState_eq, robustNat_empty, Nat.cast_zero]
  · have e : (Finset.univ.filter fun v => φ v ∈ Sᶜ) = (Finset.univ.filter fun v => φ v ∈ S)ᶜ := by
      ext v
      simp
    rw [grouped, grouped, e, bulkBase4_productState_eq, bulkBase4_productState_eq, robustNat_compl]

theorem satisfies_of_near_product (φ : Site5 → Party5) (hφ : Function.Surjective φ)
    (t : Finset Party5 → ℝ) (ht : IsSymTable t)
    (hb : ∀ S, |t S - grouped (bulkBase4 productPlace productState) φ S| ≤ 1 / 112) :
    SatisfiesHolographicEntropyInequalities t := by
  obtain ⟨p₀, hp₀⟩ := exists_double_fiber φ hφ
  set g := grouped (bulkBase4 productPlace productState) φ with hg
  have hgs : IsSymTable g := isSymTable_grouped_product φ
  set δ : Finset (Fin 6) → ℝ := fun T =>
    t (Finset.univ.filter fun a => partyIndex a ∈ T) -
      g (Finset.univ.filter fun a => partyIndex a ∈ T) with hδ
  have hδs : IsSymTable δ := by
    refine ⟨?_, fun T => ?_⟩
    · have e : (Finset.univ.filter fun a => partyIndex a ∈ (∅ : Finset (Fin 6))) = ∅ := by
        ext a
        simp
      simp only [hδ, e, ht.1, hgs.1, sub_zero]
    · have e : (Finset.univ.filter fun a => partyIndex a ∈ Tᶜ) =
          (Finset.univ.filter fun a => partyIndex a ∈ T)ᶜ := by
        ext a
        simp
      simp only [hδ, e, ht.2, hgs.2]
  have hδb : ∀ T, |δ T| ≤ 1 / 112 := fun T => hb _
  have hM := (isMinCutTable_interior (partyIndex p₀) δ hδs hδb).pullback partyIndex.symm
  have hpre : ∀ S : Finset Party5, (Finset.univ.filter fun a =>
      partyIndex a ∈ Finset.univ.filter fun k => partyIndex.symm k ∈ S) = S := by
    intro S
    ext a
    simp
  have hcard : ∀ S : Finset Party5, (Finset.univ.filter fun k => partyIndex.symm k ∈ S).card =
      S.card := by
    intro S
    have e : (Finset.univ.filter fun k => partyIndex.symm k ∈ S) =
        S.map partyIndex.toEmbedding := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    rw [e, Finset.card_map]
  have hmem : ∀ S : Finset Party5, (partyIndex p₀ ∈
      Finset.univ.filter fun k => partyIndex.symm k ∈ S) ↔ p₀ ∈ S := by
    intro S
    simp
  have hsplit : t = (160 : ℝ) • (fun S => bulk5 (Finset.univ.filter fun v => φ v ∈ S)) +
      fun S => (interiorTable (partyIndex p₀)
        (Finset.univ.filter fun k => partyIndex.symm k ∈ S) : ℝ) +
        δ (Finset.univ.filter fun k => partyIndex.symm k ∈ S) := by
    funext S
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hδ, hpre, interiorTable]
    rw [hcard]
    simp only [hmem]
    have := grouped_product φ S
    rw [hp₀ S] at this
    rw [hg, this]
    ring
  intro F hF
  rw [hsplit, hF.1.map_add, hF.1.map_smul, smul_eq_mul]
  have h1 : 0 ≤ F fun S => bulk5 (Finset.univ.filter fun v => φ v ∈ S) := five_grouping φ F hF
  have h2 : 0 ≤ F fun S => (interiorTable (partyIndex p₀)
      (Finset.univ.filter fun k => partyIndex.symm k ∈ S) : ℝ) +
      δ (Finset.univ.filter fun k => partyIndex.symm k ∈ S) := hF.2 _ hM
  linarith

end B0170
