module

public import B0136.Decomposition
public import B0136.Statements.Main
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace B0136

open Finset

theorem card_elementaryAbelianGroup : Fintype.card ElementaryAbelianGroup = 8 := by
  change Fintype.card (Fin 3 → ZMod 2) = 8
  simp

def consEquiv (r : ℕ) : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (Fin (r + 1) → ℤ) where
  toFun p := (Fin.cons p.1 p.2 : Fin (r + 1) → ℤ)
  invFun v := (v 0, Fin.tail v)
  map_add' p q := by
    funext i
    cases i using Fin.cases <;> simp
  map_smul' c p := by
    funext i
    cases i using Fin.cases <;> simp
  left_inv p := by simp
  right_inv v := by simp

def residues {r : ℕ} (h : ElementaryAbelianGroup → (Fin r → ℤ)) : Fin 3 → Fin r → ZMod 8 :=
  fun j i => (h (generator j) i : ZMod 8)

theorem exists_smul_eight_of_residues {r : ℕ}
    {ρ : Representation ℤ ElementaryAbelianGroup (Fin r → ℤ)} {χ : ElementaryAbelianGroup →* ℤˣ}
    {δ : ElementaryAbelianGroup → (Fin r → ℤ)} (hδ : IsCocycle ρ χ δ)
    (hgen : ∀ j i, (8 : ℤ) ∣ δ (generator j) i) (g : ElementaryAbelianGroup) :
    ∃ w, δ g = (8 : ℤ) • w := by
  have hmul : ∀ x y, (∃ w, δ x = (8 : ℤ) • w) → (∃ w, δ y = (8 : ℤ) • w) →
      ∃ w, δ (x * y) = (8 : ℤ) • w := by
    rintro x y ⟨wx, hx⟩ ⟨wy, hy⟩
    refine ⟨ρ x wy + (χ y : ℤ) • wx, ?_⟩
    rw [hδ x y, hx, hy, map_zsmul, smul_add, smul_comm (χ y : ℤ) (8 : ℤ)]
  have hbase : ∀ (j : Fin 3) (c : ZMod 2),
      ∃ w, δ (Multiplicative.ofAdd (Pi.single j c)) = (8 : ℤ) • w := by
    intro j c
    rcases ofAdd_single_cases j c with h | h
    · rw [h, hδ.apply_one]
      exact ⟨0, by simp⟩
    · rw [h]
      refine ⟨fun i => δ (generator j) i / 8, ?_⟩
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Int.mul_ediv_cancel' (hgen j i)]
  rw [eq_mul_generators g]
  exact hmul _ _ (hmul _ _ (hbase _ _) (hbase _ _)) (hbase _ _)

theorem eq_coboundary_of_residues {r : ℕ}
    {ρ : Representation ℤ ElementaryAbelianGroup (Fin r → ℤ)} {χ : ElementaryAbelianGroup →* ℤˣ}
    {δ : ElementaryAbelianGroup → (Fin r → ℤ)} (hδ : IsCocycle ρ χ δ)
    (hgen : ∀ j i, (8 : ℤ) ∣ δ (generator j) i) :
    ∃ u, ∀ g, δ g = (χ g : ℤ) • u - ρ g u := by
  choose w hw using exists_smul_eight_of_residues hδ hgen
  refine ⟨∑ k, (χ k : ℤ) • w k, fun g => ?_⟩
  have hsq : ∀ k, (χ k : ℤ) * χ k = 1 := character_mul_self χ
  have hU : (∑ k, (χ k : ℤ) • δ k) =
      (χ g : ℤ) • ρ g (∑ k, (χ k : ℤ) • δ k) + (8 * (χ g : ℤ)) • δ g := by
    calc (∑ k, (χ k : ℤ) • δ k) = ∑ k, (χ (g * k) : ℤ) • δ (g * k) :=
          (Equiv.sum_comp (Equiv.mulLeft g) (fun k => (χ k : ℤ) • δ k)).symm
      _ = ∑ k, ((χ g : ℤ) • ρ g ((χ k : ℤ) • δ k) + (χ g : ℤ) • δ g) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [hδ g k, map_mul, Units.val_mul, smul_add, map_zsmul, smul_smul, mul_assoc,
            hsq, mul_one]
      _ = (χ g : ℤ) • ρ g (∑ k, (χ k : ℤ) • δ k) + (8 * (χ g : ℤ)) • δ g := by
          rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum, Finset.sum_const,
            Finset.card_univ, card_elementaryAbelianGroup, ← Nat.cast_smul_eq_nsmul ℤ, mul_smul]
          norm_num
  have hUw : (∑ k, (χ k : ℤ) • δ k) = (8 : ℤ) • ∑ k, (χ k : ℤ) • w k := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hw k, smul_comm]
  apply smul_right_injective (Fin r → ℤ) (by norm_num : (8 : ℤ) ≠ 0)
  simp only
  have e : (χ g : ℤ) * (8 * χ g) = 8 := by linear_combination 8 * hsq g
  have h8 : (8 : ℤ) • δ g =
      (χ g : ℤ) • (∑ k, (χ k : ℤ) • δ k) - ρ g (∑ k, (χ k : ℤ) • δ k) := by
    have h1 := congrArg (fun v => (χ g : ℤ) • v) hU
    simp only [smul_add, smul_smul, e, hsq g, one_smul] at h1
    rw [h1]
    abel
  rw [h8, hUw, map_zsmul, smul_sub, smul_comm (χ g : ℤ) (8 : ℤ)]

theorem blockRepresentation_iso_of_residues {r : ℕ}
    (ρ : Representation ℤ ElementaryAbelianGroup (Fin r → ℤ)) (χ : ElementaryAbelianGroup →* ℤˣ)
    (h h' : ElementaryAbelianGroup → (Fin r → ℤ)) (hh : IsCocycle ρ χ h) (hh' : IsCocycle ρ χ h')
    (hres : residues h = residues h') :
    RepresentationIso (blockRepresentation ρ χ h hh) (blockRepresentation ρ χ h' hh') := by
  have hgen : ∀ j i, (8 : ℤ) ∣ (h' - h) (generator j) i := by
    intro j i
    have := congrFun (congrFun hres j) i
    simp only [residues] at this
    have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).1 this
    simpa using h2
  obtain ⟨u, hu⟩ := eq_coboundary_of_residues (hh.sub hh') hgen
  refine blockRepresentation_iso_of_coboundary ρ χ h h' hh hh' u fun g => ?_
  rw [← hu g, Pi.sub_apply, add_sub_cancel]

open Classical in
noncomputable def chosenRepresentation {r : ℕ} (l : Space)
    (ρ : Representation ℤ ElementaryAbelianGroup (Fin r → ℤ)) (d : Fin 3 → Fin r → ZMod 8) :
    Representation ℤ ElementaryAbelianGroup (Fin (r + 1) → ℤ) :=
  if hd : ∃ h, ∃ _ : IsCocycle ρ (character l) h, residues h = d then
    transportRepresentation (consEquiv r)
      (blockRepresentation ρ (character l) (Classical.choose hd)
        (Classical.choose (Classical.choose_spec hd)))
  else 1

open Classical in
noncomputable def representatives :
    (r : ℕ) → Finset (Representation ℤ ElementaryAbelianGroup (Fin r → ℤ))
  | 0 => {1}
  | r + 1 => ((univ : Finset Space) ×ˢ (representatives r) ×ˢ
      (univ : Finset (Fin 3 → Fin r → ZMod 8))).image
        fun x => chosenRepresentation x.1 x.2.1 x.2.2

theorem half_succ_mul (r : ℕ) : (r + 1) * r / 2 = r * (r - 1) / 2 + r := by
  rcases r with _ | m
  · rfl
  · have : (m + 1 + 1) * (m + 1) = (m + 1) * (m + 1 - 1) + (m + 1) * 2 := by
      simp only [Nat.add_sub_cancel]
      ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num)]

theorem card_representatives :
    ∀ r, (representatives r).card ≤ 8 ^ (r + 3 * (r * (r - 1) / 2))
  | 0 => by simp [representatives]
  | r + 1 => by
    classical
    have ih := card_representatives r
    have hc : Fintype.card (Fin 3 → Fin r → ZMod 8) = (8 ^ r) ^ 3 := by simp
    calc (representatives (r + 1)).card
        ≤ ((univ : Finset Space) ×ˢ (representatives r) ×ˢ
            (univ : Finset (Fin 3 → Fin r → ZMod 8))).card := by
          exact Finset.card_image_le
      _ = 8 * (representatives r).card * (8 ^ r) ^ 3 := by
          rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ, hc]
          have : Fintype.card Space = 8 := by simp [Fintype.card_prod]
          rw [this]
          ring
      _ ≤ 8 * 8 ^ (r + 3 * (r * (r - 1) / 2)) * (8 ^ r) ^ 3 := by
          gcongr
      _ = 8 ^ (r + 1 + 3 * ((r + 1) * (r + 1 - 1) / 2)) := by
          rw [Nat.add_sub_cancel, half_succ_mul, ← pow_mul, ← pow_succ', ← pow_add]
          congr 1
          ring

theorem exists_representative :
    ∀ (r : ℕ) (ρ : Representation ℤ ElementaryAbelianGroup (Fin r → ℤ)),
      ∃ ρ₀ ∈ representatives r, RepresentationIso ρ ρ₀
  | 0, ρ => ⟨1, by simp [representatives],
      ⟨LinearEquiv.refl ℤ _, fun g v => Subsingleton.elim _ _⟩⟩
  | r + 1, ρ => by
    classical
    obtain ⟨l, ρ', h, hh, hiso⟩ := exists_block_decomposition ρ
    obtain ⟨ρ'', hmem, Q, hQ⟩ := exists_representative r ρ'
    have hh' : IsCocycle ρ'' (character l) (fun g => Q (h g)) := hh.map Q hQ
    have hd : ∃ h₀, ∃ _ : IsCocycle ρ'' (character l) h₀,
        residues h₀ = residues (fun g => Q (h g)) := ⟨_, hh', rfl⟩
    refine ⟨chosenRepresentation l ρ'' (residues fun g => Q (h g)), ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨(l, ρ'', residues fun g => Q (h g)),
        Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨hmem, Finset.mem_univ _⟩⟩,
        rfl⟩
    · rw [chosenRepresentation, dite_eq_left hd]
      have hres := Classical.choose_spec (Classical.choose_spec hd)
      refine hiso.trans ((blockRepresentation_iso_map Q hQ _ h hh).trans
        ((blockRepresentation_iso_of_residues ρ'' (character l) _ _ hh' _ hres.symm).trans
          (representationIso_transport (consEquiv r) _)))

theorem integralRepresentationsOfElementaryAbelianGroup :
    ∀ (r K : ℕ) (ρ : Fin K → Representation ℤ (Multiplicative (Fin 3 → ZMod 2)) (Fin r → ℤ)),
      (∀ i j, (∃ e : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ), ∀ g x, e (ρ i g x) = ρ j g (e x)) → i = j) →
      K ≤ 8 ^ (r + 3 * (r * (r - 1) / 2)) := by
  intro r K ρ hρ
  choose ρ₀ hmem hiso using fun i => exists_representative r (ρ i)
  have hinj : Function.Injective ρ₀ := by
    intro i j hij
    apply hρ i j
    exact (hiso i).trans (by rw [hij]; exact (hiso j).symm)
  calc K = (univ : Finset (Fin K)).card := by simp
    _ ≤ (representatives r).card :=
        Finset.card_le_card_of_injOn ρ₀ (by intro i _; exact hmem i) hinj.injOn
    _ ≤ _ := card_representatives r

end B0136
