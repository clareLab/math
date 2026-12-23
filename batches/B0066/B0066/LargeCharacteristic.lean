module

public import B0066.Diagonal
public import B0066.Factorization
public import B0066.Multilinear

@[expose] public section

namespace B0066

open Finset Function B0055 B0055.Statements

theorem twentyFour_ne_zero (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : (24 : ZMod p) ≠ 0 := by
  intro h
  have hpp : p.Prime := Fact.out
  have hd : p ∣ 2 * 2 * 2 * 3 := (ZMod.natCast_eq_zero_iff 24 p).1 (by exact_mod_cast h)
  have h2 : ¬p ∣ 2 := fun hd2 => by
    have := Nat.le_of_dvd two_pos hd2
    omega
  have h3 : ¬p ∣ 3 := fun hd3 => by
    have := Nat.le_of_dvd three_pos hd3
    omega
  simp only [hpp.dvd_mul, h2, h3, or_self] at hd

theorem exists_factors_large_char (p n R : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (P : (Fin n → ZMod p) → UnitAddCircle) (T : (Fin 4 → Fin n → ZMod p) → ZMod p)
    (hT : PartitionRankLE T R)
    (hPT : ∀ h x, cubeDiff P h x = ZMod.toAddCircle (T h)) :
    ∃ (m : ℕ) (Q : Fin m → (Fin n → ZMod p) → UnitAddCircle)
      (F : (Fin m → UnitAddCircle) → UnitAddCircle),
      3 * m ≤ 31 * R + 3 ∧ (∀ i, IsNonclassicalPoly 3 (Q i)) ∧ ∀ x, P x = F fun i => Q i x := by
  classical
  obtain ⟨A, a, b, hAne, hTdec⟩ := hT
  obtain ⟨M, rfl, hM⟩ := exists_multilinearMap_of_cubeDiff hPT
  have h24 := twentyFour_ne_zero p hp
  let F₀ : (Fin n → ZMod p) → ZMod p := fun y => (24 : ZMod p)⁻¹ * M fun _ => y
  have hF₀ : ∀ h x, cubeDiff F₀ h x = M h := by
    intro h x
    show cubeDiff (fun y => (24 : ZMod p)⁻¹ * M fun _ => y) h x = M h
    rw [cubeDiff_mul_left, cubeDiff_diagonal_symm M hM h x, ← mul_assoc, inv_mul_cancel₀ h24,
      one_mul]
  let G : (Fin n → ZMod p) → UnitAddCircle := fun x => P x - ZMod.toAddCircle (F₀ x)
  have hG : IsNonclassicalPoly 3 G := by
    intro h x
    have e2 : cubeDiff (fun y => ZMod.toAddCircle (F₀ y)) h x = ZMod.toAddCircle (M h) :=
      (cubeDiff_comp_addMonoidHom ZMod.toAddCircle F₀ h x).trans
        (congrArg ZMod.toAddCircle (hF₀ h x))
    show cubeDiff (fun y => P y - ZMod.toAddCircle (F₀ y)) h x = 0
    rw [cubeDiff_sub, hPT, e2, sub_self]
  let Q : Unit ⊕ Fin R ⊕ Fin R → (Fin n → ZMod p) → UnitAddCircle :=
    Sum.elim (fun _ => G) (Sum.elim (fun j y => ZMod.toAddCircle (a j fun _ => y))
      (fun j y => ZMod.toAddCircle (b j fun _ => y)))
  have hdeg : ∀ i, IsNonclassicalPoly 3 (Q i) := by
    rintro (_ | j | j)
    · exact hG
    · have hc := card_compl (A j)
      have h1 := (hAne j).2.card_pos
      simp only [Fintype.card_fin] at hc
      refine (isNonclassicalPoly_diagonal (a j) ZMod.toAddCircle).mono ?_
      rw [Fintype.card_coe]
      omega
    · have hc := card_compl (A j)
      have h1 := (hAne j).1.card_pos
      simp only [Fintype.card_fin] at hc
      refine (isNonclassicalPoly_diagonal (b j) ZMod.toAddCircle).mono ?_
      rw [Fintype.card_coe]
      omega
  have hdet : ∀ x x', (∀ i, Q i x = Q i x') → P x = P x' := by
    intro x x' hxx
    have hGx : G x = G x' := hxx (Sum.inl ())
    have ha : ∀ j, a j (fun _ => x) = a j (fun _ => x') := fun j =>
      ZMod.toAddCircle_injective p (hxx (Sum.inr (Sum.inl j)))
    have hb : ∀ j, b j (fun _ => x) = b j (fun _ => x') := fun j =>
      ZMod.toAddCircle_injective p (hxx (Sum.inr (Sum.inr j)))
    have e : ∀ y, P y = G y + ZMod.toAddCircle ((24 : ZMod p)⁻¹ *
        ∑ j, a j (fun _ => y) * b j (fun _ => y)) := fun y => by
      rw [← hTdec (fun _ => y)]
      exact (sub_add_cancel _ _).symm
    rw [e x, e x', hGx]
    simp only [ha, hb]
  obtain ⟨Q', Fc, hQ', hPF⟩ := exists_function_of_factors Q P hdet
  refine ⟨_, Q', Fc, ?_, fun i => ?_, hPF⟩
  · have hcard : Fintype.card (Unit ⊕ Fin R ⊕ Fin R) = 1 + (R + R) := by
      simp [Fintype.card_sum]
    rw [hcard]
    omega
  · obtain ⟨j, hj⟩ := hQ' i
    rw [hj]
    exact hdeg j

end B0066
