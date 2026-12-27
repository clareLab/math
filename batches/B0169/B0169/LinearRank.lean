module

public import B0169.LinearStructure
public import B0169.Telescoping

@[expose] public section

namespace B0169

open Finset Function B0055 B0055.Statements B0169.FixedLength

open scoped Classical

theorem mul_succ_add_le (c q N : ℕ) : q * (c * (N + 1)) + 1 ≤ (q * c + 1) * (N + 1) := by
  rw [add_mul, one_mul, mul_assoc]
  omega

theorem linear_step_bound (c q b N : ℕ) :
    c * (N + q * (b * (q * (c * (N + 1)) + 1)) + 1) ≤
      c * ((1 + q * (b * (q * c + 1))) * (N + 1)) := by
  refine Nat.mul_le_mul_left _ ?_
  have h := Nat.mul_le_mul_left q (Nat.mul_le_mul_left b (mul_succ_add_le c q N))
  calc N + q * (b * (q * (c * (N + 1)) + 1)) + 1
      ≤ (N + 1) + q * (b * ((q * c + 1) * (N + 1))) := by omega
    _ = (1 + q * (b * (q * c + 1))) * (N + 1) := by ring

theorem linear_structure_bound_left (c q a b N : ℕ) :
    c * (N + 1) + a * (q * (c * (N + 1)) + 1) + c * (N + q * (b * (q * (c * (N + 1)) + 1)) + 1)
      ≤ (c + (a * (q * c + 1) + c * (1 + q * (b * (q * c + 1))))) * (N + 1) := by
  calc c * (N + 1) + a * (q * (c * (N + 1)) + 1) +
        c * (N + q * (b * (q * (c * (N + 1)) + 1)) + 1)
      ≤ c * (N + 1) + a * ((q * c + 1) * (N + 1)) +
        c * ((1 + q * (b * (q * c + 1))) * (N + 1)) :=
        Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (mul_succ_add_le c q N)) _)
          (linear_step_bound c q b N)
    _ = (c + (a * (q * c + 1) + c * (1 + q * (b * (q * c + 1))))) * (N + 1) := by ring

theorem linear_structure_bound_right (c q b N : ℕ) :
    b * (q * (c * (N + 1)) + 1) + c * (N + q * (b * (q * (c * (N + 1)) + 1)) + 1)
      ≤ (b * (q * c + 1) + c * (1 + q * (b * (q * c + 1)))) * (N + 1) := by
  calc b * (q * (c * (N + 1)) + 1) + c * (N + q * (b * (q * (c * (N + 1)) + 1)) + 1)
      ≤ b * ((q * c + 1) * (N + 1)) + c * ((1 + q * (b * (q * c + 1))) * (N + 1)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (mul_succ_add_le c q N))
          (linear_step_bound c q b N)
    _ = (b * (q * c + 1) + c * (1 + q * (b * (q * c + 1)))) * (N + 1) := by ring

theorem exists_linear_structureBound {d c : ℕ}
    (hH : ∀ e, 2 ≤ e → e ≤ d + 1 → SymmetrisedProductsBound e (fun r => c * (r + 1))) :
    ∀ D, 1 ≤ D → D ≤ d + 1 →
      ∃ α β : ℕ, StructureBound D (fun N => α * (N + 1)) (fun N => β * (N + 1)) := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro hD1 hDd
    rcases Nat.lt_or_ge D 2 with hD | hD
    · obtain rfl : D = 1 := by omega
      exact ⟨0, 0, structureBound_one.mono (fun _ => Nat.zero_le _) fun _ => Nat.zero_le _⟩
    have hex : ∀ e, e < D → 1 ≤ e →
        ∃ α β : ℕ, StructureBound e (fun N => α * (N + 1)) (fun N => β * (N + 1)) :=
      fun e he he1 => ih e he he1 (by omega)
    choose! α β hαβ using hex
    have hf : Monotone fun r => c * (r + 1) := fun a b hab => Nat.mul_le_mul_left _ (by omega)
    refine ⟨c + ∑ e ∈ range D, (α e * (2 ^ D * c + 1) +
        c * (1 + 2 ^ D * (β e * (2 ^ D * c + 1)))),
      c + ∑ e ∈ range D, (β e * (2 ^ D * c + 1) + c * (1 + 2 ^ D * (β e * (2 ^ D * c + 1)))),
      structureBound_step hD (hH D hD hDd) hf (a := fun e N => α e * (N + 1))
        (b := fun e N => β e * (N + 1)) (fun e he1 he => hαβ e he he1) _ _
        (fun N => Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
        (fun N => Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
        (fun N e he1 he => ?_) (fun N e he1 he => ?_)⟩
    · refine (linear_structure_bound_left c (2 ^ D) (α e) (β e) N).trans
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left ?_ c))
      exact single_le_sum (f := fun e => α e * (2 ^ D * c + 1) +
        c * (1 + 2 ^ D * (β e * (2 ^ D * c + 1)))) (fun _ _ => Nat.zero_le _) (mem_range.2 he)
    · refine (linear_structure_bound_right c (2 ^ D) (β e) N).trans
        (Nat.mul_le_mul_right _ ((single_le_sum (f := fun e => β e * (2 ^ D * c + 1) +
          c * (1 + 2 ^ D * (β e * (2 ^ D * c + 1)))) (fun _ _ => Nat.zero_le _)
          (mem_range.2 he)).trans (Nat.le_add_left _ c)))

theorem linearRankOfLinearDecompositions : LinearRankOfLinearDecompositions := by
  intro d c hH
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, fun p n R P T hp _ hT hTP => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ι, _, t, -, ht, hTe⟩ :=
      decompOn_of_partitionRankLE hT (Set.univ : Set (Fin n → ZMod p))
    have hι : IsEmpty ι := ⟨fun a => by
      have h1 := (ht a).1.part.card_le
      have h2 := (ht a).2
      rw [card_univ, Fintype.card_fin] at h1
      omega⟩
    have hT0 : ∀ h, T h = 0 := fun h => by
      rw [hTe h fun _ => Set.mem_univ _]
      simp
    refine ⟨0, fun i => i.elim0, fun _ => P 0, by simp, fun i => i.elim0, fun x => ?_⟩
    have h1 : cubeDiff P (Fin.cons x Fin.elim0 : Fin (0 + 1) → Fin n → ZMod p) 0 =
        P (0 + x) - P 0 := by
      rw [cubeDiff_cons, cubeDiff_eq_mixedDiff, univ_eq_empty, mixedDiff_empty]
      rfl
    rw [hTP, hT0, toCircle_zero, zero_add] at h1
    exact sub_eq_zero.1 h1.symm
  obtain ⟨α, β, hS⟩ := exists_linear_structureBound hH (d + 1) (by omega) le_rfl
  refine ⟨2 * ((d + 2) * α + β), fun p n R P T hp hP hT hTP => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · obtain ⟨A, a, b, -, hTe⟩ := hT
    have hT0 : ∀ h, T h = 0 := fun h => by
      rw [hTe h]
      simp
    refine ⟨1, fun _ => P, fun w => w 0, by simp, fun _ h x => ?_, fun x => rfl⟩
    rw [hTP, hT0, toCircle_zero]
  have hTd := decompOn_of_partitionRankLE hT (Set.univ : Set (Fin n → ZMod p))
  obtain ⟨L, Φ, Lo, hL, hk, hΦ, hLo, hPx⟩ := hS p n P T R hP hTP hTd
  have hL' : L.card ≤ α * (R + 1) := hL
  have hk' : Φ.k ≤ β * (R + 1) := hk
  obtain ⟨m, F₀, F, hm, hF₀, hF⟩ :=
    exists_function_of_kernel_decomposition (by omega) P hP L Φ Lo hΦ hLo hPx
  refine ⟨m, F₀, F, ?_, fun i => by simpa using hF₀ i, hF⟩
  have h1 : L.card * (d + 1 + 1) ≤ α * (2 * R) * (d + 1 + 1) :=
    Nat.mul_le_mul_right _ (hL'.trans (Nat.mul_le_mul_left _ (by omega)))
  have h2 : Φ.k ≤ β * (2 * R) := hk'.trans (Nat.mul_le_mul_left _ (by omega))
  calc m ≤ L.card * (d + 1 + 1) + 1 + Φ.k := hm
    _ ≤ α * (2 * R) * (d + 1 + 1) + 1 + β * (2 * R) :=
      Nat.add_le_add (Nat.add_le_add_right h1 1) h2
    _ = 2 * ((d + 2) * α + β) * R + 1 := by ring

end B0169
