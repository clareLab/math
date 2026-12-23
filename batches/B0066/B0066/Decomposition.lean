module

public import B0066.Elimination
public import B0066.SymmetricFlattening

@[expose] public section

namespace B0066

open Finset Function

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

local notation "τs" => (![1, 0, 2, 3] : Fin 4 → Fin 4)

local notation "τr" => (![1, 2, 3, 0] : Fin 4 → Fin 4)

theorem vecCons_comp_swap {α : Type*} (x y z w : α) :
    ![x, y, z, w] ∘ τs = ![y, x, z, w] := by
  funext i
  fin_cases i <;> rfl

theorem vecCons_comp_rotate {α : Type*} (x y z w : α) :
    ![x, y, z, w] ∘ τr = ![y, z, w, x] := by
  funext i
  fin_cases i <;> rfl

theorem vecCons_eta {α : Type*} (h : Fin 4 → α) : ![h 0, h 1, h 2, h 3] = h := by
  funext i
  fin_cases i <;> rfl

theorem exists_equivariant_kernel (W : Submodule K V) (T A B C : (Fin 4 → V) → K) (a b c m : ℕ)
    (hA : FlatteningRankLE W 0 A a) (hB : FlatteningRankLE W 1 B b)
    (hC : FlatteningRankLE W 2 C c)
    (hT : ∀ h : Fin 4 → V, (∀ i, h i ∈ W) → T h = A h + B h + C h)
    (hs : ∀ h : Fin 4 → V, T (h ∘ τs) = T h)
    (hρ : ∀ h : Fin 4 → V, T (h ∘ τr) = T h)
    (habc : 2 * a ≤ b + c) (hm : a + b + c = m) :
    ∃ (s t : ℕ) (ψ : Fin s → Module.Dual K V) (Bf : Fin t → LinearMap.BilinForm K V)
      (c' : Matrix (Fin t) (Fin t) K),
      3 * s ≤ 10 * m ∧ 3 * t ≤ m ∧ (∀ i x y, Bf i x y = Bf i y x) ∧
      c'.IsSymm ∧ IsUnit c'.det ∧ ∀ h : Fin 4 → V, (∀ i, h i ∈ W ⊓ commonKernel ψ) →
        T h = ∑ i, ∑ j, c' i j * (Bf i (h 0) (h 1) * Bf j (h 2) (h 3) +
          Bf i (h 0) (h 2) * Bf j (h 1) (h 3) + Bf i (h 0) (h 3) * Bf j (h 1) (h 2)) := by
  classical
  have hAs : FlatteningRankLE W 0 (fun h => A (h ∘ τs)) a :=
    hA.comp τs fun F G => ⟨F.flip, G, fun h => by simp [pairingPerm]⟩
  have hCs : FlatteningRankLE W 1 (fun h => C (h ∘ τs)) c :=
    hC.comp τs fun F G => ⟨G, F, fun h => by simp [pairingPerm, mul_comm]⟩
  have hCρ : FlatteningRankLE W 0 (fun h => C (h ∘ τr)) c :=
    hC.comp τr fun F G => ⟨F.flip, G, fun h => by simp [pairingPerm]⟩
  have hBρ : FlatteningRankLE W 1 (fun h => B (h ∘ τr)) b :=
    hB.comp τr fun F G => ⟨G.flip, F, fun h => by simp [pairingPerm, mul_comm]⟩
  have hAρ : FlatteningRankLE W 2 (fun h => A (h ∘ τr)) a :=
    hA.comp τr fun F G => ⟨G.flip, F, fun h => by simp [pairingPerm, mul_comm]⟩
  have hss : ∀ h : Fin 4 → V, (h ∘ τs) ∘ τs = h := fun h => by
    funext i
    fin_cases i <;> rfl
  obtain ⟨s₁, ψ₁, hs₁, hψ₁⟩ := exists_kernel_transposition (a + a + (b + c)) W
    (fun h => A h - A (h ∘ τs)) (fun h => B h - C (h ∘ τs)) (a + a) (b + c) le_rfl
    (hA.sub hAs) (hB.sub hCs) (fun h hh => by
      have h1 := hT h hh
      have h2 := hT (h ∘ τs) fun i => hh _
      have h3 := hs h
      show A h - A (h ∘ τs) + (B h - C (h ∘ τs)) - (B (h ∘ τs) - C ((h ∘ τs) ∘ τs)) = 0
      rw [hss]
      linear_combination h2 - h1 - h3)
  let W₁ := W ⊓ commonKernel ψ₁
  have hW₁ : W₁ ≤ W := inf_le_left
  let X : Fin 3 → (Fin 4 → V) → K :=
    ![fun h => A h - C (h ∘ τr), fun h => B h - B (h ∘ τr), fun h => C h - A (h ∘ τr)]
  let n : Fin 3 → ℕ := ![a + c, b + b, c + a]
  have hX : ∀ k, FlatteningRankLE W₁ k (X k) (n k) := by
    intro k
    fin_cases k
    · exact (hA.sub hCρ).antitone hW₁
    · exact (hB.sub hBρ).antitone hW₁
    · exact (hC.sub hAρ).antitone hW₁
  obtain ⟨s₂, ψ₂, hs₂, hψ₂⟩ := exists_kernel_three_pairings (∑ k, n k) W₁ X n le_rfl hX
    (fun h hh => by
      have hhW : ∀ i, h i ∈ W := fun i => hW₁ (hh i)
      have h1 := hT h hhW
      have h2 := hT (h ∘ τr) fun i => hhW _
      have h3 := hρ h
      rw [Fin.sum_univ_three]
      show A h - C (h ∘ τr) + (B h - B (h ∘ τr)) + (C h - A (h ∘ τr)) = 0
      linear_combination h2 - h1 - h3)
  let V₁ := W₁ ⊓ commonKernel ψ₂
  have hV₁ : V₁ ≤ W := le_trans inf_le_left hW₁
  have hvec : ∀ {x y z w : V}, x ∈ V₁ → y ∈ V₁ → z ∈ V₁ → w ∈ V₁ →
      ∀ i, ![x, y, z, w] i ∈ V₁ := fun hx hy hz hw i => vecCons_mem hx hy hz hw i
  have hvecW₁ : ∀ {x y z w : V}, x ∈ V₁ → y ∈ V₁ → z ∈ V₁ → w ∈ V₁ →
      ∀ i, ![x, y, z, w] i ∈ W₁ := fun hx hy hz hw i =>
        (Submodule.mem_inf.1 (hvec hx hy hz hw i)).1
  have hswap : ∀ {x y z w : V}, x ∈ V₁ → y ∈ V₁ → z ∈ V₁ → w ∈ V₁ →
      A ![x, y, z, w] = A ![y, x, z, w] ∧ B ![x, y, z, w] = C ![y, x, z, w] := by
    intro x y z w hx hy hz hw
    have e1 : A ![x, y, z, w] - A (![x, y, z, w] ∘ τs) = 0 :=
      (hψ₁ ![x, y, z, w] (hvecW₁ hx hy hz hw)).1
    have e2 : B ![x, y, z, w] - C (![x, y, z, w] ∘ τs) = 0 :=
      (hψ₁ ![x, y, z, w] (hvecW₁ hx hy hz hw)).2
    rw [vecCons_comp_swap] at e1 e2
    exact ⟨sub_eq_zero.1 e1, sub_eq_zero.1 e2⟩
  have hrot : ∀ {x y z w : V}, x ∈ V₁ → y ∈ V₁ → z ∈ V₁ → w ∈ V₁ →
      A ![x, y, z, w] = C ![y, z, w, x] ∧ C ![x, y, z, w] = A ![y, z, w, x] := by
    intro x y z w hx hy hz hw
    have e0 : A ![x, y, z, w] - C (![x, y, z, w] ∘ τr) = 0 := hψ₂ _ (hvec hx hy hz hw) 0
    have e2 : C ![x, y, z, w] - A (![x, y, z, w] ∘ τr) = 0 := hψ₂ _ (hvec hx hy hz hw) 2
    rw [vecCons_comp_rotate] at e0 e2
    exact ⟨sub_eq_zero.1 e0, sub_eq_zero.1 e2⟩
  have hpairswap : ∀ {x y z w : V}, x ∈ V₁ → y ∈ V₁ → z ∈ V₁ → w ∈ V₁ →
      A ![z, w, x, y] = A ![x, y, z, w] := fun hx hy hz hw =>
    ((hrot hx hy hz hw).1.trans (hrot hy hz hw hx).2).symm
  have hBA : ∀ {x y z w : V}, x ∈ V₁ → y ∈ V₁ → z ∈ V₁ → w ∈ V₁ →
      B ![x, y, z, w] = A ![x, z, w, y] := fun hx hy hz hw =>
    (hswap hx hy hz hw).2.trans (hrot hy hx hz hw).2
  have hTV : ∀ {x y z w : V}, x ∈ V₁ → y ∈ V₁ → z ∈ V₁ → w ∈ V₁ →
      T ![x, y, z, w] = A ![x, y, z, w] + A ![x, z, w, y] + A ![y, z, w, x] := by
    intro x y z w hx hy hz hw
    rw [hT _ fun i => hV₁ (hvec hx hy hz hw i), hBA hx hy hz hw, (hrot hx hy hz hw).2]
  obtain ⟨ιA, _, FA, GA, hcA, hAFG⟩ := hA
  obtain ⟨ιB, _, FB, GB, hcB, hBFG⟩ := hB
  obtain ⟨ιC, _, FC, GC, hcC, hCFG⟩ := hC
  have hAD : ∀ {x y z w : V}, x ∈ V₁ → y ∈ V₁ → z ∈ V₁ → w ∈ V₁ →
      A ![x, y, z, w] = ∑ i, FA i x y * GA i z w := fun hx hy hz hw =>
    hAFG _ fun i => hV₁ (hvec hx hy hz hw i)
  obtain ⟨t, Bf, c', hBf, hcs, hcu, hdec, hbound⟩ := exists_symmetric_flattening V₁ FA GA
    (fun x hx y hy z hz w hw => by
      rw [← hAD hy hx hz hw, ← hAD hx hy hz hw]
      exact (hswap hx hy hz hw).1.symm)
    (fun x hx y hy z hz w hw => by
      rw [← hAD hz hw hx hy, ← hAD hx hy hz hw]
      exact hpairswap hx hy hz hw)
  have htA : t ≤ a := (hbound ιA FA GA fun _ _ _ _ _ _ _ _ => rfl).trans hcA
  have htB : t ≤ b := by
    refine (hbound ιB FB (fun i => (GB i).flip) fun x hx y hy z hz w hw => ?_).trans hcB
    rw [← hAD hx hy hz hw, ← hBA hx hw hy hz, hBFG _ fun i => hV₁ (hvec hx hw hy hz i),
      pairingSum_one]
    simp
  have htC : t ≤ c := by
    refine (hbound ιC GC (fun i => (FC i).flip) fun x hx y hy z hz w hw => ?_).trans hcC
    rw [← hAD hx hy hz hw, ← (hrot hw hx hy hz).2, hCFG _ fun i => hV₁ (hvec hw hx hy hz i),
      pairingSum_two]
    simp [mul_comm]
  have hs₂' : s₂ ≤ a + c + (b + b) + (c + a) :=
    le_of_le_of_eq hs₂ (by simp [Fin.sum_univ_three, n])
  refine ⟨s₁ + s₂, t, Fin.append ψ₁ ψ₂, Bf, c', by omega, by omega, hBf, hcs, hcu,
    fun h hh => ?_⟩
  have hh' : ∀ i, h i ∈ V₁ := fun i => by
    have := hh i
    rwa [inf_commonKernel_append] at this
  have h0 := hh' 0
  have h1 := hh' 1
  have h2 := hh' 2
  have h3 := hh' 3
  rw [← vecCons_eta h, hTV h0 h1 h2 h3, hAD h0 h1 h2 h3, hAD h0 h2 h3 h1, hAD h1 h2 h3 h0,
    hdec _ h0 _ h1 _ h2 _ h3, hdec _ h0 _ h2 _ h3 _ h1, hdec _ h1 _ h2 _ h3 _ h0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have e3 : ∑ i, ∑ j, c' i j * (Bf i (h 1) (h 2) * Bf j (h 3) (h 0)) =
      ∑ i, ∑ j, c' i j * (Bf i (h 0) (h 3) * Bf j (h 1) (h 2)) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hcs.apply j i, hBf i (h 3) (h 0)]
    ring
  rw [e3, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hBf j (h 3) (h 1)]
  ring

theorem quarticSymmetricDecomposition : Statements.QuarticSymmetricDecomposition := by
  intro K V _ _ _ T r A a b hsym hA hT
  classical
  have hperm : ∀ τ : Fin 4 → Fin 4, Bijective τ → ∀ h : Fin 4 → V, T (h ∘ τ) = T h :=
    fun τ hτ h => hsym (Equiv.ofBijective τ hτ) h
  choose io ψo hψo using fun j (hj : (A j).card ≠ 2) =>
    exists_dual_of_odd_term (hA j) hj (a j) (b j)
  choose kk FF GG hkk using fun j (hj : (A j).card = 2) => exists_pairing_term (A j) hj (a j) (b j)
  let e₁ : Fin (Fintype.card {j // (A j).card ≠ 2}) ≃ {j // (A j).card ≠ 2} :=
    (Fintype.equivFin _).symm
  let ψ₁ : Fin (Fintype.card {j // (A j).card ≠ 2}) → Module.Dual K V := fun t =>
    ψo (e₁ t).1 (e₁ t).2
  let W := commonKernel ψ₁
  have hodd : ∀ h : Fin 4 → V, (∀ i, h i ∈ W) → ∀ j, (A j).card ≠ 2 →
      a j (fun i => h i) * b j (fun i => h i) = 0 := by
    intro h hh j hj
    apply hψo j hj h
    have := mem_commonKernel.1 (hh (io j hj)) (e₁.symm ⟨j, hj⟩)
    simpa [ψ₁] using this
  let kk' : Fin r → Fin 3 := fun j => if hj : (A j).card = 2 then kk j hj else 0
  let Fp : Fin r → LinearMap.BilinForm K V := fun j =>
    if hj : (A j).card = 2 then FF j hj else 0
  let Gp : Fin r → LinearMap.BilinForm K V := fun j =>
    if hj : (A j).card = 2 then GG j hj else 0
  have hkk' : ∀ j, (A j).card = 2 → ∀ h : Fin 4 → V,
      a j (fun i => h i) * b j (fun i => h i) =
        Fp j (h (pairingPerm (kk' j) 0)) (h (pairingPerm (kk' j) 1)) *
          Gp j (h (pairingPerm (kk' j) 2)) (h (pairingPerm (kk' j) 3)) := by
    intro j hj h
    simp only [kk', Fp, Gp, hj, ↓reduceDIte]
    exact hkk j hj h
  let S : Fin 3 → Finset (Fin r) := fun k => univ.filter fun j => (A j).card = 2 ∧ kk' j = k
  let X : Fin 3 → (Fin 4 → V) → K := fun k h =>
    ∑ j ∈ S k, a j (fun i => h i) * b j (fun i => h i)
  have hX : ∀ k, FlatteningRankLE W k (X k) (S k).card := by
    intro k
    refine ⟨{j // j ∈ S k}, inferInstance, fun j => Fp j, fun j => Gp j, by simp,
      fun h _ => ?_⟩
    show ∑ j ∈ S k, _ = _
    rw [pairingSum, ← sum_coe_sort (S k)]
    refine sum_congr rfl fun j _ => ?_
    have hj := (mem_filter.1 j.2).2
    rw [hkk' j hj.1 h, hj.2]
  have hTW : ∀ h : Fin 4 → V, (∀ i, h i ∈ W) → T h = X 0 h + X 1 h + X 2 h := by
    intro h hh
    rw [hT h, ← sum_filter_add_sum_filter_not univ (fun j => (A j).card = 2)]
    have h1 : ∑ j ∈ univ.filter (fun j => ¬(A j).card = 2),
        a j (fun i => h i) * b j (fun i => h i) = 0 :=
      sum_eq_zero fun j hj => hodd h hh j (mem_filter.1 hj).2
    rw [h1, add_zero]
    have hfib := sum_fiberwise_of_maps_to (s := univ.filter fun j => (A j).card = 2)
      (t := univ) (g := kk') (fun _ _ => mem_univ _)
      (fun j => a j (fun i => h i) * b j (fun i => h i))
    rw [← hfib, Fin.sum_univ_three]
    simp only [X, S, filter_filter]
  have hm : (S 0).card + (S 1).card + (S 2).card =
      (univ.filter fun j => (A j).card = 2).card := by
    rw [card_eq_sum_card_fiberwise (s := univ.filter fun j => (A j).card = 2) (f := kk')
      (t := univ) (fun _ _ => mem_univ _), Fin.sum_univ_three]
    simp only [S, filter_filter]
  have hl : Fintype.card {j // (A j).card ≠ 2} = (univ.filter fun j => (A j).card ≠ 2).card :=
    Fintype.card_subtype _
  have key : ∃ (s t : ℕ) (ψ : Fin s → Module.Dual K V) (Bf : Fin t → LinearMap.BilinForm K V)
      (c' : Matrix (Fin t) (Fin t) K),
      3 * s ≤ 10 * ((S 0).card + (S 1).card + (S 2).card) ∧
      3 * t ≤ (S 0).card + (S 1).card + (S 2).card ∧ (∀ i x y, Bf i x y = Bf i y x) ∧
      c'.IsSymm ∧ IsUnit c'.det ∧ ∀ h : Fin 4 → V, (∀ i, h i ∈ W ⊓ commonKernel ψ) →
        T h = ∑ i, ∑ j, c' i j * (Bf i (h 0) (h 1) * Bf j (h 2) (h 3) +
          Bf i (h 0) (h 2) * Bf j (h 1) (h 3) + Bf i (h 0) (h 3) * Bf j (h 1) (h 2)) := by
    have hs := hperm τs (by decide)
    have hρ := hperm τr (by decide)
    by_cases h0 : (S 0).card ≤ (S 1).card ∧ (S 0).card ≤ (S 2).card
    · exact exists_equivariant_kernel W T (X 0) (X 1) (X 2) _ _ _ _ (hX 0) (hX 1) (hX 2) hTW hs hρ
        (by omega) (by omega)
    by_cases h1 : (S 1).card ≤ (S 0).card ∧ (S 1).card ≤ (S 2).card
    · exact exists_equivariant_kernel W T (fun h => X 1 (h ∘ ![0, 2, 1, 3]))
        (fun h => X 0 (h ∘ ![0, 2, 1, 3])) (fun h => X 2 (h ∘ ![0, 2, 1, 3])) _ _ _ _
        ((hX 1).comp _ fun F G => ⟨F, G, fun h => by simp [pairingPerm]⟩)
        ((hX 0).comp _ fun F G => ⟨F, G, fun h => by simp [pairingPerm]⟩)
        ((hX 2).comp _ fun F G => ⟨F, G.flip, fun h => by simp [pairingPerm]⟩)
        (fun h hh => by
          rw [← hperm ![0, 2, 1, 3] (by decide) h, hTW (h ∘ ![0, 2, 1, 3]) fun i => hh _]
          ring)
        hs hρ (by omega) (by omega)
    · exact exists_equivariant_kernel W T (fun h => X 2 (h ∘ ![0, 3, 2, 1]))
        (fun h => X 1 (h ∘ ![0, 3, 2, 1])) (fun h => X 0 (h ∘ ![0, 3, 2, 1])) _ _ _ _
        ((hX 2).comp _ fun F G => ⟨F, G.flip, fun h => by simp [pairingPerm]⟩)
        ((hX 1).comp _ fun F G => ⟨F, G.flip, fun h => by simp [pairingPerm]⟩)
        ((hX 0).comp _ fun F G => ⟨F, G.flip, fun h => by simp [pairingPerm]⟩)
        (fun h hh => by
          rw [← hperm ![0, 3, 2, 1] (by decide) h, hTW (h ∘ ![0, 3, 2, 1]) fun i => hh _]
          ring)
        hs hρ (by omega) (by omega)
  obtain ⟨s, t, ψ, Bf, c', hs, ht, hB, hc1, hc2, hdec⟩ := key
  refine ⟨Fintype.card {j // (A j).card ≠ 2} + s, t, Fin.append ψ₁ ψ, Bf, c', by omega,
    by omega, hB, hc1, hc2, fun h hh => hdec h fun i => ?_⟩
  refine Submodule.mem_inf.2 ⟨mem_commonKernel.2 fun u => ?_, mem_commonKernel.2 fun u => ?_⟩
  · simpa using hh i (Fin.castAdd _ u)
  · simpa using hh i (Fin.natAdd _ u)

end B0066
