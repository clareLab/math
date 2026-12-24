module

public import B0085.Smoothed

@[expose] public section

namespace B0085

open Matrix Statements B0031.Statements
open scoped ComplexOrder Kronecker

section Coordinates

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} {p q : κ}

theorem fin_subsingleton {m : ℕ} (h : m = 1) : Subsingleton (Fin m) := by
  subst h
  infer_instance

omit [Fintype κ] in
theorem idx_ext (hd : ∀ i, i ≠ p → i ≠ q → d i = 1) {x y : Idx d} (hp : x p = y p)
    (hq : x q = y q) : x = y := by
  funext i
  by_cases h1 : i = p
  · subst h1
    exact hp
  · by_cases h2 : i = q
    · subst h2
      exact hq
    · have := fin_subsingleton (hd i h1 h2)
      exact Subsingleton.elim _ _

omit [Fintype κ] in
theorem idxIn_ext (hd : ∀ i, i ≠ p → i ≠ q → d i = 1) {T : Finset κ} (hp : p ∈ T) (hq : q ∉ T)
    {u v : IdxIn d T} (h : u ⟨p, hp⟩ = v ⟨p, hp⟩) : u = v := by
  funext i
  by_cases h1 : i.1 = p
  · have hi : i = ⟨p, hp⟩ := Subtype.ext h1
    subst hi
    exact h
  · have := fin_subsingleton (hd i.1 h1 fun h2 => hq (h2 ▸ i.2))
    exact Subsingleton.elim _ _

omit [Fintype κ] in
theorem idxOut_ext (hd : ∀ i, i ≠ p → i ≠ q → d i = 1) {T : Finset κ} (hp : p ∈ T) (hq : q ∉ T)
    {u v : IdxOut d T} (h : u ⟨q, hq⟩ = v ⟨q, hq⟩) : u = v := by
  funext i
  by_cases h1 : i.1 = q
  · have hi : i = ⟨q, hq⟩ := Subtype.ext h1
    subst hi
    exact h
  · have := fin_subsingleton (hd i.1 (fun h2 => i.2 (h2 ▸ hp)) h1)
    exact Subsingleton.elim _ _

theorem card_idx (hd : ∀ i, i ≠ p → i ≠ q → d i = 1) (hpq : p ≠ q) :
    Fintype.card (Idx d) = d p * d q := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
  rw [Finset.prod_eq_one fun i hi => hd i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    (Finset.mem_erase.mp hi).1, mul_one]

omit [Fintype κ] in
theorem card_idxIn (hd : ∀ i, i ≠ p → i ≠ q → d i = 1) {T : Finset κ} (hp : p ∈ T)
    (hq : q ∉ T) : Fintype.card (IdxIn d T) = d p := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_eq_single (⟨p, hp⟩ : {i // i ∈ T})]
  · intro i _ hi
    exact hd i.1 (fun h => hi (Subtype.ext h)) fun h => hq (h ▸ i.2)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem card_idxOut (hd : ∀ i, i ≠ p → i ≠ q → d i = 1) {T : Finset κ} (hp : p ∈ T)
    (hq : q ∉ T) : Fintype.card (IdxOut d T) = d q := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_eq_single (⟨q, hq⟩ : {i // i ∉ T})]
  · intro i _ hi
    exact hd i.1 (fun h => i.2 (h ▸ hp)) fun h => hi (Subtype.ext h)
  · intro h
    exact absurd (Finset.mem_univ _) h

noncomputable def idxEquiv (hd : ∀ i, i ≠ p → i ≠ q → d i = 1) (hpq : p ≠ q) :
    Idx d ≃ Fin (d p) × Fin (d q) :=
  Equiv.ofBijective (fun x => (x p, x q)) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ hxy => idx_ext hd (Prod.mk.inj hxy).1 (Prod.mk.inj hxy).2, by
      rw [card_idx hd hpq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]⟩)

noncomputable def idxInEquiv (hd : ∀ i, i ≠ p → i ≠ q → d i = 1) {T : Finset κ} (hp : p ∈ T)
    (hq : q ∉ T) : IdxIn d T ≃ Fin (d p) :=
  Equiv.ofBijective (fun u => u ⟨p, hp⟩) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => idxIn_ext hd hp hq h, by rw [card_idxIn hd hp hq, Fintype.card_fin]⟩)

noncomputable def idxOutEquiv (hd : ∀ i, i ≠ p → i ≠ q → d i = 1) {T : Finset κ} (hp : p ∈ T)
    (hq : q ∉ T) : IdxOut d T ≃ Fin (d q) :=
  Equiv.ofBijective (fun u => u ⟨q, hq⟩) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => idxOut_ext hd hp hq h, by rw [card_idxOut hd hp hq, Fintype.card_fin]⟩)

end Coordinates

section Embedding

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} {b c : κ}

def embedDim (N : ℕ) (b c : κ) (i : κ) : ℕ := (if i = b then N else 1) * (if i = c then N else 1)

omit [Fintype κ] in
theorem embedDim_left (N : ℕ) (hbc : b ≠ c) : embedDim N b c b = N := by
  simp [embedDim, hbc]

omit [Fintype κ] in
theorem embedDim_right (N : ℕ) (hbc : b ≠ c) : embedDim N b c c = N := by
  simp [embedDim, hbc.symm]

omit [Fintype κ] in
theorem embedDim_other (N : ℕ) : ∀ i, i ≠ b → i ≠ c → embedDim N b c i = 1 := by
  intro i hb hc
  simp [embedDim, hb, hc]

omit [Fintype κ] in
theorem embedDim_other' (N : ℕ) : ∀ i, i ≠ c → i ≠ b → embedDim N b c i = 1 :=
  fun i hc hb => embedDim_other N i hb hc

def bitsEquiv {m : ℕ} (h : m = 2 ^ n) : Fin m ≃ Bits n :=
  (finCongr h).trans finFunctionFinEquiv.symm

noncomputable def embedEquiv (hbc : b ≠ c) :
    Fin (2 ^ n) × Idx (embedDim (2 ^ n) b c) ≃ BitTriple n :=
  Equiv.prodCongr (bitsEquiv rfl) ((idxEquiv (embedDim_other (2 ^ n)) hbc).trans
    (Equiv.prodCongr (bitsEquiv (embedDim_left _ hbc)) (bitsEquiv (embedDim_right _ hbc))))

theorem embedEquiv_apply (hbc : b ≠ c) (a : Fin (2 ^ n)) (x : Idx (embedDim (2 ^ n) b c)) :
    embedEquiv hbc (a, x) = (bitsEquiv rfl a, (bitsEquiv (embedDim_left _ hbc) (x b),
      bitsEquiv (embedDim_right _ hbc) (x c))) :=
  rfl

theorem marginalOn_embed_left (hbc : b ≠ c) {T : Finset κ} (hb : b ∈ T) (hc : c ∉ T)
    (X : Matrix (BitTriple n) (BitTriple n) ℂ) :
    marginalOn T (X.submatrix (embedEquiv hbc) (embedEquiv hbc)) =
      (marginalAB X).submatrix
        (Equiv.prodCongr (bitsEquiv rfl) ((idxInEquiv (embedDim_other (2 ^ n)) hb hc).trans
          (bitsEquiv (embedDim_left _ hbc))))
        (Equiv.prodCongr (bitsEquiv rfl) ((idxInEquiv (embedDim_other (2 ^ n)) hb hc).trans
          (bitsEquiv (embedDim_left _ hbc)))) := by
  ext x y
  simp only [marginalOn, marginalAB, Matrix.submatrix_apply]
  refine Fintype.sum_equiv ((idxOutEquiv (embedDim_other (2 ^ n)) hb hc).trans
    (bitsEquiv (embedDim_right _ hbc))) _ _ fun v => ?_
  simp [embedEquiv_apply, join, hb, hc, idxInEquiv, idxOutEquiv]

theorem marginalOn_embed_right (hbc : b ≠ c) {T : Finset κ} (hc : c ∈ T) (hb : b ∉ T)
    (X : Matrix (BitTriple n) (BitTriple n) ℂ) :
    marginalOn T (X.submatrix (embedEquiv hbc) (embedEquiv hbc)) =
      (marginalAC X).submatrix
        (Equiv.prodCongr (bitsEquiv rfl) ((idxInEquiv (embedDim_other' (2 ^ n)) hc hb).trans
          (bitsEquiv (embedDim_right _ hbc))))
        (Equiv.prodCongr (bitsEquiv rfl) ((idxInEquiv (embedDim_other' (2 ^ n)) hc hb).trans
          (bitsEquiv (embedDim_right _ hbc)))) := by
  ext x y
  simp only [marginalOn, marginalAC, Matrix.submatrix_apply]
  refine Fintype.sum_equiv ((idxOutEquiv (embedDim_other' (2 ^ n)) hc hb).trans
    (bitsEquiv (embedDim_left _ hbc))) _ _ fun v => ?_
  simp [embedEquiv_apply, join, hb, hc, idxInEquiv, idxOutEquiv]

end Embedding

end B0085
