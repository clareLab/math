module

public import Mathlib.Algebra.Polynomial.Basis
public import B0078.Bundles.NoSES
public import B0078.Kronecker.Rep

@[expose] public section

open Module Polynomial

namespace B0078

noncomputable section

namespace KMod

variable {U V W U' V' W' : KMod}

def Iso.refl (V : KMod) : Iso V V :=
  ⟨LinearEquiv.refl ℂ _, LinearEquiv.refl ℂ _, fun _ => rfl⟩

def Iso.trans (e : Iso U V) (f : Iso V W) : Iso U W where
  e₀ := e.e₀.trans f.e₀
  e₁ := e.e₁.trans f.e₁
  comm j := LinearMap.ext fun u => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    rw [e.comm_apply, f.comm_apply]

def Iso.sumCongr (e : Iso V V') (f : Iso W W') : Iso (sum V W) (sum V' W') where
  e₀ := e.e₀.prodCongr f.e₀
  e₁ := e.e₁.prodCongr f.e₁
  comm j := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.prodCongr_apply,
      LinearMap.prodMap_apply]
    rw [e.comm_apply, f.comm_apply]

def Iso.copiesCongr (e : Iso V V') : (k : ℕ) → Iso (copies k V) (copies k V')
  | 0 => Iso.refl _
  | k + 1 => (Iso.copiesCongr e k).sumCongr e

lemma exact_conj {A B C A' B' C' : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] [AddCommGroup C] [Module ℂ C] [AddCommGroup A'] [Module ℂ A'] [AddCommGroup B']
    [Module ℂ B'] [AddCommGroup C'] [Module ℂ C'] {i : A →ₗ[ℂ] B} {p : B →ₗ[ℂ] C}
    (h : Function.Exact i p) (e₁ : A ≃ₗ[ℂ] A') (e₂ : B ≃ₗ[ℂ] B') (e₃ : C ≃ₗ[ℂ] C') :
    Function.Exact (⇑e₂ ∘ ⇑i ∘ ⇑e₁.symm) (⇑e₃ ∘ ⇑p ∘ ⇑e₂.symm) := by
  intro y
  simp only [Function.comp_apply, LinearEquiv.map_eq_zero_iff, Set.mem_range]
  rw [h]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e₁ x, by rw [LinearEquiv.symm_apply_apply, hx, LinearEquiv.apply_symm_apply]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨e₁.symm x, by rw [LinearEquiv.symm_apply_apply]⟩

def SES.ofIso (s : SES U V W) (eU : Iso U U') (eV : Iso V V') (eW : Iso W W') :
    SES U' V' W' where
  i := (eV.toMor.comp s.i).comp eU.symm.toMor
  p := (eW.toMor.comp s.p).comp eV.symm.toMor
  inj₀ := eV.e₀.injective.comp (s.inj₀.comp eU.e₀.symm.injective)
  inj₁ := eV.e₁.injective.comp (s.inj₁.comp eU.e₁.symm.injective)
  surj₀ := eW.e₀.surjective.comp (s.surj₀.comp eV.e₀.symm.surjective)
  surj₁ := eW.e₁.surjective.comp (s.surj₁.comp eV.e₁.symm.surjective)
  exact₀ := exact_conj s.exact₀ eU.e₀ eV.e₀ eW.e₀
  exact₁ := exact_conj s.exact₁ eU.e₁ eV.e₁ eW.e₁

def isoOfBasis (V : KMod) {m n : ℕ} (b₀ : Basis (Fin m) ℂ V.V₀) (b₁ : Basis (Fin n) ℂ V.V₁)
    (A : Rep ℂ m n) (hA : ∀ j i, V.arr j (b₀ i) = ∑ r, A j r i • b₁ r) :
    Iso (Rep.toKMod A) V where
  e₀ := b₀.equivFun.symm
  e₁ := b₁.equivFun.symm
  comm j := by
    refine LinearMap.pi_ext fun i c => ?_
    have h1 : (Rep.toKMod A).arr j (Pi.single i c) = fun r => A j r i * c := by
      ext r; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    have h2 : b₀.equivFun.symm (Pi.single i c) = c • b₀ i := by
      simp [Basis.equivFun_symm_apply, Pi.single_apply, ite_smul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h1, h2, map_smul, hA j i, Basis.equivFun_symm_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, mul_comm]

end KMod

namespace Rep

open KMod

variable {d₀ d₁ e₀ e₁ : ℕ}

def sumEquiv (m n : ℕ) : (Fin (m + n) → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) × (Fin n → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ)

lemma sumEquiv_apply (m n : ℕ) (v : Fin (m + n) → ℂ) :
    sumEquiv m n v = (fun i => v (Fin.castAdd n i), fun i => v (Fin.natAdd m i)) := by
  ext i <;> simp [sumEquiv, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft]

def isoSum (a : Rep ℂ d₀ d₁) (b : Rep ℂ e₀ e₁) :
    Iso (toKMod (sum a b)) (KMod.sum (toKMod a) (toKMod b)) where
  e₀ := sumEquiv d₀ e₀
  e₁ := sumEquiv d₁ e₁
  comm j := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, sumEquiv_apply]
    simp only [Rep.sum, Matrix.toLin'_apply, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
      Equiv.symm_symm]
    refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
    · simp [finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_mulVec, Function.comp_def]
    · simp [finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_mulVec, Function.comp_def]

instance (a : Rep ℂ d₀ d₁) : Subsingleton (toKMod (copies 0 a)).V₀ :=
  ⟨fun u v => funext fun i => absurd i.2 (by simp)⟩

instance (a : Rep ℂ d₀ d₁) : Subsingleton (toKMod (copies 0 a)).V₁ :=
  ⟨fun u v => funext fun i => absurd i.2 (by simp)⟩

def isoCopies (a : Rep ℂ d₀ d₁) : (k : ℕ) → Iso (toKMod (copies k a)) (KMod.copies k (toKMod a))
  | 0 => show Iso (toKMod (copies 0 a)) KMod.zero from
    { e₀ := LinearEquiv.ofSubsingleton _ _
      e₁ := LinearEquiv.ofSubsingleton _ _
      comm := fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _ }
  | k + 1 => (isoSum (copies k a) a).trans ((isoCopies a k).sumCongr (Iso.refl _))

lemma map_sum {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (a : Rep S d₀ d₁)
    (b : Rep S e₀ e₁) : (sum a b).map f = sum (a.map f) (b.map f) := by
  funext j
  simp only [Rep.map, Rep.sum, Matrix.reindex_apply]
  rw [← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero f),
    Matrix.map_zero _ (map_zero f)]

end Rep

namespace Curve

open KMod

def mono (m : ℕ × Fin 2) : R := xc ^ m.1 * yc ^ (m.2 : ℕ)

def monoZ : Option (ℕ × Fin 2) → K := fun o => Option.casesOn' o z (⇑toK ∘ mono)

@[simp] lemma monoZ_none : monoZ none = z := rfl

@[simp] lemma monoZ_some (i : ℕ) (ε : Fin 2) :
    monoZ (some (i, ε)) = algebraMap R K xc ^ i * algebraMap R K yc ^ (ε : ℕ) := by
  simp [monoZ, mono, toK_apply]

lemma mono_eq_smulTower : mono = ⇑((Polynomial.basisMonomials ℂ).smulTower basis) := by
  funext ⟨i, ε⟩
  rw [Basis.smulTower_apply, Polynomial.coe_basisMonomials]
  simp only [← Polynomial.X_pow_eq_monomial, Algebra.smul_def, map_pow]
  obtain ⟨_ | _ | e, hε⟩ := ε
  · simp [mono, basis_zero, xc]
  · simp [mono, show (⟨1, hε⟩ : Fin 2) = 1 from rfl, basis_one, xc]
  · omega

lemma linearIndependent_monoZ : LinearIndependent ℂ monoZ := by
  have h1 : LinearIndependent ℂ mono := by
    rw [mono_eq_smulTower]; exact Basis.linearIndependent _
  refine LinearIndependent.option (h1.map' toK
    (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective R K))) fun h => z_notMem_range ?_
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨m, rfl⟩
  exact ⟨mono m, rfl⟩

def weightLeA (n : ℕ) : Option (ℕ × Fin 2) → Bool
  | none => false
  | some m => decide (2 * m.1 + 3 * (m.2 : ℕ) ≤ n)

def weightLeB (n : ℕ) : Option (ℕ × Fin 2) → Bool
  | none => true
  | some m => decide (2 * m.1 + 3 * (m.2 : ℕ) ≤ n)

lemma mono_mem_Rle {n : ℕ} (m : ℕ × Fin 2) (h : 2 * m.1 + 3 * (m.2 : ℕ) ≤ n) : mono m ∈ Rle n := by
  obtain ⟨i, ⟨_ | _ | e, hε⟩⟩ := m
  · have e : mono (i, ⟨0, hε⟩) = (X ^ i : ℂ[X]) • (1 : R) + (0 : ℂ[X]) • yc := by
      simp [mono, Algebra.smul_def, xc]
    rw [mem_Rle_iff, e, degN_le_iff]
    refine ⟨Polynomial.mem_degreeLT.mpr ?_, Submodule.zero_mem _⟩
    rw [Polynomial.degree_X_pow, Nat.cast_withBot, Nat.cast_withBot]
    exact WithBot.coe_lt_coe.mpr (by simp at h; omega)
  · have e : mono (i, ⟨1, hε⟩) = (0 : ℂ[X]) • (1 : R) + (X ^ i : ℂ[X]) • yc := by
      simp [mono, Algebra.smul_def, xc]
    rw [mem_Rle_iff, e, degN_le_iff]
    refine ⟨Submodule.zero_mem _, Polynomial.mem_degreeLT.mpr ?_⟩
    rw [Polynomial.degree_X_pow, Nat.cast_withBot, Nat.cast_withBot]
    exact WithBot.coe_lt_coe.mpr (by simp at h; omega)
  · omega

lemma memA {n : ℕ} {o : Option (ℕ × Fin 2)} (h : weightLeA n o = true) :
    monoZ o ∈ L (Finsupp.single none (n : ℤ)) := by
  rcases o with _ | m
  · simp [weightLeA] at h
  · rw [mem_L_single_none_iff]
    exact ⟨mono m, mono_mem_Rle m (by simpa [weightLeA] using h), rfl⟩

lemma memB {n : ℕ} (hn : 1 ≤ n) {o : Option (ℕ × Fin 2)} (h : weightLeB n o = true) :
    monoZ o ∈ L (Finsupp.single none (n : ℤ) + Finsupp.single (some vp) 1) := by
  rcases o with _ | m
  · refine L_mono ?_ z_mem
    exact add_le_add_left (Finsupp.single_le_single.mpr (by exact_mod_cast hn)) _
  · refine L_mono (le_add_of_nonneg_right (single_nonneg _)) ?_
    rw [mem_L_single_none_iff]
    exact ⟨mono m, mono_mem_Rle m (by simpa [weightLeB] using h), rfl⟩

def basisL (D : Divisor) (n : ℕ) (g : Fin n → Option (ℕ × Fin 2)) (hg : Function.Injective g)
    (hmem : ∀ i, monoZ (g i) ∈ L D) (hdeg : deg D = n) (hn : 1 ≤ n) : Basis (Fin n) ℂ (L D) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun i => ⟨monoZ (g i), hmem i⟩)
    (LinearIndependent.of_comp (L D).subtype (linearIndependent_monoZ.comp g hg))
    (by
      rw [Fintype.card_fin]
      have := finrank_L (D := D) (by omega)
      omega)

lemma basisL_apply (D : Divisor) (n : ℕ) (g : Fin n → Option (ℕ × Fin 2)) (hg hmem hdeg hn)
    (i : Fin n) : (basisL D n g hg hmem hdeg hn i : K) = monoZ (g i) := by
  simp [basisL]

def isoF (D : Divisor) {m n : ℕ} (b₀ : Basis (Fin m) ℂ (L (6 • oD - D)))
    (b₁ : Basis (Fin n) ℂ (L (9 • oD - D))) (A : Rep ℂ m n)
    (hA : ∀ j i, sec j * (b₀ i : K) = ∑ r, A j r i • (b₁ r : K)) : Iso (Rep.toKMod A) (F D) :=
  isoOfBasis (F D) b₀ b₁ A fun j i => Subtype.ext (by
    rw [F_arr_apply, Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    exact hA j i)

def g6 : Fin 6 → Option (ℕ × Fin 2) :=
  ![some (0, 0), some (1, 0), some (2, 0), some (3, 0), some (0, 1), some (1, 1)]

def g9 : Fin 9 → Option (ℕ × Fin 2) :=
  ![some (0, 0), some (1, 0), some (2, 0), some (3, 0), some (4, 0), some (0, 1), some (1, 1),
    some (2, 1), some (3, 1)]

def g3 : Fin 3 → Option (ℕ × Fin 2) := ![some (0, 0), some (1, 0), some (0, 1)]

def g8 : Fin 9 → Option (ℕ × Fin 2) :=
  ![some (0, 0), some (1, 0), some (2, 0), some (3, 0), some (4, 0), some (0, 1), some (1, 1),
    some (2, 1), none]

def g11 : Fin 12 → Option (ℕ × Fin 2) :=
  ![some (0, 0), some (1, 0), some (2, 0), some (3, 0), some (4, 0), some (5, 0), some (0, 1),
    some (1, 1), some (2, 1), some (3, 1), some (4, 1), none]

lemma Mblock_rel (j : Fin 3) (i : Fin 6) :
    sec j * monoZ (g6 i) = ∑ r, ((Mblock j r i : ℤ) : ℂ) • monoZ (g9 r) := by
  fin_cases j <;> fin_cases i <;>
    simp [sec, g6, g9, Mblock, Fin.sum_univ_succ, Algebra.smul_def] <;>
    first | ring1 | linear_combination yK_sq | linear_combination algebraMap R K xc * yK_sq

lemma Nblock₂_rel (j : Fin 3) (i : Fin 3) :
    sec j * monoZ (g3 i) = ∑ r, ((Nblock₂ j r i : ℤ) : ℂ) • monoZ (g6 r) := by
  fin_cases j <;> fin_cases i <;>
    simp [sec, g3, g6, Nblock₂, Fin.sum_univ_succ, Algebra.smul_def] <;>
    first | ring1 | linear_combination yK_sq

lemma Nblock₁_rel (j : Fin 3) (i : Fin 9) :
    sec j * monoZ (g8 i) = ∑ r, ((Nblock₁ j r i : ℤ) : ℂ) • monoZ (g11 r) := by
  fin_cases j <;> fin_cases i <;>
    simp [sec, g8, g11, Nblock₁, Fin.sum_univ_succ, Algebra.smul_def] <;>
    first | ring1 | linear_combination yK_sq | linear_combination algebraMap R K xc * yK_sq |
      linear_combination algebraMap R K xc ^ 2 * yK_sq | linear_combination xK_mul_z |
      linear_combination yK_mul_z

lemma d60 : 6 • oD - (0 : Divisor) = Finsupp.single none ((6 : ℕ) : ℤ) := by
  ext v; rcases v with _ | q <;> simp [oD]

lemma d90 : 9 • oD - (0 : Divisor) = Finsupp.single none ((9 : ℕ) : ℤ) := by
  ext v; rcases v with _ | q <;> simp [oD]

lemma d6N₂ : 6 • oD - divN₂ = Finsupp.single none ((3 : ℕ) : ℤ) := by
  ext v; rcases v with _ | q <;> simp [oD, divN₂]

lemma d9N₂ : 9 • oD - divN₂ = Finsupp.single none ((6 : ℕ) : ℤ) := by
  ext v; rcases v with _ | q <;> simp [oD, divN₂]

lemma d6N₁ :
    6 • oD - divN₁ vp = Finsupp.single none ((8 : ℕ) : ℤ) + Finsupp.single (some vp) 1 := by
  ext v; rcases v with _ | q <;> simp [oD, divN₁, pointDiv]

lemma d9N₁ :
    9 • oD - divN₁ vp = Finsupp.single none ((11 : ℕ) : ℤ) + Finsupp.single (some vp) 1 := by
  ext v; rcases v with _ | q <;> simp [oD, divN₁, pointDiv]

def bM₀ : Basis (Fin 6) ℂ (L (6 • oD - (0 : Divisor))) :=
  basisL _ 6 g6 (by decide) (fun i => by rw [d60]; exact memA (by revert i; decide))
    (by rw [d60, deg_single]) (by norm_num)

def bM₁ : Basis (Fin 9) ℂ (L (9 • oD - (0 : Divisor))) :=
  basisL _ 9 g9 (by decide) (fun i => by rw [d90]; exact memA (by revert i; decide))
    (by rw [d90, deg_single]) (by norm_num)

def bN₂₀ : Basis (Fin 3) ℂ (L (6 • oD - divN₂)) :=
  basisL _ 3 g3 (by decide) (fun i => by rw [d6N₂]; exact memA (by revert i; decide))
    (by rw [d6N₂, deg_single]) (by norm_num)

def bN₂₁ : Basis (Fin 6) ℂ (L (9 • oD - divN₂)) :=
  basisL _ 6 g6 (by decide) (fun i => by rw [d9N₂]; exact memA (by revert i; decide))
    (by rw [d9N₂, deg_single]) (by norm_num)

def bN₁₀ : Basis (Fin 9) ℂ (L (6 • oD - divN₁ vp)) :=
  basisL _ 9 g8 (by decide) (fun i => by rw [d6N₁]; exact memB (by norm_num) (by revert i; decide))
    (by rw [d6N₁, map_add, deg_single, deg_single]; norm_num) (by norm_num)

def bN₁₁ : Basis (Fin 12) ℂ (L (9 • oD - divN₁ vp)) :=
  basisL _ 12 g11 (by decide)
    (fun i => by rw [d9N₁]; exact memB (by norm_num) (by revert i; decide))
    (by rw [d9N₁, map_add, deg_single, deg_single]; norm_num) (by norm_num)

lemma bM₀_apply (i : Fin 6) : (bM₀ i : K) = monoZ (g6 i) := basisL_apply _ _ _ _ _ _ _ i
lemma bM₁_apply (i : Fin 9) : (bM₁ i : K) = monoZ (g9 i) := basisL_apply _ _ _ _ _ _ _ i
lemma bN₂₀_apply (i : Fin 3) : (bN₂₀ i : K) = monoZ (g3 i) := basisL_apply _ _ _ _ _ _ _ i
lemma bN₂₁_apply (i : Fin 6) : (bN₂₁ i : K) = monoZ (g6 i) := basisL_apply _ _ _ _ _ _ _ i
lemma bN₁₀_apply (i : Fin 9) : (bN₁₀ i : K) = monoZ (g8 i) := basisL_apply _ _ _ _ _ _ _ i
lemma bN₁₁_apply (i : Fin 12) : (bN₁₁ i : K) = monoZ (g11 i) := basisL_apply _ _ _ _ _ _ _ i

lemma map_cast_apply {m n : ℕ} (a : Rep ℤ m n) (j : Fin 3) (r : Fin n) (i : Fin m) :
    a.map (Int.castRingHom ℂ) j r i = ((a j r i : ℤ) : ℂ) := by
  simp [Rep.map]

def isoMblock : Iso (Rep.toKMod (Mblock.map (Int.castRingHom ℂ))) (F 0) :=
  isoF 0 bM₀ bM₁ _ fun j i => by
    simp only [bM₀_apply, bM₁_apply, map_cast_apply]; exact Mblock_rel j i

def isoNblock₂ : Iso (Rep.toKMod (Nblock₂.map (Int.castRingHom ℂ))) (F divN₂) :=
  isoF divN₂ bN₂₀ bN₂₁ _ fun j i => by
    simp only [bN₂₀_apply, bN₂₁_apply, map_cast_apply]; exact Nblock₂_rel j i

def isoNblock₁ : Iso (Rep.toKMod (Nblock₁.map (Int.castRingHom ℂ))) (F (divN₁ vp)) :=
  isoF (divN₁ vp) bN₁₀ bN₁₁ _ fun j i => by
    simp only [bN₁₀_apply, bN₁₁_apply, map_cast_apply]; exact Nblock₁_rel j i

end Curve

open KMod Curve

def Mint : Rep ℤ 12 18 := Rep.sum Mblock Mblock

def Nint : Rep ℤ 12 18 := Rep.sum Nblock₁ Nblock₂

def Rep.isoOfEq {d₀ d₁ : ℕ} {a b : Rep ℂ d₀ d₁} (h : a = b) : Iso (Rep.toKMod a) (Rep.toKMod b) :=
  h ▸ Iso.refl _

def isoM : Iso (Rep.toKMod M) Mk :=
  (Rep.isoOfEq (Rep.map_sum _ Mblock Mblock)).trans
    ((Rep.isoSum _ _).trans (isoMblock.sumCongr isoMblock))

def isoN : Iso (Rep.toKMod N) Nk :=
  (Rep.isoOfEq (Rep.map_sum _ Nblock₁ Nblock₂)).trans
    ((Rep.isoSum _ _).trans (isoNblock₁.sumCongr isoNblock₂))

theorem hom_order_in {e₀ e₁ : ℕ} (X : Rep ℂ e₀ e₁) :
    finrank ℂ (Rep.Hom X M) ≤ finrank ℂ (Rep.Hom X N) := by
  rw [Rep.finrank_hom, Rep.finrank_hom, isoM.hdim_right, isoN.hdim_right]
  exact hom_order_right vp _

theorem hom_order_out {e₀ e₁ : ℕ} (X : Rep ℂ e₀ e₁) :
    finrank ℂ (Rep.Hom M X) ≤ finrank ℂ (Rep.Hom N X) := by
  rw [Rep.finrank_hom, Rep.finrank_hom, isoM.hdim_left, isoN.hdim_left]
  exact hom_order_left vp _

def isoNZ (k : ℕ) {z₀ z₁ : ℕ} (Z : Rep ℂ z₀ z₁) :
    Iso (Rep.toKMod ((N.copies k).sum Z)) (sum (copies k Nk) (Rep.toKMod Z)) :=
  (Rep.isoSum _ _).trans (((Rep.isoCopies N k).trans (isoN.copiesCongr k)).sumCongr (Iso.refl _))

def isoMZ (k : ℕ) {z₀ z₁ : ℕ} (Z : Rep ℂ z₀ z₁) :
    Iso (Rep.toKMod ((M.copies k).sum Z)) (sum (copies k Mk) (Rep.toKMod Z)) :=
  (Rep.isoSum _ _).trans (((Rep.isoCopies M k).trans (isoM.copiesCongr k)).sumCongr (Iso.refl _))

theorem no_ses_rep {k : ℕ} (hk : 1 ≤ k) {z₀ z₁ : ℕ} (Z : Rep ℂ z₀ z₁) (W' : KMod) :
    IsEmpty (SES (Rep.toKMod ((N.copies k).sum Z)) (sum (Rep.toKMod ((M.copies k).sum Z)) W') W') :=
        by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact ⟨fun s => (no_ses n (Rep.toKMod Z) W').false
    (s.ofIso (isoNZ (n + 1) Z) ((isoMZ (n + 1) Z).sumCongr (Iso.refl _)) (Iso.refl _))⟩

end

end B0078
