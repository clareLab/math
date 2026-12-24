module

public import B0091.Integral.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace B0091

open Matrix Module

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem exists_intCast_eq {α : Type*} (q : ℕ) (v : α → ZMod q) :
    ∃ w : α → ℤ, (fun i => (w i : ZMod q)) = v :=
  ⟨fun i => (ZMod.intCast_surjective (v i)).choose,
    funext fun i => (ZMod.intCast_surjective (v i)).choose_spec⟩

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
theorem map_mulVec_intCast {R : Type*} [CommRing R] (T : Matrix m n ℤ) (w : n → ℤ) :
    (T.map (Int.cast : ℤ → R)) *ᵥ (fun j => (w j : R)) = fun i => ((T *ᵥ w) i : R) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

omit [DecidableEq m] [DecidableEq n] in
theorem imageCard_le (q : ℕ) [NeZero q] (T : Matrix m n ℤ) :
    imageCard q T ≤ q ^ rationalRank T := by
  classical
  obtain ⟨s, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ m) (LinearMap.range T.mulVecLin)
  let Φ : (Fin s → ZMod q) → (m → ZMod q) := fun c r => ∑ i, c i * ((b i : m → ℤ) r : ZMod q)
  have hsub : (LinearMap.range (T.map (Int.cast : ℤ → ZMod q)).mulVecLin : Set (m → ZMod q)) ⊆
      Φ '' Set.univ := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := exists_intCast_eq q v
    have hTw : T *ᵥ w ∈ LinearMap.range T.mulVecLin := ⟨w, rfl⟩
    refine ⟨fun i => (b.repr ⟨_, hTw⟩ i : ZMod q), Set.mem_univ _, ?_⟩
    have hsum := congrArg Subtype.val (b.sum_repr ⟨_, hTw⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
    funext r
    have hr := congrFun hsum r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr
    simp only [Φ, Matrix.mulVecLin_apply, map_mulVec_intCast]
    rw [← hr]
    push_cast
    rfl
  have hli : LinearIndependent ℚ fun i => fun r => (((b i : m → ℤ) r : ℤ) : ℚ) := by
    have h1 : LinearIndependent ℤ fun i => (b i : m → ℤ) :=
      b.linearIndependent.map' (LinearMap.range T.mulVecLin).subtype
        (Submodule.ker_subtype _)
    let ι : (m → ℤ) →ₗ[ℤ] (m → ℚ) := LinearMap.compLeft (Int.castAddHom ℚ).toIntLinearMap m
    have hι : LinearMap.ker ι = ⊥ := LinearMap.ker_eq_bot.2 fun x y h =>
      funext fun r => Int.cast_injective (congrFun h r)
    exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 (h1.map' ι hι)
  have hle : Submodule.span ℚ (Set.range fun i => fun r => (((b i : m → ℤ) r : ℤ) : ℚ)) ≤
      LinearMap.range (T.map (Int.cast : ℤ → ℚ)).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := (b i).2
    refine ⟨fun j => (u j : ℚ), ?_⟩
    simp only [Matrix.mulVecLin_apply, map_mulVec_intCast]
    rw [← hu]
    rfl
  have hs : s ≤ rationalRank T := by
    have := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli, Fintype.card_fin] at this
    exact this
  calc imageCard q T ≤ Nat.card (Φ '' Set.univ) := Nat.card_mono (Set.toFinite _) hsub
    _ ≤ Nat.card (Set.univ : Set (Fin s → ZMod q)) := Nat.card_image_le (Set.toFinite _)
    _ = q ^ s := by simp
    _ ≤ q ^ rationalRank T := Nat.pow_le_pow_right (NeZero.pos q) hs

omit [DecidableEq m] in
theorem imageCard_submatrix_le (q : ℕ) [NeZero q] (T : Matrix m n ℤ) {t : ℕ} (e : Fin t → m)
    (f : Fin t → n) : imageCard q (T.submatrix e f) ≤ imageCard q T := by
  classical
  set A := T.map (Int.cast : ℤ → ZMod q)
  let ext : (Fin t → ZMod q) → (n → ZMod q) := fun u j => ∑ a, if f a = j then u a else 0
  have hsub : (LinearMap.range ((T.submatrix e f).map (Int.cast : ℤ → ZMod q)).mulVecLin :
      Set (Fin t → ZMod q)) ⊆
      (fun w : m → ZMod q => fun i => w (e i)) '' (LinearMap.range A.mulVecLin : Set _) := by
    rintro _ ⟨u, rfl⟩
    refine ⟨A *ᵥ ext u, ⟨ext u, rfl⟩, ?_⟩
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ext, A, Matrix.map_apply,
      Matrix.submatrix_apply, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp
  calc imageCard q (T.submatrix e f)
      ≤ Nat.card ((fun w : m → ZMod q => fun i => w (e i)) ''
          (LinearMap.range A.mulVecLin : Set _)) := Nat.card_mono (Set.toFinite _) hsub
    _ ≤ imageCard q T := Nat.card_image_le (Set.toFinite _)

theorem index_dvd_natAbs_det (q : ℕ) [NeZero q] {t : ℕ} (M : Matrix (Fin t) (Fin t) ℤ)
    (hM : M.det ≠ 0) :
    (LinearMap.range (M.map (Int.cast : ℤ → ZMod q)).mulVecLin).toAddSubgroup.index ∣
      M.det.natAbs := by
  classical
  set H := (LinearMap.range (M.map (Int.cast : ℤ → ZMod q)).mulVecLin).toAddSubgroup
  let σ : (Fin t → ℤ) →+ (Fin t → ZMod q) := (Int.castAddHom (ZMod q)).compLeft (Fin t)
  have hσ : Function.Surjective σ := fun v => by
    obtain ⟨w, hw⟩ := exists_intCast_eq q v
    exact ⟨w, hw⟩
  set N := (LinearMap.range M.mulVecLin).toAddSubgroup
  have hNH : N ≤ H.comap σ := by
    rintro _ ⟨u, rfl⟩
    refine ⟨fun j => (u j : ZMod q), ?_⟩
    simp only [Matrix.mulVecLin_apply, map_mulVec_intCast]
    rfl
  have hli : LinearIndependent ℤ M.col := by
    rw [← Matrix.mulVec_injective_iff]
    exact mulVec_injective_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hM)
  let bS : Basis (Fin t) ℤ (Submodule.span ℤ (Set.range M.col)) := Basis.span hli
  let e0 : (Submodule.span ℤ (Set.range M.col)) ≃+ N :=
    { toFun := fun x => ⟨x.1, by
        change x.1 ∈ LinearMap.range M.mulVecLin
        rw [Matrix.range_mulVecLin]
        exact x.2⟩
      invFun := fun x => ⟨x.1, by
        rw [← Matrix.range_mulVecLin]
        exact x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let bN : Basis (Fin t) ℤ N := bS.map e0.toIntLinearEquiv
  have hidx : N.index = M.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin t)) N bN, Basis.det_apply]
    congr 2
    ext i j
    rw [Basis.toMatrix_apply, Pi.basisFun_repr, Basis.map_apply]
    change (Basis.span hli j : Fin t → ℤ) i = M i j
    rw [Basis.span_apply]
    rfl
  rw [← AddSubgroup.index_comap_of_surjective H hσ, ← hidx]
  exact AddSubgroup.index_dvd_of_le hNH

omit [DecidableEq m] in
theorem pow_le_imageCard_mul {p : ℕ} (hp : p.Prime) (k : ℕ) (T : Matrix m n ℤ) {t : ℕ}
    (e : Fin t → m) (f : Fin t → n) (hdet : (T.submatrix e f).det ≠ 0) (a : ℕ)
    (ha : ¬ (p : ℤ) ^ (a + 1) ∣ (T.submatrix e f).det) :
    p ^ (k * t) ≤ imageCard (p ^ k) T * p ^ a := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set M := T.submatrix e f
  set H := (LinearMap.range (M.map (Int.cast : ℤ → ZMod (p ^ k))).mulVecLin).toAddSubgroup
  have hcard : H.index * imageCard (p ^ k) M = p ^ (k * t) := by
    have := H.index_mul_card
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul] at this
    exact this
  have hdvd : H.index ∣ p ^ (k * t) := Dvd.intro _ hcard
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hba : b ≤ a := by
    by_contra hlt
    apply ha
    have h1 : p ^ (a + 1) ∣ M.det.natAbs :=
      (Nat.pow_dvd_pow p (by omega)).trans (hb ▸ index_dvd_natAbs_det (p ^ k) M hdet)
    have h2 := Int.natCast_dvd.2 h1
    simpa using h2
  calc p ^ (k * t) = imageCard (p ^ k) M * p ^ b := by rw [← hcard, hb, mul_comm]
    _ ≤ imageCard (p ^ k) T * p ^ a :=
      Nat.mul_le_mul (imageCard_submatrix_le _ T e f) (Nat.pow_le_pow_right hp.pos hba)

end B0091
