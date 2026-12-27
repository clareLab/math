module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

namespace B0155

open Equiv

noncomputable section

def coxeterRelators (n : ℕ) : Set (FreeGroup (Fin n)) :=
  (Set.range fun i : Fin n => FreeGroup.of i * FreeGroup.of i) ∪
  {x | ∃ i j : Fin n, i.val + 2 ≤ j.val ∧
    x = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹} ∪
  {x | ∃ i j : Fin n, j.val = i.val + 1 ∧
    x = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹}

theorem lift_coxeterRelators {n : ℕ} {H : Type*} [Group H] (h : Fin n → H)
    (h1 : ∀ i, h i * h i = 1) (h2 : ∀ i j : Fin n, i.val + 2 ≤ j.val → h i * h j = h j * h i)
    (h3 : ∀ i j : Fin n, j.val = i.val + 1 → h i * h j * h i = h j * h i * h j) :
    ∀ r ∈ coxeterRelators n, FreeGroup.lift h r = 1 := by
  rintro r ((⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩) | ⟨i, j, hij, rfl⟩)
  · simp only [map_mul, FreeGroup.lift_apply_of, h1]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [h2 i j hij, mul_inv_cancel]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [h3 i j hij, mul_inv_cancel]

def coxeterGenerator (n i : ℕ) : PresentedGroup (coxeterRelators n) :=
  if h : i < n then PresentedGroup.of ⟨i, h⟩ else 1

theorem coxeterGenerator_of_lt {n i : ℕ} (h : i < n) :
    coxeterGenerator n i = PresentedGroup.of ⟨i, h⟩ := by
  simp [coxeterGenerator, h]

theorem coxeterGenerator_mul_self (n i : ℕ) : coxeterGenerator n i * coxeterGenerator n i = 1 := by
  by_cases h : i < n
  · rw [coxeterGenerator_of_lt h]
    have := PresentedGroup.one_of_mem (rels := coxeterRelators n)
      (Set.mem_union_left _ (Set.mem_union_left _ ⟨⟨i, h⟩, rfl⟩))
    simp only [map_mul] at this
    exact this
  · simp [coxeterGenerator, h]

theorem coxeterGenerator_comm (n : ℕ) {i j : ℕ} (hij : i + 2 ≤ j) :
    coxeterGenerator n i * coxeterGenerator n j = coxeterGenerator n j * coxeterGenerator n i := by
  by_cases hj : j < n
  · have hi : i < n := by omega
    rw [coxeterGenerator_of_lt hi, coxeterGenerator_of_lt hj]
    have := PresentedGroup.one_of_mem (rels := coxeterRelators n)
      (Set.mem_union_left _ (Set.mem_union_right _ ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, rfl⟩))
    simp only [map_mul, map_inv] at this
    exact mul_inv_eq_one.1 this
  · simp [coxeterGenerator, hj]

theorem coxeterGenerator_braid (n : ℕ) {i : ℕ} (hi : i + 1 < n) :
    coxeterGenerator n i * coxeterGenerator n (i + 1) * coxeterGenerator n i =
      coxeterGenerator n (i + 1) * coxeterGenerator n i * coxeterGenerator n (i + 1) := by
  have hi' : i < n := by omega
  rw [coxeterGenerator_of_lt hi', coxeterGenerator_of_lt hi]
  have := PresentedGroup.one_of_mem (rels := coxeterRelators n)
    (Set.mem_union_right _ ⟨⟨i, hi'⟩, ⟨i + 1, hi⟩, rfl, rfl⟩)
  simp only [map_mul, map_inv] at this
  exact mul_inv_eq_one.1 this

theorem swap_mul_swap_comm_of_le {N : ℕ} (a b c d : Fin N) (hb : b.val = a.val + 1)
    (hd : d.val = c.val + 1) (hac : a.val + 2 ≤ c.val) :
    swap a b * swap c d = swap c d * swap a b := by
  refine Equiv.ext fun x => ?_
  simp only [Perm.mul_apply, swap_apply_def]
  split_ifs <;> (simp only [Fin.ext_iff] at *) <;> omega

theorem swap_braid {N : ℕ} (a b c : Fin N) (hb : b.val = a.val + 1) (hc : c.val = b.val + 1) :
    swap a b * swap b c * swap a b = swap b c * swap a b * swap b c := by
  have hab : a ≠ b := fun h => by rw [h] at hb; omega
  have hac : a ≠ c := fun h => by rw [h] at hb; omega
  have hbc : b ≠ c := fun h => by rw [h] at hc; omega
  have h1 : swap a b * swap b c * swap a b = swap a c := by
    calc swap a b * swap b c * swap a b = swap a b * swap b c * (swap a b)⁻¹ := by
          rw [swap_inv]
      _ = swap (swap a b b) (swap a b c) := (swap_apply_apply _ _ _).symm
      _ = swap a c := by
          rw [swap_apply_right, swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc)]
  have h2 : swap b c * swap a b * swap b c = swap a c := by
    calc swap b c * swap a b * swap b c = swap b c * swap a b * (swap b c)⁻¹ := by
          rw [swap_inv]
      _ = swap (swap b c a) (swap b c b) := (swap_apply_apply _ _ _).symm
      _ = swap a c := by rw [swap_apply_left, swap_apply_of_ne_of_ne hab hac]
  rw [h1, h2]

def adjacentSwap (n : ℕ) (i : Fin n) : Perm (Fin (n + 1)) := swap i.castSucc i.succ

theorem lift_coxeterRelators_adjacentSwap (n : ℕ) :
    ∀ r ∈ coxeterRelators n, FreeGroup.lift (adjacentSwap n) r = 1 := by
  refine lift_coxeterRelators _ (fun i => swap_mul_self _ _) (fun i j hij => ?_)
    (fun i j hij => ?_)
  · exact swap_mul_swap_comm_of_le _ _ _ _ (by simp) (by simp) (by simpa using hij)
  · have e : j.castSucc = i.succ := Fin.ext (by simp [hij])
    unfold adjacentSwap
    rw [e]
    exact swap_braid _ _ _ (by simp) (by simp [hij])

def coxeterToPerm (n : ℕ) : PresentedGroup (coxeterRelators n) →* Perm (Fin (n + 1)) :=
  PresentedGroup.toGroup (lift_coxeterRelators_adjacentSwap n)

theorem coxeterToPerm_of (n : ℕ) (i : Fin n) :
    coxeterToPerm n (PresentedGroup.of i) = swap i.castSucc i.succ := by
  simp [coxeterToPerm, adjacentSwap]

theorem coxeterToPerm_surjective (n : ℕ) : Function.Surjective (coxeterToPerm n) := by
  intro σ
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top σ
  have hle : Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) ≤
      (coxeterToPerm n).range.toSubmonoid := by
    rw [Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨PresentedGroup.of i, coxeterToPerm_of n i⟩
  exact hle hσ

def IsCastSuccExtension {n : ℕ} (σ : Perm (Fin (n + 2))) (τ : Perm (Fin (n + 1))) : Prop :=
  σ (Fin.last (n + 1)) = Fin.last (n + 1) ∧ ∀ p : Fin (n + 1), σ p.castSucc = (τ p).castSucc

theorem isCastSuccExtension_mul {n : ℕ} {σ σ' : Perm (Fin (n + 2))} {τ τ' : Perm (Fin (n + 1))}
    (h : IsCastSuccExtension σ τ) (h' : IsCastSuccExtension σ' τ') :
    IsCastSuccExtension (σ * σ') (τ * τ') := by
  refine ⟨?_, fun p => ?_⟩
  · rw [Perm.mul_apply, h'.1, h.1]
  · rw [Perm.mul_apply, h'.2, h.2, Perm.mul_apply]

theorem isCastSuccExtension_inv {n : ℕ} {σ : Perm (Fin (n + 2))} {τ : Perm (Fin (n + 1))}
    (h : IsCastSuccExtension σ τ) : IsCastSuccExtension σ⁻¹ τ⁻¹ := by
  refine ⟨?_, fun p => ?_⟩
  · rw [Perm.inv_eq_iff_eq, h.1]
  · rw [Perm.inv_eq_iff_eq, h.2]
    simp

def castSuccHom (n : ℕ) :
    PresentedGroup (coxeterRelators n) →* PresentedGroup (coxeterRelators (n + 1)) :=
  PresentedGroup.toGroup (f := fun i : Fin n => coxeterGenerator (n + 1) i.val)
    (lift_coxeterRelators _ (fun i => coxeterGenerator_mul_self _ _)
      (fun i j hij => coxeterGenerator_comm _ hij)
      (fun i j hij => by
        rw [hij]
        exact coxeterGenerator_braid _ (by have := j.isLt; omega)))

theorem castSuccHom_generator {n i : ℕ} (h : i < n) :
    castSuccHom n (coxeterGenerator n i) = coxeterGenerator (n + 1) i := by
  rw [coxeterGenerator_of_lt h]
  simp [castSuccHom]

theorem isCastSuccExtension_castSuccHom (n : ℕ) (y : PresentedGroup (coxeterRelators n)) :
    IsCastSuccExtension (coxeterToPerm (n + 1) (castSuccHom n y)) (coxeterToPerm n y) := by
  induction y using PresentedGroup.induction_on with
  | H z =>
    induction z using FreeGroup.induction_on with
    | one => simp only [map_one]; exact ⟨rfl, fun p => rfl⟩
    | of x =>
      change IsCastSuccExtension (coxeterToPerm (n + 1) (castSuccHom n (PresentedGroup.of x)))
        (coxeterToPerm n (PresentedGroup.of x))
      have e : castSuccHom n (PresentedGroup.of x) = PresentedGroup.of x.castSucc := by
        simp only [castSuccHom, PresentedGroup.toGroup.of]
        rw [coxeterGenerator_of_lt (Nat.lt_succ_of_lt x.isLt)]
        rfl
      rw [e, coxeterToPerm_of, coxeterToPerm_of]
      have hx := x.isLt
      refine ⟨?_, fun p => ?_⟩
      · refine swap_apply_of_ne_of_ne ?_ ?_
        · intro h
          have := congrArg Fin.val h
          simp at this
          omega
        · intro h
          have := congrArg Fin.val h
          simp at this
          omega
      · rw [Fin.succ_castSucc]
        exact (Fin.castSucc_injective _).swap_apply _ _ _
    | inv_of x hx =>
      simp only [map_inv] at hx ⊢
      exact isCastSuccExtension_inv hx
    | mul x y hx hy =>
      simp only [map_mul] at hx hy ⊢
      exact isCastSuccExtension_mul hx hy

def descendingProduct (n : ℕ) : ℕ → PresentedGroup (coxeterRelators (n + 1))
  | 0 => 1
  | m + 1 => descendingProduct n m * coxeterGenerator (n + 1) (n - m)

theorem generator_mul_descendingProduct (n : ℕ) :
    ∀ m i, i + 2 ≤ n + 1 - m →
      coxeterGenerator (n + 1) i * descendingProduct n m =
        descendingProduct n m * coxeterGenerator (n + 1) i := by
  intro m
  induction m with
  | zero => intro i _; simp [descendingProduct]
  | succ m ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 := coxeterGenerator_comm (n + 1) (i := i) (j := n - m) (by omega)
    simp only [descendingProduct]
    set g := coxeterGenerator (n + 1)
    set d := descendingProduct n
    calc g i * (d m * g (n - m)) = (g i * d m) * g (n - m) := (mul_assoc _ _ _).symm
      _ = (d m * g i) * g (n - m) := by rw [h1]
      _ = d m * (g i * g (n - m)) := mul_assoc _ _ _
      _ = d m * (g (n - m) * g i) := by rw [h2]
      _ = d m * g (n - m) * g i := (mul_assoc _ _ _).symm

theorem descendingProduct_mul_generator (n : ℕ) :
    ∀ m, m ≤ n + 1 → ∀ i, n + 1 - m < i → i ≤ n →
      descendingProduct n m * coxeterGenerator (n + 1) i =
        coxeterGenerator (n + 1) (i - 1) * descendingProduct n m := by
  intro m
  induction m with
  | zero => intro _ i hi hin; omega
  | succ m ih =>
    intro hm i hi hin
    by_cases hlt : n + 1 - m < i
    · have h1 := ih (by omega) i hlt hin
      have h2 := coxeterGenerator_comm (n + 1) (i := n - m) (j := i) (by omega)
      simp only [descendingProduct]
      set g := coxeterGenerator (n + 1)
      set d := descendingProduct n
      calc d m * g (n - m) * g i = d m * (g (n - m) * g i) := mul_assoc _ _ _
        _ = d m * (g i * g (n - m)) := by rw [h2]
        _ = (d m * g i) * g (n - m) := (mul_assoc _ _ _).symm
        _ = (g (i - 1) * d m) * g (n - m) := by rw [h1]
        _ = g (i - 1) * (d m * g (n - m)) := mul_assoc _ _ _
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hi1 : n - m' = i := by omega
      have hi2 : n - (m' + 1) = i - 1 := by omega
      have hbraid := coxeterGenerator_braid (n + 1) (i := i - 1) (by omega)
      have hi3 : i - 1 + 1 = i := by omega
      rw [hi3] at hbraid
      have hcomm := generator_mul_descendingProduct n m' (i - 1) (by omega)
      simp only [descendingProduct]
      rw [hi1, hi2]
      calc descendingProduct n m' * coxeterGenerator (n + 1) i *
            coxeterGenerator (n + 1) (i - 1) * coxeterGenerator (n + 1) i
          = descendingProduct n m' * (coxeterGenerator (n + 1) i *
            coxeterGenerator (n + 1) (i - 1) * coxeterGenerator (n + 1) i) := by
            simp only [mul_assoc]
        _ = descendingProduct n m' * (coxeterGenerator (n + 1) (i - 1) *
            coxeterGenerator (n + 1) i * coxeterGenerator (n + 1) (i - 1)) := by rw [hbraid]
        _ = (coxeterGenerator (n + 1) (i - 1) * descendingProduct n m') *
            coxeterGenerator (n + 1) i * coxeterGenerator (n + 1) (i - 1) := by
            rw [hcomm]
            simp only [mul_assoc]
        _ = coxeterGenerator (n + 1) (i - 1) * (descendingProduct n m' *
            coxeterGenerator (n + 1) i * coxeterGenerator (n + 1) (i - 1)) := by
            simp only [mul_assoc]

theorem exists_castSuccHom_mul_descendingProduct (n : ℕ)
    (x : PresentedGroup (coxeterRelators (n + 1))) :
    ∃ y m, m ≤ n + 1 ∧ x = castSuccHom n y * descendingProduct n m := by
  have step : ∀ y m, m ≤ n + 1 → ∀ i, i < n + 1 →
      ∃ y' m', m' ≤ n + 1 ∧ castSuccHom n y * descendingProduct n m * coxeterGenerator (n + 1) i =
        castSuccHom n y' * descendingProduct n m' := by
    intro y m hm i hi
    by_cases h1 : i + 2 ≤ n + 1 - m
    · refine ⟨y * coxeterGenerator n i, m, hm, ?_⟩
      rw [map_mul, castSuccHom_generator (by omega), mul_assoc, mul_assoc,
        generator_mul_descendingProduct n m i h1]
    · by_cases h2 : i + 1 = n + 1 - m
      · refine ⟨y, m + 1, by omega, ?_⟩
        have : n - m = i := by omega
        simp only [descendingProduct, this, mul_assoc]
      · by_cases h3 : i = n + 1 - m
        · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          refine ⟨y, m', by omega, ?_⟩
          have : n - m' = i := by omega
          simp only [descendingProduct, this, mul_assoc, coxeterGenerator_mul_self, mul_one]
        · refine ⟨y * coxeterGenerator n (i - 1), m, hm, ?_⟩
          rw [map_mul, castSuccHom_generator (by omega), mul_assoc, mul_assoc,
            descendingProduct_mul_generator n m hm i (by omega) (by omega)]
  have key : ∀ z : FreeGroup (Fin (n + 1)), ∀ x', (∃ y m, m ≤ n + 1 ∧
      x' = castSuccHom n y * descendingProduct n m) →
      ∃ y m, m ≤ n + 1 ∧ x' * PresentedGroup.mk _ z = castSuccHom n y * descendingProduct n m := by
    intro z
    induction z using FreeGroup.induction_on with
    | one => intro x' hx'; simpa using hx'
    | of i =>
      rintro x' ⟨y, m, hm, rfl⟩
      have e : PresentedGroup.mk (coxeterRelators (n + 1)) (FreeGroup.of i) =
          coxeterGenerator (n + 1) i.val := by
        rw [coxeterGenerator_of_lt i.isLt]
        rfl
      rw [e]
      exact step y m hm i.val i.isLt
    | inv_of i hi =>
      intro x' hx'
      have e : PresentedGroup.mk (coxeterRelators (n + 1)) (FreeGroup.of i)⁻¹ =
          PresentedGroup.mk (coxeterRelators (n + 1)) (FreeGroup.of i) := by
        rw [map_inv, inv_eq_iff_mul_eq_one]
        have := coxeterGenerator_mul_self (n + 1) i.val
        rw [coxeterGenerator_of_lt i.isLt] at this
        exact this
      rw [e]
      exact hi x' hx'
    | mul a b ha hb =>
      intro x' hx'
      rw [map_mul, ← mul_assoc]
      exact hb _ (ha x' hx')
  obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective _ x
  have := key z 1 ⟨1, 0, by omega, by simp [descendingProduct]⟩
  simpa using this

theorem coxeterToPerm_descendingProduct (n : ℕ) :
    ∀ m (hm : m ≤ n + 1), coxeterToPerm (n + 1) (descendingProduct n m) ⟨n + 1 - m, by omega⟩ =
      Fin.last (n + 1) := by
  intro m
  induction m with
  | zero => intro _; simp [descendingProduct, Fin.ext_iff]
  | succ m ih =>
    intro hm
    simp only [descendingProduct, map_mul, Perm.mul_apply]
    have hlt : n - m < n + 1 := by omega
    rw [coxeterGenerator_of_lt hlt, coxeterToPerm_of]
    have e1 : (⟨n + 1 - (m + 1), by omega⟩ : Fin (n + 2)) =
        (⟨n - m, hlt⟩ : Fin (n + 1)).castSucc :=
      Fin.ext (by simp only [Fin.val_castSucc]; omega)
    have e2 : (⟨n - m, hlt⟩ : Fin (n + 1)).succ = ⟨n + 1 - m, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [e1, swap_apply_left, e2]
    exact ih (by omega)

theorem coxeterToPerm_injective : ∀ n, Function.Injective (coxeterToPerm n)
  | 0 => by
    intro x y _
    have h : ∀ x : PresentedGroup (coxeterRelators 0), x = 1 := by
      intro x
      induction x using PresentedGroup.induction_on with
      | H z =>
        induction z using FreeGroup.induction_on with
        | one => simp
        | of i => exact i.elim0
        | inv_of i _ => exact i.elim0
        | mul a b ha hb => rw [map_mul, ha, hb, mul_one]
    rw [h x, h y]
  | n + 1 => by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨y, m, hm, rfl⟩ := exists_castSuccHom_mul_descendingProduct n x
    have hB := isCastSuccExtension_castSuccHom n y
    have h1 := congrArg (fun σ : Perm (Fin (n + 2)) => σ ⟨n + 1 - m, by omega⟩) hx
    simp only [map_mul, Perm.mul_apply, Perm.one_apply] at h1
    rw [coxeterToPerm_descendingProduct n m hm, hB.1] at h1
    have hm0 : m = 0 := by
      have := congrArg Fin.val h1
      simp at this
      omega
    subst hm0
    simp only [descendingProduct, mul_one] at hx ⊢
    have hy : coxeterToPerm n y = 1 := by
      refine Equiv.ext fun p => ?_
      have := hB.2 p
      rw [hx, Perm.one_apply] at this
      rw [Perm.one_apply]
      exact Fin.castSucc_injective _ this.symm
    rw [coxeterToPerm_injective n (hy.trans (map_one _).symm), map_one]

theorem exists_hom_of_coxeter (n : ℕ) {H : Type*} [Group H] (h : Fin n → H)
    (h1 : ∀ i, h i * h i = 1) (h2 : ∀ i j : Fin n, i.val + 2 ≤ j.val → h i * h j = h j * h i)
    (h3 : ∀ i j : Fin n, j.val = i.val + 1 → h i * h j * h i = h j * h i * h j) :
    ∃ φ : Perm (Fin (n + 1)) →* H, ∀ i, φ (swap i.castSucc i.succ) = h i := by
  let e := MulEquiv.ofBijective (coxeterToPerm n)
    ⟨coxeterToPerm_injective n, coxeterToPerm_surjective n⟩
  refine ⟨(PresentedGroup.toGroup (lift_coxeterRelators h h1 h2 h3)).comp e.symm.toMonoidHom,
    fun i => ?_⟩
  have : e.symm (swap i.castSucc i.succ) = PresentedGroup.of i := by
    rw [MulEquiv.symm_apply_eq]
    exact (coxeterToPerm_of n i).symm
  simp [this]

end

end B0155
