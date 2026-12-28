module

public import B0041.Section.Enum

@[expose] public section

namespace B0041

open Finset

def c2B (d : ℕ) : ℕ := 2 ^ d * (2 * tau d + 1) * (2 ^ d + 1)

def kB (d : ℕ) : ℕ := alphaB d * 2 ^ d * (2 * tau d + 1)

def dispBound (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => muB d * (2 * tau d * dispBound d i + c2B d * (kB d + 1) * (1 + dispBound d i))

theorem sum_comp_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β) (p : α → β)
    (G : β → ℕ) (n : ℕ) (hp : ∀ x ∈ s, p x ∈ t)
    (hfib : ∀ y ∈ t, (s.filter fun x => p x = y).card ≤ n) :
    ∑ x ∈ s, G (p x) ≤ n * ∑ y ∈ t, G y := by
  rw [← Finset.sum_fiberwise_of_maps_to hp, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hfib y hy)

variable {d : ℕ} [NeZero d] (Λ : AddSubgroup (Fin d → ℤ))

noncomputable def nuS (i : ℕ) (y : Fin d → ℤ) : Fin d → ℤ := y - redS Λ i y

noncomputable def disp (i : ℕ) (e : Fin d → ℤ) : ℕ := ∑ u ∈ cell Λ i, nrm (nuS Λ i (u + pp Λ i e))

theorem pp_add (i : ℕ) (a b : Fin d → ℤ) : pp Λ i (a + b) = pp Λ i a + pp Λ i b := by
  funext t
  by_cases ht : t ∈ pivots Λ i <;> simp [pp, ht]

theorem pivots_mono {i j : ℕ} (hij : i ≤ j) : pivots Λ i ⊆ pivots Λ j :=
  image_subset_image (range_subset_range.2 hij)

theorem pp_pp_of_le {i j : ℕ} (hij : i ≤ j) (z : Fin d → ℤ) : pp Λ i (pp Λ j z) = pp Λ i z := by
  funext t
  by_cases ht : t ∈ pivots Λ i
  · simp [pp, ht, pivots_mono Λ hij ht]
  · simp [pp, ht]

theorem pv_notMem_pivots {i : ℕ} (hg : HasPivots (cv Λ) (i + 1)) : pv (cv Λ) i ∉ pivots Λ i := by
  intro hm
  obtain ⟨j, hj, he⟩ := (mem_pivots Λ).1 hm
  exact pv_ne (cv Λ) hg hj he

theorem mem_pivots_succ {i : ℕ} {t : Fin d} :
    t ∈ pivots Λ (i + 1) ↔ t ∈ pivots Λ i ∨ t = pv (cv Λ) i := by
  rw [mem_pivots, mem_pivots]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨i, by omega, rfl⟩

theorem eq_pp_add_single {i : ℕ} (hg : HasPivots (cv Λ) (i + 1)) {u : Fin d → ℤ}
    (hu : ∀ t ∉ pivots Λ (i + 1), u t = 0) :
    u = pp Λ i u + u (pv (cv Λ) i) • (Pi.single (pv (cv Λ) i) 1 : Fin d → ℤ) := by
  have hn := pv_notMem_pivots Λ hg
  funext t
  by_cases ht : t ∈ pivots Λ i
  · have : t ≠ pv (cv Λ) i := fun e => hn (e ▸ ht)
    simp [pp, ht, this]
  · by_cases hp : t = pv (cv Λ) i
    · subst hp
      simp [pp, ht]
    · have : t ∉ pivots Λ (i + 1) := fun h' => by
        rcases (mem_pivots_succ Λ).1 h' with h1 | h1
        · exact ht h1
        · exact hp h1
      simp [pp, ht, hp, hu t this]

section Sec

variable {Λ} {i : ℕ} (h : IsSection Λ i)
include h

theorem IsSection.nuS_mem (y : Fin d → ℤ) : nuS Λ i y ∈ chainGroup Λ i := by
  have := (chainGroup Λ i).neg_mem (h.red_sub y)
  rwa [neg_sub] at this

theorem IsSection.nuS_pp (z : Fin d → ℤ) : nuS Λ i z = nuS Λ i (pp Λ i z) := by
  unfold nuS
  rw [h.red_pp z]
  abel

theorem IsSection.red_single (hg : HasPivots (cv Λ) (i + 1)) (w : Fin d → ℤ) (t : ℤ) :
    redS Λ i (w + t • (Pi.single (pv (cv Λ) i) 1 : Fin d → ℤ)) =
      redS Λ i w + t • (Pi.single (pv (cv Λ) i) 1 : Fin d → ℤ) := by
  refine h.red_shift fun j hj => ?_
  have hne : pv (cv Λ) j ≠ pv (cv Λ) i := pv_ne (cv Λ) hg hj
  simp [hne]

theorem IsSection.abs_nuS_le (ho : Out Λ (chainSpan Λ i)) {v : Fin d → ℤ} {V : ℚ} (hV : 0 ≤ V)
    (hv : ∀ j < i, |(v (pv (cv Λ) j) : ℚ)| ≤ V) (t : Fin d) :
    |(nuS Λ i v t : ℚ)| ≤ (2 ^ i - 1) * (V + tau d * cl Λ i) := by
  have hgi : HasPivots (cv Λ) i := (hasPivots_succ ho).mono _ (Nat.le_succ i)
  have hmem : toQ (nuS Λ i v) ∈ spanBelow (cv Λ) i := by
    rw [spanBelow_cv]
    exact (h.nuS_mem v).2
  have hB : (0 : ℚ) ≤ V + tau d * cl Λ i := by positivity
  have := abs_le_of_mem_spanBelow (cv Λ) hgi hmem hB (fun j hj => by
    rw [toQ_apply]
    have h1 := hv j hj
    have h2 := h.piv _ (h.red_mem v) j hj
    have h3 : ((nuS Λ i v (pv (cv Λ) j) : ℤ) : ℚ) =
        v (pv (cv Λ) j) - redS Λ i v (pv (cv Λ) j) := by simp [nuS]
    rw [h3]
    have h4 : (tau j : ℚ) * cl Λ j ≤ tau d * cl Λ i := by
      have a : (tau j : ℚ) ≤ tau d := by
        exact_mod_cast tau_mono (by have := lt_d_of_out Λ ho; omega)
      have b : (cl Λ j : ℚ) ≤ cl Λ i := by exact_mod_cast cl_mono Λ hj.le ho
      exact mul_le_mul a b (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h5 : (0 : ℚ) ≤ redS Λ i v (pv (cv Λ) j) := by exact_mod_cast h2.1
    calc |(v (pv (cv Λ) j) : ℚ) - redS Λ i v (pv (cv Λ) j)|
        ≤ |(v (pv (cv Λ) j) : ℚ)| + |(redS Λ i v (pv (cv Λ) j) : ℚ)| := abs_sub _ _
      _ ≤ V + tau d * cl Λ i := by
          rw [abs_of_nonneg h5]
          linarith [h2.2]) t
  rwa [toQ_apply] at this

end Sec

section Step

variable {Λ} {i : ℕ}

theorem canS_succ_sub {z : Fin d → ℤ} (hz : z ∈ canS Λ (i + 1)) : z ∈ canS Λ i :=
  ((mem_canS_succ Λ).1 hz).1

theorem pp_mem_cell (h : IsSection Λ i) (h' : IsSection Λ (i + 1)) {u : Fin d → ℤ}
    (hu : u ∈ cell Λ (i + 1)) : pp Λ i u ∈ cell Λ i := by
  refine (mem_cell Λ h).2 ⟨?_, fun t ht => by simp [pp, ht]⟩
  rw [← h.mem_iff_pp]
  exact canS_succ_sub ((mem_cell Λ h').1 hu).1

theorem nrm_second_le (hout : ∀ m < i + 1, Out Λ (chainSpan Λ m)) {e : Fin d → ℤ} (he : nrm e ≤ 1)
    {u : Fin d → ℤ} (hu : u ∈ cell Λ (i + 1)) :
    nrm (redS Λ i (u + pp Λ (i + 1) e) - redS Λ (i + 1) (redS Λ i (u + pp Λ (i + 1) e))) ≤
      c2B d * cl Λ i := by
  have ho := hout i (Nat.lt_succ_self i)
  have h := isSection Λ i fun m hm => hout m (by omega)
  have h' := isSection Λ (i + 1) hout
  have hg := hasPivots_succ ho
  have hid := lt_d_of_out Λ ho
  have hcl : (1 : ℚ) ≤ cl Λ i := by exact_mod_cast one_le_cl Λ ho
  have hτ : (0 : ℚ) ≤ tau d := Nat.cast_nonneg _
  have huc := ((mem_cell Λ h').1 hu).1
  set x := u + pp Λ (i + 1) e with hx
  set y := redS Λ i x with hy
  have hE : ∀ t, |((pp Λ (i + 1) e t : ℤ) : ℚ)| ≤ 1 := by
    intro t
    have : (pp Λ (i + 1) e t).natAbs ≤ 1 := by
      unfold pp
      split_ifs
      · exact (natAbs_le_nrm e t).trans he
      · simp
    exact abs_le_of_natAbs_le this
  have hupiv : ∀ j ≤ i, |(u (pv (cv Λ) j) : ℚ)| ≤ tau d * cl Λ i := by
    intro j hj
    obtain ⟨a, b⟩ := h'.piv u huc j (by omega)
    rw [abs_of_nonneg (by exact_mod_cast a)]
    refine b.trans (mul_le_mul ?_ ?_ (Nat.cast_nonneg _) hτ)
    · exact_mod_cast tau_mono (by omega)
    · exact_mod_cast cl_mono Λ hj ho
  have hxpiv : ∀ j ≤ i, |(x (pv (cv Λ) j) : ℚ)| ≤ tau d * cl Λ i + 1 := by
    intro j hj
    have e1 : ((x (pv (cv Λ) j) : ℤ) : ℚ) = u (pv (cv Λ) j) + pp Λ (i + 1) e (pv (cv Λ) j) := by
      simp [hx]
    rw [e1]
    exact (abs_add_le _ _).trans (add_le_add (hupiv j hj) (hE _))
  have hyx : ∀ t, ((y t : ℤ) : ℚ) = x t - nuS Λ i x t := by
    intro t
    simp [nuS, hy]
  have hnu : ∀ t, |((nuS Λ i x t : ℤ) : ℚ)| ≤ (2 ^ i - 1) * (tau d * cl Λ i + 1 + tau d * cl Λ i) :=
    fun t => h.abs_nuS_le ho (by positivity) (fun j hj => hxpiv j hj.le) t
  have h2i : (2 : ℚ) ^ i ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hid.le
  have h2i1 : (1 : ℚ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  set c1 : ℚ := (2 * tau d + 1) * (1 + 2 ^ d) with hc1
  have hwpiv : ∀ j < i + 1, |((y - redS Λ (i + 1) y) (pv (cv Λ) j) : ℚ)| ≤ c1 * cl Λ i := by
    intro j hj
    obtain ⟨r0, r1⟩ := h'.piv _ (h'.red_mem y) j hj
    have r1' : (redS Λ (i + 1) y (pv (cv Λ) j) : ℚ) ≤ tau d * cl Λ i := by
      refine r1.trans (mul_le_mul ?_ ?_ (Nat.cast_nonneg _) hτ)
      · exact_mod_cast tau_mono (by omega)
      · exact_mod_cast cl_mono Λ (by omega) ho
    have r0' : (0 : ℚ) ≤ redS Λ (i + 1) y (pv (cv Λ) j) := by exact_mod_cast r0
    have hyj : |(y (pv (cv Λ) j) : ℚ)| ≤ tau d * cl Λ i + 1 + 2 ^ d * (2 * tau d * cl Λ i + 1) := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · obtain ⟨a, b⟩ := h.piv y (h.red_mem x) j hj
        rw [abs_of_nonneg (by exact_mod_cast a)]
        have : (tau j : ℚ) * cl Λ j ≤ tau d * cl Λ i := mul_le_mul
          (by exact_mod_cast tau_mono (by omega)) (by exact_mod_cast cl_mono Λ hj.le ho)
          (Nat.cast_nonneg _) hτ
        have : (0 : ℚ) ≤ 2 ^ d * (2 * tau d * cl Λ i + 1) := by positivity
        linarith
      · rw [hj, hyx]
        have a1 := hxpiv i le_rfl
        have a2 := hnu (pv (cv Λ) i)
        have a3 : ((2 : ℚ) ^ i - 1) * (tau d * cl Λ i + 1 + tau d * cl Λ i) ≤
            2 ^ d * (2 * tau d * cl Λ i + 1) := by
          have : (0 : ℚ) ≤ tau d * cl Λ i := by positivity
          nlinarith
        calc |(x (pv (cv Λ) i) : ℚ) - nuS Λ i x (pv (cv Λ) i)|
            ≤ |(x (pv (cv Λ) i) : ℚ)| + |(nuS Λ i x (pv (cv Λ) i) : ℚ)| := abs_sub _ _
          _ ≤ _ := by linarith
    have e2 : (((y - redS Λ (i + 1) y) (pv (cv Λ) j) : ℤ) : ℚ) =
        y (pv (cv Λ) j) - redS Λ (i + 1) y (pv (cv Λ) j) := by simp
    rw [e2]
    calc |(y (pv (cv Λ) j) : ℚ) - redS Λ (i + 1) y (pv (cv Λ) j)|
        ≤ |(y (pv (cv Λ) j) : ℚ)| + |(redS Λ (i + 1) y (pv (cv Λ) j) : ℚ)| := abs_sub _ _
      _ ≤ tau d * cl Λ i + 1 + 2 ^ d * (2 * tau d * cl Λ i + 1) + tau d * cl Λ i := by
          rw [abs_of_nonneg r0']
          linarith
      _ ≤ c1 * cl Λ i := by
          rw [hc1]
          nlinarith
  have hmem : toQ (y - redS Λ (i + 1) y) ∈ spanBelow (cv Λ) (i + 1) := by
    rw [spanBelow_cv]
    have := (chainGroup Λ (i + 1)).neg_mem (h'.red_sub y)
    rw [neg_sub] at this
    exact this.2
  have hc1n : (0 : ℚ) ≤ c1 * cl Λ i := by positivity
  rw [nrm_le_iff]
  intro t
  apply natAbs_le_of_abs_le
  have := abs_le_of_mem_spanBelow (cv Λ) hg hmem hc1n (fun j hj => by
    rw [toQ_apply]
    exact hwpiv j hj) t
  rw [toQ_apply] at this
  refine this.trans ?_
  have h2d : (2 : ℚ) ^ (i + 1) ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hid
  unfold c2B
  push_cast
  rw [hc1]
  have : (0 : ℚ) ≤ (2 * tau d + 1) * (1 + 2 ^ d) * cl Λ i := by positivity
  nlinarith

open Classical in
theorem nrm_nuS_succ_le (hout : ∀ m < i + 1, Out Λ (chainSpan Λ m)) {e : Fin d → ℤ} (he : nrm e ≤ 1)
    {u : Fin d → ℤ} (hu : u ∈ cell Λ (i + 1)) :
    nrm (nuS Λ (i + 1) (u + pp Λ (i + 1) e)) ≤ nrm (nuS Λ i (pp Λ i u + pp Λ i e)) +
      (if redS Λ i (u + pp Λ (i + 1) e) ∈ canS Λ (i + 1) then 0 else c2B d * cl Λ i) := by
  classical
  have h := isSection Λ i fun m hm => hout m (by omega)
  have h' := isSection Λ (i + 1) hout
  have hppx : pp Λ i (u + pp Λ (i + 1) e) = pp Λ i u + pp Λ i e := by
    rw [pp_add, pp_pp_of_le Λ (Nat.le_succ i)]
  have hred : redS Λ (i + 1) (u + pp Λ (i + 1) e) =
      redS Λ (i + 1) (redS Λ i (u + pp Λ (i + 1) e)) :=
    h'.red_congr (chainGroup_mono Λ (Nat.le_succ i) (h.nuS_mem _))
  have e1 : nuS Λ (i + 1) (u + pp Λ (i + 1) e) = nuS Λ i (pp Λ i u + pp Λ i e) +
      (redS Λ i (u + pp Λ (i + 1) e) - redS Λ (i + 1) (redS Λ i (u + pp Λ (i + 1) e))) := by
    rw [← hppx, ← h.nuS_pp]
    unfold nuS
    rw [hred]
    abel
  rw [e1]
  refine (nrm_add_le _ _).trans (Nat.add_le_add_left ?_ _)
  split_ifs with hyc
  · rw [h'.red_eq_self hyc, sub_self, nrm_zero]
  · exact nrm_second_le hout he hu

theorem sum_first_le (hout : ∀ m < i + 1, Out Λ (chainSpan Λ m)) (e : Fin d → ℤ) :
    ∑ u ∈ cell Λ (i + 1), nrm (nuS Λ i (pp Λ i u + pp Λ i e)) ≤
      (tau i * cl Λ i + 1) * disp Λ i e := by
  classical
  have ho := hout i (Nat.lt_succ_self i)
  have h := isSection Λ i fun m hm => hout m (by omega)
  have h' := isSection Λ (i + 1) hout
  have hg := hasPivots_succ ho
  unfold disp
  refine sum_comp_le (cell Λ (i + 1)) (cell Λ i) (pp Λ i)
    (fun u' => nrm (nuS Λ i (u' + pp Λ i e))) _
    (fun u hu => pp_mem_cell h h' hu) fun u' _ => ?_
  calc ((cell Λ (i + 1)).filter fun u => pp Λ i u = u').card ≤
      (range (tau i * cl Λ i + 1)).card := by
        refine card_le_card_of_injOn (fun u => (u (pv (cv Λ) i)).toNat) (fun u hu => ?_)
          (fun u hu v hv huv => ?_)
        · obtain ⟨hu1, -⟩ := mem_filter.1 (mem_coe.1 hu)
          obtain ⟨a, b⟩ := h'.piv u ((mem_cell Λ h').1 hu1).1 i (Nat.lt_succ_self i)
          simp only [mem_coe, mem_range]
          have : u (pv (cv Λ) i) ≤ (tau i * cl Λ i : ℕ) := by
            have : (u (pv (cv Λ) i) : ℚ) ≤ ((tau i * cl Λ i : ℕ) : ℚ) := by push_cast; exact b
            exact_mod_cast this
          omega
        · obtain ⟨hu1, hu2⟩ := mem_filter.1 (mem_coe.1 hu)
          obtain ⟨hv1, hv2⟩ := mem_filter.1 (mem_coe.1 hv)
          have a := (h'.piv u ((mem_cell Λ h').1 hu1).1 i (Nat.lt_succ_self i)).1
          have b := (h'.piv v ((mem_cell Λ h').1 hv1).1 i (Nat.lt_succ_self i)).1
          have hcoord : u (pv (cv Λ) i) = v (pv (cv Λ) i) := by
            simp only at huv
            omega
          rw [eq_pp_add_single Λ hg ((mem_cell Λ h').1 hu1).2,
            eq_pp_add_single Λ hg ((mem_cell Λ h').1 hv1).2, hu2, hv2, hcoord]
    _ = tau i * cl Λ i + 1 := card_range _

open Classical in
theorem card_notMem_canS_succ_le (hout : ∀ m < i + 1, Out Λ (chainSpan Λ m)) {e : Fin d → ℤ}
    (he : nrm e ≤ 1) :
    ((cell Λ (i + 1)).filter fun u => redS Λ i (u + pp Λ (i + 1) e) ∉ canS Λ (i + 1)).card ≤
      (kB d + 1) * (ms Λ i + disp Λ i e) := by
  classical
  have ho := hout i (Nat.lt_succ_self i)
  have h := isSection Λ i fun m hm => hout m (by omega)
  have h' := isSection Λ (i + 1) hout
  have hg := hasPivots_succ ho
  have hid := lt_d_of_out Λ ho
  set p := pv (cv Λ) i with hp
  set s1 : Fin d → ℤ := Pi.single p 1 with hs1
  set E := pp Λ (i + 1) e with hE
  set hh := hv Λ i with hhh
  set α : ℕ → (Fin d → ℤ) → ℤ := fun q u' => redS Λ i (u' + (-(q : ℤ)) • hh) p with hα
  set β : ℕ → (Fin d → ℤ) → ℤ := fun q u' => redS Λ i (u' + E + (-(q : ℤ)) • hh) p with hβ
  set F : ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ) := fun q u' => (cell Λ (i + 1)).filter fun u =>
    pp Λ i u = u' ∧ ¬ ((0 ≤ u p + α q u') ↔ (0 ≤ u p + β q u')) with hF
  have hs1p : s1 p = 1 := by simp [hs1]
  have hsub : ((cell Λ (i + 1)).filter fun u => redS Λ i (u + E) ∉ canS Λ (i + 1)) ⊆
      (range (kB d + 1)).biUnion fun q => (cell Λ i).biUnion fun u' => F q u' := by
    intro u hu
    obtain ⟨huU, hfail⟩ := mem_filter.1 hu
    have huc := ((mem_cell Λ h').1 huU).1
    obtain ⟨huci, hup, huneg⟩ := (mem_canS_succ Λ).1 huc
    have hup' : 0 ≤ u p := hup
    have huneg' : ∀ k : ℤ, k < 0 → redS Λ i (u + k • hh) p < 0 := huneg
    have hdec := eq_pp_add_single Λ hg ((mem_cell Λ h').1 huU).2
    have hu'cell : pp Λ i u ∈ cell Λ i := pp_mem_cell h h' huU
    have hu'c : pp Λ i u ∈ canS Λ i := ((mem_cell Λ h).1 hu'cell).1
    have hu'p : pp Λ i u p = 0 := by simp [pp, pv_notMem_pivots Λ hg, hp]
    have hshift : ∀ w : Fin d → ℤ, redS Λ i (w + u p • s1) p = redS Λ i w p + u p := by
      intro w
      rw [h.red_single hg]
      simp [hp]
    have hαu : ∀ k : ℤ, redS Λ i (u + k • hh) p = u p + redS Λ i (pp Λ i u + k • hh) p := by
      intro k
      have e1 : u + k • hh = (pp Λ i u + k • hh) + u p • s1 := by
        conv_lhs => rw [hdec]
        abel
      rw [e1, hshift]
      ring
    have hβu : ∀ k : ℤ, redS Λ i (redS Λ i (u + E) + k • hh) p =
        u p + redS Λ i (pp Λ i u + E + k • hh) p := by
      intro k
      rw [h.red_red]
      have e1 : u + E + k • hh = (pp Λ i u + E + k • hh) + u p • s1 := by
        conv_lhs => rw [hdec]
        abel
      rw [e1, hshift]
      ring
    have hβ0 : redS Λ i (u + E) p = u p + β 0 (pp Λ i u) := by
      have e1 : u + E = (pp Λ i u + E + (-((0 : ℕ) : ℤ)) • hh) + u p • s1 := by
        conv_lhs => rw [hdec]
        simp
        abel
      rw [e1, hshift]
      simp only [hβ]
      ring
    have hα0 : α 0 (pp Λ i u) = 0 := by
      simp only [hα, Nat.cast_zero, neg_zero, zero_smul, add_zero, h.red_eq_self hu'c, hu'p]
    have hy : ¬ (0 ≤ redS Λ i (u + E) p ∧
        ∀ k : ℤ, k < 0 → redS Λ i (redS Λ i (u + E) + k • hh) p < 0) := by
      rintro ⟨a, b⟩
      exact hfail ((mem_canS_succ Λ).2 ⟨h.red_mem _, a, b⟩)
    obtain ⟨q, hq, hdiff⟩ : ∃ q ≤ kB d,
        ¬ ((0 ≤ u p + α q (pp Λ i u)) ↔ (0 ≤ u p + β q (pp Λ i u))) := by
      by_cases hb0 : 0 ≤ u p + β 0 (pp Λ i u)
      · have hex : ∃ k : ℤ, k < 0 ∧ 0 ≤ redS Λ i (redS Λ i (u + E) + k • hh) p := by
          by_contra hno
          push Not at hno
          exact hy ⟨by rw [hβ0]; exact hb0, hno⟩
        obtain ⟨k, hk, hk0⟩ := hex
        have hkq : (-(((-k).toNat : ℕ) : ℤ)) = k := by omega
        refine ⟨(-k).toNat, ?_, ?_⟩
        · have hor := h.orbit ho (u + E) k
          have hk0' : (0 : ℚ) ≤ redS Λ i (u + E + k • hh) p := by
            have := hk0
            rw [h.red_red] at this
            exact_mod_cast this
          have hpos := ht_pos ho
          have hαa := cl_le_alpha_ht ho
          have heps := eps_le Λ ho
          have hcl : (1 : ℚ) ≤ cl Λ i := by exact_mod_cast one_le_cl Λ ho
          have hτ : (0 : ℚ) ≤ tau d := Nat.cast_nonneg _
          have hlam : |lam (cv Λ) i (toQ (u + E))| ≤ 2 ^ i * (tau d * cl Λ i + 1) :=
            abs_lam_le (cv Λ) i (hg.mono _ (Nat.le_succ i)) _ _ (fun j hj => by
              rw [toQ_apply]
              have e1 : (((u + E) (pv (cv Λ) j) : ℤ) : ℚ) = u (pv (cv Λ) j) + E (pv (cv Λ) j) := by
                simp
              rw [e1]
              have a1 : |(u (pv (cv Λ) j) : ℚ)| ≤ tau d * cl Λ i := by
                obtain ⟨a, b⟩ := h'.piv u huc j (by omega)
                rw [abs_of_nonneg (by exact_mod_cast a)]
                refine b.trans (mul_le_mul ?_ ?_ (Nat.cast_nonneg _) hτ)
                · exact_mod_cast tau_mono (by omega)
                · exact_mod_cast cl_mono Λ hj ho
              have a2 : |(E (pv (cv Λ) j) : ℚ)| ≤ 1 := by
                have : (E (pv (cv Λ) j)).natAbs ≤ 1 := by
                  rw [hE]
                  unfold pp
                  split_ifs
                  · exact (natAbs_le_nrm e _).trans he
                  · simp
                exact abs_le_of_natAbs_le this
              exact (abs_add_le _ _).trans (add_le_add a1 a2))
          have a1 := (abs_le.1 hor).2
          have a2 := (abs_le.1 hlam).2
          have hK : (0 : ℚ) ≤ -k := by
            have : (k : ℚ) < 0 := by exact_mod_cast hk
            linarith
          have h1 : (-(k : ℚ)) * ht Λ i ≤ 2 ^ d * (2 * tau d + 1) * cl Λ i := by
            have h2i : (2 : ℚ) ^ i ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hid.le
            have hA : (2 : ℚ) ^ i * (tau d * cl Λ i + 1) ≤ 2 ^ d * (tau d * cl Λ i + 1) :=
              mul_le_mul_of_nonneg_right h2i (by positivity)
            have hB : (2 : ℚ) ^ d * (tau d * cl Λ i + 1) ≤ 2 ^ d * (tau d * cl Λ i + cl Λ i) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            linarith
          have h2 : (-(k : ℚ)) * cl Λ i ≤ (alphaB d : ℚ) * (2 ^ d * (2 * tau d + 1)) * cl Λ i := by
            have e2 : (alphaB d : ℚ) = 2 ^ (d * d + 1) := by unfold alphaB; push_cast; ring
            have h3 : (-(k : ℚ)) * cl Λ i ≤ (-k) * (2 ^ (d * d + 1) * ht Λ i) :=
              mul_le_mul_of_nonneg_left hαa hK
            have h4 : (0 : ℚ) ≤ 2 ^ (d * d + 1) := by positivity
            have h5 := mul_le_mul_of_nonneg_left h1 h4
            rw [e2]
            nlinarith
          have h3 : (-(k : ℚ)) ≤ (kB d : ℚ) := by
            have e3 : (kB d : ℚ) = (alphaB d : ℚ) * (2 ^ d * (2 * tau d + 1)) := by
              unfold kB
              push_cast
              ring
            rw [e3]
            exact le_of_mul_le_mul_right h2 (by linarith)
          have : -k ≤ (kB d : ℤ) := by exact_mod_cast h3
          omega
        · have h1 := hβu k
          have h2 := huneg' k hk
          rw [hαu k] at h2
          rw [h1] at hk0
          have h3 : β (-k).toNat (pp Λ i u) = redS Λ i (pp Λ i u + E + k • hh) p := by
            simp only [hβ, hkq]
          have h4 : α (-k).toNat (pp Λ i u) = redS Λ i (pp Λ i u + k • hh) p := by
            simp only [hα, hkq]
          rw [h3, h4]
          intro hiff
          have := hiff.2 hk0
          omega
      · refine ⟨0, Nat.zero_le _, fun hiff => hb0 (hiff.1 ?_)⟩
        rw [hα0]
        omega
    refine mem_biUnion.2 ⟨q, mem_range.2 (by omega), mem_biUnion.2 ⟨pp Λ i u, hu'cell, ?_⟩⟩
    exact mem_filter.2 ⟨huU, rfl, hdiff⟩
  have hFc : ∀ q u', (F q u').card ≤ (α q u' - β q u').natAbs := by
    intro q u'
    calc (F q u').card ≤ (Ico (min (-α q u') (-β q u')) (max (-α q u') (-β q u'))).card := by
          refine card_le_card_of_injOn (fun u => u p) (fun u hu => ?_) (fun u hu v hv huv => ?_)
          · obtain ⟨-, -, hne⟩ := mem_filter.1 (mem_coe.1 hu)
            simp only [mem_coe, mem_Ico]
            rcases le_or_gt 0 (u p + α q u') with h1 | h1 <;>
              rcases le_or_gt 0 (u p + β q u') with h2 | h2
            · exact absurd ⟨fun _ => h2, fun _ => h1⟩ hne
            · omega
            · omega
            · exact absurd ⟨fun h3 => absurd h3 (not_le.2 h1), fun h3 => absurd h3 (not_le.2 h2)⟩
                hne
          · obtain ⟨hu1, hu2, -⟩ := mem_filter.1 (mem_coe.1 hu)
            obtain ⟨hv1, hv2, -⟩ := mem_filter.1 (mem_coe.1 hv)
            simp only at huv
            rw [eq_pp_add_single Λ hg ((mem_cell Λ h').1 hu1).2,
              eq_pp_add_single Λ hg ((mem_cell Λ h').1 hv1).2, hu2, hv2, huv]
      _ = (α q u' - β q u').natAbs := by
          rw [Int.card_Ico]
          omega
  have hsum : ∀ q, ∑ u' ∈ cell Λ i, (α q u' - β q u').natAbs ≤ ms Λ i + disp Λ i e := by
    intro q
    set w' : (Fin d → ℤ) → (Fin d → ℤ) := fun u' => pp Λ i (redS Λ i (u' + (-(q : ℤ)) • hh))
      with hw'
    have hab : ∀ u' ∈ cell Λ i,
        (α q u' - β q u').natAbs ≤ 1 + nrm (nuS Λ i (w' u' + pp Λ i e)) := by
      intro u' _
      have e1 : redS Λ i (u' + E + (-(q : ℤ)) • hh) =
          redS Λ i (redS Λ i (u' + (-(q : ℤ)) • hh) + E) := by
        rw [h.red_red]
        congr 1
        abel
      have e2 : w' u' + pp Λ i e = pp Λ i (redS Λ i (u' + (-(q : ℤ)) • hh) + E) := by
        rw [pp_add, hE, pp_pp_of_le Λ (Nat.le_succ i)]
      have e3 : redS Λ i (redS Λ i (u' + (-(q : ℤ)) • hh) + E) =
          (redS Λ i (u' + (-(q : ℤ)) • hh) + E) - nuS Λ i (w' u' + pp Λ i e) := by
        rw [e2, ← h.nuS_pp]
        unfold nuS
        abel
      have hb : β q u' =
          redS Λ i (u' + (-(q : ℤ)) • hh) p + E p - nuS Λ i (w' u' + pp Λ i e) p := by
        simp only [hβ]
        rw [e1, e3]
        simp
      have ha : α q u' = redS Λ i (u' + (-(q : ℤ)) • hh) p := rfl
      rw [ha, hb]
      have h1 : (E p).natAbs ≤ 1 := by
        rw [hE]
        unfold pp
        split_ifs
        · exact (natAbs_le_nrm e _).trans he
        · simp
      have h2 := natAbs_le_nrm (nuS Λ i (w' u' + pp Λ i e)) p
      omega
    have hmaps : ∀ u' ∈ cell Λ i, w' u' ∈ cell Λ i := fun u' _ =>
      (mem_cell Λ h).2 ⟨by rw [← h.mem_iff_pp]; exact h.red_mem _,
        fun t ht => by simp [hw', pp, ht]⟩
    have hinj : Set.InjOn w' ↑(cell Λ i) := by
      intro u1 hu1 u2 hu2 heq
      have hc1 := ((mem_cell Λ h).1 (mem_coe.1 hu1)).1
      have hc2 := ((mem_cell Λ h).1 (mem_coe.1 hu2)).1
      set r1 := redS Λ i (u1 + (-(q : ℤ)) • hh) with hr1
      set r2 := redS Λ i (u2 + (-(q : ℤ)) • hh) with hr2
      have hf : ∀ j < i, (r1 - r2) (pv (cv Λ) j) = 0 := by
        intro j hj
        have := congrFun heq (pv (cv Λ) j)
        simp only [hw', pp_apply_piv Λ hj] at this
        rw [Pi.sub_apply, sub_eq_zero]
        exact this
      have hr : redS Λ i (u2 + (-(q : ℤ)) • hh + (r1 - r2)) = r1 := by
        rw [h.red_shift hf]
        abel
      have hcong : (u2 + (r1 - r2)) - u1 ∈ chainGroup Λ i := by
        have a := h.red_sub (u1 + (-(q : ℤ)) • hh)
        have b := h.red_sub (u2 + (-(q : ℤ)) • hh + (r1 - r2))
        rw [hr] at b
        have := (chainGroup Λ i).sub_mem a b
        convert this using 1
        abel
      have heq2 := h.uniq u1 (u2 + (r1 - r2)) hc1 (h.shift u2 _ hf hc2) hcong
      have hpf : pp Λ i (r1 - r2) = 0 := by
        funext t
        simp only [pp]
        split_ifs with ht
        · obtain ⟨j, hj, rfl⟩ := (mem_pivots Λ).1 ht
          exact hf j hj
        · rfl
      have := congrArg (pp Λ i) heq2
      rw [pp_eq_self Λ ((mem_cell Λ h).1 (mem_coe.1 hu1)).2, pp_add,
        pp_eq_self Λ ((mem_cell Λ h).1 (mem_coe.1 hu2)).2, hpf, add_zero] at this
      exact this
    calc ∑ u' ∈ cell Λ i, (α q u' - β q u').natAbs
        ≤ ∑ u' ∈ cell Λ i, (1 + nrm (nuS Λ i (w' u' + pp Λ i e))) := sum_le_sum hab
      _ = ms Λ i + ∑ u' ∈ cell Λ i, nrm (nuS Λ i (w' u' + pp Λ i e)) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
          rfl
      _ = ms Λ i + ∑ w ∈ (cell Λ i).image w', nrm (nuS Λ i (w + pp Λ i e)) := by
          rw [sum_image hinj]
      _ ≤ ms Λ i + disp Λ i e := Nat.add_le_add_left (sum_le_sum_of_subset fun x hx => by
          obtain ⟨u', hu', rfl⟩ := mem_image.1 hx
          exact hmaps u' hu') _
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ q ∈ range (kB d + 1), ((cell Λ i).biUnion fun u' => F q u').card := card_biUnion_le
    _ ≤ ∑ q ∈ range (kB d + 1), ∑ u' ∈ cell Λ i, (F q u').card :=
        sum_le_sum fun q _ => card_biUnion_le
    _ ≤ ∑ q ∈ range (kB d + 1), ∑ u' ∈ cell Λ i, (α q u' - β q u').natAbs :=
        sum_le_sum fun q _ => sum_le_sum fun u' _ => hFc q u'
    _ ≤ ∑ _q ∈ range (kB d + 1), (ms Λ i + disp Λ i e) := sum_le_sum fun q _ => hsum q
    _ = (kB d + 1) * (ms Λ i + disp Λ i e) := by rw [sum_const, card_range, smul_eq_mul]

end Step

theorem disp_le : ∀ i, (∀ m < i, Out Λ (chainSpan Λ m)) → ∀ e : Fin d → ℤ, nrm e ≤ 1 →
    disp Λ i e ≤ dispBound d i * ms Λ i
  | 0, _, e, _ => by
    have : ∀ u, nuS Λ 0 u = 0 := fun u => by simp [nuS]
    simp [disp, this, dispBound]
  | i + 1, hout, e, he => by
    classical
    have ih := disp_le i (fun m hm => hout m (by omega)) e he
    have ho := hout i (Nat.lt_succ_self i)
    have hA : disp Λ (i + 1) e ≤ ∑ u ∈ cell Λ (i + 1), nrm (nuS Λ i (pp Λ i u + pp Λ i e)) +
        ∑ u ∈ cell Λ (i + 1), (if redS Λ i (u + pp Λ (i + 1) e) ∈ canS Λ (i + 1) then 0
          else c2B d * cl Λ i) := by
      unfold disp
      rw [← sum_add_distrib]
      exact sum_le_sum fun u hu => nrm_nuS_succ_le hout he hu
    have hC : ∑ u ∈ cell Λ (i + 1), (if redS Λ i (u + pp Λ (i + 1) e) ∈ canS Λ (i + 1) then 0
        else c2B d * cl Λ i) = ((cell Λ (i + 1)).filter fun u =>
          redS Λ i (u + pp Λ (i + 1) e) ∉ canS Λ (i + 1)).card * (c2B d * cl Λ i) := by
      rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul]
    have hB := sum_first_le hout e
    have hD := card_notMem_canS_succ_le hout he
    have hm := ms_mul_cl_le Λ hout
    have htl : tau i * cl Λ i + 1 ≤ 2 * tau d * cl Λ i := by
      have a := tau_mono (show i ≤ d by have := lt_d_of_out Λ ho; omega)
      have b := one_le_cl Λ ho
      have c := one_le_tau d
      have : tau i * cl Λ i ≤ tau d * cl Λ i := Nat.mul_le_mul_right _ a
      nlinarith
    calc disp Λ (i + 1) e
        ≤ (tau i * cl Λ i + 1) * disp Λ i e +
            ((cell Λ (i + 1)).filter fun u =>
                redS Λ i (u + pp Λ (i + 1) e) ∉ canS Λ (i + 1)).card *
              (c2B d * cl Λ i) := by rw [← hC]; exact hA.trans (Nat.add_le_add_right hB _)
      _ ≤ 2 * tau d * cl Λ i * (dispBound d i * ms Λ i) +
            (kB d + 1) * (ms Λ i + dispBound d i * ms Λ i) * (c2B d * cl Λ i) := by
          refine Nat.add_le_add (Nat.mul_le_mul htl ih) (Nat.mul_le_mul_right _ ?_)
          exact hD.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ih _))
      _ = (2 * tau d * dispBound d i + c2B d * (kB d + 1) * (1 + dispBound d i)) *
            (ms Λ i * cl Λ i) := by ring
      _ ≤ (2 * tau d * dispBound d i + c2B d * (kB d + 1) * (1 + dispBound d i)) *
          (muB d * ms Λ (i + 1)) :=
          Nat.mul_le_mul_left _ hm
      _ = dispBound d (i + 1) * ms Λ (i + 1) := by
          simp only [dispBound]
          ring

end B0041
