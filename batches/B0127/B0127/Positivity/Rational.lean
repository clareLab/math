module

public import B0127.Positivity.QuadraticModule

@[expose] public section

namespace B0127

open MonoidAlgebra FreeStarAlgebra

variable {W : Type}

theorem natCast_mem_subfield (T : Subfield ℝ) (n : ℕ) : (n : ℝ) ∈ T := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact T.add_mem ih T.one_mem

namespace CoeffIn

variable {S : Subfield ℝ}

theorem zero : CoeffIn S (0 : FreeStarAlgebra W) := fun m => by
  simp only [coeff_zero, Finsupp.coe_zero, Pi.zero_apply, Complex.zero_re, Complex.zero_im]
  exact ⟨S.zero_mem, S.zero_mem⟩

theorem add {x y : FreeStarAlgebra W} (hx : CoeffIn S x) (hy : CoeffIn S y) :
    CoeffIn S (x + y) := fun m => by
  rw [coeff_add, Finsupp.add_apply, Complex.add_re, Complex.add_im]
  exact ⟨S.add_mem (hx m).1 (hy m).1, S.add_mem (hx m).2 (hy m).2⟩

theorem smul {x : FreeStarAlgebra W} (hx : CoeffIn S x) {r : ℝ} (hr : r ∈ S) :
    CoeffIn S ((r : ℂ) • x) := fun m => by
  rw [coeff_smul_apply, smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  exact ⟨S.mul_mem hr (hx m).1, S.mul_mem hr (hx m).2⟩

theorem neg {x : FreeStarAlgebra W} (hx : CoeffIn S x) : CoeffIn S (-x) := fun m => by
  rw [coeff_neg, Finsupp.neg_apply, Complex.neg_re, Complex.neg_im]
  exact ⟨S.neg_mem (hx m).1, S.neg_mem (hx m).2⟩

theorem sub {x y : FreeStarAlgebra W} (hx : CoeffIn S x) (hy : CoeffIn S y) :
    CoeffIn S (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem val [DecidableEq W] (p : Poly W) : CoeffIn S p.val := fun m => by
  rw [← FreeMonoid.ofList_toList m, Poly.coeff_val]
  simp only [Poly.coeffOf, Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.mul_re,
    Complex.sub_im, Complex.natCast_im, Complex.I_re, Complex.I_im, Complex.add_im,
    Complex.mul_im, mul_zero, sub_zero, mul_one, add_zero, zero_add]
  exact ⟨S.sub_mem (natCast_mem_subfield S _) (natCast_mem_subfield S _),
    S.sub_mem (natCast_mem_subfield S _) (natCast_mem_subfield S _)⟩

end CoeffIn

theorem IsGenerator.exists_poly {ρs : Set (FreeStarAlgebra W)} {tr : Bool}
    (hρ : ∀ ρ ∈ ρs, ∃ p : Poly W, ρ = p.val) {x : FreeStarAlgebra W}
    (h : IsGenerator ρs tr x) : ∃ p : Poly W, x = p.val := by
  rcases h with ⟨b, rfl⟩ | ⟨u, s, s', ρ, hρs, rfl⟩ | ⟨-, u, s, s', rfl⟩
  · exact ⟨Poly.mul (Poly.star b) b, by rw [Poly.val_mul, Poly.val_star]⟩
  · obtain ⟨r, rfl⟩ := hρ ρ hρs
    let q := Poly.unit u (Poly.mul (Poly.mul (Poly.ofWord s) r) (Poly.ofWord s'))
    refine ⟨q ++ Poly.star q, ?_⟩
    rw [Poly.val_append, Poly.val_star]
    simp only [q, Poly.val_unit, Poly.val_mul, Poly.val_ofWord]
  · let q := Poly.unit u (Poly.mul (Poly.ofWord s) (Poly.ofWord s') ++
      Poly.unit 2 (Poly.mul (Poly.ofWord s') (Poly.ofWord s)))
    refine ⟨q ++ Poly.star q, ?_⟩
    have e : q.val = Complex.I ^ u • (word s * word s' - word s' * word s) := by
      simp only [q, Poly.val_unit, Poly.val_append, Poly.val_mul, Poly.val_ofWord,
        Complex.I_sq, neg_one_smul, sub_eq_add_neg]
    rw [Poly.val_append, Poly.val_star, e]

theorem coeffIn_of_mem_quadraticModule [DecidableEq W] {ρs : Set (FreeStarAlgebra W)}
    {tr : Bool} (hρ : ∀ ρ ∈ ρs, ∃ p : Poly W, ρ = p.val) {S : Subfield ℝ}
    {x : FreeStarAlgebra W} (hx : x ∈ quadraticModule S ρs tr) : CoeffIn S x := by
  obtain ⟨l, hl, rfl⟩ := hx
  induction l with
  | nil => exact CoeffIn.zero
  | cons q l ih =>
    rw [List.map_cons, List.sum_cons]
    refine CoeffIn.add ?_ (ih fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))
    obtain ⟨hS, -, hgen⟩ := hl q List.mem_cons_self
    obtain ⟨p, hp⟩ := hgen.exists_poly hρ
    rw [hp]
    exact (CoeffIn.val p).smul hS

namespace quadraticModule

variable {ρs : Set (FreeStarAlgebra W)} {tr : Bool}

theorem exists_approx {x : FreeStarAlgebra W} (hx : x ∈ quadraticModule ⊤ ρs tr) {η : ℝ}
    (hη : 0 < η) : ∃ y ∈ quadraticModule ratSubfield ρs tr, l1Norm (x - y) ≤ η := by
  obtain ⟨l, hl, rfl⟩ := hx
  induction l generalizing η with
  | nil => exact ⟨0, zero_mem, by simpa [l1Norm] using hη.le⟩
  | cons q l ih =>
    obtain ⟨y', hy', hτ'⟩ := ih (half_pos hη)
      (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))
    obtain ⟨-, ht, hgen⟩ := hl q List.mem_cons_self
    set τa := l1Norm q.2
    have hτa := l1Norm_nonneg q.2
    have hδ : 0 < η / (2 * (τa + 1)) := div_pos hη (by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right q.1 hδ)
    refine ⟨((r : ℝ) : ℂ) • q.2 + y', add_mem (smul_mem (generator_mem hgen)
      (ratCast_mem_ratSubfield r) (by linarith)) hy', ?_⟩
    rw [List.map_cons, List.sum_cons]
    have e : (q.1 : ℂ) • q.2 + (l.map fun q => (q.1 : ℂ) • q.2).sum - (((r : ℝ) : ℂ) • q.2 + y') =
        ((q.1 - r : ℝ) : ℂ) • q.2 + ((l.map fun q => (q.1 : ℂ) • q.2).sum - y') := by
      push_cast
      module
    rw [e]
    refine (l1Norm_add_le _ _).trans ?_
    rw [l1Norm_smul]
    have h1 : |q.1 - r| ≤ η / (2 * (τa + 1)) := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      linarith
    have h2 : η / (2 * (τa + 1)) * τa ≤ η / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hτa]

theorem add_mem_ratSubfield [DecidableEq W] (hidem : ∀ w, gen w * gen w - gen w ∈ ρs)
    (hρ : ∀ ρ ∈ ρs, ∃ p : Poly W, ρ = p.val) {x : FreeStarAlgebra W}
    (hx : x ∈ quadraticModule ⊤ ρs tr) (hxc : CoeffIn ratSubfield x) {ε : ℝ}
    (hεS : ε ∈ ratSubfield) (hε : 0 < ε) :
    x + (ε : ℂ) • (1 : FreeStarAlgebra W) ∈ quadraticModule ratSubfield ρs tr := by
  obtain ⟨y, hy, hτ⟩ := exists_approx hx hε
  have hE : CoeffIn ratSubfield (x - y) := hxc.sub (coeffIn_of_mem_quadraticModule hρ hy)
  have hsa : IsSelfAdjoint (x - y) := (isSelfAdjoint hx).sub (isSelfAdjoint hy)
  have h1 := l1Norm_add_mem_of_isSelfAdjoint (tr := tr) hidem hE hsa
  have h2 := smul_mem (one_mem (S := ratSubfield) (ρs := ρs) (tr := tr))
    (ratSubfield.sub_mem hεS (l1Norm_mem hE)) (sub_nonneg.mpr hτ)
  have e : x + (ε : ℂ) • (1 : FreeStarAlgebra W) = y + ((((l1Norm (x - y)) : ℝ) : ℂ) • 1 +
      (x - y)) + (((ε - l1Norm (x - y)) : ℝ) : ℂ) • 1 := by
    push_cast
    module
  rw [e]
  exact add_mem (add_mem hy h1) h2

end quadraticModule

end B0127
