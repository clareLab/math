module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import B0078.Kronecker.Rep

@[expose] public section

open Module Matrix MvPolynomial

namespace B0078

noncomputable section

namespace Rep

variable {d₀ d₁ e₀ e₁ : ℕ}

abbrev Coord (d₀ d₁ : ℕ) : Type := Fin 3 × Fin d₁ × Fin d₀

theorem degenerates_of_poly {a b : Rep ℂ d₀ d₁} {a' : Rep ℂ e₀ e₁} (Ψ : Rep ℂ d₀ d₁ → Rep ℂ e₀ e₁)
    (poly : Coord e₀ e₁ → MvPolynomial (Coord d₀ d₁) ℂ)
    (hpoly : ∀ x i, eval (flat x) (poly i) = flat (Ψ x) i)
    (horb : ∀ g, flat (Ψ (act g a)) ∈ zariskiClosure (flat '' Set.range fun g => act g a'))
    (h : Degenerates a b) : Degenerates a' (Ψ b) := by
  intro f hf
  have hpull : ∀ x, eval (flat x) (aeval poly f) = eval (flat (Ψ x)) f := by
    intro x
    have h1 : (aeval (flat x)).comp (aeval poly) = aeval (flat (Ψ x)) := by
      rw [MvPolynomial.comp_aeval]
      congr 1
      funext i
      exact hpoly x i
    exact congrArg (fun φ => φ f) h1
  have h' : ∀ f : MvPolynomial (Coord d₀ d₁) ℂ,
      (∀ y ∈ flat '' Set.range fun g => act g a, eval y f = 0) → eval (flat b) f = 0 := h
  rw [← hpull]
  refine h' _ ?_
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  rw [hpull]
  exact horb g f hf

def actPoly (g : GL (Fin d₀) ℂ × GL (Fin d₁) ℂ) : Coord d₀ d₁ → MvPolynomial (Coord d₀ d₁) ℂ :=
  fun i => ∑ r : Fin d₁, ∑ c : Fin d₀, C ((g.2 : Matrix (Fin d₁) (Fin d₁) ℂ) i.2.1 r *
    ((g.1⁻¹ : GL (Fin d₀) ℂ) : Matrix (Fin d₀) (Fin d₀) ℂ) c i.2.2) * X (i.1, r, c)

lemma eval_actPoly (g : GL (Fin d₀) ℂ × GL (Fin d₁) ℂ) (x : Rep ℂ d₀ d₁) (i : Coord d₀ d₁) :
    eval (flat x) (actPoly g i) = flat (act g x) i := by
  show _ = ((g.2 : Matrix (Fin d₁) (Fin d₁) ℂ) * x i.1 *
    ((g.1⁻¹ : GL (Fin d₀) ℂ) : Matrix (Fin d₀) (Fin d₀) ℂ)) i.2.1 i.2.2
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  simp only [actPoly, map_sum, map_mul, eval_C, eval_X, flat]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by ring

lemma act_mul (g h : GL (Fin d₀) ℂ × GL (Fin d₁) ℂ) (x : Rep ℂ d₀ d₁) :
    act g (act h x) = act (g * h) x := by
  have key : ∀ (A B : Matrix (Fin d₁) (Fin d₁) ℂ) (Y : Matrix (Fin d₁) (Fin d₀) ℂ)
      (C D : Matrix (Fin d₀) (Fin d₀) ℂ), A * (B * Y * C) * D = A * B * Y * (C * D) := by
    intros; simp only [Matrix.mul_assoc]
  funext j
  simp only [act, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, Units.val_mul]
  exact key _ _ _ _ _

lemma act_one (x : Rep ℂ d₀ d₁) : act 1 x = x := by
  funext j
  simp only [act, Prod.fst_one, Prod.snd_one, inv_one, Units.val_one]
  exact (congrArg (· * (1 : Matrix (Fin d₀) (Fin d₀) ℂ)) (Matrix.one_mul (x j))).trans
    (Matrix.mul_one (x j))

lemma mem_closure_of_mem {S : Set (Coord d₀ d₁ → ℂ)} {y : Coord d₀ d₁ → ℂ} (hy : y ∈ S) :
    y ∈ zariskiClosure S := subset_zariskiClosure S hy

theorem Degenerates.act_right {a b : Rep ℂ d₀ d₁} (h : Degenerates a b) (g : GL (Fin d₀) ℂ × GL (Fin
    d₁) ℂ) :
    Degenerates a (Rep.act g b) :=
  degenerates_of_poly (Rep.act g) (actPoly g) (eval_actPoly g)
    (fun h' => mem_closure_of_mem ⟨_, ⟨g * h', rfl⟩, by rw [act_mul]⟩) h

theorem Degenerates.refl (a : Rep ℂ d₀ d₁) : Degenerates a a :=
  mem_closure_of_mem ⟨_, ⟨1, rfl⟩, by show flat (Rep.act 1 a) = flat a; rw [act_one]⟩

theorem Degenerates.of_act {a b : Rep ℂ d₀ d₁} (g : GL (Fin d₀) ℂ × GL (Fin d₁) ℂ)
    (h : Degenerates a b) : Degenerates (Rep.act g a) b := by
  have := degenerates_of_poly (a' := Rep.act g a) id (fun i => X i) (fun x i => by simp)
    (fun h' => mem_closure_of_mem ⟨_, ⟨h' * g⁻¹, rfl⟩, by
      simp only [id, act_mul, mul_assoc, inv_mul_cancel, mul_one]⟩) h
  exact this

theorem Degenerates.trans {a b c : Rep ℂ d₀ d₁} (hab : Degenerates a b) (hbc : Degenerates b c) :
    Degenerates a c := by
  intro f hf
  have hb : ∀ g, eval (flat (Rep.act g b)) f = 0 := fun g => (hab.act_right g) f hf
  have h' : ∀ f : MvPolynomial (Coord d₀ d₁) ℂ,
      (∀ y ∈ flat '' Set.range fun g => Rep.act g b, eval y f = 0) → eval (flat c) f = 0 := hbc
  exact h' f (by rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact hb g)

def bdGL {m n : ℕ} (g : GL (Fin m) ℂ) (h : GL (Fin n) ℂ) : GL (Fin (m + n)) ℂ where
  val := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (g : Matrix (Fin m) (Fin m) ℂ) 0 0 (h : Matrix (Fin n) (Fin n) ℂ))
  inv := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) 0 0
      ((h⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))
  val_inv := by
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  inv_val := by
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]

lemma bdGL_val {m n : ℕ} (g : GL (Fin m) ℂ) (h : GL (Fin n) ℂ) :
    ((bdGL g h : GL (Fin (m + n)) ℂ) : Matrix (Fin (m + n)) (Fin (m + n)) ℂ) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (g : Matrix (Fin m) (Fin m) ℂ) 0 0 (h : Matrix (Fin n) (Fin n) ℂ)) := rfl

lemma bdGL_inv {m n : ℕ} (g : GL (Fin m) ℂ) (h : GL (Fin n) ℂ) :
    (((bdGL g h)⁻¹ : GL (Fin (m + n)) ℂ) : Matrix (Fin (m + n)) (Fin (m + n)) ℂ) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) 0 0
          ((h⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) := rfl

lemma reindex_conj {m n p q : ℕ} (G : Matrix (Fin p) (Fin p) ℂ) (H : Matrix (Fin q) (Fin q) ℂ)
    (A : Matrix (Fin p) (Fin m) ℂ) (B : Matrix (Fin p) (Fin n) ℂ) (D : Matrix (Fin q) (Fin n) ℂ)
    (G' : Matrix (Fin m) (Fin m) ℂ) (H' : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks G 0 0 H) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B 0 D) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks G' 0 0 H') =
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (G * A * G') (G * B * H') 0 (H * D * H')) := by
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

lemma act_sum {z₀ z₁ : ℕ} (g : GL (Fin d₀) ℂ × GL (Fin d₁) ℂ) (a : Rep ℂ d₀ d₁) (z : Rep ℂ z₀ z₁) :
    (act g a).sum z = act (bdGL g.1 1, bdGL g.2 1) (a.sum z) := by
  funext j
  simp only [act, Rep.sum, bdGL_val, bdGL_inv]
  refine Eq.trans ?_ (reindex_conj _ _ _ _ _ _ _).symm
  congr 1
  rw [Matrix.fromBlocks_inj]
  refine ⟨rfl, by simp, rfl, by simp⟩

def sumPoly {z₀ z₁ : ℕ} (z : Rep ℂ z₀ z₁) :
    Coord (d₀ + z₀) (d₁ + z₁) → MvPolynomial (Coord d₀ d₁) ℂ := fun i =>
  match finSumFinEquiv.symm i.2.1, finSumFinEquiv.symm i.2.2 with
  | .inl r, .inl c => X (i.1, r, c)
  | .inr r, .inr c => C (z i.1 r c)
  | _, _ => 0

lemma eval_sumPoly {z₀ z₁ : ℕ} (z : Rep ℂ z₀ z₁) (x : Rep ℂ d₀ d₁) (i : Coord (d₀ + z₀) (d₁ + z₁)) :
    eval (flat x) (sumPoly z i) = flat (x.sum z) i := by
  obtain ⟨j, r, c⟩ := i
  simp only [sumPoly, flat, Rep.sum, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm r with r | r <;> rcases finSumFinEquiv.symm c with c | c <;> simp
  rfl

theorem Degenerates.sum {z₀ z₁ : ℕ} {a b : Rep ℂ d₀ d₁} (h : Degenerates a b) (z : Rep ℂ z₀ z₁) :
    Degenerates (a.sum z) (b.sum z) :=
  degenerates_of_poly (fun x => x.sum z) (sumPoly z) (eval_sumPoly z)
    (fun g => mem_closure_of_mem ⟨_, ⟨(bdGL g.1 1, bdGL g.2 1), rfl⟩, by rw [act_sum]⟩) h

def tri {w₀ w₁ : ℕ} (u : Rep ℂ d₀ d₁) (w : Rep ℂ w₀ w₁) (ξ : Fin 3 → Matrix (Fin d₁) (Fin w₀) ℂ) :
    Rep ℂ (d₀ + w₀) (d₁ + w₁) :=
  fun j => Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (u j) (ξ j) 0 (w j))

lemma tri_zero {w₀ w₁ : ℕ} (u : Rep ℂ d₀ d₁) (w : Rep ℂ w₀ w₁) : tri u w 0 = u.sum w := rfl

lemma tri_smul {w₀ w₁ : ℕ} (u : Rep ℂ d₀ d₁) (w : Rep ℂ w₀ w₁)
    (ξ : Fin 3 → Matrix (Fin d₁) (Fin w₀) ℂ) {τ : ℂ} (hτ : τ ≠ 0) :
    tri u w (τ • ξ) = act (bdGL (Units.mk0 τ hτ • 1) 1,
        bdGL (Units.mk0 τ hτ • 1) 1) (tri u w ξ) := by
  funext j
  simp only [act, tri, bdGL_val, bdGL_inv]
  refine Eq.trans ?_ (reindex_conj _ _ _ _ _ _ _).symm
  congr 1
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, rfl, by simp⟩
  · simp [Units.smul_def, smul_smul, hτ]
  · simp [Units.smul_def]

def triPoly {w₀ w₁ : ℕ} (u : Rep ℂ d₀ d₁) (w : Rep ℂ w₀ w₁) (ξ : Fin 3 → Matrix (Fin d₁) (Fin w₀) ℂ)
    :
    Coord (d₀ + w₀) (d₁ + w₁) → Polynomial ℂ := fun i =>
  match finSumFinEquiv.symm i.2.1, finSumFinEquiv.symm i.2.2 with
  | .inl r, .inl c => Polynomial.C (u i.1 r c)
  | .inl r, .inr c => Polynomial.C (ξ i.1 r c) * Polynomial.X
  | .inr r, .inr c => Polynomial.C (w i.1 r c)
  | .inr _, .inl _ => 0

lemma eval_triPoly {w₀ w₁ : ℕ} (u : Rep ℂ d₀ d₁) (w : Rep ℂ w₀ w₁)
    (ξ : Fin 3 → Matrix (Fin d₁) (Fin w₀) ℂ) (τ : ℂ) (i : Coord (d₀ + w₀) (d₁ + w₁)) :
    (triPoly u w ξ i).eval τ = flat (tri u w (τ • ξ)) i := by
  obtain ⟨j, r, c⟩ := i
  simp only [triPoly, flat, tri, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm r with r | r <;> rcases finSumFinEquiv.symm c with c | c <;>
    simp
  ring

theorem degenerates_tri {w₀ w₁ : ℕ} (u : Rep ℂ d₀ d₁) (w : Rep ℂ w₀ w₁)
    (ξ : Fin 3 → Matrix (Fin d₁) (Fin w₀) ℂ) : Degenerates (tri u w ξ) (u.sum w) := by
  intro f hf
  let q : Polynomial ℂ := MvPolynomial.aeval (triPoly u w ξ) f
  have hq : ∀ τ, q.eval τ = eval (flat (tri u w (τ • ξ))) f := by
    intro τ
    have h1 : (Polynomial.aeval τ).comp (MvPolynomial.aeval (triPoly u w ξ)) =
        MvPolynomial.aeval (flat (tri u w (τ • ξ))) := by
      rw [MvPolynomial.comp_aeval]
      congr 1
      funext i
      rw [Polynomial.coe_aeval_eq_eval]
      exact eval_triPoly u w ξ τ i
    have := congrArg (fun φ => φ f) h1
    simpa [Polynomial.coe_aeval_eq_eval, q] using this
  have hroots : ∀ τ : ℂ, τ ≠ 0 → q.IsRoot τ := by
    intro τ hτ
    rw [Polynomial.IsRoot, hq, tri_smul u w ξ hτ]
    exact hf _ ⟨_, ⟨_, rfl⟩, rfl⟩
  have hinf : ({0}ᶜ : Set ℂ).Infinite := (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q
    (hinf.mono fun τ hτ => hroots τ hτ)
  have := hq 0
  rw [hq0, Polynomial.eval_zero, zero_smul, tri_zero] at this
  exact this.symm

def glOfEquiv {d : ℕ} (e : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) : GL (Fin d) ℂ where
  val := LinearMap.toMatrix' (e : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
  inv := LinearMap.toMatrix' (e.symm : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
  val_inv := by rw [← LinearMap.toMatrix'_comp]; simp
  inv_val := by rw [← LinearMap.toMatrix'_comp]; simp

lemma conj_eq_of_mul_eq {K : Type*} [Field K] {m n : ℕ} (G : Matrix (Fin m) (Fin m) K)
    (A A' : Matrix (Fin m) (Fin n) K) (H H' : Matrix (Fin n) (Fin n) K) (hc : G * A = A' * H)
    (hH : H * H' = 1) : G * A * H' = A' := by
  rw [hc, Matrix.mul_assoc, hH, Matrix.mul_one]

set_option maxHeartbeats 1000000 in
lemma act_of_iso {a a' : Rep ℂ d₀ d₁} (e : KMod.Iso (toKMod a) (toKMod a')) :
    act (glOfEquiv e.e₀, glOfEquiv e.e₁) a = a' := by
  funext j
  have hc := congrArg LinearMap.toMatrix' (e.comm j)
  change LinearMap.toMatrix' ((e.e₁ : (Fin d₁ → ℂ) →ₗ[ℂ] _) ∘ₗ Matrix.toLin' (a j)) =
    LinearMap.toMatrix' (Matrix.toLin' (a' j) ∘ₗ (e.e₀ : (Fin d₀ → ℂ) →ₗ[ℂ] _)) at hc
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_toLin'] at hc
  have hH : LinearMap.toMatrix' (e.e₀ : (Fin d₀ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ)) *
      LinearMap.toMatrix' (e.e₀.symm : (Fin d₀ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ)) = 1 := by
    rw [← LinearMap.toMatrix'_comp]; simp
  exact conj_eq_of_mul_eq _ _ _ _ _ hc hH

theorem Degenerates.of_iso {a b a' b' : Rep ℂ d₀ d₁} (h : Degenerates a b)
    (ea : KMod.Iso (toKMod a) (toKMod a')) (eb : KMod.Iso (toKMod b) (toKMod b')) :
    Degenerates a' b' := by
  have h1 := (h.act_right (glOfEquiv eb.e₀, glOfEquiv eb.e₁)).of_act (glOfEquiv ea.e₀,
      glOfEquiv ea.e₁)
  rwa [act_of_iso ea, act_of_iso eb] at h1

end Rep

end

end B0078
