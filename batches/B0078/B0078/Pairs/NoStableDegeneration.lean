module

public import B0078.Pairs.ToRep
public import B0078.Pairs.Pencil
public import B0078.Kronecker.NoStableDegeneration

@[expose] public section

open Module Matrix

namespace B0078

noncomputable section

namespace KMod

variable {U V W X : KMod}

def Iso.sumAssoc (U V W : KMod) : Iso (sum (sum U V) W) (sum U (sum V W)) where
  e₀ := LinearEquiv.prodAssoc ℂ _ _ _
  e₁ := LinearEquiv.prodAssoc ℂ _ _ _
  comm _j := LinearMap.ext fun _x => rfl

def Iso.sumSumSum (U V W X : KMod) : Iso (sum (sum U V) (sum W X)) (sum (sum U W) (sum V X)) where
  e₀ := LinearEquiv.prodProdProdComm ℂ _ _ _ _
  e₁ := LinearEquiv.prodProdProdComm ℂ _ _ _ _
  comm _j := LinearMap.ext fun _x => rfl

def Iso.copiesSum (V W : KMod) : (k : ℕ) → Iso (copies k (sum V W)) (sum (copies k V) (copies k W))
  | 0 => (Iso.zeroSum zero zero).symm
  | k + 1 => ((Iso.copiesSum V W k).sumCongr (Iso.refl _)).trans (Iso.sumSumSum _ _ _ _)

abbrev zeroArr (A B : Type) [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] [AddCommGroup B]
    [Module ℂ B] [FiniteDimensional ℂ B] : KMod := ⟨A, B, fun _ => 0⟩

end KMod

namespace PMod

open KMod

def conjEnd {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (e : A ≃ₗ[ℂ] B) : Module.End ℂ A →ₐ[ℂ] Module.End ℂ B where
  toFun f := (e : A →ₗ[ℂ] B) ∘ₗ f ∘ₗ (e.symm : B →ₗ[ℂ] A)
  map_one' := LinearMap.ext fun b => by simp
  map_mul' f g := LinearMap.ext fun b => by simp
  map_zero' := LinearMap.ext fun b => by simp
  map_add' f g := LinearMap.ext fun b => by simp
  commutes' c := LinearMap.ext fun b => by simp

abbrev pairToKMod (U : PMod) : KMod := ⟨U.V, U.V, fun j => LagrangeIdem.P (U.X 0) (U.X 1) j⟩

def pairToKModIso {U U' : PMod} (e : Iso U U') : KMod.Iso (pairToKMod U) (pairToKMod U') where
  e₀ := e.e
  e₁ := e.e
  comm j := by
    have h0 : conjEnd e.e (U.X 0) = U'.X 0 := LinearMap.ext fun v => by
      simp [conjEnd, e.comm_apply]
    have h1 : conjEnd e.e (U.X 1) = U'.X 1 := LinearMap.ext fun v => by
      simp [conjEnd, e.comm_apply]
    have := LagrangeIdem.P_map (conjEnd e.e) (U.X 0) (U.X 1) j
    rw [h0, h1] at this
    show (e.e : U.V →ₗ[ℂ] U'.V) ∘ₗ LagrangeIdem.P (U.X 0) (U.X 1) j =
      LagrangeIdem.P (U'.X 0) (U'.X 1) j ∘ₗ (e.e : U.V →ₗ[ℂ] U'.V)
    rw [← this]
    exact LinearMap.ext fun v => by simp [conjEnd]

def pairToKModMat {n : ℕ} (X : Pair ℂ n) :
    KMod.Iso (Rep.toKMod (Pair.toRep X)) (pairToKMod (Pair.toPMod X)) where
  e₀ := LinearEquiv.refl ℂ _
  e₁ := LinearEquiv.refl ℂ _
  comm j := by
    have := LagrangeIdem.P_map (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom (X 0) (X 1) j
    show Matrix.toLin' (LagrangeIdem.P (X 0) (X 1) j) ∘ₗ LinearMap.id =
      LinearMap.id ∘ₗ LagrangeIdem.P (Matrix.toLin' (X 0)) (Matrix.toLin' (X 1)) j
    rw [LinearMap.comp_id, LinearMap.id_comp]
    exact this

def diag4 (V : KMod) : (ℂ × ℂ × ℂ × ℂ) →ₐ[ℂ] Module.End ℂ (encK V).V where
  toFun t :=
    { toFun := fun x => (t.1 • x.1, t.2.1 • x.2.1, t.2.2.1 • x.2.2.1, t.2.2.2 • x.2.2.2)
      map_add' := fun x y => by ext <;> simp [smul_add]
      map_smul' := fun c x => by ext <;> simp [smul_comm c] }
  map_one' := LinearMap.ext fun x => by ext <;> simp
  map_mul' s t := LinearMap.ext fun x => by ext <;> simp [mul_smul]
  map_zero' := LinearMap.ext fun x => by ext <;> simp
  map_add' s t := LinearMap.ext fun x => by ext <;> simp [add_smul]
  commutes' c := LinearMap.ext fun x => by ext <;> simp [Algebra.algebraMap_eq_smul_one]

lemma encX₁_eq (V : KMod) : encX₁ V = diag4 V (0, 1, 2, 3) :=
  LinearMap.ext fun x => by
    show encX₁ V x = ((0 : ℂ) • x.1, (1 : ℂ) • x.2.1, (2 : ℂ) • x.2.2.1, (3 : ℂ) • x.2.2.2)
    ext <;> simp [encX₁]

lemma E_vals : LagrangeIdem.E ((0, 1, 2, 3) : ℂ × ℂ × ℂ × ℂ) =
    ![(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)] := by
  funext i
  fin_cases i <;> ext <;>
    simp [LagrangeIdem.E, Prod.fst_mul, Prod.snd_mul, Prod.fst_sub, Prod.snd_sub, Prod.fst_one,
      Prod.snd_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_ofNat, Prod.snd_ofNat] <;> norm_num

lemma E_enc (V : KMod) (i : Fin 4) :
    LagrangeIdem.E (encX₁ V) i = diag4 V (![(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0,
        1)] i) := by
  rw [encX₁_eq, ← LagrangeIdem.E_map, E_vals]

lemma E₀_enc (V : KMod) (x : (encK V).V) : LagrangeIdem.E (encX₁ V) 0 x = (x.1, 0, 0, 0) := by
  rw [E_enc]
  change ((1 : ℂ) • x.1, (0 : ℂ) • x.2.1, (0 : ℂ) • x.2.2.1, (0 : ℂ) • x.2.2.2) = _
  simp

lemma E₁_enc (V : KMod) (x : (encK V).V) : LagrangeIdem.E (encX₁ V) 1 x = (0, x.2.1, 0, 0) := by
  rw [E_enc]
  change ((0 : ℂ) • x.1, (1 : ℂ) • x.2.1, (0 : ℂ) • x.2.2.1, (0 : ℂ) • x.2.2.2) = _
  simp

lemma E₂_enc (V : KMod) (x : (encK V).V) : LagrangeIdem.E (encX₁ V) 2 x = (0, 0, x.2.2.1, 0) := by
  rw [E_enc]
  change ((0 : ℂ) • x.1, (0 : ℂ) • x.2.1, (1 : ℂ) • x.2.2.1, (0 : ℂ) • x.2.2.2) = _
  simp

lemma E₃_enc (V : KMod) (x : (encK V).V) : LagrangeIdem.E (encX₁ V) 3 x = (0, 0, 0, x.2.2.2) := by
  rw [E_enc]
  change ((0 : ℂ) • x.1, (0 : ℂ) • x.2.1, (0 : ℂ) • x.2.2.1, (1 : ℂ) • x.2.2.2) = _
  simp

lemma P_enc (V : KMod) (j : Fin 3) (x : (encK V).V) :
    LagrangeIdem.P (encX₁ V) (encX₂ V) j x = (0, 0, 0, V.arr j x.1) := by
  fin_cases j <;> simp [LagrangeIdem.P, E₀_enc, E₁_enc, E₂_enc, E₃_enc, encX₂]

abbrev zeroPart (V : KMod) : KMod := KMod.zeroArr (V.V₀ × V.V₀ × V.V₁) (V.V₀ × V.V₀ × V.V₀)

def pairToKModEnc (V : KMod) : KMod.Iso (pairToKMod (encK V)) (KMod.sum V (zeroPart V)) where
  e₀ := LinearEquiv.refl ℂ _
  e₁ :=
    { toFun := fun x => (x.2.2.2, x.1, x.2.1, x.2.2.1)
      invFun := fun y => (y.2.1, y.2.2.1, y.2.2.2, y.1)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  comm j := LinearMap.ext fun x => by
    show _ = (V.arr j x.1, 0)
    simp only [LinearMap.comp_apply]
    change (fun x => (x.2.2.2, x.1, x.2.1, x.2.2.1)) (LagrangeIdem.P (encX₁ V) (encX₂ V) j x) = _
    rw [P_enc]
    rfl

def zeroPartIso : KMod.Iso (zeroPart Curve.Mk) (zeroPart Curve.Nk) where
  e₀ := LinearEquiv.ofFinrankEq _ _ (by
    simp only [finrank_prod, ← isoM.e₀.finrank_eq, ← isoM.e₁.finrank_eq, ← isoN.e₀.finrank_eq,
      ← isoN.e₁.finrank_eq])
  e₁ := LinearEquiv.ofFinrankEq _ _ (by
    simp only [finrank_prod, ← isoM.e₀.finrank_eq, ← isoN.e₀.finrank_eq])
  comm j := LinearMap.ext fun x => by simp

end PMod

open KMod PMod

theorem Pair.degenerates_toRep {n : ℕ} {X Y : Pair ℂ n} (h : Pair.Degenerates X Y) :
    Rep.Degenerates (Pair.toRep X) (Pair.toRep Y) := by
  classical
  let Xg : Pair (MvPolynomial (Fin 2 × Fin n × Fin n) ℂ) n :=
    fun i => Matrix.of fun a b => MvPolynomial.X (i, a, b)
  have hXg : ∀ X' : Pair ℂ n, Xg.map (MvPolynomial.aeval (Pair.flat X')).toRingHom = X' := by
    intro X'
    funext i
    ext a b
    simp [Xg, Pair.map, Pair.flat, MvPolynomial.eval_X]
  have hR : ∀ (X' : Pair ℂ n) x, MvPolynomial.aeval (Pair.flat X')
      (Pair.toRep Xg x.1 x.2.1 x.2.2) = Rep.flat (Pair.toRep X') x := by
    intro X' x
    have := congrArg (fun R => Rep.flat R x)
      (Pair.toRep_map (MvPolynomial.aeval (Pair.flat X')) Xg)
    rw [hXg X'] at this
    exact this
  have hpull : ∀ (f : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ) (X' : Pair ℂ n),
      MvPolynomial.eval (Pair.flat X')
        (MvPolynomial.aeval (fun x => Pair.toRep Xg x.1 x.2.1 x.2.2) f) =
      MvPolynomial.eval (Rep.flat (Pair.toRep X')) f := by
    intro f X'
    have h1 : (MvPolynomial.aeval (Pair.flat X')).comp
        (MvPolynomial.aeval fun x => Pair.toRep Xg x.1 x.2.1 x.2.2) =
        MvPolynomial.aeval (Rep.flat (Pair.toRep X')) := by
      rw [MvPolynomial.comp_aeval]
      congr 1
      funext x
      exact hR X' x
    exact congrArg (fun φ => φ f) h1
  intro f hf
  have h' : ∀ f : MvPolynomial (Fin 2 × Fin n × Fin n) ℂ,
      (∀ y ∈ Pair.flat '' Set.range fun g => Pair.conj g X, MvPolynomial.eval y f = 0) →
      MvPolynomial.eval (Pair.flat Y) f = 0 := h
  rw [← hpull]
  refine h' _ ?_
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  rw [hpull, Pair.toRep_conj]
  exact hf _ ⟨_, ⟨(g, g), rfl⟩, rfl⟩

def isoKModA (k : ℕ) {z : ℕ} (Z : Pair ℂ z) :
    KMod.Iso (Rep.toKMod (Pair.toRep ((Apair.copies k).sum Z)))
      (KMod.sum (copies k Curve.Mk) (KMod.sum (copies k (zeroPart Curve.Nk))
        (Rep.toKMod (Pair.toRep Z)))) :=
  (Rep.isoOfEq (by rw [Pair.toRep_sum, Pair.toRep_copies])).trans
    ((Rep.isoSum _ _).trans ((((Rep.isoCopies _ k).trans
      ((((pairToKModMat Apair).trans ((pairToKModIso isoA).trans ((pairToKModEnc Curve.Mk).trans
        ((Iso.refl _).sumCongr zeroPartIso)))).copiesCongr k).trans
          (Iso.copiesSum _ _ k))).sumCongr (Iso.refl _)).trans (Iso.sumAssoc _ _ _)))

def isoKModB (k : ℕ) {z : ℕ} (Z : Pair ℂ z) :
    KMod.Iso (Rep.toKMod (Pair.toRep ((Bpair.copies k).sum Z)))
      (KMod.sum (copies k Curve.Nk) (KMod.sum (copies k (zeroPart Curve.Nk))
        (Rep.toKMod (Pair.toRep Z)))) :=
  (Rep.isoOfEq (by rw [Pair.toRep_sum, Pair.toRep_copies])).trans
    ((Rep.isoSum _ _).trans ((((Rep.isoCopies _ k).trans
      ((((pairToKModMat Bpair).trans ((pairToKModIso isoB).trans
        (pairToKModEnc Curve.Nk))).copiesCongr k).trans
          (Iso.copiesSum _ _ k))).sumCongr (Iso.refl _)).trans (Iso.sumAssoc _ _ _)))

theorem pair_no_stable_degeneration {k : ℕ} (hk : 1 ≤ k) {z : ℕ} (Z : Pair ℂ z) :
    ¬ Pair.Degenerates ((Apair.copies k).sum Z) ((Bpair.copies k).sum Z) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  intro h
  obtain ⟨W, ⟨s⟩⟩ := OrbitClosure.exists_ses_of_degenerates (Pair.degenerates_toRep h)
  exact (Curve.no_ses n _ W).false
    (s.ofIso (isoKModB (n + 1) Z) ((isoKModA (n + 1) Z).sumCongr (Iso.refl _)) (Iso.refl _))

end

end B0078
