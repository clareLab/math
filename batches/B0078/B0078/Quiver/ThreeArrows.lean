module

public import B0078.Main

@[expose] public section

open Module Matrix

namespace B0078

noncomputable section

namespace ThreeArrows

variable {W B : Type} {s' t' : B → Vertex W}

def res {d : Vertex W → ℕ} (X : QRep s' t' d) :
    Rep ℂ (d none) (d (some none)) :=
  fun j => X (Sum.inl j)

lemma res_act {d : Vertex W → ℕ} (g : ∀ w, GL (Fin (d w)) ℂ)
    (X : QRep s' t' d) :
    res (QRep.act g X) = Rep.act (g none, g (some none)) (res X) := rfl

lemma res_sum {d e : Vertex W → ℕ} (X : QRep s' t' d)
    (Z : QRep s' t' e) :
    res (QRep.sum X Z) = Rep.sum (res X) (res Z) := rfl

lemma res_copies {d : Vertex W → ℕ} (X : QRep s' t' d) :
    ∀ k, res (QRep.copies k X) = Rep.copies k (res X)
  | 0 => rfl
  | k + 1 => by
    show Rep.sum (res (QRep.copies k X)) (res X) =
      Rep.sum (Rep.copies k (res X)) (res X)
    rw [res_copies X k]

lemma res_ext {d₀ d₁ : ℕ} (Y : Rep ℂ d₀ d₁) : res (QRep.ext s' t' Y) = Y := rfl

theorem degenerates_res {d : Vertex W → ℕ} {X Y : QRep s' t' d}
    (h : QRep.Degenerates X Y) : Rep.Degenerates (res X) (res Y) := by
  intro f hf
  let ι : Fin 3 × Fin (d (some none)) × Fin (d none) →
      (Σ α : Fin 3 ⊕ B, Fin (d (tgt t' α)) × Fin (d (src s' α))) :=
    fun x => ⟨Sum.inl x.1, x.2.1, x.2.2⟩
  have key : ∀ Z : QRep s' t' d, MvPolynomial.eval (Rep.flat (res Z)) f =
      MvPolynomial.eval (QRep.flat Z) (MvPolynomial.rename ι f) := fun Z => by
    rw [MvPolynomial.eval_rename]; rfl
  rw [key]
  refine h _ fun y hy => ?_
  obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := hy
  rw [← key, res_act]
  exact hf _ ⟨_, ⟨(g none, g (some none)), rfl⟩, rfl⟩

variable {e : Vertex W → ℕ}

def castL (e : Vertex W → ℕ) {a b : Vertex W} (h : a = b) :
    (Fin (e b) → ℂ) →ₗ[ℂ] (Fin (e a) → ℂ) := by
  subst h; exact LinearMap.id

lemma mat_eq {m n : Type*} [Fintype n] [DecidableEq n] {A A' : Matrix m n ℂ}
    (h : ∀ c, A *ᵥ c = A' *ᵥ c) : A = A' :=
  Matrix.toLin'.injective (LinearMap.ext h)

lemma vec_of_mul {l m n o : Type*} [Fintype m] [Fintype n] [Fintype o] {A : Matrix l m ℂ}
    {B : Matrix m n ℂ} {C : Matrix l o ℂ} {D : Matrix o n ℂ} (h : A * B = C * D) (c : n → ℂ) :
    A *ᵥ (B *ᵥ c) = C *ᵥ (D *ᵥ c) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

lemma mulVec_eq_zero_of {l m n : Type*} [Fintype m] [Fintype n] (A : Matrix l m ℂ)
    (B : Matrix m n ℂ) (hB : B = 0) (c : n → ℂ) : A *ᵥ (B *ᵥ c) = 0 := by
  rw [hB, Matrix.zero_mulVec, Matrix.mulVec_zero]

def Ksrc (X : QRep s' t' e) (w : Vertex W) :
    Submodule ℂ (Fin (e w) → ℂ) :=
  ⨅ (β : B) (h : s' β = w), LinearMap.ker (Matrix.toLin' (X (Sum.inr β)) ∘ₗ castL e h)

def V0 (X : QRep s' t' e) : Submodule ℂ (Fin (e none) → ℂ) :=
  Ksrc X none ⊓ ⨅ j : Fin 3, (Ksrc X (some none)).comap (Matrix.toLin' (X (Sum.inl j)))

lemma mem_V0_arr (X : QRep s' t' e) (j : Fin 3) (x : Fin (e none) → ℂ)
    (hx : x ∈ V0 X) : Matrix.toLin' (X (Sum.inl j)) x ∈ Ksrc X (some none) :=
  (Submodule.mem_iInf _).mp (Submodule.mem_inf.mp hx).2 j

def arrSub (X : QRep s' t' e) (j : Fin 3) : V0 X →ₗ[ℂ] Ksrc X (some none) :=
  (Matrix.toLin' (X (Sum.inl j))).restrict (mem_V0_arr X j)

abbrev Xsub (X : QRep s' t' e) : KMod where
  V₀ := V0 X
  V₁ := Ksrc X (some none)
  arr j := arrSub X j

variable {d₀ d₁ : ℕ}

lemma col_mem {Y : Rep ℂ d₀ d₁} {X : QRep s' t' e}
    (f : QRep.Hom (QRep.ext s' t' Y) X) (w : Vertex W)
    (c : Fin (QRep.dim d₀ d₁ w) → ℂ) : f.1 w *ᵥ c ∈ Ksrc X w := by
  refine (Submodule.mem_iInf _).mpr fun β => (Submodule.mem_iInf _).mpr fun h => ?_
  subst h
  rw [LinearMap.mem_ker]
  exact (vec_of_mul (f.2 (Sum.inr β)) c).symm.trans (mulVec_eq_zero_of _ _ rfl c)

lemma mem_V0 {Y : Rep ℂ d₀ d₁} {X : QRep s' t' e}
    (f : QRep.Hom (QRep.ext s' t' Y) X) (c : Fin d₀ → ℂ) :
    f.1 none *ᵥ c ∈ V0 X := by
  refine Submodule.mem_inf.mpr ⟨col_mem f none c, (Submodule.mem_iInf _).mpr fun j => ?_⟩
  have h : Matrix.toLin' (X (Sum.inl j)) (f.1 none *ᵥ c) = f.1 (some none) *ᵥ (Y j *ᵥ c) :=
    (vec_of_mul (f.2 (Sum.inl j)) c).symm
  show Matrix.toLin' (X (Sum.inl j)) (f.1 none *ᵥ c) ∈ Ksrc X (some none)
  exact h ▸ col_mem f (some none) (Y j *ᵥ c)

def homRightFun (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e)
    (f : QRep.Hom (QRep.ext s' t' Y) X) :
    KMod.homSpace (Rep.toKMod Y) (Xsub X) :=
  ⟨(LinearMap.codRestrict (V0 X) (Matrix.toLin' (f.1 none)) (mem_V0 f),
    LinearMap.codRestrict (Ksrc X (some none)) (Matrix.toLin' (f.1 (some none)))
      (col_mem f (some none))), fun j => by
    refine LinearMap.ext fun c => Subtype.ext ?_
    exact vec_of_mul (f.2 (Sum.inl j)) c⟩

def homRight (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e) :
    QRep.Hom (QRep.ext s' t' Y) X →ₗ[ℂ]
      KMod.homSpace (Rep.toKMod Y) (Xsub X) where
  toFun := homRightFun Y X
  map_add' f g := Subtype.ext (Prod.ext
    (LinearMap.ext fun c => Subtype.ext (Matrix.add_mulVec (f.1 none) (g.1 none) c))
    (LinearMap.ext fun c => Subtype.ext (Matrix.add_mulVec (f.1 (some none)) (g.1 (some none)) c)))
  map_smul' a f := Subtype.ext (Prod.ext
    (LinearMap.ext fun c => Subtype.ext (Matrix.smul_mulVec a (f.1 none) c))
    (LinearMap.ext fun c => Subtype.ext (Matrix.smul_mulVec a (f.1 (some none)) c)))

lemma zero_cols {w : W} {m : Type*} (A A' : Matrix m (Fin (QRep.dim d₀ d₁
    (some (some w)))) ℂ) : A = A' :=
  Matrix.ext fun _ j => j.elim0

lemma zero_rows {w : W} {n : Type*} (A A' : Matrix (Fin (QRep.dim d₀ d₁
    (some (some w)))) n ℂ) : A = A' :=
  Matrix.ext fun i _ => i.elim0

lemma homRight_injective (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e) :
    Function.Injective (homRight Y X) := by
  intro f g h
  have h0 := congrArg (fun φ => (φ.1.1 : (Fin d₀ → ℂ) →ₗ[ℂ] V0 X)) h
  have h1 := congrArg (fun φ => (φ.1.2 : (Fin d₁ → ℂ) →ₗ[ℂ] Ksrc X (some none))) h
  refine Subtype.ext (funext fun w => ?_)
  rcases w with _ | _ | w
  · exact mat_eq fun c => congrArg Subtype.val (LinearMap.congr_fun h0 c)
  · exact mat_eq fun c => congrArg Subtype.val (LinearMap.congr_fun h1 c)
  · exact zero_cols _ _

def matRight (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e)
    (g : KMod.homSpace (Rep.toKMod Y) (Xsub X)) :
    ∀ w, Matrix (Fin (e w)) (Fin (QRep.dim d₀ d₁ w)) ℂ
  | none => LinearMap.toMatrix' ((V0 X).subtype ∘ₗ g.1.1)
  | some none => LinearMap.toMatrix' ((Ksrc X (some none)).subtype ∘ₗ g.1.2)
  | some (some _) => 0

lemma matRight_col (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e)
    (g : KMod.homSpace (Rep.toKMod Y) (Xsub X)) (w : Vertex W)
    (c : Fin (QRep.dim d₀ d₁ w) → ℂ) : matRight Y X g w *ᵥ c ∈ Ksrc X w := by
  rcases w with _ | _ | w
  · rw [matRight, LinearMap.toMatrix'_mulVec]
    exact (Submodule.mem_inf.mp (g.1.1 c).2).1
  · rw [matRight, LinearMap.toMatrix'_mulVec]
    exact (g.1.2 c).2
  · rw [matRight, Matrix.zero_mulVec]
    exact Submodule.zero_mem _

lemma matRight_mem (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e)
    (g : KMod.homSpace (Rep.toKMod Y) (Xsub X)) :
    matRight Y X g ∈ QRep.Hom (QRep.ext s' t' Y) X := by
  have e0 : ∀ v, matRight Y X g none *ᵥ v = ((g.1.1 v : V0 X) : Fin (e none) → ℂ) :=
    fun v => LinearMap.toMatrix'_mulVec _ v
  have e1 : ∀ v, matRight Y X g (some none) *ᵥ v =
      ((g.1.2 v : Ksrc X (some none)) : Fin (e (some none)) → ℂ) :=
    fun v => LinearMap.toMatrix'_mulVec _ v
  intro α
  rcases α with j | β
  · refine mat_eq fun c => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact ((e1 _).trans (congrArg Subtype.val (LinearMap.congr_fun (g.2 j) c))).trans
      (congrArg (Matrix.mulVec (X (Sum.inl j))) (e0 c).symm)
  · refine mat_eq fun c => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine (mulVec_eq_zero_of _ _ rfl c).trans ?_
    have hc := matRight_col Y X g (s' β) c
    have := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hc β) rfl
    exact (LinearMap.mem_ker.mp this).symm

lemma homRight_surjective (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e) :
    Function.Surjective (homRight Y X) := by
  intro g
  refine ⟨⟨matRight Y X g, matRight_mem Y X g⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact LinearMap.ext fun c => Subtype.ext (LinearMap.toMatrix'_mulVec _ c)
  · exact LinearMap.ext fun c => Subtype.ext (LinearMap.toMatrix'_mulVec _ c)

theorem finrank_hom_ext_left (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e) :
    finrank ℂ (QRep.Hom (QRep.ext s' t' Y) X) =
      KMod.hdim (Rep.toKMod Y) (Xsub X) :=
  (LinearEquiv.ofBijective (homRight Y X)
    ⟨homRight_injective Y X, homRight_surjective Y X⟩).finrank_eq

def Itgt (X : QRep s' t' e) (w : Vertex W) :
    Submodule ℂ (Fin (e w) → ℂ) :=
  ⨆ (β : B) (h : t' β = w), LinearMap.range (castL e h.symm ∘ₗ Matrix.toLin' (X (Sum.inr β)))

def I1 (X : QRep s' t' e) : Submodule ℂ (Fin (e (some none)) → ℂ) :=
  Itgt X (some none) ⊔ ⨆ j : Fin 3, (Itgt X none).map (Matrix.toLin' (X (Sum.inl j)))

lemma Itgt_le_I1 (X : QRep s' t' e) (j : Fin 3) :
    Itgt X none ≤ (I1 X).comap (Matrix.toLin' (X (Sum.inl j))) :=
  Submodule.map_le_iff_le_comap.mp (le_sup_of_le_right (le_iSup_of_le j le_rfl))

def arrQ (X : QRep s' t' e) (j : Fin 3) :
    ((Fin (e none) → ℂ) ⧸ Itgt X none) →ₗ[ℂ] ((Fin (e (some none)) → ℂ) ⧸ I1 X) :=
  (Itgt X none).mapQ (I1 X) (Matrix.toLin' (X (Sum.inl j))) (Itgt_le_I1 X j)

abbrev Xquot (X : QRep s' t' e) : KMod where
  V₀ := (Fin (e none) → ℂ) ⧸ Itgt X none
  V₁ := (Fin (e (some none)) → ℂ) ⧸ I1 X
  arr j := arrQ X j

lemma kill_row {Y : Rep ℂ d₀ d₁} {X : QRep s' t' e}
    (f : QRep.Hom X (QRep.ext s' t' Y)) (w : Vertex W) :
    Itgt X w ≤ LinearMap.ker (Matrix.toLin' (f.1 w)) := by
  refine iSup_le fun β => iSup_le fun h => ?_
  subst h
  intro y hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  rw [LinearMap.mem_ker]
  exact (vec_of_mul (f.2 (Sum.inr β)) x).trans (Matrix.zero_mulVec _)

lemma kill_I1 {Y : Rep ℂ d₀ d₁} {X : QRep s' t' e}
    (f : QRep.Hom X (QRep.ext s' t' Y)) :
    I1 X ≤ LinearMap.ker (Matrix.toLin' (f.1 (some none))) := by
  refine sup_le (kill_row f _) (iSup_le fun j => Submodule.map_le_iff_le_comap.mpr ?_)
  intro x hx
  have hx0 : f.1 none *ᵥ x = 0 := LinearMap.mem_ker.mp (kill_row f none hx)
  rw [Submodule.mem_comap, LinearMap.mem_ker]
  exact (vec_of_mul (f.2 (Sum.inl j)) x).trans
    ((congrArg (Matrix.mulVec (Y j)) hx0).trans (Matrix.mulVec_zero _))

def homLeftFun (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e)
    (f : QRep.Hom X (QRep.ext s' t' Y)) :
    KMod.homSpace (Xquot X) (Rep.toKMod Y) :=
  ⟨((Itgt X none).liftQ (Matrix.toLin' (f.1 none)) (kill_row f none),
    (I1 X).liftQ (Matrix.toLin' (f.1 (some none))) (kill_I1 f)), fun j => by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    exact vec_of_mul (f.2 (Sum.inl j)) x⟩

def homLeft (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e) :
    QRep.Hom X (QRep.ext s' t' Y) →ₗ[ℂ]
      KMod.homSpace (Xquot X) (Rep.toKMod Y) where
  toFun := homLeftFun Y X
  map_add' f g := Subtype.ext (Prod.ext
    (Submodule.linearMap_qext _ (LinearMap.ext fun x =>
      Matrix.add_mulVec (f.1 none) (g.1 none) x))
    (Submodule.linearMap_qext _ (LinearMap.ext fun x =>
      Matrix.add_mulVec (f.1 (some none)) (g.1 (some none)) x)))
  map_smul' a f := Subtype.ext (Prod.ext
    (Submodule.linearMap_qext _ (LinearMap.ext fun x => Matrix.smul_mulVec a (f.1 none) x))
    (Submodule.linearMap_qext _ (LinearMap.ext fun x =>
      Matrix.smul_mulVec a (f.1 (some none)) x)))

lemma homLeft_injective (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e) :
    Function.Injective (homLeft Y X) := by
  intro f g h
  have h0 := congrArg (fun φ => (φ.1.1 : (Xquot X).V₀ →ₗ[ℂ] (Fin d₀ → ℂ))) h
  have h1 := congrArg (fun φ => (φ.1.2 : (Xquot X).V₁ →ₗ[ℂ] (Fin d₁ → ℂ))) h
  refine Subtype.ext (funext fun w => ?_)
  rcases w with _ | _ | w
  · exact mat_eq fun c => LinearMap.congr_fun h0 (Submodule.Quotient.mk c)
  · exact mat_eq fun c => LinearMap.congr_fun h1 (Submodule.Quotient.mk c)
  · exact zero_rows _ _

def matLeft (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e)
    (g : KMod.homSpace (Xquot X) (Rep.toKMod Y)) :
    ∀ w, Matrix (Fin (QRep.dim d₀ d₁ w)) (Fin (e w)) ℂ
  | none => LinearMap.toMatrix' (g.1.1 ∘ₗ (Itgt X none).mkQ)
  | some none => LinearMap.toMatrix' (g.1.2 ∘ₗ (I1 X).mkQ)
  | some (some _) => 0

lemma matLeft_apply0 (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e)
    (g : KMod.homSpace (Xquot X) (Rep.toKMod Y)) (v : Fin (e none) → ℂ) :
    matLeft Y X g none *ᵥ v = g.1.1 (Submodule.Quotient.mk v) :=
  LinearMap.toMatrix'_mulVec _ v

lemma matLeft_apply1 (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e)
    (g : KMod.homSpace (Xquot X) (Rep.toKMod Y)) (v : Fin (e (some none)) → ℂ) :
    matLeft Y X g (some none) *ᵥ v = g.1.2 (Submodule.Quotient.mk v) :=
  LinearMap.toMatrix'_mulVec _ v

lemma matLeft_kill (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e)
    (g : KMod.homSpace (Xquot X) (Rep.toKMod Y)) (w : Vertex W)
    (x : Fin (e w) → ℂ) (hx : x ∈ Itgt X w) : matLeft Y X g w *ᵥ x = 0 := by
  rcases w with _ | _ | w
  · rw [matLeft_apply0]
    exact (congrArg g.1.1 ((Submodule.Quotient.mk_eq_zero _).mpr hx)).trans (map_zero _)
  · rw [matLeft_apply1]
    exact (congrArg g.1.2 ((Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_sup_left hx : x ∈ I1 X))).trans (map_zero _)
  · exact funext fun i => i.elim0

lemma matLeft_mem (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e)
    (g : KMod.homSpace (Xquot X) (Rep.toKMod Y)) :
    matLeft Y X g ∈ QRep.Hom X (QRep.ext s' t' Y) := by
  intro α
  rcases α with j | β
  · refine mat_eq fun c => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact ((matLeft_apply1 Y X g _).trans
      (LinearMap.congr_fun (g.2 j) (Submodule.Quotient.mk c))).trans
      (congrArg (Matrix.mulVec (Y j)) (matLeft_apply0 Y X g c).symm)
  · refine mat_eq fun c => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine (matLeft_kill Y X g (t' β) _ ?_).trans (Matrix.zero_mulVec _).symm
    exact Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem rfl
      (LinearMap.mem_range.mpr ⟨c, rfl⟩))

lemma homLeft_surjective (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e) :
    Function.Surjective (homLeft Y X) := by
  intro g
  refine ⟨⟨matLeft Y X g, matLeft_mem Y X g⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact Submodule.linearMap_qext _ (LinearMap.ext fun c => LinearMap.toMatrix'_mulVec _ c)
  · exact Submodule.linearMap_qext _ (LinearMap.ext fun c => LinearMap.toMatrix'_mulVec _ c)

theorem finrank_hom_ext_right (Y : Rep ℂ d₀ d₁) (X : QRep s' t' e) :
    finrank ℂ (QRep.Hom X (QRep.ext s' t' Y)) =
      KMod.hdim (Xquot X) (Rep.toKMod Y) :=
  (LinearEquiv.ofBijective (homLeft Y X)
    ⟨homLeft_injective Y X, homLeft_surjective Y X⟩).finrank_eq

end ThreeArrows

open ThreeArrows Curve in
theorem threeArrowQuivers : Statements.ThreeArrowQuivers := by
  intro W B s' t'
  refine ⟨fun X => ?_, fun X => ?_, fun k hk {z} Z h => ?_⟩
  · rw [finrank_hom_ext_right, finrank_hom_ext_right,
      isoM.hdim_right, isoN.hdim_right]
    exact hom_order_right vp _
  · rw [finrank_hom_ext_left, finrank_hom_ext_left,
      isoM.hdim_left, isoN.hdim_left]
    exact hom_order_left vp _
  · have h' := degenerates_res h
    rw [res_sum, res_sum, res_copies, res_copies, res_ext, res_ext] at h'
    exact homOrderWithoutStableDegeneration.2.2 k hk _ h'

end

end B0078
