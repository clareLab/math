module

public import B0078.Kronecker.Basic

@[expose] public section

open Module

namespace B0078

noncomputable section

structure PMod where
  V : Type
  [acg : AddCommGroup V]
  [mod : Module ℂ V]
  [fin : FiniteDimensional ℂ V]
  X : Fin 2 → V →ₗ[ℂ] V

attribute [instance] PMod.acg PMod.mod PMod.fin

namespace PMod

variable {U V W Y : PMod}

def homSpace (U V : PMod) : Submodule ℂ (U.V →ₗ[ℂ] V.V) where
  carrier := {f | ∀ i, f ∘ₗ U.X i = V.X i ∘ₗ f}
  add_mem' {f g} hf hg i := by
    simp only [Set.mem_ofPred_eq] at *
    rw [LinearMap.add_comp, LinearMap.comp_add, hf i, hg i]
  zero_mem' i := by simp
  smul_mem' c f hf i := by
    simp only [Set.mem_ofPred_eq] at *
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hf i]

def hdim (U V : PMod) : ℕ := finrank ℂ (homSpace U V)

structure Mor (U V : PMod) where
  f : U.V →ₗ[ℂ] V.V
  comm : ∀ i, f ∘ₗ U.X i = V.X i ∘ₗ f

structure SES (U V W : PMod) where
  i : Mor U V
  p : Mor V W
  inj : Function.Injective i.f
  surj : Function.Surjective p.f
  exact : Function.Exact i.f p.f

theorem hdim_le_of_ses (Y : PMod) (s : SES U V W) : hdim Y V ≤ hdim Y U + hdim Y W := by
  let post : ∀ {A B : PMod}, Mor A B → homSpace Y A →ₗ[ℂ] homSpace Y B := fun g =>
    { toFun := fun f => ⟨g.f ∘ₗ f.1, fun i => by
        rw [LinearMap.comp_assoc, f.2 i, ← LinearMap.comp_assoc, g.comm i, LinearMap.comp_assoc]⟩
      map_add' := fun f f' => Subtype.ext (LinearMap.comp_add _ _ _)
      map_smul' := fun c f => Subtype.ext (LinearMap.comp_smul _ _ _) }
  have hker : LinearMap.ker (post s.p) ≤ LinearMap.range (post s.i) := by
    intro f hf
    have hf0 : s.p.f ∘ₗ f.1 = 0 := congrArg Subtype.val hf
    obtain ⟨g, hg⟩ := KMod.exists_factor_inj s.inj (f := f.1) fun a =>
      (s.exact (f.1 a)).mp (by simpa using congrArg (fun h => h a) hf0)
    have hcomm : ∀ i, g ∘ₗ Y.X i = U.X i ∘ₗ g := by
      intro i
      apply (LinearMap.cancel_left s.inj).mp
      conv_rhs => rw [← LinearMap.comp_assoc, s.i.comm i, LinearMap.comp_assoc, hg]
      rw [← LinearMap.comp_assoc, hg, f.2 i]
    exact ⟨⟨g, hcomm⟩, Subtype.ext hg⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (post s.p)
  have h2 : finrank ℂ (LinearMap.ker (post s.p)) ≤ hdim Y U :=
    (Submodule.finrank_mono hker).trans (LinearMap.finrank_range_le _)
  have h3 : finrank ℂ (LinearMap.range (post s.p)) ≤ hdim Y W := Submodule.finrank_le _
  unfold hdim at *
  omega

theorem hdim_le_of_ses' (Y : PMod) (s : SES U V W) : hdim V Y ≤ hdim U Y + hdim W Y := by
  let pre : ∀ {A B : PMod}, Mor A B → homSpace B Y →ₗ[ℂ] homSpace A Y := fun g =>
    { toFun := fun f => ⟨f.1 ∘ₗ g.f, fun i => by
        rw [LinearMap.comp_assoc, g.comm i, ← LinearMap.comp_assoc, f.2 i, LinearMap.comp_assoc]⟩
      map_add' := fun f f' => Subtype.ext (LinearMap.add_comp _ _ _)
      map_smul' := fun c f => Subtype.ext (LinearMap.smul_comp _ _ _) }
  have hker : LinearMap.ker (pre s.i) ≤ LinearMap.range (pre s.p) := by
    intro f hf
    have hf0 : f.1 ∘ₗ s.i.f = 0 := congrArg Subtype.val hf
    obtain ⟨g, hg⟩ := KMod.exists_factor_surj s.surj (f := f.1) fun a ha => by
      obtain ⟨u, rfl⟩ := (s.exact a).mp ha
      simpa using congrArg (fun h => h u) hf0
    have hcomm : ∀ i, g ∘ₗ W.X i = Y.X i ∘ₗ g := by
      intro i
      apply (LinearMap.cancel_right s.surj).mp
      rw [LinearMap.comp_assoc, ← s.p.comm i, ← LinearMap.comp_assoc, hg, f.2 i,
        LinearMap.comp_assoc, hg]
    exact ⟨⟨g, hcomm⟩, Subtype.ext hg⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (pre s.i)
  have h2 : finrank ℂ (LinearMap.ker (pre s.i)) ≤ hdim W Y :=
    (Submodule.finrank_mono hker).trans (LinearMap.finrank_range_le _)
  have h3 : finrank ℂ (LinearMap.range (pre s.i)) ≤ hdim U Y := Submodule.finrank_le _
  unfold hdim at *
  omega

structure Iso (U V : PMod) where
  e : U.V ≃ₗ[ℂ] V.V
  comm : ∀ i, (e : U.V →ₗ[ℂ] V.V) ∘ₗ U.X i = V.X i ∘ₗ (e : U.V →ₗ[ℂ] V.V)

lemma Iso.comm_apply (e : Iso U V) (i : Fin 2) (u : U.V) : e.e (U.X i u) = V.X i (e.e u) := by
  simpa using congrArg (fun g => g u) (e.comm i)

lemma Iso.symm_comm_apply (e : Iso U V) (i : Fin 2) (v : V.V) :
    e.e.symm (V.X i v) = U.X i (e.e.symm v) := by
  rw [LinearEquiv.symm_apply_eq, e.comm_apply, LinearEquiv.apply_symm_apply]

def Iso.homRight (e : Iso U V) (Y : PMod) : homSpace Y U ≃ₗ[ℂ] homSpace Y V where
  toFun f := ⟨(e.e : U.V →ₗ[ℂ] V.V) ∘ₗ f.1, fun i => LinearMap.ext fun y => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← e.comm_apply]; exact congrArg e.e (congrArg (fun g => g y) (f.2 i))⟩
  invFun f := ⟨(e.e.symm : V.V →ₗ[ℂ] U.V) ∘ₗ f.1, fun i => LinearMap.ext fun y => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← e.symm_comm_apply]; exact congrArg e.e.symm (congrArg (fun g => g y) (f.2 i))⟩
  map_add' f f' := by ext; simp
  map_smul' c f := by ext; simp
  left_inv f := by ext; simp
  right_inv f := by ext; simp

def Iso.homLeft (e : Iso U V) (Y : PMod) : homSpace U Y ≃ₗ[ℂ] homSpace V Y where
  toFun f := ⟨f.1 ∘ₗ (e.e.symm : V.V →ₗ[ℂ] U.V), fun i => LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [e.symm_comm_apply]; exact congrArg (fun g => g (e.e.symm v)) (f.2 i)⟩
  invFun f := ⟨f.1 ∘ₗ (e.e : U.V →ₗ[ℂ] V.V), fun i => LinearMap.ext fun u => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [e.comm_apply]; exact congrArg (fun g => g (e.e u)) (f.2 i)⟩
  map_add' f f' := by ext; simp
  map_smul' c f := by ext; simp
  left_inv f := by ext; simp
  right_inv f := by ext; simp

theorem Iso.hdim_right (e : Iso U V) (Y : PMod) : hdim Y U = hdim Y V := (e.homRight Y).finrank_eq

theorem Iso.hdim_left (e : Iso U V) (Y : PMod) : hdim U Y = hdim V Y := (e.homLeft Y).finrank_eq

abbrev sum (U V : PMod) : PMod where
  V := U.V × V.V
  X i := LinearMap.prodMap (U.X i) (V.X i)

theorem hdim_le (Y V : PMod) : hdim Y V ≤ finrank ℂ Y.V * finrank ℂ V.V := by
  unfold hdim
  calc finrank ℂ (homSpace Y V) ≤ finrank ℂ (Y.V →ₗ[ℂ] V.V) := Submodule.finrank_le _
    _ = _ := finrank_linearMap ℂ ℂ _ _

def homSumRight (Y U V : PMod) : homSpace Y (sum U V) ≃ₗ[ℂ] homSpace Y U × homSpace Y V where
  toFun f := (⟨LinearMap.fst ℂ _ _ ∘ₗ f.1, fun i => LinearMap.ext fun y =>
      congrArg (fun g => (g y).1) (f.2 i)⟩,
    ⟨LinearMap.snd ℂ _ _ ∘ₗ f.1, fun i => LinearMap.ext fun y =>
      congrArg (fun g => (g y).2) (f.2 i)⟩)
  invFun g := ⟨LinearMap.prod g.1.1 g.2.1, fun i => LinearMap.ext fun y =>
    Prod.ext (congrArg (fun h => h y) (g.1.2 i)) (congrArg (fun h => h y) (g.2.2 i))⟩
  map_add' f f' := by ext <;> rfl
  map_smul' c f := by ext <;> rfl
  left_inv f := by ext <;> rfl
  right_inv g := by ext <;> rfl

def homSumLeft (U V Y : PMod) : homSpace (sum U V) Y ≃ₗ[ℂ] homSpace U Y × homSpace V Y where
  toFun f := (⟨f.1 ∘ₗ LinearMap.inl ℂ _ _, fun i => LinearMap.ext fun u => by
      have h := congrArg (fun g => g (u, 0)) (f.2 i)
      simpa using h⟩,
    ⟨f.1 ∘ₗ LinearMap.inr ℂ _ _, fun i => LinearMap.ext fun v => by
      have h := congrArg (fun g => g (0, v)) (f.2 i)
      simpa using h⟩)
  invFun g := ⟨LinearMap.coprod g.1.1 g.2.1, fun i => LinearMap.ext fun x => by
    have h1 := congrArg (fun h => h x.1) (g.1.2 i)
    have h2 := congrArg (fun h => h x.2) (g.2.2 i)
    simp only [LinearMap.comp_apply] at h1 h2
    simp [h1, h2]⟩
  map_add' f f' := by ext <;> rfl
  map_smul' c f := by ext <;> rfl
  left_inv f := by
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    simp only [LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.inl_apply,
      LinearMap.inr_apply]
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  right_inv g := by
    refine Prod.ext (Subtype.ext (LinearMap.ext fun x => ?_)) (Subtype.ext (LinearMap.ext fun x =>
        ?_))
      <;> simp

theorem hdim_sum_right (Y U V : PMod) : hdim Y (sum U V) = hdim Y U + hdim Y V := by
  unfold hdim; rw [(homSumRight Y U V).finrank_eq, finrank_prod]

theorem hdim_sum_left (U V Y : PMod) : hdim (sum U V) Y = hdim U Y + hdim V Y := by
  unfold hdim; rw [(homSumLeft U V Y).finrank_eq, finrank_prod]

variable {p q : ℕ} (S : Fin 3 → Matrix (Fin p) (Fin q) ℂ)

def pencil (V : PMod) : (Fin q → V.V) →ₗ[ℂ] (Fin p → V.V) where
  toFun ξ r := ∑ l, (S 0 r l • ξ l + S 1 r l • V.X 0 (ξ l) + S 2 r l • V.X 1 (ξ l))
  map_add' ξ η := by
    ext r; simp only [Pi.add_apply, map_add, smul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_; abel
  map_smul' c ξ := by
    ext r; simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum, smul_add]
    refine Finset.sum_congr rfl fun l _ => ?_; rw [smul_comm c (S 0 r l), smul_comm c (S 1 r l),
      smul_comm c (S 2 r l)]

def kdim (V : PMod) : ℕ := finrank ℂ (LinearMap.ker (pencil S V))

lemma pencil_comp {U V : PMod} (g : Mor U V) (ξ : Fin q → U.V) :
    pencil S V (fun l => g.f (ξ l)) = fun r => g.f (pencil S U ξ r) := by
  ext r
  simp only [pencil, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_add, map_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← LinearMap.comp_apply g.f (U.X 0), g.comm 0, ← LinearMap.comp_apply g.f (U.X 1), g.comm 1]
  rfl

theorem kdim_le_of_ses (s : SES U V W) : kdim S V ≤ kdim S U + kdim S W := by
  let πK : LinearMap.ker (pencil S V) →ₗ[ℂ] LinearMap.ker (pencil S W) :=
    { toFun := fun ξ => ⟨fun l => s.p.f (ξ.1 l), by
        rw [LinearMap.mem_ker, pencil_comp, LinearMap.mem_ker.mp ξ.2]; ext r; simp⟩
      map_add' := fun ξ η => Subtype.ext (funext fun l => map_add _ _ _)
      map_smul' := fun c ξ => Subtype.ext (funext fun l => map_smul _ _ _) }
  let ιK : LinearMap.ker (pencil S U) →ₗ[ℂ] LinearMap.ker (pencil S V) :=
    { toFun := fun η => ⟨fun l => s.i.f (η.1 l), by
        rw [LinearMap.mem_ker, pencil_comp, LinearMap.mem_ker.mp η.2]; ext r; simp⟩
      map_add' := fun ξ η => Subtype.ext (funext fun l => map_add _ _ _)
      map_smul' := fun c ξ => Subtype.ext (funext fun l => map_smul _ _ _) }
  have hker : LinearMap.ker πK ≤ LinearMap.range ιK := by
    intro ξ hξ
    have h0 : ∀ l, s.p.f (ξ.1 l) = 0 := fun l => congrFun (congrArg Subtype.val hξ) l
    choose η hη using fun l => (s.exact (ξ.1 l)).mp (h0 l)
    have hηK : η ∈ LinearMap.ker (pencil S U) := by
      rw [LinearMap.mem_ker]
      ext r
      apply s.inj
      have := congrFun (pencil_comp S s.i η) r
      rw [Pi.zero_apply, map_zero, ← this]
      have hξ' := LinearMap.mem_ker.mp ξ.2
      simp only [hη]
      exact congrFun hξ' r
    exact ⟨⟨η, hηK⟩, Subtype.ext (funext hη)⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker πK
  have h2 : finrank ℂ (LinearMap.ker πK) ≤ kdim S U :=
    (Submodule.finrank_mono hker).trans (LinearMap.finrank_range_le _)
  have h3 : finrank ℂ (LinearMap.range πK) ≤ kdim S W := Submodule.finrank_le _
  unfold kdim at *
  omega

def fstMor (U V : PMod) : Mor (sum U V) U := ⟨LinearMap.fst ℂ _ _, fun _ => rfl⟩

def sndMor (U V : PMod) : Mor (sum U V) V := ⟨LinearMap.snd ℂ _ _, fun _ => rfl⟩

def inlMor (U V : PMod) : Mor U (sum U V) :=
  ⟨LinearMap.inl ℂ _ _, fun _ => LinearMap.ext fun u => by simp⟩

def inrMor (U V : PMod) : Mor V (sum U V) :=
  ⟨LinearMap.inr ℂ _ _, fun _ => LinearMap.ext fun u => by simp⟩

def kerSum (U V : PMod) : LinearMap.ker (pencil S (sum U V)) ≃ₗ[ℂ]
    LinearMap.ker (pencil S U) × LinearMap.ker (pencil S V) where
  toFun ξ := (⟨fun l => (fstMor U V).f (ξ.1 l), by
      rw [LinearMap.mem_ker, pencil_comp, LinearMap.mem_ker.mp ξ.2]; ext r; simp⟩,
    ⟨fun l => (sndMor U V).f (ξ.1 l), by
      rw [LinearMap.mem_ker, pencil_comp, LinearMap.mem_ker.mp ξ.2]; ext r; simp⟩)
  invFun η := ⟨fun l => (inlMor U V).f (η.1.1 l) + (inrMor U V).f (η.2.1 l), by
    rw [LinearMap.mem_ker]
    have e : (fun l => (inlMor U V).f (η.1.1 l) + (inrMor U V).f (η.2.1 l)) =
        (fun l => (inlMor U V).f (η.1.1 l)) + (fun l => (inrMor U V).f (η.2.1 l)) := rfl
    rw [e, map_add, pencil_comp, pencil_comp, LinearMap.mem_ker.mp η.1.2,
      LinearMap.mem_ker.mp η.2.2]
    ext r <;> simp⟩
  map_add' ξ ξ' := rfl
  map_smul' c ξ := rfl
  left_inv ξ := Subtype.ext (funext fun l => by simp [fstMor, sndMor, inlMor, inrMor])
  right_inv η := by
    refine Prod.ext (Subtype.ext (funext fun l => ?_)) (Subtype.ext (funext fun l => ?_)) <;>
      simp [fstMor, sndMor, inlMor, inrMor]

theorem kdim_sum (U V : PMod) : kdim S (sum U V) = kdim S U + kdim S V := by
  unfold kdim; rw [(kerSum S U V).finrank_eq, finrank_prod]

def Iso.toMor (e : Iso U V) : Mor U V := ⟨e.e, e.comm⟩

def Iso.invMor (e : Iso U V) : Mor V U := ⟨e.e.symm, fun i => LinearMap.ext fun v => by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]; exact e.symm_comm_apply i v⟩

theorem Iso.kdim_eq (e : Iso U V) : kdim S U = kdim S V := by
  let f : LinearMap.ker (pencil S U) ≃ₗ[ℂ] LinearMap.ker (pencil S V) :=
    { toFun := fun ξ => ⟨fun l => e.toMor.f (ξ.1 l), by
        rw [LinearMap.mem_ker, pencil_comp, LinearMap.mem_ker.mp ξ.2]; ext r; simp⟩
      invFun := fun ξ => ⟨fun l => e.invMor.f (ξ.1 l), by
        rw [LinearMap.mem_ker, pencil_comp, LinearMap.mem_ker.mp ξ.2]; ext r; simp⟩
      map_add' := fun ξ η => Subtype.ext (funext fun l => map_add _ _ _)
      map_smul' := fun c ξ => Subtype.ext (funext fun l => map_smul _ _ _)
      left_inv := fun ξ => Subtype.ext (funext fun l => e.e.symm_apply_apply _)
      right_inv := fun ξ => Subtype.ext (funext fun l => e.e.apply_symm_apply _) }
  exact f.finrank_eq

theorem kdim_le (V : PMod) : kdim S V ≤ q * finrank ℂ V.V := by
  unfold kdim
  calc finrank ℂ (LinearMap.ker (pencil S V)) ≤ finrank ℂ (Fin q → V.V) := Submodule.finrank_le _
    _ = _ := by rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]

end PMod

end

end B0078
