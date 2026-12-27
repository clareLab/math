module

public import B0078.Pairs.PMod
public import B0078.Modules.Matrices

@[expose] public section

open Module

namespace B0078

noncomputable section

namespace PMod

open KMod

def encX₁ (V : KMod) : (V.V₀ × V.V₀ × V.V₀ × V.V₁) →ₗ[ℂ] (V.V₀ × V.V₀ × V.V₀ × V.V₁) where
  toFun x := (0, x.2.1, (2 : ℂ) • x.2.2.1, (3 : ℂ) • x.2.2.2)
  map_add' x y := by ext <;> simp [smul_add]
  map_smul' c x := by ext <;> simp [smul_comm c]

def encX₂ (V : KMod) : (V.V₀ × V.V₀ × V.V₀ × V.V₁) →ₗ[ℂ] (V.V₀ × V.V₀ × V.V₀ × V.V₁) where
  toFun x := (0, x.1, x.2.1, V.arr 0 x.1 + V.arr 1 x.2.1 + V.arr 2 x.2.2.1)
  map_add' x y := by ext <;> simp; abel
  map_smul' c x := by ext <;> simp [smul_add]

abbrev encK (V : KMod) : PMod where
  V := V.V₀ × V.V₀ × V.V₀ × V.V₁
  X := ![encX₁ V, encX₂ V]

def encMor {V W : KMod} (f : KMod.Mor V W) : Mor (encK V) (encK W) where
  f := f.f₀.prodMap (f.f₀.prodMap (f.f₀.prodMap f.f₁))
  comm i := by
    fin_cases i
    · exact LinearMap.ext fun x => by ext <;> simp [encX₁]
    · refine LinearMap.ext fun x => ?_
      have h0 := congrArg (fun g => g x.1) (f.comm 0)
      have h1 := congrArg (fun g => g x.2.1) (f.comm 1)
      have h2 := congrArg (fun g => g x.2.2.1) (f.comm 2)
      simp only [LinearMap.comp_apply] at h0 h1 h2
      ext <;> simp [encX₂, h0, h1, h2]

def encSES {U V W : KMod} (s : KMod.SES U V W) : SES (encK U) (encK V) (encK W) where
  i := encMor s.i
  p := encMor s.p
  inj x y h := by
    have h' : (s.i.f₀ x.1, s.i.f₀ x.2.1, s.i.f₀ x.2.2.1, s.i.f₁ x.2.2.2) =
        (s.i.f₀ y.1, s.i.f₀ y.2.1, s.i.f₀ y.2.2.1, s.i.f₁ y.2.2.2) := h
    simp only [Prod.mk.injEq] at h'
    have h := h'
    exact Prod.ext (s.inj₀ h.1) (Prod.ext (s.inj₀ h.2.1) (Prod.ext (s.inj₀ h.2.2.1) (s.inj₁
        h.2.2.2)))
  surj y := by
    obtain ⟨a, ha⟩ := s.surj₀ y.1
    obtain ⟨b, hb⟩ := s.surj₀ y.2.1
    obtain ⟨c, hc⟩ := s.surj₀ y.2.2.1
    obtain ⟨d, hd⟩ := s.surj₁ y.2.2.2
    exact ⟨(a, b, c, d), Prod.ext ha (Prod.ext hb (Prod.ext hc hd))⟩
  exact y := by
    show (s.p.f₀ y.1, s.p.f₀ y.2.1, s.p.f₀ y.2.2.1, s.p.f₁ y.2.2.2) = 0 ↔
      ∃ x : (encK U).V, (s.i.f₀ x.1, s.i.f₀ x.2.1, s.i.f₀ x.2.2.1, s.i.f₁ x.2.2.2) = y
    simp only [Prod.mk_eq_zero]
    rw [s.exact₀, s.exact₀, s.exact₀, s.exact₁]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
      exact ⟨(a, b, c, d), by simp [ha, hb, hc, hd]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

def encSum (V W : KMod) : Iso (encK (KMod.sum V W)) (sum (encK V) (encK W)) where
  e :=
    { toFun := fun x => ((x.1.1, x.2.1.1, x.2.2.1.1, x.2.2.2.1), (x.1.2, x.2.1.2, x.2.2.1.2,
        x.2.2.2.2))
      invFun := fun y => ((y.1.1, y.2.1), (y.1.2.1, y.2.2.1), (y.1.2.2.1, y.2.2.2.1),
        (y.1.2.2.2, y.2.2.2.2))
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  comm i := by
    fin_cases i
    · exact LinearMap.ext fun x => by ext <;> simp [encX₁]
    · exact LinearMap.ext fun x => by ext <;> simp [encX₂]

def encIso {V W : KMod} (e : KMod.Iso V W) : Iso (encK V) (encK W) where
  e := e.e₀.prodCongr (e.e₀.prodCongr (e.e₀.prodCongr e.e₁))
  comm i := (encMor e.toMor).comm i

lemma finrank_encK (V : KMod) : finrank ℂ (encK V).V = 3 * finrank ℂ V.V₀ + finrank ℂ V.V₁ := by
  simp only [finrank_prod]; ring

end PMod

namespace Curve

open KMod PMod

theorem order_of_ses_chain (f : KMod → ℕ)
    (hses : ∀ {U V W : KMod}, KMod.SES U V W → f V ≤ f U + f W)
    (hsum : ∀ V W : KMod, f (KMod.sum V W) = f V + f W) (C : ℕ)
    (hC : ∀ i, f (F (divChain vp i)) ≤ C) :
    f Mk ≤ f Nk := by
  rw [hsum, hsum]
  have h := telescope (a := f (F 0)) (b := f (F (divN₁ vp)) + f (F divN₂)) (C := C)
    (fun i => f (F (divChain vp i)))
    (fun i => by
      obtain ⟨s₁⟩ := ses₁ vp i
      obtain ⟨s₂⟩ := ses₂ vp i
      have h1 := hses s₁
      have h2 := hses s₂
      rw [hsum] at h1 h2
      omega)
    hC
  omega

lemma finrank_encK_chain (i : ℕ) : finrank ℂ (encK (F (divChain vp i))).V = 31 := by
  rw [finrank_encK, finrank_chain₀, finrank_chain₁]

theorem pair_hom_order_in (Y : PMod) : PMod.hdim Y (encK Mk) ≤ PMod.hdim Y (encK Nk) :=
  order_of_ses_chain (fun V => PMod.hdim Y (encK V)) (fun s => PMod.hdim_le_of_ses Y (encSES s))
    (fun V W => by
      rw [(encSum V W).hdim_right, PMod.hdim_sum_right])
    (finrank ℂ Y.V * 31) (fun i => by
      have := PMod.hdim_le Y (encK (F (divChain vp i)))
      rwa [finrank_encK_chain] at this)

theorem pair_hom_order_out (Y : PMod) : PMod.hdim (encK Mk) Y ≤ PMod.hdim (encK Nk) Y :=
  order_of_ses_chain (fun V => PMod.hdim (encK V) Y) (fun s => PMod.hdim_le_of_ses' Y (encSES s))
    (fun V W => by
      rw [(encSum V W).hdim_left, PMod.hdim_sum_left])
    (31 * finrank ℂ Y.V) (fun i => by
      have := PMod.hdim_le (encK (F (divChain vp i))) Y
      rw [finrank_encK_chain] at this
      linarith)

theorem pencil_order {p q : ℕ} (S : Fin 3 → Matrix (Fin p) (Fin q) ℂ) :
    PMod.kdim S (encK Mk) ≤ PMod.kdim S (encK Nk) :=
  order_of_ses_chain (fun V => PMod.kdim S (encK V)) (fun s => PMod.kdim_le_of_ses S (encSES s))
    (fun V W => by
      rw [(encSum V W).kdim_eq S, kdim_sum])
    (q * 31) (fun i => by
      have := PMod.kdim_le S (encK (F (divChain vp i)))
      rwa [finrank_encK_chain] at this)

end Curve

end

end B0078
