module

public import B0082.Certificate.Unique
public import B0082.Tensor.Product
public import B0082.Tensor.PairUnit

@[expose] public section

namespace B0082

open B0073 B0073.Network

namespace Network

variable (N : Network) {P : Type} [Fintype P] [DecidableEq P] (ι : N.V → P)

def sessionTensor (F : Type*) [Field F] (q k : ℕ) : Tensor F P :=
  Tensor.familyProduct fun j : N.S × Fin k => Tensor.pairUnit F q (ι (N.src j.1)) (ι (N.snk j.1))

def slotTensor (F : Type*) [Field F] (q n : ℕ) : Tensor F P :=
  Tensor.familyProduct fun s : (Σ e : N.E, Fin (N.cap e * n)) =>
    Tensor.pairUnit F q (ι (N.ends s.1).1) (ι (N.ends s.1).2)

variable {N ι}

theorem sessionTensor_isRestriction_slotTensor {K : Type} [Field K] [Fintype K] {k n : ℕ}
    (C : N.LinearCertificate K k n) (hu : ∀ a, ∃! x, ∀ v, N.view v x a a ∈ C.check v)
    (F : Type*) [Field F] :
    (N.sessionTensor ι F (Fintype.card K) k).IsRestriction
      (N.slotTensor ι F (Fintype.card K) n) := by
  classical
  have hq : 0 < Fintype.card K := Fintype.card_pos
  let χ : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let dec : ℕ → K := fun u => χ.symm ⟨u % Fintype.card K, Nat.mod_lt _ hq⟩
  have hχdec : ∀ u, u < Fintype.card K → Fin.val (χ (dec u)) = u := by
    intro u hu
    simp [dec, Nat.mod_eq_of_lt hu]
  have hdec : ∀ y : K, dec (Fin.val (χ y)) = y := by
    intro y
    simp [dec, Nat.mod_eq_of_lt (χ y).isLt]
  have hdec_inj : ∀ u w, u < Fintype.card K → w < Fintype.card K → dec u = dec w → u = w := by
    intro u w hu hw h
    rw [← hχdec u hu, ← hχdec w hw, h]
  have hu' : ∀ a, ∃ x, (∀ v, N.view v x a a ∈ C.check v) ∧
      ∀ y, (∀ v, N.view v y a a ∈ C.check v) → y = x := hu
  choose xa hxa huniq using hu'
  let α : ((i : P) → (N.sessionTensor ι F (Fintype.card K) k).index i) → N.S × Fin k → K :=
    fun b j => dec (Fin.val (b (ι (N.src j.1)) j))
  let f : ((i : P) → (N.sessionTensor ι F (Fintype.card K) k).index i) →
      (i : P) → (N.slotTensor ι F (Fintype.card K) n).index i := fun b i s =>
    (⟨if i = ι (N.ends s.1).1 ∨ i = ι (N.ends s.1).2 then Fin.val (χ (xa (α b) s)) else 0, by
        split_ifs with h <;> first | exact (χ _).isLt | exact Nat.one_pos⟩ :
      Fin (if i = ι (N.ends s.1).1 ∨ i = ι (N.ends s.1).2 then Fintype.card K else 1))
  have hf : ∀ b i s, Fin.val (f b i s) =
      if i = ι (N.ends s.1).1 ∨ i = ι (N.ends s.1).2 then Fin.val (χ (xa (α b) s)) else 0 :=
    fun _ _ _ => rfl
  refine Tensor.isRestriction_of_relation (S := N.sessionTensor ι F (Fintype.card K) k)
    (T := N.slotTensor ι F (Fintype.card K) n)
    (fun b => ∀ j : N.S × Fin k,
      Fin.val (b (ι (N.src j.1)) j) = Fin.val (b (ι (N.snk j.1)) j))
    (fun a => ∀ s : (Σ e : N.E, Fin (N.cap e * n)),
      Fin.val (a (ι (N.ends s.1).1) s) = Fin.val (a (ι (N.ends s.1).2) s))
    (fun b h => Tensor.familyProduct_entry_eq_one _ b fun j => ite_eq_left (h j))
    (fun b h => by
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact Tensor.familyProduct_entry_eq_zero _ b j (ite_eq_right hj))
    (fun a h => Tensor.familyProduct_entry_eq_one _ a fun s => ite_eq_left (h s))
    (fun a h => by
      push Not at h
      obtain ⟨s, hs⟩ := h
      exact Tensor.familyProduct_entry_eq_zero _ a s (ite_eq_right hs))
    (fun i (bi : (N.sessionTensor ι F (Fintype.card K) k).index i)
      (ai : (N.slotTensor ι F (Fintype.card K) n).index i) => ∀ v, ι v = i →
        N.view v (fun s => dec (Fin.val (ai s))) (fun j => dec (Fin.val (bi j)))
          (fun j => dec (Fin.val (bi j))) ∈ C.check v) f ?_ ?_
  · intro b hb
    have hbc : ∀ (j : N.S × Fin k) (i i' : P), i = i' → Fin.val (b i j) = Fin.val (b i' j) := by
      rintro j i _ rfl
      rfl
    refine ⟨fun s => ?_, fun i v hv => ?_⟩
    · rw [hf, hf, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
    · subst hv
      convert hxa (α b) v using 1
      funext t
      rcases t with ⟨s, hs⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
      · show dec (Fin.val (f b (ι v) s)) = xa (α b) s
        have hv : Fin.val (f b (ι v) s) = Fin.val (χ (xa (α b) s)) :=
          (hf b (ι v) s).trans
            (ite_eq_left (hs.imp (fun h => congrArg ι h.symm) (fun h => congrArg ι h.symm)))
        exact (congrArg dec hv).trans (hdec _)
      · show dec (Fin.val (b (ι v) j)) = dec (Fin.val (b (ι (N.src j.1)) j))
        rw [hbc j (ι v) (ι (N.src j.1)) (by rw [hj])]
      · show dec (Fin.val (b (ι v) j)) = dec (Fin.val (b (ι (N.src j.1)) j))
        rw [hbc j (ι v) (ι (N.snk j.1)) (by rw [hj]), hb j]
  · intro b a ha hR
    have hbc : ∀ (j : N.S × Fin k) (i i' : P), i = i' → Fin.val (b i j) = Fin.val (b i' j) := by
      rintro j i _ rfl
      rfl
    have hac : ∀ (s : Σ e : N.E, Fin (N.cap e * n)) (i i' : P), i = i' →
        Fin.val (a i s) = Fin.val (a i' s) := by
      rintro s i _ rfl
      rfl
    let x : N.Slot n → K := fun s => dec (Fin.val (a (ι (N.ends s.1).1) s))
    let γ : N.S × Fin k → K := fun j => dec (Fin.val (b (ι (N.snk j.1)) j))
    have hacc : ∀ v, N.view v x (α b) γ ∈ C.check v := by
      intro v
      convert hR (ι v) v rfl using 1
      funext t
      rcases t with ⟨s, hs⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
      · show dec (Fin.val (a (ι (N.ends s.1).1) s)) = dec (Fin.val (a (ι v) s))
        rcases hs with h | h
        · rw [hac s _ (ι v) (by rw [h])]
        · rw [ha s, hac s _ (ι v) (by rw [h])]
      · show dec (Fin.val (b (ι (N.src j.1)) j)) = dec (Fin.val (b (ι v) j))
        rw [hbc j _ (ι v) (by rw [hj])]
      · show dec (Fin.val (b (ι (N.snk j.1)) j)) = dec (Fin.val (b (ι v) j))
        rw [hbc j _ (ι v) (by rw [hj])]
    have hγ : γ = α b := C.sound x (α b) γ hacc
    have hP : ∀ j : N.S × Fin k,
        Fin.val (b (ι (N.src j.1)) j) = Fin.val (b (ι (N.snk j.1)) j) := fun j =>
      hdec_inj _ _ (Tensor.val_lt_of (Or.inl rfl) (b (ι (N.src j.1)) j))
        (Tensor.val_lt_of (Or.inr rfl) (b (ι (N.snk j.1)) j)) (congrFun hγ j).symm
    refine ⟨hP, ?_⟩
    have hacc' : ∀ v, N.view v x (α b) (α b) ∈ C.check v := by
      rw [hγ] at hacc
      exact hacc
    have hx : x = xa (α b) := huniq (α b) x hacc'
    funext i s
    apply Fin.ext
    rw [hf]
    have hxs : xa (α b) s = dec (Fin.val (a (ι (N.ends s.1).1) s)) := by
      rw [← hx]
    split_ifs with hc
    · rw [hxs, hχdec _ (Tensor.val_lt_of (Or.inl rfl) (a (ι (N.ends s.1).1) s))]
      rcases hc with h | h
      · exact hac s _ _ h
      · rw [hac s _ _ h, ha s]
    · exact Tensor.val_eq_zero_of_not hc (a i s)

end Network

namespace Tensor

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

def powerEquiv (p : Prop) [Decidable p] (r : ℕ) :
    Fin (if p then 2 ^ r else 1) ≃ (Fin r → Fin (if p then 2 else 1)) :=
  if h : p then
    (finCongr (ite_eq_left h)).trans (finFunctionFinEquiv.symm.trans
      (Equiv.piCongrRight fun _ => finCongr (ite_eq_left h).symm))
  else
    (finCongr (ite_eq_right h)).trans ((Equiv.ofUnique (Fin 1) (Fin r → Fin 1)).trans
      (Equiv.piCongrRight fun _ => finCongr (ite_eq_right h).symm))

theorem powerEquiv_val {p : Prop} [Decidable p] {r : ℕ} (h : p)
    (u : Fin (if p then 2 ^ r else 1)) (c : Fin r) :
    Fin.val (powerEquiv p r u c) =
      Fin.val (finFunctionFinEquiv.symm (⟨Fin.val u, Tensor.val_lt_of h u⟩ : Fin (2 ^ r)) c) := by
  simp only [powerEquiv, dite_eq_left h]
  rfl

theorem powerEquiv_val_eq_iff {p p' : Prop} [Decidable p] [Decidable p'] {r : ℕ} (h : p)
    (h' : p') (u : Fin (if p then 2 ^ r else 1)) (w : Fin (if p' then 2 ^ r else 1)) :
    (∀ c, Fin.val (powerEquiv p r u c) = Fin.val (powerEquiv p' r w c)) ↔
      Fin.val u = Fin.val w := by
  simp only [powerEquiv_val h, powerEquiv_val h']
  constructor
  · intro hc
    have h2 := finFunctionFinEquiv.symm.injective (funext fun c => Fin.ext (hc c))
    exact congrArg Fin.val h2
  · intro hv c
    have h2 : (⟨Fin.val u, val_lt_of h u⟩ : Fin (2 ^ r)) = ⟨Fin.val w, val_lt_of h' w⟩ :=
      Fin.ext hv
    rw [h2]

end Tensor

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem IsSpectralPoint.pairUnit_two_pow {φ : Tensor F ι → ℝ} (hφ : IsSpectralPoint φ) (r : ℕ)
    (x y : ι) : φ (Tensor.pairUnit F (2 ^ r) x y) = φ (Tensor.pairUnit F 2 x y) ^ r := by
  have h1 : φ (Tensor.familyProduct fun _ : Fin r => Tensor.pairUnit F 2 x y) =
      φ (Tensor.pairUnit F 2 x y) ^ r := by
    rw [hφ.familyProduct]
    simp
  rw [← h1]
  refine hφ.eq_of_equiv (fun i => Tensor.powerEquiv (i = x ∨ i = y) r) fun b => ?_
  show (if Fin.val (b x) = Fin.val (b y) then (1 : F) else 0) =
    ∏ c : Fin r, if Fin.val (Tensor.powerEquiv (x = x ∨ x = y) r (b x) c) =
      Fin.val (Tensor.powerEquiv (y = x ∨ y = y) r (b y) c) then 1 else 0
  have key := Tensor.powerEquiv_val_eq_iff (r := r) (Or.inl rfl : x = x ∨ x = y)
    (Or.inr rfl : y = x ∨ y = y) (b x) (b y)
  by_cases hv : Fin.val (b x) = Fin.val (b y)
  · rw [ite_eq_left hv]
    exact (Finset.prod_eq_one fun c _ => ite_eq_left (key.2 hv c)).symm
  · rw [ite_eq_right hv]
    obtain ⟨c, hc⟩ : ∃ c, ¬ Fin.val (Tensor.powerEquiv (x = x ∨ x = y) r (b x) c) =
        Fin.val (Tensor.powerEquiv (y = x ∨ y = y) r (b y) c) := by
      by_contra hne
      push Not at hne
      exact hv (key.1 hne)
    exact (Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc)).symm

end B0082
