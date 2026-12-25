module

public import B0127.Groups.MachinePresentation
public import B0127.Groups.MachineModelFacts

@[expose] public section

namespace B0127.Groups

open Machines GroupTerm

section Wreath

variable {G : Type*} [Group G]

def jElt (w : G) : Wreath G := ⟨(w, w⁻¹), swapElt⟩

theorem jElt_mul_self (w : G) : jElt w * jElt w = 1 := by
  ext <;> simp [jElt, swapHom_swapElt, swapElt_mul_self]

theorem jElt_mul_jElt_one (w : G) : jElt w * jElt 1 = SemidirectProduct.inl (w, w⁻¹) := by
  ext <;> simp [jElt, swapHom_swapElt, swapElt_mul_self]

theorem conj_inl_firstHom (w y : G) :
    MulAut.conj (SemidirectProduct.inl (w, w⁻¹) : Wreath G) (firstHom y) =
      firstHom (MulAut.conj w y) := by
  rw [MulAut.conj_apply, MulAut.conj_apply, firstHom, MonoidHom.comp_apply,
    MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  ext <;> simp

theorem conj_inv_inl_firstHom (w y : G) :
    (MulAut.conj (SemidirectProduct.inl (w, w⁻¹) : Wreath G))⁻¹ (firstHom y) =
      firstHom ((MulAut.conj w)⁻¹ y) := by
  rw [MulAut.conj_inv_apply, MulAut.conj_inv_apply, firstHom, MonoidHom.comp_apply,
    MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  ext <;> simp

theorem commute_inl {w z : G} (h : Commute w z) :
    Commute (SemidirectProduct.inl (w, w⁻¹) : Wreath G) (SemidirectProduct.inl (z, z⁻¹)) := by
  show _ * _ = _ * _
  rw [← map_mul, ← map_mul]
  congr 1
  ext
  · exact h.eq
  · exact (h.inv_inv).eq

theorem firstHom_injective : Function.Injective (firstHom (G := G)) :=
  SemidirectProduct.inl_injective.comp fun _ _ h => congrArg Prod.fst h

end Wreath

namespace MachineLetter

variable {K : ℕ} {P : Program}

local notation "𝔐" => modelElements (K := K) (P := P)

noncomputable def genOf (g : (Fin K ⊕ Fin K) × Bool) : ModelGroup K P :=
  bif g.2 then (𝔐).gen' g.1 else (𝔐).gen g.1

theorem genOf_eq (g : (Fin K ⊕ Fin K) × Bool) :
    genOf (P := P) g = SemidirectProduct.inr (gUnit g) := by
  obtain ⟨c, s⟩ := g
  cases s
  · exact modelElements_gen c
  · exact modelElements_gen' c

theorem commute_genOf (g h : (Fin K ⊕ Fin K) × Bool) :
    Commute (genOf (P := P) g) (genOf h) := by
  rw [genOf_eq, genOf_eq]
  exact gUnit_commute g h

def IsVec (y : ModelGroup K P) : Prop := ∃ w, y = vecElt w

theorem IsVec.mul {y z : ModelGroup K P} (hy : IsVec y) (hz : IsVec z) : IsVec (y * z) := by
  obtain ⟨w, rfl⟩ := hy
  obtain ⟨w', rfl⟩ := hz
  exact ⟨w + w', (vecElt_add w w').symm⟩

theorem IsVec.mul_self {y : ModelGroup K P} (hy : IsVec y) : y * y = 1 := by
  obtain ⟨w, rfl⟩ := hy
  exact vecElt_mul_self w

theorem IsVec.commute {y z : ModelGroup K P} (hy : IsVec y) (hz : IsVec z) : Commute y z := by
  obtain ⟨w, rfl⟩ := hy
  obtain ⟨w', rfl⟩ := hz
  exact vecElt_commute w w'

theorem IsVec.conj_genOf {y : ModelGroup K P} (hy : IsVec y) (g : (Fin K ⊕ Fin K) × Bool) :
    IsVec (MulAut.conj (genOf g) y) := by
  obtain ⟨w, rfl⟩ := hy
  rw [genOf_eq, conj_inr_vecElt]
  exact ⟨_, rfl⟩

theorem IsVec.conj_inv_genOf {y : ModelGroup K P} (hy : IsVec y) (g : (Fin K ⊕ Fin K) × Bool) :
    IsVec ((MulAut.conj (genOf g))⁻¹ y) := by
  obtain ⟨w, rfl⟩ := hy
  rw [genOf_eq, conj_inv_inr_vecElt]
  exact ⟨_, rfl⟩

theorem IsVec.conj_A {y : ModelGroup K P} (hy : IsVec y) (μ : Option (Fin K)) :
    IsVec (MulAut.conj ((𝔐).A μ) y) := by
  obtain ⟨w, rfl⟩ := hy
  exact ⟨_, conj_inr_vecElt _ w⟩

theorem isVec_x (q : ℕ) (u : Finset (Option (Fin K))) : IsVec ((𝔐).x q u) := ⟨_, rfl⟩

theorem IsVec.starA {y : ModelGroup K P} (hy : IsVec y) (i : Fin K) : IsVec ((𝔐).starA i y) :=
  ((hy.mul (hy.conj_genOf (.inl i, false))).mul (hy.conj_inv_genOf (.inl i, false))).mul
    (hy.conj_inv_genOf (.inl i, true))

theorem IsVec.starFix {y : ModelGroup K P} (hy : IsVec y) (μ : Option (Fin K)) :
    IsVec ((𝔐).starFix μ y) :=
  hy.mul (hy.conj_A μ)

theorem isVec_chain (i : Fin K) (k : ℕ) : IsVec (((𝔐).starA i)^[k] ((𝔐).X 1)) := by
  induction k with
  | zero => exact isVec_x 1 {none}
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.starA i

noncomputable def modelLetter (i : Fin K) : MachineLetter K → Wreath (ModelGroup K P)
  | .x q u => firstHom ((𝔐).x q u)
  | .A μ => firstHom ((𝔐).A μ)
  | .J g => jElt (genOf g)
  | .S => jElt 1
  | .y k => firstHom (((𝔐).starA i)^[k] ((𝔐).X 1))

theorem modelLetter_mul_self (i : Fin K) (b : MachineLetter K) :
    modelLetter (P := P) i b * modelLetter i b = 1 := by
  cases b with
  | x q u => rw [modelLetter, ← map_mul, (isVec_x q u).mul_self, map_one]
  | A μ => rw [modelLetter, ← map_mul, modelElements_commutationRelations.A_mul_self, map_one]
  | J g => exact jElt_mul_self _
  | S => exact jElt_mul_self _
  | y k => rw [modelLetter, ← map_mul, (isVec_chain i k).mul_self, map_one]

theorem actElt_modelLetter (i : Fin K) (g : (Fin K ⊕ Fin K) × Bool) :
    actElt (modelLetter (P := P) i) g = SemidirectProduct.inl (genOf g, (genOf g)⁻¹) :=
  jElt_mul_jElt_one _

def VecTerm (i : Fin K) (t : Term K) (y : ModelGroup K P) : Prop :=
  MulCommute (modelLetter (P := P) i) t ∧ eval (modelLetter (P := P) i) t = firstHom y ∧ IsVec y

section VecTerm

variable {i : Fin K}

theorem vecTerm_x (q : ℕ) (u : Finset (Option (Fin K))) :
    VecTerm (P := P) i (xT q u) ((𝔐).x q u) :=
  ⟨trivial, rfl, isVec_x q u⟩

theorem vecTerm_chain (k : ℕ) :
    VecTerm (P := P) i (.base (y k)) (((𝔐).starA i)^[k] ((𝔐).X 1)) :=
  ⟨trivial, rfl, isVec_chain i k⟩

theorem VecTerm.act {t : Term K} {z : ModelGroup K P} (h : VecTerm i t z)
    (g : (Fin K ⊕ Fin K) × Bool) : VecTerm i (act g t) (MulAut.conj (genOf g) z) := by
  refine ⟨⟨trivial, trivial, h.1⟩, ?_, h.2.2.conj_genOf g⟩
  rw [eval_act (modelLetter_mul_self i), h.2.1, actElt_modelLetter, conj_inl_firstHom]

theorem VecTerm.actInv {t : Term K} {z : ModelGroup K P} (h : VecTerm i t z)
    (g : (Fin K ⊕ Fin K) × Bool) : VecTerm i (actInv g t) ((MulAut.conj (genOf g))⁻¹ z) := by
  refine ⟨⟨trivial, trivial, h.1⟩, ?_, h.2.2.conj_inv_genOf g⟩
  rw [eval_actInv (modelLetter_mul_self i), h.2.1, actElt_modelLetter, conj_inv_inl_firstHom]

theorem VecTerm.conjA {t : Term K} {z : ModelGroup K P} (h : VecTerm i t z)
    (μ : Option (Fin K)) : VecTerm i (conjA μ t) (MulAut.conj ((𝔐).A μ) z) := by
  refine ⟨⟨trivial, h.1⟩, ?_, h.2.2.conj_A μ⟩
  rw [eval_conjA (modelLetter_mul_self i), h.2.1]
  show MulAut.conj (firstHom ((𝔐).A μ)) (firstHom z) = _
  rw [MulAut.conj_apply, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]

theorem VecTerm.mul {s t : Term K} {y z : ModelGroup K P} (hs : VecTerm i s y)
    (ht : VecTerm i t z) : VecTerm i (.mul s t) (y * z) := by
  refine ⟨⟨hs.1, ht.1, ?_⟩, ?_, hs.2.2.mul ht.2.2⟩
  · rw [hs.2.1, ht.2.1]
    exact (hs.2.2.commute ht.2.2).map firstHom
  · show eval (modelLetter i) s * eval (modelLetter i) t = _
    rw [hs.2.1, ht.2.1, map_mul]

theorem VecTerm.starT {t : Term K} {z : ModelGroup K P} (h : VecTerm i t z) (c : Fin K) :
    VecTerm i (starT c t) ((𝔐).starA c z) :=
  ((h.mul (h.act (.inl c, false))).mul (h.actInv (.inl c, false))).mul (h.actInv (.inl c, true))

theorem VecTerm.fixT {t : Term K} {z : ModelGroup K P} (h : VecTerm i t z)
    (μ : Option (Fin K)) : VecTerm i (fixT μ t) ((𝔐).starFix μ z) :=
  h.mul (h.conjA μ)

theorem VecTerm.powerT {t : Term K} {z : ModelGroup K P} (h : VecTerm i t z)
    (c : Fin K ⊕ Fin K) (k : Fin 3) : ∃ z' : ModelGroup K P, VecTerm i (powerT c k t) z' := by
  unfold MachineLetter.powerT
  by_cases h₁ : k.val = 1
  · simp only [h₁, ↓reduceIte]
    exact ⟨_, h.act _⟩
  · by_cases h₂ : k.val = 2
    · simp only [h₂, ↓reduceIte]
      exact ⟨_, h.actInv _⟩
    · simp only [h₁, h₂, ↓reduceIte]
      exact ⟨_, h⟩

theorem exists_vecTerm_compList {f : Fin K ⊕ Fin K → Term K → Term K}
    (hf : ∀ c t z, VecTerm (P := P) i t z → ∃ z' : ModelGroup K P, VecTerm i (f c t) z') :
    ∀ (L : List (Fin K ⊕ Fin K)) (t : Term K) (z : ModelGroup K P), VecTerm i t z →
      ∃ z' : ModelGroup K P, VecTerm i (compList f L t) z'
  | [], _, z, h => ⟨z, h⟩
  | c :: L, t, z, h => by
    obtain ⟨z', h'⟩ := exists_vecTerm_compList hf L t z h
    exact hf c _ z' h'

theorem VecTerm.brT {t : Term K} {z : ModelGroup K P} (h : VecTerm i t z)
    (β : Fin K ⊕ Fin K → Fin 3) : ∃ z' : ModelGroup K P, VecTerm i (brT β t) z' :=
  exists_vecTerm_compList (fun c _ _ h => h.powerT c (β c)) _ t z h

theorem vecTerm_fixAll :
    ∀ (L : List (Fin K)) (t : Term K) (z : ModelGroup K P), VecTerm i t z →
      VecTerm i (compList (fun c => MachineLetter.fixT (some c)) L t)
        (compList (fun c => (𝔐).starFix (some c)) L z)
  | [], _, _, h => h
  | c :: L, t, z, h => (vecTerm_fixAll L t z h).fixT (some c)

end VecTerm

section Identifications

variable {i : Fin K}

def Holds (i : Fin K) (e : Ident K) : Prop :=
  MulCommute (modelLetter (P := P) i) e.1 ∧ MulCommute (modelLetter (P := P) i) e.2 ∧
    eval (modelLetter (P := P) i) e.1 = eval (modelLetter i) e.2

theorem holds_of_vecTerm {s t : Term K} {y z : ModelGroup K P} (hs : VecTerm i s y)
    (ht : VecTerm i t z) (h : y = z) : Holds (P := P) i (s, t) :=
  ⟨hs.1, ht.1, by rw [hs.2.1, ht.2.1, h]⟩

theorem holds_comm (g h : (Fin K ⊕ Fin K) × Bool) (b : MachineLetter K) :
    Holds (P := P) i (act g (act h (.base b)), act h (act g (.base b))) := by
  have hv := modelLetter_mul_self (P := P) i
  refine ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial,
    trivial⟩, ?_⟩
  show eval _ (act g (act h (.base b))) = eval _ (act h (act g (.base b)))
  rw [eval_act hv, eval_act hv, eval_act hv, eval_act hv, ← MulAut.mul_apply, ← MulAut.mul_apply,
    ← map_mul, ← map_mul, actElt_modelLetter, actElt_modelLetter,
    (commute_inl (commute_genOf g h)).eq]

theorem conj_firstHom (a y : ModelGroup K P) :
    MulAut.conj (firstHom a) (firstHom y) = firstHom (MulAut.conj a y) := by
  rw [MulAut.conj_apply, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]

theorem conj_eq_of_commute {a b : ModelGroup K P} (h : Commute a b) : MulAut.conj a b = b := by
  rw [MulAut.conj_apply, h.eq, mul_inv_cancel_right]

theorem commute_genOf_A {μ : Option (Fin K)} {g : (Fin K ⊕ Fin K) × Bool}
    (h : MachineElements.coordClass g.1 ≠ μ) : Commute (genOf (P := P) g) ((𝔐).A μ) := by
  obtain ⟨c, s⟩ := g
  cases s
  · exact (modelElements_commutationRelations.A_gen μ c h).symm
  · exact (modelElements_commutationRelations.A_gen' μ c h).symm

theorem holds_A (μ ν : Option (Fin K)) :
    Holds (P := P) i (MachineLetter.conjA μ (.base (A ν)), .base (A ν)) := by
  refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
  show eval _ (MachineLetter.conjA μ (.base (A ν))) = modelLetter i (A ν)
  rw [eval_conjA (modelLetter_mul_self i)]
  show MulAut.conj (firstHom ((𝔐).A μ)) (firstHom ((𝔐).A ν)) = firstHom ((𝔐).A ν)
  rw [conj_firstHom, conj_eq_of_commute (modelElements_commutationRelations.A_A μ ν)]

theorem holds_act_A {μ : Option (Fin K)} {g : (Fin K ⊕ Fin K) × Bool}
    (h : MachineElements.coordClass g.1 ≠ μ) :
    Holds (P := P) i (act g (.base (A μ)), .base (A μ)) := by
  refine ⟨⟨trivial, trivial, trivial⟩, trivial, ?_⟩
  show eval _ (act g (.base (A μ))) = firstHom ((𝔐).A μ)
  rw [eval_act (modelLetter_mul_self i), actElt_modelLetter]
  show MulAut.conj _ (firstHom ((𝔐).A μ)) = _
  rw [conj_inl_firstHom, conj_eq_of_commute (commute_genOf_A h)]

theorem holds_classIds (q : ℕ) (u : Finset (Option (Fin K))) (μ : Option (Fin K)) :
    Holds (P := P) i (classIds q u μ) := by
  unfold classIds
  by_cases hμ : μ ∈ u
  · simp only [hμ, ↓reduceIte]
    exact holds_of_vecTerm ((vecTerm_x q u).conjA μ) (vecTerm_x q u)
      (modelElements_commutationRelations.A_x_fixed q u μ hμ)
  · simp only [hμ, ↓reduceIte]
    exact holds_of_vecTerm ((vecTerm_x q u).conjA μ)
      ((vecTerm_x q u).mul (vecTerm_x q (insert μ u)))
      (modelElements_commutationRelations.A_x q u μ hμ)

theorem holds_coordIds (q : ℕ) (u : Finset (Option (Fin K))) (c : Fin K ⊕ Fin K) :
    ∀ e ∈ coordIds q u c, Holds (P := P) i e := by
  unfold coordIds
  by_cases hc : MachineElements.coordClass c ∈ u
  · simp only [hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    obtain ⟨h₁, h₂⟩ := modelElements_commutationRelations.fixed q u c hc
    rintro e (rfl | rfl)
    · exact holds_of_vecTerm ((vecTerm_x q u).act (c, false)) (vecTerm_x q u) h₁
    · exact holds_of_vecTerm ((vecTerm_x q u).act (c, true)) (vecTerm_x q u) h₂
  · simp only [hc, ↓reduceIte, List.mem_singleton]
    rintro e rfl
    exact holds_of_vecTerm ((vecTerm_x q u).act (c, true))
      ((vecTerm_x q u).mul ((vecTerm_x q u).act (c, false)))
      (modelElements_commutationRelations.unfixed q u c hc)

theorem holds_transferIds (q : ℕ) (u : Finset (Option (Fin K))) (j : Fin K) :
    ∀ e ∈ transferIds q u j, Holds (P := P) i e := by
  unfold transferIds
  by_cases hc : none ∉ u ∧ some j ∉ u
  · simp only [hc, not_false_eq_true, and_self, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false]
    obtain ⟨h₁, h₂⟩ := modelElements_commutationRelations.transfer q u j hc.1 hc.2
    rintro e (rfl | rfl)
    · exact holds_of_vecTerm ((vecTerm_x q u).act (.inl j, false))
        ((vecTerm_x q u).act (.inr j, false)) h₁
    · exact holds_of_vecTerm ((vecTerm_x q u).act (.inl j, true))
        ((vecTerm_x q u).act (.inr j, true)) h₂
  · simp only [hc, ↓reduceIte, List.not_mem_nil, false_imp_iff, imp_true_iff]

theorem holds_bracket (β : Fin K ⊕ Fin K → Fin 3) (q q' : ℕ)
    (u u' : Finset (Option (Fin K))) :
    Holds (P := P) i (.conj (xT q' u') (brT β (xT q u)), brT β (xT q u)) := by
  obtain ⟨z, hz⟩ := (vecTerm_x (P := P) (i := i) q u).brT β
  refine ⟨⟨trivial, hz.1⟩, hz.1, ?_⟩
  show modelLetter i (x q' u') * eval _ (brT β (xT q u)) * modelLetter i (x q' u') = _
  rw [hz.2.1]
  show firstHom _ * firstHom z * firstHom _ = firstHom z
  rw [← map_mul, ← map_mul, ((isVec_x q' u').commute hz.2.2).eq, mul_assoc,
    (isVec_x q' u').mul_self, mul_one]

theorem holds_instrIds {q : ℕ} {ins : Instr} (h : P[q]? = some ins) :
    ∀ e ∈ instrIds q ins, Holds (P := P) i e := by
  have hR := modelElements_machineRelations (K := K) (P := P)
  cases ins with
  | inc c j =>
    unfold instrIds
    by_cases hc : c < K
    · simp only [hc, ↓reduceDIte, List.mem_singleton]
      rintro e rfl
      exact holds_of_vecTerm (vecTerm_x (q + 1) {none}) ((vecTerm_x j {none}).starT ⟨c, hc⟩)
        (hR.inc q c j hc h)
    · simp only [hc, ↓reduceDIte, List.not_mem_nil, false_imp_iff, imp_true_iff]
  | dec c j l =>
    unfold instrIds
    by_cases hc : c < K
    · simp only [hc, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false]
      rintro e (rfl | rfl)
      · exact holds_of_vecTerm ((vecTerm_x (q + 1) {none}).starT ⟨c, hc⟩) (vecTerm_x j {none})
          (hR.dec_pos q c j l hc h)
      · exact holds_of_vecTerm ((vecTerm_x (q + 1) {none}).fixT (some ⟨c, hc⟩))
          ((vecTerm_x l {none}).fixT (some ⟨c, hc⟩)) (hR.dec_zero q c j l hc h)
    · simp only [hc, ↓reduceDIte, List.not_mem_nil, false_imp_iff, imp_true_iff]

theorem holds_programIds : ∀ e ∈ programIds K P, Holds (P := P) i e := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨trivial, trivial, by
      show firstHom ((𝔐).X 0) = 1
      rw [modelElements_machineRelations.halt, map_one]⟩
  · obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
    have hins : P[q]? = some (P[q]'(List.mem_range.mp hq)) :=
      List.getElem?_eq_getElem (List.mem_range.mp hq)
    rw [hins] at he
    exact holds_instrIds hins e he

theorem holds_constIds : ∀ e ∈ constIds K P, Holds (P := P) i e := by
  intro e he
  simp only [constIds, List.mem_append, List.mem_singleton] at he
  rcases he with ((((he | he) | he) | he) | he) | rfl
  · obtain ⟨g, -, he⟩ := List.mem_flatMap.mp he
    obtain ⟨h, -, he⟩ := List.mem_flatMap.mp he
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp he
    exact holds_comm g h b
  · obtain ⟨μ, -, he⟩ := List.mem_flatMap.mp he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨ν, -, rfl⟩ := List.mem_map.mp he
      exact holds_A μ ν
    · obtain ⟨g, -, he⟩ := List.mem_flatMap.mp he
      by_cases hg : MachineElements.coordClass g.1 = μ
      · simp only [hg, ↓reduceIte, List.not_mem_nil] at he
      · simp only [hg, ↓reduceIte, List.mem_singleton] at he
        subst he
        exact holds_act_A hg
  · obtain ⟨p, -, he⟩ := List.mem_flatMap.mp he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨μ, -, rfl⟩ := List.mem_map.mp he
        exact holds_classIds p.1 p.2 μ
      · obtain ⟨c, -, he⟩ := List.mem_flatMap.mp he
        exact holds_coordIds p.1 p.2 c e he
    · obtain ⟨j, -, he⟩ := List.mem_flatMap.mp he
      exact holds_transferIds p.1 p.2 j e he
  · obtain ⟨β, -, he⟩ := List.mem_flatMap.mp he
    obtain ⟨p, -, he⟩ := List.mem_flatMap.mp he
    obtain ⟨p', -, rfl⟩ := List.mem_map.mp he
    exact holds_bracket β p.1 p'.1 p.2 p'.2
  · exact holds_programIds e he
  · exact ⟨trivial, trivial, rfl⟩

theorem holds_machineIds {n : ℕ} : ∀ e ∈ machineIds K P i n, Holds (P := P) i e := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · exact holds_constIds e he
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp he
      refine holds_of_vecTerm (vecTerm_chain (k + 1)) ((vecTerm_chain k).starT i) ?_
      rw [Function.iterate_succ_apply']
  · rw [List.mem_singleton.mp he]
    obtain h := vecTerm_fixAll (P := P) (i := i) (List.finRange K) _ _ (vecTerm_chain n)
    exact holds_of_vecTerm h h rfl

theorem eval_designatedT_model (hi : i.val = 0) (n : ℕ) :
    eval (modelLetter (P := P) i) (designatedT n) = firstHom ((𝔐).designated n) := by
  show eval _ (compList (fun c => MachineLetter.fixT (some c)) (List.finRange K) (.base (y n))) = _
  rw [(vecTerm_fixAll (P := P) (i := i) (List.finRange K) _ _ (vecTerm_chain n)).2.1]
  unfold MachineElements.designated MachineElements.fixAll
  rw [MachineElements.starPow_input _ hi]

theorem eval_designatedT_ne_one (hi : i.val = 0) {n : ℕ}
    (h : ¬ Halts P (1, fun k => if k = 0 then n else 0)) :
    eval (modelLetter (P := P) i) (designatedT n) ≠ 1 := by
  rw [eval_designatedT_model hi, ← map_one firstHom]
  exact fun e => modelElements_designated_ne_one (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) n h
    (firstHom_injective e)

end Identifications

end MachineLetter

end B0127.Groups
