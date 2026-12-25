module

public import B0127.Groups.MachineWreath
public import B0127.Groups.CodedSystem
public import B0127.Groups.MachineInterface
public import B0127.Machines.RE

@[expose] public section

namespace B0127.Groups

open Machines Primrec B0060 B0060.Statements

namespace GroupTerm

variable {B B' : Type}

def map (f : B → B') : GroupTerm B → GroupTerm B'
  | .one => .one
  | .base b => .base (f b)
  | .conj p t => .conj (map f p) (map f t)
  | .mul s t => .mul (map f s) (map f t)

def code (g : B → ℕ) : GroupTerm B → ℕ
  | .one => 0
  | .base b => 4 * g b + 1
  | .conj p t => 4 * Nat.pair (code g p) (code g t) + 2
  | .mul s t => 4 * Nat.pair (code g s) (code g t) + 3

theorem code_injective {g : B → ℕ} (hg : Function.Injective g) :
    Function.Injective (code g) := by
  intro s
  induction s with
  | one =>
    intro t h
    rcases t with _ | b' | ⟨p', q'⟩ | ⟨p', q'⟩ <;> simp only [code] at h
    · rfl
    all_goals omega
  | base b =>
    intro t h
    rcases t with _ | b' | ⟨p', q'⟩ | ⟨p', q'⟩ <;> simp only [code] at h
    · omega
    · rw [hg (show g b = g b' by omega)]
    all_goals omega
  | conj p q ihp ihq =>
    intro t h
    rcases t with _ | b' | ⟨p', q'⟩ | ⟨p', q'⟩ <;> simp only [code] at h
    · omega
    · omega
    · obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.mp
        (show Nat.pair (code g p) (code g q) = Nat.pair (code g p') (code g q') by omega)
      rw [ihp e₁, ihq e₂]
    · omega
  | mul p q ihp ihq =>
    intro t h
    rcases t with _ | b' | ⟨p', q'⟩ | ⟨p', q'⟩ <;> simp only [code] at h
    · omega
    · omega
    · omega
    · obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.mp
        (show Nat.pair (code g p) (code g q) = Nat.pair (code g p') (code g q') by omega)
      rw [ihp e₁, ihq e₂]

theorem code_map (g : B' → ℕ) (f : B → B') : ∀ t, code g (map f t) = code (g ∘ f) t
  | .one => rfl
  | .base _ => rfl
  | .conj p t => by simp only [map, code, code_map g f p, code_map g f t]
  | .mul s t => by simp only [map, code, code_map g f s, code_map g f t]

theorem parTriples_map (f : B → B') :
    ∀ t, parTriples (map f t) = (parTriples t).map (tripleMap (map f))
  | .one => rfl
  | .base _ => rfl
  | .conj p t => by simp [map, parTriples, parTriples_map f p, parTriples_map f t]
  | .mul s t => by simp [map, parTriples, parTriples_map f s, parTriples_map f t, tripleMap]

theorem conjTriples_map (f : B → B') :
    ∀ t, conjTriples (map f t) = (conjTriples t).map (tripleMap (map f))
  | .one => rfl
  | .base _ => rfl
  | .conj p t => by simp [map, conjTriples, conjTriples_map f p, conjTriples_map f t, tripleMap]
  | .mul s t => by simp [map, conjTriples, conjTriples_map f s, conjTriples_map f t]

theorem tripleMap_comp (g : B' → ℕ) (f : B → B') :
    tripleMap (code g) ∘ tripleMap (map f) = tripleMap (code (g ∘ f)) := by
  funext t
  simp only [Function.comp_apply, tripleMap, code_map]

theorem idTriples_map (g : B' → ℕ) (f : B → B') (e : GroupTerm B × GroupTerm B) :
    (idTriples (map f e.1, map f e.2)).map (tripleMap (code g)) =
      (idTriples e).map (tripleMap (code (g ∘ f))) := by
  simp only [idTriples, parTriples_map, List.map_append, List.map_map, tripleMap_comp,
    List.map_cons, List.map_nil]
  simp only [tripleMap, code_map, code]

theorem idConjTriples_map (g : B' → ℕ) (f : B → B') (e : GroupTerm B × GroupTerm B) :
    (idConjTriples (map f e.1, map f e.2)).map (tripleMap (code g)) =
      (idConjTriples e).map (tripleMap (code (g ∘ f))) := by
  simp only [idConjTriples, conjTriples_map, List.map_append, List.map_map, tripleMap_comp]

section Primrec

variable {σ : ℕ → B → ℕ} (hσ : ∀ b, Primrec fun n => σ n b)

include hσ

theorem primrec_code : ∀ t : GroupTerm B, Primrec fun n => code (σ n) t
  | .one => (const 0).of_eq fun _ => rfl
  | .base b => (primrec_affine (hσ b) 4 1).of_eq fun _ => rfl
  | .conj p t =>
    (primrec_affine (Primrec₂.natPair.comp (primrec_code p) (primrec_code t)) 4 2).of_eq
      fun _ => rfl
  | .mul s t =>
    (primrec_affine (Primrec₂.natPair.comp (primrec_code s) (primrec_code t)) 4 3).of_eq
      fun _ => rfl

theorem primrec_parTriples :
    ∀ t : GroupTerm B, Primrec fun n => (parTriples t).map (tripleMap (code (σ n)))
  | .one => (const []).of_eq fun _ => rfl
  | .base _ => (const []).of_eq fun _ => rfl
  | .conj p t => (list_append.comp (primrec_parTriples p) (primrec_parTriples t)).of_eq
      fun _ => by simp [parTriples]
  | .mul s t => (list_append.comp (list_append.comp (primrec_parTriples s) (primrec_parTriples t))
      (list_cons.comp (primrec_quad (primrec_code hσ s) (primrec_code hσ t)
        (primrec_code hσ (.mul s t)) (const false)) (const []))).of_eq
      fun _ => by simp [parTriples, tripleMap]

theorem primrec_conjTriples :
    ∀ t : GroupTerm B, Primrec fun n => (conjTriples t).map (tripleMap (code (σ n)))
  | .one => (const []).of_eq fun _ => rfl
  | .base _ => (const []).of_eq fun _ => rfl
  | .conj p t => (list_append.comp (list_append.comp (primrec_conjTriples p)
      (primrec_conjTriples t)) (list_cons.comp (primrec_quad (primrec_code hσ p)
        (primrec_code hσ t) (primrec_code hσ (.conj p t)) (const false)) (const []))).of_eq
      fun _ => by simp [conjTriples, tripleMap]
  | .mul s t => (list_append.comp (primrec_conjTriples s) (primrec_conjTriples t)).of_eq
      fun _ => by simp [conjTriples]

theorem primrec_idTriples (e : GroupTerm B × GroupTerm B) :
    Primrec fun n => (idTriples e).map (tripleMap (code (σ n))) :=
  (list_append.comp (list_append.comp (primrec_parTriples hσ e.1) (primrec_parTriples hσ e.2))
    (list_cons.comp (primrec_quad (primrec_code hσ e.1) (primrec_code hσ e.2)
      (primrec_code hσ .one) (const false)) (const []))).of_eq
    fun _ => by simp [idTriples, tripleMap]

theorem primrec_idConjTriples (e : GroupTerm B × GroupTerm B) :
    Primrec fun n => (idConjTriples e).map (tripleMap (code (σ n))) :=
  (list_append.comp (primrec_conjTriples hσ e.1) (primrec_conjTriples hσ e.2)).of_eq
    fun _ => by simp [idConjTriples]

end Primrec

end GroupTerm

noncomputable def finCode {α : Type} [Fintype α] (a : α) : ℕ := (Fintype.equivFin α a).val

theorem finCode_injective {α : Type} [Fintype α] : Function.Injective (finCode (α := α)) :=
  fun _ _ h => (Fintype.equivFin α).injective (Fin.ext h)

namespace MachineLetter

variable {K : ℕ}

noncomputable def code : MachineLetter K → ℕ
  | .x q u => 5 * Nat.pair q (finCode u)
  | .A μ => 5 * finCode μ + 1
  | .J g => 5 * finCode g + 2
  | .S => 3
  | .y k => 5 * k + 4

theorem code_injective : Function.Injective (code (K := K)) := by
  intro b b' h
  rcases b with ⟨q, u⟩ | μ | g | _ | k <;> rcases b' with ⟨q', u'⟩ | μ' | g' | _ | k' <;>
    simp only [code] at h
  all_goals first
    | omega
    | rfl
    | (obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.mp
          (show Nat.pair q (finCode u) = Nat.pair q' (finCode u') by omega)
       rw [e₁, finCode_injective e₂])
    | rw [finCode_injective (show finCode μ = finCode μ' by omega)]
    | rw [finCode_injective (show finCode g = finCode g' by omega)]
    | rw [show k = k' by omega]

def shiftY (k : ℕ) : MachineLetter K → MachineLetter K
  | .y j => .y (k + j)
  | b => b

theorem primrec_code_shiftY (b : MachineLetter K) : Primrec fun k => code (shiftY k b) := by
  cases b with
  | y j => exact (primrec_affine (nat_add.comp Primrec.id (const j)) 5 4).of_eq fun _ => rfl
  | x q u => exact (const _).of_eq fun _ => rfl
  | A μ => exact (const _).of_eq fun _ => rfl
  | J g => exact (const _).of_eq fun _ => rfl
  | S => exact (const _).of_eq fun _ => rfl

noncomputable def termCode : Term K → ℕ := GroupTerm.code code

theorem termCode_injective : Function.Injective (termCode (K := K)) :=
  GroupTerm.code_injective code_injective

theorem chainStep_eq (i : Fin K) (k : ℕ) :
    chainStep i k = (GroupTerm.map (shiftY k) (chainStep i 0).1,
      GroupTerm.map (shiftY k) (chainStep i 0).2) := rfl

theorem map_compList_fixT (k : ℕ) : ∀ (L : List (Fin K)) (t : Term K),
    GroupTerm.map (shiftY k) (compList (fun c => fixT (some c)) L t) =
      compList (fun c => fixT (some c)) L (GroupTerm.map (shiftY k) t)
  | [], _ => rfl
  | c :: L, t => by
    show GroupTerm.map (shiftY k) (fixT (some c) (compList (fun c => fixT (some c)) L t)) =
      fixT (some c) (compList (fun c => fixT (some c)) L (GroupTerm.map (shiftY k) t))
    rw [← map_compList_fixT k L t]
    rfl

theorem designatedT_eq (n : ℕ) :
    designatedT (K := K) n = GroupTerm.map (shiftY n) (designatedT 0) := by
  unfold designatedT fixAllT
  exact (map_compList_fixT n (List.finRange K) (.base (y 0))).symm

noncomputable def idCodes (e : Ident K) : TripleList :=
  (GroupTerm.idTriples e).map (tripleMap termCode)

noncomputable def idConjCodes (e : Ident K) : TripleList :=
  (GroupTerm.idConjTriples e).map (tripleMap termCode)

section Data

variable (K) (P : Program) (i : Fin K)

noncomputable abbrev system (n : ℕ) : RelSystem (Term K) :=
  GroupTerm.idSystem (machineIds K P i n)

noncomputable def parList (n : ℕ) : TripleList := (system K P i n).par.map (tripleMap termCode)

noncomputable def conjList (n : ℕ) : TripleList := (system K P i n).conj.map (tripleMap termCode)

noncomputable def bound (n : ℕ) : ℕ :=
  max (maxLetter (parList K P i n))
    (max (maxLetter (conjList K P i n)) (termCode (designatedT (K := K) n)))

noncomputable def machineData (n : ℕ) : ℕ × TripleList × TripleList × ℕ :=
  (bound K P i n, parList K P i n, conjList K P i n, termCode (designatedT (K := K) n))

theorem parList_eq (n : ℕ) : parList K P i n =
    (GroupTerm.idSystem (constIds K P)).par.map (tripleMap termCode) ++
      (List.range n).flatMap (fun k => idCodes (chainStep i k)) ++
        idCodes (designatedT (K := K) n, designatedT n) := by
  simp [parList, idCodes, GroupTerm.idSystem, machineIds, List.flatMap_append, List.map_flatMap,
    List.flatMap_map]

theorem conjList_eq (n : ℕ) : conjList K P i n =
    (GroupTerm.idSystem (constIds K P)).conj.map (tripleMap termCode) ++
      (List.range n).flatMap (fun k => idConjCodes (chainStep i k)) ++
        idConjCodes (designatedT (K := K) n, designatedT n) := by
  simp [conjList, idConjCodes, GroupTerm.idSystem, machineIds, List.flatMap_append,
    List.map_flatMap, List.flatMap_map]

theorem primrec_termCode_designatedT : Primrec fun n => termCode (K := K) (designatedT n) :=
  (GroupTerm.primrec_code (σ := fun n => code ∘ shiftY n) primrec_code_shiftY
    (designatedT 0)).of_eq fun n => by
      rw [termCode, designatedT_eq n, GroupTerm.code_map]

theorem primrec_parList : Primrec (parList K P i) := by
  have hσ : ∀ b : MachineLetter K, Primrec fun n => (code ∘ shiftY n) b := primrec_code_shiftY
  have h₁ : Primrec fun k => idCodes (chainStep i k) :=
    (GroupTerm.primrec_idTriples hσ (chainStep i 0)).of_eq fun k => by
      rw [idCodes, chainStep_eq i k, termCode,
        GroupTerm.idTriples_map code (shiftY k) (chainStep i 0)]
  have h₂ : Primrec fun n => idCodes (designatedT (K := K) n, designatedT n) :=
    (GroupTerm.primrec_idTriples hσ (designatedT 0, designatedT 0)).of_eq fun n => by
      rw [idCodes, designatedT_eq n, termCode,
        GroupTerm.idTriples_map code (shiftY n) (designatedT 0, designatedT 0)]
  exact (list_append.comp (list_append.comp (const _)
    (list_flatMap list_range (h₁.comp snd).to₂)) h₂).of_eq fun n => (parList_eq K P i n).symm

theorem primrec_conjList : Primrec (conjList K P i) := by
  have hσ : ∀ b : MachineLetter K, Primrec fun n => (code ∘ shiftY n) b := primrec_code_shiftY
  have h₁ : Primrec fun k => idConjCodes (chainStep i k) :=
    (GroupTerm.primrec_idConjTriples hσ (chainStep i 0)).of_eq fun k => by
      rw [idConjCodes, chainStep_eq i k, termCode,
        GroupTerm.idConjTriples_map code (shiftY k) (chainStep i 0)]
  have h₂ : Primrec fun n => idConjCodes (designatedT (K := K) n, designatedT n) :=
    (GroupTerm.primrec_idConjTriples hσ (designatedT 0, designatedT 0)).of_eq fun n => by
      rw [idConjCodes, designatedT_eq n, termCode,
        GroupTerm.idConjTriples_map code (shiftY n) (designatedT 0, designatedT 0)]
  exact (list_append.comp (list_append.comp (const _)
    (list_flatMap list_range (h₁.comp snd).to₂)) h₂).of_eq fun n => (conjList_eq K P i n).symm

theorem primrec_machineData : Primrec (machineData K P i) := by
  have hp := primrec_parList K P i
  have hc := primrec_conjList K P i
  have hd := primrec_termCode_designatedT K
  have hb : Primrec (bound K P i) :=
    (nat_max.comp (primrec_maxLetter.comp hp) (nat_max.comp (primrec_maxLetter.comp hc) hd)).of_eq
      fun _ => rfl
  exact (Primrec.pair hb (Primrec.pair hp (Primrec.pair hc hd))).of_eq fun _ => rfl

theorem bounded_parList (n : ℕ) : Bounded (bound K P i n) (parList K P i n) := fun t ht => by
  obtain ⟨h₁, h₂, h₃⟩ := le_maxLetter _ t ht
  have h : maxLetter (parList K P i n) ≤ bound K P i n := by
    unfold bound
    omega
  exact ⟨h₁.trans h, h₂.trans h, h₃.trans h⟩

theorem bounded_conjList (n : ℕ) : Bounded (bound K P i n) (conjList K P i n) := fun t ht => by
  obtain ⟨h₁, h₂, h₃⟩ := le_maxLetter _ t ht
  have h : maxLetter (conjList K P i n) ≤ bound K P i n := by
    unfold bound
    omega
  exact ⟨h₁.trans h, h₂.trans h, h₃.trans h⟩

theorem designated_le_bound (n : ℕ) : termCode (designatedT (K := K) n) ≤ bound K P i n := by
  unfold bound
  omega

theorem unsigned_machineData (n : ℕ) :
    (relOfData (bound K P i n) (parList K P i n) (conjList K P i n)).Unsigned := by
  obtain ⟨hp, hc⟩ := GroupTerm.idSystem_unsigned (machineIds K P i n)
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact hp r hr
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact hc r hr

theorem of_designated_eq_one (hP : WellFormed P K) (hlen : 1 ≤ P.length) (hi : i.val = 0)
    {n : ℕ} (h : Halts P (1, fun k => if k = 0 then n else 0)) :
    (PresentedGroup.of (finLetter (bound K P i n) (termCode (designatedT (K := K) n))) :
      (relOfData (bound K P i n) (parList K P i n) (conjList K P i n)).Γ
        (List.finRange (bound K P i n + 1))) = 1 := by
  have hf := groupHolds_coded termCode (bound K P i n) (system K P i n).par
    (system K P i n).conj
  have hf' : (system K P i n).GroupHolds _ := hf
  have e := GroupTerm.eq_eval_fst hf' (designated_mem (P := P) (i := i) (n := n))
  refine e.trans ?_
  exact eval_designatedT_eq_one (fun b => hf'.sq _)
    (fun e he => GroupTerm.eval_eq_of_groupHolds hf' he) hP hlen hi h

theorem exists_model_designated (hi : i.val = 0) {n : ℕ}
    (h : ¬ Halts P (1, fun k => if k = 0 then n else 0)) :
    ∃ (G : Type) (_ : Group G), FolnerCondition G ∧
      ∃ φ : Fin (bound K P i n + 1) → G,
        (∀ r ∈ (relOfData (bound K P i n) (parList K P i n) (conjList K P i n)).relWords
          (List.finRange (bound K P i n + 1)), wordVal φ r = 1) ∧
        φ (finLetter (bound K P i n) (termCode (designatedT (K := K) n))) ≠ 1 := by
  have hv := modelLetter_mul_self (P := P) i
  obtain ⟨hpar, hconj⟩ := GroupTerm.idSystem_holds hv (I := machineIds K P i n)
    fun e he => holds_machineIds e he
  obtain ⟨φ, hφ, hφv⟩ := exists_coded_model (par := (system K P i n).par)
    (conj := (system K P i n).conj) termCode_injective
    (GroupTerm.eval (modelLetter (P := P) i))
    (bounded_parList K P i n) (bounded_conjList K P i n) hpar hconj
  refine ⟨Wreath (ModelGroup K P), inferInstance, FolnerCondition.wreath _
    folnerCondition_modelGroup, φ, hφ, ?_⟩
  have ho : Occurs (system K P i n).par (system K P i n).conj (designatedT n) := by
    refine ⟨(designatedT n, designatedT n, .one, false), List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, designated_mem, ?_⟩)), Or.inl rfl⟩
    exact List.mem_append_right _ List.mem_cons_self
  rw [hφv _ ho]
  exact eval_designatedT_ne_one hi h

end Data

end MachineLetter

open MachineLetter in
theorem machineFamily_of_rePred {S : ℕ → Prop} (hS : REPred S) : MachineFamily S := by
  obtain ⟨P, K, hP, hlen, hiff⟩ := exists_program_of_rePred hS
  have hP' : WellFormed P (K + 1) := fun ins hins => by
    have h := hP ins hins
    cases ins with
    | inc c j => exact ⟨Nat.lt_succ_of_lt h.1, h.2⟩
    | dec c j l => exact ⟨Nat.lt_succ_of_lt h.1, h.2⟩
  refine ⟨machineData (K + 1) P 0, primrec_machineData (K + 1) P 0, fun n => ?_⟩
  dsimp only [machineData]
  refine ⟨bounded_parList (K + 1) P 0 n, bounded_conjList (K + 1) P 0 n,
    designated_le_bound (K + 1) P 0 n, unsigned_machineData (K + 1) P 0 n, fun h => ?_,
    fun h => ?_⟩
  · exact of_designated_eq_one (K + 1) P 0 hP' hlen rfl ((hiff n).mp h)
  · exact exists_model_designated (K + 1) P 0 rfl fun h' => h ((hiff n).mpr h')

end B0127.Groups
