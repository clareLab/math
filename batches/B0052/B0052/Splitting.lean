module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import B0052.Residue

@[expose] public section

namespace B0052

noncomputable section

section Representative

variable {K : Type*} [Field K]

open scoped Classical in
def leadingEntry (u : Fin 3 → K) : K := if u 0 ≠ 0 then u 0 else if u 1 ≠ 0 then u 1 else u 2

def representative (u : Fin 3 → K) : Fin 3 → K := (leadingEntry u)⁻¹ • u

theorem leadingEntry_smul {b : K} (hb : b ≠ 0) (u : Fin 3 → K) :
    leadingEntry (b • u) = b * leadingEntry u := by
  by_cases h0 : u 0 = 0 <;> by_cases h1 : u 1 = 0 <;> simp [leadingEntry, hb, h0, h1]

theorem leadingEntry_zero : leadingEntry (0 : Fin 3 → K) = 0 := by
  simp [leadingEntry]

theorem leadingEntry_ne_zero {u : Fin 3 → K} (hu : u ≠ 0) : leadingEntry u ≠ 0 := by
  unfold leadingEntry
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · intro h2
    apply hu
    funext i
    fin_cases i <;> simp_all

theorem leadingEntry_smul_representative (u : Fin 3 → K) :
    leadingEntry u • representative u = u := by
  by_cases hu : u = 0
  · rw [hu, leadingEntry_zero, zero_smul]
  · rw [representative, smul_smul, mul_inv_cancel₀ (leadingEntry_ne_zero hu), one_smul]

theorem representative_smul {b : K} (hb : b ≠ 0) (u : Fin 3 → K) :
    representative (b • u) = representative u := by
  rw [representative, representative, leadingEntry_smul hb, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hb, mul_one]

theorem representative_representative {u : Fin 3 → K} (hu : u ≠ 0) :
    representative (representative u) = representative u :=
  representative_smul (inv_ne_zero (leadingEntry_ne_zero hu)) u

theorem leadingEntry_representative {u : Fin 3 → K} (hu : u ≠ 0) :
    leadingEntry (representative u) = 1 := by
  rw [representative, leadingEntry_smul (inv_ne_zero (leadingEntry_ne_zero hu)),
    inv_mul_cancel₀ (leadingEntry_ne_zero hu)]

end Representative

variable {p : ℕ} [Fact p.Prime]

def reductionSection (y : (Fin 3 → ZMod p) → Fin 3 → ZMod (p ^ 2)) (u : Fin 3 → ZMod p) :
    Fin 3 → ZMod (p ^ 2) :=
  lift (leadingEntry u) • y (representative u)

variable {y : (Fin 3 → ZMod p) → Fin 3 → ZMod (p ^ 2)}

theorem reduceVec_reductionSection (hy : ∀ u, reduceVec (y u) = u) (u : Fin 3 → ZMod p) :
    reduceVec (reductionSection y u) = u := by
  rw [reductionSection, reduceVec_smul, reduce_lift, hy, leadingEntry_smul_representative]

theorem reductionSection_zero : reductionSection y 0 = 0 := by
  rw [reductionSection, leadingEntry_zero, lift_zero, zero_smul]

theorem reductionSection_smul {u : Fin 3 → ZMod p} (hu : u ≠ 0) (t : ZMod p) :
    reductionSection y (t • representative u) = lift t • y (representative u) := by
  by_cases ht : t = 0
  · rw [ht, zero_smul, reductionSection_zero, lift_zero, zero_smul]
  · rw [reductionSection, representative_smul ht, representative_representative hu,
      leadingEntry_smul ht, leadingEntry_representative hu, mul_one]

variable {E : Type} [AddCommGroup E]

def residueMap : (Fin 3 → ZMod (p ^ 2)) × E →+ Fin 3 → ZMod p :=
  reduceVec.comp (AddMonoidHom.fst _ _)

def residueImage (H : AddSubgroup ((Fin 3 → ZMod (p ^ 2)) × E)) : AddSubgroup (Fin 3 → ZMod p) :=
  H.map residueMap

theorem prime_smul_mem (hE : ∀ t : E, p • t = 0) {H : AddSubgroup ((Fin 3 → ZMod (p ^ 2)) × E)}
    {w : Fin 3 → ZMod (p ^ 2)} (hw : reduceVec w ∈ residueImage H) :
    ((p : ZMod (p ^ 2)) • w, (0 : E)) ∈ H := by
  obtain ⟨x, hx, hxw⟩ := hw
  have hp : p • x ∈ H := H.nsmul_mem hx p
  have e : p • x = ((p : ZMod (p ^ 2)) • w, (0 : E)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.smul_fst, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ 2)), prime_smul_eq,
        prime_smul_eq w]
      exact congrArg (fun z => (p : ZMod (p ^ 2)) • liftVec z) hxw
    · rw [Prod.smul_snd, hE]
  rwa [e] at hp

def splitMap (σ : (Fin 3 → ZMod p) → Fin 3 → ZMod (p ^ 2))
    (t : ((Fin 3 → ZMod p) × (Fin 3 → ZMod p)) × E) : (Fin 3 → ZMod (p ^ 2)) × E :=
  (σ t.1.1 + (p : ZMod (p ^ 2)) • liftVec t.1.2, t.2)

variable {σ : (Fin 3 → ZMod p) → Fin 3 → ZMod (p ^ 2)}

omit [AddCommGroup E] in
theorem splitMap_bijective (hσ : ∀ u, reduceVec (σ u) = u) :
    Function.Bijective (splitMap (E := E) σ) := by
  constructor
  · rintro ⟨⟨u, z⟩, e⟩ ⟨⟨u', z'⟩, e'⟩ h
    simp only [splitMap, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have hu : u = u' := by
      have h2 := congrArg reduceVec h1
      rwa [reduceVec_add_prime_smul, reduceVec_add_prime_smul, hσ, hσ] at h2
    subst hu
    have hz := add_left_cancel h1
    have hd : (p : ZMod (p ^ 2)) • liftVec (z + -z') = 0 := by
      rw [prime_smul_liftVec_add, smul_add, prime_smul_liftVec_neg, hz, add_neg_cancel]
    rw [prime_smul_liftVec_eq_zero, add_neg_eq_zero] at hd
    rw [hd]
  · rintro ⟨x, e⟩
    obtain ⟨z, hz⟩ := eq_prime_smul_liftVec (y := x - σ (reduceVec x)) (by
      rw [map_sub, hσ, sub_self])
    refine ⟨((reduceVec x, z), e), ?_⟩
    simp only [splitMap, ← hz, add_sub_cancel]

theorem splitMap_add (t t' : ((Fin 3 → ZMod p) × (Fin 3 → ZMod p)) × E) :
    splitMap σ (t + t') =
      splitMap σ t + splitMap σ t' - (σ t.1.1 + σ t'.1.1 - σ (t.1.1 + t'.1.1), (0 : E)) := by
  refine Prod.ext ?_ ?_
  · simp only [splitMap, Prod.fst_add, Prod.snd_add, Prod.fst_sub, prime_smul_liftVec_add,
      smul_add]
    abel
  · simp only [splitMap, Prod.snd_add, Prod.snd_sub, sub_zero]

theorem splitMap_neg (t : ((Fin 3 → ZMod p) × (Fin 3 → ZMod p)) × E) :
    splitMap σ (-t) = -splitMap σ t + (σ t.1.1 + σ (-t.1.1), (0 : E)) := by
  refine Prod.ext ?_ ?_
  · simp only [splitMap, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, prime_smul_liftVec_neg]
    abel
  · simp only [splitMap, Prod.snd_neg, Prod.snd_add, add_zero]

theorem residueMap_splitMap (hσ : ∀ u, reduceVec (σ u) = u)
    (t : ((Fin 3 → ZMod p) × (Fin 3 → ZMod p)) × E) : residueMap (splitMap σ t) = t.1.1 := by
  simp only [residueMap, splitMap, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.coe_fst, reduceVec_add_prime_smul, hσ]

def pullbackSubgroup (hσ : ∀ u, reduceVec (σ u) = u) (hσ0 : σ 0 = 0)
    (H : AddSubgroup ((Fin 3 → ZMod (p ^ 2)) × E))
    (hH : ∀ u ∈ residueImage H, ∀ v ∈ residueImage H, (σ u + σ v - σ (u + v), (0 : E)) ∈ H) :
    AddSubgroup (((Fin 3 → ZMod p) × (Fin 3 → ZMod p)) × E) where
  carrier := {t | splitMap σ t ∈ H}
  zero_mem' := by
    have h : splitMap σ (0 : ((Fin 3 → ZMod p) × (Fin 3 → ZMod p)) × E) = 0 := by
      simp only [splitMap, Prod.fst_zero, Prod.snd_zero, hσ0, liftVec_zero, smul_zero, add_zero]
      rfl
    show splitMap σ 0 ∈ H
    rw [h]
    exact H.zero_mem
  add_mem' := by
    intro t t' ht ht'
    show splitMap σ (t + t') ∈ H
    rw [splitMap_add]
    exact H.sub_mem (H.add_mem ht ht')
      (hH t.1.1 ⟨splitMap σ t, ht, residueMap_splitMap hσ t⟩ t'.1.1
        ⟨splitMap σ t', ht', residueMap_splitMap hσ t'⟩)
  neg_mem' := by
    intro t ht
    have hu : t.1.1 ∈ residueImage H := ⟨splitMap σ t, ht, residueMap_splitMap hσ t⟩
    have h := hH _ hu _ ((residueImage H).neg_mem hu)
    rw [add_neg_cancel, hσ0, sub_zero] at h
    show splitMap σ (-t) ∈ H
    rw [splitMap_neg]
    exact H.add_mem (H.neg_mem ht) h

theorem exists_cocycle_eq (hσ : ∀ u, reduceVec (σ u) = u) (u v : Fin 3 → ZMod p) :
    ∃ z : Fin 3 → ZMod p, σ u + σ v - σ (u + v) = (p : ZMod (p ^ 2)) • liftVec z :=
  eq_prime_smul_liftVec (by rw [map_sub, map_add, hσ, hσ, hσ, sub_self])

variable (hE : ∀ t : E, p • t = 0)
include hE

theorem cocycle_mem_of_top (hσ : ∀ u, reduceVec (σ u) = u)
    {H : AddSubgroup ((Fin 3 → ZMod (p ^ 2)) × E)} (hS : ∀ v, v ∈ residueImage H) :
    ∀ u ∈ residueImage H, ∀ v ∈ residueImage H, (σ u + σ v - σ (u + v), (0 : E)) ∈ H := by
  intro u _ v _
  obtain ⟨z, hz⟩ := exists_cocycle_eq hσ u v
  rw [hz]
  exact prime_smul_mem hE (hS _)

theorem cocycle_mem_of_plane (hσ : ∀ u, reduceVec (σ u) = u)
    {H : AddSubgroup ((Fin 3 → ZMod (p ^ 2)) × E)} {N : Fin 3 → ZMod p}
    (n : Fin 3 → ZMod (p ^ 2)) (hn : reduceVec n = N)
    (hplane : ∀ v, v ∈ residueImage H ↔ N ⬝ᵥ v = 0) (hker : ∀ v, N ⬝ᵥ v = 0 → n ⬝ᵥ σ v = 0) :
    ∀ u ∈ residueImage H, ∀ v ∈ residueImage H, (σ u + σ v - σ (u + v), (0 : E)) ∈ H := by
  intro u hu v hv
  obtain ⟨z, hz⟩ := exists_cocycle_eq hσ u v
  have hnd : n ⬝ᵥ (σ u + σ v - σ (u + v)) = 0 := by
    rw [dotProduct_sub, dotProduct_add, hker u ((hplane u).mp hu), hker v ((hplane v).mp hv),
      hker (u + v) ((hplane _).mp ((residueImage H).add_mem hu hv)), add_zero, sub_zero]
  rw [hz, dotProduct_smul, smul_eq_mul, prime_mul_eq, reduce_dotProduct, hn, reduceVec_liftVec,
    prime_mul_lift_eq_zero] at hnd
  rw [hz]
  apply prime_smul_mem hE
  rw [reduceVec_liftVec, hplane]
  exact hnd

theorem cocycle_mem_of_line (hy : ∀ u, reduceVec (y u) = u)
    {H : AddSubgroup ((Fin 3 → ZMod (p ^ 2)) × E)} {r : Fin 3 → ZMod p} (hr : r ≠ 0)
    (hline : ∀ v ∈ residueImage H, ∃ t : ZMod p, v = t • r) :
    ∀ u ∈ residueImage H, ∀ v ∈ residueImage H,
      (reductionSection y u + reductionSection y v - reductionSection y (u + v), (0 : E)) ∈ H := by
  have smul_mem : ∀ (c : ZMod p) {w}, w ∈ residueImage H → c • w ∈ residueImage H :=
    fun c w hw => (AddSubgroup.toZModSubmodule p (residueImage H)).smul_mem c hw
  have hline' : ∀ v ∈ residueImage H, ∃ t : ZMod p, v = t • representative r := by
    intro v hv
    obtain ⟨t, rfl⟩ := hline v hv
    refine ⟨t * leadingEntry r, ?_⟩
    rw [mul_smul, leadingEntry_smul_representative]
  intro u hu v hv
  obtain ⟨a, rfl⟩ := hline' u hu
  obtain ⟨b, rfl⟩ := hline' v hv
  rw [← add_smul, reductionSection_smul hr, reductionSection_smul hr, reductionSection_smul hr]
  obtain ⟨e, he⟩ := eq_prime_mul_lift (a := lift a + lift b - lift (a + b)) (by
    rw [map_sub, map_add, reduce_lift, reduce_lift, reduce_lift, sub_self])
  have hδ : lift a • y (representative r) + lift b • y (representative r) -
      lift (a + b) • y (representative r) =
        (p : ZMod (p ^ 2)) • (lift e • y (representative r)) := by
    rw [← add_smul, ← sub_smul, he, mul_smul]
  rw [hδ]
  apply prime_smul_mem hE
  rw [reduceVec_smul, reduce_lift, hy]
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · rw [ha, hb, add_zero, lift_zero, add_zero, sub_self, eq_comm,
        prime_mul_lift_eq_zero] at he
      rw [he, zero_smul]
      exact (residueImage H).zero_mem
    · have h := smul_mem b⁻¹ hv
      rw [smul_smul, inv_mul_cancel₀ hb, one_smul] at h
      exact smul_mem e h
  · have h := smul_mem a⁻¹ hu
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at h
    exact smul_mem e h

end

end B0052
