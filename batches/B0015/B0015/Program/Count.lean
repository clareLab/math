module

public import B0015.Program.AuxBits
public import B0015.Concrete.Rule

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Polynomial

def letE (a b : Ex) : Ex := .fold (.num 1) a b

@[simp] theorem sem_letE (a b : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (letE a b).sem L β = b.sem L (0 :: a.sem L β :: β) := rfl

theorem poly_letE {a b : Ex} (ha : a.PolyBounded) (hb : b.PolyBounded) : (letE a b).PolyBounded :=
    by
  obtain ⟨pa, hpa⟩ := ha.bound
  obtain ⟨pb, hpb⟩ := hb.bound
  refine poly_fold (poly_num 1) ha hb ⟨pa + pb.comp (X + pa), fun V L β hβ hL => ?_⟩
  have e : (pa + pb.comp (X + pa)).eval V = pa.eval V + pb.eval (V + pa.eval V) := by
    simp [eval_comp]
  refine ⟨fun i x => if i = 0 then x ≤ (pa + pb.comp (X + pa)).eval V else x ≤ pa.eval V,
    ?_, ?_, ?_⟩
  · show (if (1 : ℕ) = 0 then _ else _)
    rw [ite_eq_right one_ne_zero]
    exact hpa V L β hβ hL
  · intro i x h
    split_ifs at h
    · exact h
    · rw [e]
      omega
  · intro i hi x hx
    have hi0 : i = 0 := by
      have : i < 1 := hi
      omega
    subst hi0
    have hx' : x ≤ pa.eval V := by simpa using hx
    rw [ite_eq_left rfl, e]
    have hV : V ≤ V + pa.eval V := Nat.le_add_right _ _
    have hb' := hpb (V + pa.eval V) L (0 :: x :: β)
      (((hβ.mono hV).cons (by omega : x ≤ V + pa.eval V)).cons (Nat.zero_le _)) (hL.mono hV)
    omega

theorem dfold_count (p : ℕ → Bool) : ∀ m a,
    dfold (fun i x => x + bitNat (p i)) m a = a + (List.range m).countP p
  | 0, a => by simp [dfold]
  | m + 1, a => by
      rw [dfold, dfold_count p m, List.range_succ, List.countP_append, List.countP_singleton]
      cases p m
      · simp [bitNat]
      · simp [bitNat]
        omega

theorem beq_bit (x y : Bool) : (if bitNat x = bitNat y then 1 else 0) = bitNat (x == y) := by
  cases x <;> cases y <;> rfl

def agreeStep (w n d m t : Ex) : Ex :=
  addE (.bv 1)
    (eqE (letE (addE (lift 2 n) (.bv 0)) (lift 1 (Ex.sh 1 2 w)))
      (auxE (lift 2 d) (lift 2 m) (lift 2 t) (.bv 0)))

def agreeE (w n d m t : Ex) : Ex := .fold (auxSizeE m) (.num 0) (agreeStep w n d m t)

def lowE (w n d m t : Ex) : Ex :=
  leE (addE (mulE (.num 2) (agreeE w n d m t)) m) (addE (auxSizeE m) (.num 3))

section Sem

variable {w : Ex} {L : ℕ → List ℕ} {β : List ℕ} {z : Search.Assignment}

theorem sem_reader (hw : ∀ i, w.sem L (i :: β) = bitNat (z i)) (v i x : ℕ) :
    (lift 1 (Ex.sh 1 2 w)).sem L (0 :: v :: i :: x :: β) = bitNat (z v) := by
  rw [sem_lift1, Ex.sem_sh]
  exact hw v

theorem sem_agreeStep (n d m t : Ex) (hw : ∀ i, w.sem L (i :: β) = bitNat (z i))
    (hm : m.sem L β = 2 ^ d.sem L β) (i x : ℕ) :
    (agreeStep w n d m t).sem L (i :: x :: β) =
      x + bitNat (z (n.sem L β + i) == Search.auxAt (d.sem L β) (t.sem L β) i) := by
  have hm' : (lift 2 m).sem L (i :: x :: β) = 2 ^ (lift 2 d).sem L (i :: x :: β) := by
    rw [sem_lift2, sem_lift2, hm]
  have hp : (auxE (lift 2 d) (lift 2 m) (lift 2 t) (.bv 0)).sem L (i :: x :: β) =
      bitNat (Search.auxAt (d.sem L β) (t.sem L β) i) := by
    rw [sem_auxE _ _ _ _ L _ hm', sem_lift2, sem_lift2]
    rfl
  have hv : (addE (lift 2 n) (.bv 0)).sem L (i :: x :: β) = n.sem L β + i := by
    rw [sem_addE, sem_lift2]
    rfl
  rw [agreeStep, sem_addE, sem_eqE, hp, sem_letE, hv, sem_reader hw, beq_bit]
  rfl

theorem sem_agreeE (n d m t : Ex) (hw : ∀ i, w.sem L (i :: β) = bitNat (z i))
    (hm : m.sem L β = 2 ^ d.sem L β) :
    (agreeE w n d m t).sem L β = Search.agreeAt (n.sem L β) (d.sem L β) z (t.sem L β) := by
  show dfold _ ((auxSizeE m).sem L β) 0 = _
  rw [sem_auxSizeE L β hm,
    dfold_congr _ _ (fun i _ x => sem_agreeStep n d m t hw hm i x), dfold_count, Nat.zero_add]
  rfl

theorem sem_lowE (n d m t : Ex) (hw : ∀ i, w.sem L (i :: β) = bitNat (z i))
    (hm : m.sem L β = 2 ^ d.sem L β) :
    (lowE w n d m t).sem L β = bitNat (Search.lowAt (n.sem L β) (d.sem L β) z (t.sem L β)) := by
  rw [lowE, sem_leE_bit, sem_addE, sem_mulE, sem_agreeE n d m t hw hm, sem_addE,
    sem_auxSizeE L β hm, hm]
  rfl

end Sem

theorem poly_agreeStep {w n d m t : Ex} (hw : w.PolyBounded) (hn : n.PolyBounded)
    (hd : d.PolyBounded) (hm : m.PolyBounded)
    (ht : t.PolyBounded) : (agreeStep w n d m t).PolyBounded :=
  poly_addE (poly_bv 1)
    (poly_eqE (poly_letE (poly_addE (poly_lift hn 2) (poly_bv 0)) (poly_lift (poly_sh hw 1 2) 1))
      (poly_auxE (poly_lift hd 2) (poly_lift hm 2) (poly_lift ht 2) (poly_bv 0)))

theorem poly_agreeE {w n d m t : Ex} (hw : w.PolyBounded) (hn : n.PolyBounded) (hd : d.PolyBounded)
    (hm : m.PolyBounded)
    (ht : t.PolyBounded) : (agreeE w n d m t).PolyBounded := by
  refine poly_fold_add (poly_auxSizeE hm) (poly_num 0) (poly_agreeStep hw hn hd hm ht) 1
    (fun V L β _ _ i _ a => ?_)
  rw [agreeStep, sem_addE, sem_eqE, eval_one]
  have h : (Ex.bv 1).sem L (i :: a :: β) = a := rfl
  rw [h]
  split_ifs <;> omega

theorem poly_lowE {w n d m t : Ex} (hw : w.PolyBounded) (hn : n.PolyBounded) (hd : d.PolyBounded)
    (hm : m.PolyBounded)
    (ht : t.PolyBounded) : (lowE w n d m t).PolyBounded :=
  poly_leE (poly_addE (poly_mulE (poly_num 2) (poly_agreeE hw hn hd hm ht)) hm)
    (poly_addE (poly_auxSizeE hm) (poly_num 3))

end B0015.Poly
