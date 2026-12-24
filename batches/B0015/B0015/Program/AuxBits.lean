module

public import B0015.Program.Digits

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Polynomial

def codeBitE (d m a b p r : Ex) : Ex :=
  xorE p (xorE (dotE (divE r m) a d m) (dotE (modE r m) b d m))

def auxE (d m t q : Ex) : Ex :=
  .ifz q (signE t)
    (selE q (addE (.num 1) m) (xorE (signE t) (eqE (rowE m t) (subE q (.num 1))))
    (selE q (addE (.num 1) (mulE (.num 2) m))
      (xorE (signE t) (leE (rowE m t) (subE (subE q (.num 1)) m)))
    (selE q (addE (.num 1) (mulE (.num 3) m))
      (xorE (signE t) (eqE (colE m t) (subE (subE q (.num 1)) (mulE (.num 2) m))))
    (selE q (addE (.num 1) (mulE (.num 4) m))
      (xorE (signE t) (leE (colE m t) (subE (subE q (.num 1)) (mulE (.num 3) m))))
    (selE q (addE (addE (.num 1) (mulE (.num 4) m)) (mulE m m))
      (xorE (signE t) (eqE (subE (subE q (.num 1)) (mulE (.num 4) m))
        (addE (colE m t) (mulE m (rowE m t)))))
      (codeBitE d m (rowE m t) (colE m t) (signE t)
        (subE (subE (subE q (.num 1)) (mulE (.num 4) m)) (mulE m m))))))))

theorem sem_codeBitE (d m a b p r : Ex) (L : ℕ → List ℕ) (β : List ℕ) {P : Bool}
    (hm : m.sem L β = 2 ^ d.sem L β) (hp : p.sem L β = bitNat P) :
    (codeBitE d m a b p r).sem L β =
      bitNat (Search.codeBitAt (d.sem L β) (a.sem L β) (b.sem L β) P (r.sem L β)) := by
  have h1 := sem_dotE (divE r m) a d m L β (le_of_eq hm.symm)
  have h2 := sem_dotE (modE r m) b d m L β (le_of_eq hm.symm)
  rw [sem_divE, hm] at h1
  rw [sem_modE, hm] at h2
  rw [codeBitE, sem_xorE_bit L β hp (sem_xorE_bit L β h1 h2), Search.codeBitAt]

theorem sem_auxE (d m t q : Ex) (L : ℕ → List ℕ) (β : List ℕ)
    (hm : m.sem L β = 2 ^ d.sem L β) :
    (auxE d m t q).sem L β =
      bitNat (Search.auxAt (d.sem L β) (t.sem L β) (q.sem L β)) := by
  have hr := sem_rowE L β t hm
  have hc := sem_colE L β t hm
  have hs := sem_signE L β t
  have hg := sem_codeBitE d m (rowE m t) (colE m t) (signE t)
    (subE (subE (subE q (.num 1)) (mulE (.num 4) m)) (mulE m m)) L β hm hs
  rw [hr, hc] at hg
  simp only [sem_subE, sem_mulE, Ex.sem, hm] at hg
  simp only [auxE, Ex.sem, sem_selE, sem_addE, sem_mulE, sem_subE, sem_xorE, sem_eqE_bit,
    sem_leE_bit, hs, hr, hc, hm, xor_bitNat, hg, Search.auxAt]
  split_ifs <;> rfl

section Tags

variable {L : ℕ → List ℕ} {β : List ℕ} {D : ℕ}

theorem sem_signE_eq {t : Ex} (tg : Search.Tag D)
    (ht : t.sem L β = (Search.tagIndex D tg).val) : (signE t).sem L β = bitNat tg.2.2 := by
  rw [sem_signE L β t, ht, Search.tagSign_eq]

theorem sem_rowE_eq {m t : Ex} (tg : Search.Tag D) (hm : m.sem L β = 2 ^ D)
    (ht : t.sem L β = (Search.tagIndex D tg).val) :
    (rowE m t).sem L β = (Search.binary D tg.1).val := by
  rw [sem_rowE L β t hm, ht, Search.tagRow_eq]

theorem sem_colE_eq {m t : Ex} (tg : Search.Tag D) (hm : m.sem L β = 2 ^ D)
    (ht : t.sem L β = (Search.tagIndex D tg).val) :
    (colE m t).sem L β = (Search.binary D tg.2.1).val := by
  rw [sem_colE L β t hm, ht, Search.tagCol_eq]

theorem sem_codeBitE_eq {d m a b p r : Ex} (tg : Search.Tag D) (ij : Search.Cell D)
    (hd : d.sem L β = D) (hm : m.sem L β = 2 ^ D)
    (ha : a.sem L β = (Search.binary D tg.1).val)
    (hb : b.sem L β = (Search.binary D tg.2.1).val) (hp : p.sem L β = bitNat tg.2.2)
    (hr : r.sem L β = (Search.cellIndex D ij).val) :
    (codeBitE d m a b p r).sem L β = bitNat (Search.codeBit tg ij) := by
  subst hd
  rw [sem_codeBitE d m a b p r L β hm hp, ha, hb, hr, Search.codeBit_eq]

theorem sem_auxE_eq {d m t q : Ex} (tg : Search.Tag D) (pq : Search.Aux D)
    (hd : d.sem L β = D) (hm : m.sem L β = 2 ^ D)
    (ht : t.sem L β = (Search.tagIndex D tg).val)
    (hq : q.sem L β = (Search.auxIndex D pq).val) :
    (auxE d m t q).sem L β = bitNat (Search.auxBits tg pq) := by
  subst hd
  rw [sem_auxE d m t q L β hm, ht, hq, Search.auxBits_eq]

end Tags

theorem poly_codeBitE {d m a b p r : Ex} (hd : d.PolyBounded) (hm : m.PolyBounded)
    (ha : a.PolyBounded) (hb : b.PolyBounded)
    (hp : p.PolyBounded) (hr : r.PolyBounded) : (codeBitE d m a b p r).PolyBounded :=
  poly_xorE hp (poly_xorE (poly_dotE (poly_divE hr hm) ha hd hm) (poly_dotE
      (poly_modE hr hm) hb hd hm))

theorem poly_auxE {d m t q : Ex} (hd : d.PolyBounded) (hm : m.PolyBounded) (ht : t.PolyBounded)
    (hq : q.PolyBounded) :
    (auxE d m t q).PolyBounded := by
  have hs := poly_signE ht
  have hr := poly_rowE hm ht
  have hc := poly_colE hm ht
  unfold auxE
  repeat' (first
    | assumption
    | apply poly_codeBitE
    | apply poly_selE
    | apply poly_xorE
    | apply poly_ifz
    | apply poly_addE
    | apply poly_subE
    | apply poly_mulE
    | exact poly_num _)

end B0015.Poly
