module

public import B0198.RamifiedCharacters.Descent.AlternatingExtension
public import B0198.RamifiedCharacters.Descent.UniformSeparation
public import B0198.RamifiedCharacters.Algebra.CyclicDivisibility

public section

namespace B0198.RamifiedCharacters

theorem missing_vertex : Statements.MissingVertex := by
  intro G B _ _ j _ _ ρ T hf
  obtain ⟨E, hE, hsep⟩ := uniform_separation ρ T hf
  refine ⟨E, hE, ?_⟩
  intro I _ s l c hj hs ht hc hu
  let V := B → ZMod (2 ^ j)
  let U := (E : Set G) ∪ T
  have sub {u t : Finset I} (hu' : u ⊆ t) (h : t ⊂ s) : u ⊂ s :=
    ⟨hu'.trans h.1, fun hsu => h.2 (hsu.trans hu')⟩
  have div (t : Finset I) (h : t ⊂ s) (g : G) :
      ∃ v, alternatingSum (fun u => c u g) t = (2 ^ t.card : ℕ) • v := by
    apply (cyclic_divisibility j t.card _).mp
    refine hsep j t l c (cyclic_exponent j) (fun u h' => ht u (sub h' h))
      (fun u h' => hc u (sub h' h)) ?_ g t (Finset.Subset.refl _)
    intro a ha
    obtain ⟨w, hw, he⟩ := hu a ha
    exact ⟨w, hw, fun u hu' v hv => he u (hu'.trans h.1) v (hv.trans h.1)⟩
  obtain ⟨d, hd, hds, he, hz⟩ := alternating_extension hu hs ht
  have prop (t : Finset I) (h : t ⊂ s) (g k : G) :
      d t (g * k) = d t g + ρ g (twist (l g) (fun u => d u k) t) := by
    rw [twist_congr (l g) (fun u => d u k) (fun u => c u k) t (congrFun (hd t h) k),
      hd t h, hc t h]
  have kill (v : V) : (2 ^ s.card : ℕ) • v = 0 :=
    pow_smul_zero_of_le hj.le (cyclic_exponent j v)
  have diff (g : G) (t : Finset I) (h : t ⊂ s) :
      ∃ v, alternatingSum (fun u => d u g) t = (2 ^ t.card : ℕ) • v := by
    obtain ⟨v, hv⟩ := div t h g
    refine ⟨v, Eq.trans ?_ hv⟩
    refine Finset.sum_congr rfl fun u hm => ?_
    dsimp only
    rw [hd u (sub (Finset.mem_powerset.mp hm) h)]
  have cross := crossed_equation s ρ l d kill diff hz prop
  refine ⟨d s, ⟨hds, he, ?_⟩, ?_⟩
  · intro g k
    rw [cross, twist_congr (l g) (fun u => d u k) (fun _ => d s k) s rfl]
  · rintro x ⟨tx, ex, cx⟩
    let y := fun t => if t = s then x else c t
    have top : y s = x := by simp [y]
    have old (t) (h : t ⊂ s) : y t = c t := by
      simp [y, (Finset.ssubset_iff_subset_ne.mp h).2]
    have same (g) (hg : g ∈ U) (t) : y t g = c t g := by
      unfold y
      split
      · subst t
        exact ex g hg
      · rfl
    have yc (t) (h : t ⊆ s) : Continuous (y t) := by
      by_cases e : t = s
      · rw [e, top]
        exact tx
      have hh := Finset.ssubset_iff_subset_ne.mpr ⟨h, e⟩
      rw [old t hh]
      exact ht t hh
    have ye (t) (h : t ⊆ s) (g k : G) :
        y t (g * k) = y t g + ρ g (twist (l g) (fun u => y u k) t) := by
      by_cases e : t = s
      · subst t
        rw [twist_congr (l g) (fun u => y u k) (fun _ => x k) s (congrFun top k), top]
        exact cx g k
      have hh := Finset.ssubset_iff_subset_ne.mpr ⟨h, e⟩
      rw [twist_congr (l g) (fun u => y u k) (fun u => c u k) t (congrFun (old t hh) k),
        old t hh, hc t hh]
    have yu : coordinateValues j s y U := by
      intro g hg
      obtain ⟨w, hw, ew⟩ := hu g hg
      refine ⟨w, hw, ?_⟩
      intro u h v hv
      rw [same g hg, same g hg]
      exact ew u h v hv
    funext g
    have zero := hsep j s l y (cyclic_exponent j) yc ye yu g s (Finset.Subset.refl _)
    rw [Nat.sub_eq_zero_of_le hj.le, pow_zero, one_smul] at zero
    rw [← top]
    exact last_eq (s := s) (x := fun u => y u g) (y := fun u => d u g)
      (zero.trans (hz g).symm) (fun t h => congrFun ((old t h).trans (hd t h).symm) g)

end B0198.RamifiedCharacters
