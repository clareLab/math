module

public import B0029.Words.Three.Safe0
public import B0029.Words.Three.Safe1
public import B0029.Words.Three.Safe2
public import B0029.Words.Three.Safe3
public import B0029.Words.Three.Safe4
public import B0029.Words.Three.Safe5
public import B0029.Words.Three.Safe6
public import B0029.Words.Three.Safe7
public import B0029.Words.Three.Safe8
public import B0029.Words.Three.Safe9
public import B0029.Words.Three.Safe10
public import B0029.Words.Three.Full0
public import B0029.Words.Three.Full1
public import B0029.Words.Three.Full2
public import B0029.Words.Three.Full3
public import B0029.Words.Three.Full4
public import B0029.Words.Three.Full5
public import B0029.Words.Three.Full6
public import B0029.Words.Three.Full7
public import B0029.Words.Three.Full8
public import B0029.Words.Three.Full9
public import B0029.Words.Three.Full10
public import B0029.Words.Three.Full11
public import B0029.Words.Three.Full12
public import B0029.Words.Three.Full13
public import B0029.Words.Three.Full14
public import B0029.Words.Three.Full15
public import B0029.Words.Three.Full16
public import B0029.Words.Three.Full17
public import B0029.Words.Three.Full18
public import B0029.Words.Three.Full19
public import B0029.Words.Three.Full20
public import B0029.Words.Three.Full21
public import B0029.Words.Three.Full22
public import B0029.Words.Three.Full23
public import B0029.Words.Three.Full24
public import B0029.Words.Three.Full25
public import B0029.Words.Three.Full26
public import B0029.Words.Three.Full27
public import B0029.Words.Three.Full28
public import B0029.Words.Three.Full29
public import B0029.Words.Three.Full30
public import B0029.Words.Three.Full31
public import B0029.Words.Three.Full32
public import B0029.Words.Three.Full33
public import B0029.Words.Three.Full34
public import B0029.Words.Three.Full35
public import B0029.Words.Three.Full36
public import B0029.Words.Three.Full37
public import B0029.Words.Three.Full38
public import B0029.Words.Three.Full39
public import B0029.Words.Split

@[expose] public section

namespace B0029.Words.Three

theorem correct : Correct acceptor 3 21278 3 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, ?_⟩
  exact (safe_from0
    |>.append safe_from2112
    |>.append safe_from4224
    |>.append safe_from6336
    |>.append safe_from8448
    |>.append safe_from10560
    |>.append safe_from12672
    |>.append safe_from14784
    |>.append safe_from16896
    |>.append safe_from19008
    |>.append safe_from21120).all

theorem covered : Periodic acceptor counter phase 3 30590 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact (full_from0
    |>.append full_from768
    |>.append full_from1536
    |>.append full_from2304
    |>.append full_from3072
    |>.append full_from3840
    |>.append full_from4608
    |>.append full_from5376
    |>.append full_from6144
    |>.append full_from6912
    |>.append full_from7680
    |>.append full_from8448
    |>.append full_from9216
    |>.append full_from9984
    |>.append full_from10752
    |>.append full_from11520
    |>.append full_from12288
    |>.append full_from13056
    |>.append full_from13824
    |>.append full_from14592
    |>.append full_from15360
    |>.append full_from16128
    |>.append full_from16896
    |>.append full_from17664
    |>.append full_from18432
    |>.append full_from19200
    |>.append full_from19968
    |>.append full_from20736
    |>.append full_from21504
    |>.append full_from22272
    |>.append full_from23040
    |>.append full_from23808
    |>.append full_from24576
    |>.append full_from25344
    |>.append full_from26112
    |>.append full_from26880
    |>.append full_from27648
    |>.append full_from28416
    |>.append full_from29184
    |>.append full_from29952).all

theorem sharp (n : ℕ) (large : 3 ≤ n) :
    Reaches n 3 (target n 3) ∧ ∀ q, Reaches n 3 q → q ≤ target n 3 :=
  three_of_critical (fun _ h tight => periodic correct covered (by decide) h tight) n large

end B0029.Words.Three
