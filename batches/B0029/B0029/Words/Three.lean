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
public import B0029.Words.Three.Consistent0
public import B0029.Words.Three.Consistent1
public import B0029.Words.Three.Consistent2
public import B0029.Words.Three.Consistent3
public import B0029.Words.Three.Consistent4
public import B0029.Words.Three.Consistent5
public import B0029.Words.Three.Consistent6
public import B0029.Words.Three.Consistent7
public import B0029.Words.Three.Consistent8
public import B0029.Words.Three.Consistent9
public import B0029.Words.Three.Consistent10
public import B0029.Words.Three.Consistent11
public import B0029.Words.Three.Consistent12
public import B0029.Words.Three.Consistent13
public import B0029.Words.Three.Consistent14
public import B0029.Words.Three.Consistent15
public import B0029.Words.Three.Consistent16
public import B0029.Words.Three.Consistent17
public import B0029.Words.Three.Consistent18
public import B0029.Words.Three.Consistent19
public import B0029.Words.Three.Consistent20
public import B0029.Words.Three.Consistent21
public import B0029.Words.Three.Consistent22
public import B0029.Words.Three.Consistent23
public import B0029.Words.Three.Consistent24
public import B0029.Words.Three.Consistent25
public import B0029.Words.Three.Consistent26
public import B0029.Words.Three.Consistent27
public import B0029.Words.Three.Consistent28
public import B0029.Words.Three.Consistent29
public import B0029.Words.Three.Consistent30
public import B0029.Words.Three.Consistent31
public import B0029.Words.Three.Consistent32
public import B0029.Words.Three.Consistent33
public import B0029.Words.Three.Consistent34
public import B0029.Words.Three.Consistent35
public import B0029.Words.Three.Consistent36
public import B0029.Words.Three.Consistent37
public import B0029.Words.Three.Consistent38
public import B0029.Words.Three.Consistent39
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

theorem periodic_runs : Periodic acceptor dfa residue 3 30590 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact (consistent_from0
    |>.append consistent_from768
    |>.append consistent_from1536
    |>.append consistent_from2304
    |>.append consistent_from3072
    |>.append consistent_from3840
    |>.append consistent_from4608
    |>.append consistent_from5376
    |>.append consistent_from6144
    |>.append consistent_from6912
    |>.append consistent_from7680
    |>.append consistent_from8448
    |>.append consistent_from9216
    |>.append consistent_from9984
    |>.append consistent_from10752
    |>.append consistent_from11520
    |>.append consistent_from12288
    |>.append consistent_from13056
    |>.append consistent_from13824
    |>.append consistent_from14592
    |>.append consistent_from15360
    |>.append consistent_from16128
    |>.append consistent_from16896
    |>.append consistent_from17664
    |>.append consistent_from18432
    |>.append consistent_from19200
    |>.append consistent_from19968
    |>.append consistent_from20736
    |>.append consistent_from21504
    |>.append consistent_from22272
    |>.append consistent_from23040
    |>.append consistent_from23808
    |>.append consistent_from24576
    |>.append consistent_from25344
    |>.append consistent_from26112
    |>.append consistent_from26880
    |>.append consistent_from27648
    |>.append consistent_from28416
    |>.append consistent_from29184
    |>.append consistent_from29952).all

theorem hasPartition_three (n : ℕ) (large : 3 ≤ n) :
    HasPartition n 3 (optimalQ n 3) :=
  hasPartition_three_of_residue
    (fun _ h tight => hasPartition_of_periodic correct periodic_runs (by decide) h tight) n large

end B0029.Words.Three
