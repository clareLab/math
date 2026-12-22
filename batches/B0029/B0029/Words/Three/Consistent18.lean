module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent13824 : Window (ConsistentMod acceptor dfa residue 3 30590) 13824 13848 :=
  window (by decide +kernel)

theorem consistent13848 : Window (ConsistentMod acceptor dfa residue 3 30590) 13848 13872 :=
  window (by decide +kernel)

theorem consistent13872 : Window (ConsistentMod acceptor dfa residue 3 30590) 13872 13896 :=
  window (by decide +kernel)

theorem consistent13896 : Window (ConsistentMod acceptor dfa residue 3 30590) 13896 13920 :=
  window (by decide +kernel)

theorem consistent13920 : Window (ConsistentMod acceptor dfa residue 3 30590) 13920 13944 :=
  window (by decide +kernel)

theorem consistent13944 : Window (ConsistentMod acceptor dfa residue 3 30590) 13944 13968 :=
  window (by decide +kernel)

theorem consistent13968 : Window (ConsistentMod acceptor dfa residue 3 30590) 13968 13992 :=
  window (by decide +kernel)

theorem consistent13992 : Window (ConsistentMod acceptor dfa residue 3 30590) 13992 14016 :=
  window (by decide +kernel)

theorem consistent14016 : Window (ConsistentMod acceptor dfa residue 3 30590) 14016 14040 :=
  window (by decide +kernel)

theorem consistent14040 : Window (ConsistentMod acceptor dfa residue 3 30590) 14040 14064 :=
  window (by decide +kernel)

theorem consistent14064 : Window (ConsistentMod acceptor dfa residue 3 30590) 14064 14088 :=
  window (by decide +kernel)

theorem consistent14088 : Window (ConsistentMod acceptor dfa residue 3 30590) 14088 14112 :=
  window (by decide +kernel)

theorem consistent14112 : Window (ConsistentMod acceptor dfa residue 3 30590) 14112 14136 :=
  window (by decide +kernel)

theorem consistent14136 : Window (ConsistentMod acceptor dfa residue 3 30590) 14136 14160 :=
  window (by decide +kernel)

theorem consistent14160 : Window (ConsistentMod acceptor dfa residue 3 30590) 14160 14184 :=
  window (by decide +kernel)

theorem consistent14184 : Window (ConsistentMod acceptor dfa residue 3 30590) 14184 14208 :=
  window (by decide +kernel)

theorem consistent14208 : Window (ConsistentMod acceptor dfa residue 3 30590) 14208 14232 :=
  window (by decide +kernel)

theorem consistent14232 : Window (ConsistentMod acceptor dfa residue 3 30590) 14232 14256 :=
  window (by decide +kernel)

theorem consistent14256 : Window (ConsistentMod acceptor dfa residue 3 30590) 14256 14280 :=
  window (by decide +kernel)

theorem consistent14280 : Window (ConsistentMod acceptor dfa residue 3 30590) 14280 14304 :=
  window (by decide +kernel)

theorem consistent14304 : Window (ConsistentMod acceptor dfa residue 3 30590) 14304 14328 :=
  window (by decide +kernel)

theorem consistent14328 : Window (ConsistentMod acceptor dfa residue 3 30590) 14328 14352 :=
  window (by decide +kernel)

theorem consistent14352 : Window (ConsistentMod acceptor dfa residue 3 30590) 14352 14376 :=
  window (by decide +kernel)

theorem consistent14376 : Window (ConsistentMod acceptor dfa residue 3 30590) 14376 14400 :=
  window (by decide +kernel)

theorem consistent14400 : Window (ConsistentMod acceptor dfa residue 3 30590) 14400 14424 :=
  window (by decide +kernel)

theorem consistent14424 : Window (ConsistentMod acceptor dfa residue 3 30590) 14424 14448 :=
  window (by decide +kernel)

theorem consistent14448 : Window (ConsistentMod acceptor dfa residue 3 30590) 14448 14472 :=
  window (by decide +kernel)

theorem consistent14472 : Window (ConsistentMod acceptor dfa residue 3 30590) 14472 14496 :=
  window (by decide +kernel)

theorem consistent14496 : Window (ConsistentMod acceptor dfa residue 3 30590) 14496 14520 :=
  window (by decide +kernel)

theorem consistent14520 : Window (ConsistentMod acceptor dfa residue 3 30590) 14520 14544 :=
  window (by decide +kernel)

theorem consistent14544 : Window (ConsistentMod acceptor dfa residue 3 30590) 14544 14568 :=
  window (by decide +kernel)

theorem consistent14568 : Window (ConsistentMod acceptor dfa residue 3 30590) 14568 14592 :=
  window (by decide +kernel)

theorem consistent_from13824 : Window (ConsistentMod acceptor dfa residue 3 30590) 13824 14592 :=
  (consistent13824
    |>.append consistent13848
    |>.append consistent13872
    |>.append consistent13896
    |>.append consistent13920
    |>.append consistent13944
    |>.append consistent13968
    |>.append consistent13992
    |>.append consistent14016
    |>.append consistent14040
    |>.append consistent14064
    |>.append consistent14088
    |>.append consistent14112
    |>.append consistent14136
    |>.append consistent14160
    |>.append consistent14184
    |>.append consistent14208
    |>.append consistent14232
    |>.append consistent14256
    |>.append consistent14280
    |>.append consistent14304
    |>.append consistent14328
    |>.append consistent14352
    |>.append consistent14376
    |>.append consistent14400
    |>.append consistent14424
    |>.append consistent14448
    |>.append consistent14472
    |>.append consistent14496
    |>.append consistent14520
    |>.append consistent14544
    |>.append consistent14568)

end B0029.Words.Three
