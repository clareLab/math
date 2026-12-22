module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent0 : Window (ConsistentMod acceptor dfa residue 3 30590) 0 24 :=
  window (by decide +kernel)

theorem consistent24 : Window (ConsistentMod acceptor dfa residue 3 30590) 24 48 :=
  window (by decide +kernel)

theorem consistent48 : Window (ConsistentMod acceptor dfa residue 3 30590) 48 72 :=
  window (by decide +kernel)

theorem consistent72 : Window (ConsistentMod acceptor dfa residue 3 30590) 72 96 :=
  window (by decide +kernel)

theorem consistent96 : Window (ConsistentMod acceptor dfa residue 3 30590) 96 120 :=
  window (by decide +kernel)

theorem consistent120 : Window (ConsistentMod acceptor dfa residue 3 30590) 120 144 :=
  window (by decide +kernel)

theorem consistent144 : Window (ConsistentMod acceptor dfa residue 3 30590) 144 168 :=
  window (by decide +kernel)

theorem consistent168 : Window (ConsistentMod acceptor dfa residue 3 30590) 168 192 :=
  window (by decide +kernel)

theorem consistent192 : Window (ConsistentMod acceptor dfa residue 3 30590) 192 216 :=
  window (by decide +kernel)

theorem consistent216 : Window (ConsistentMod acceptor dfa residue 3 30590) 216 240 :=
  window (by decide +kernel)

theorem consistent240 : Window (ConsistentMod acceptor dfa residue 3 30590) 240 264 :=
  window (by decide +kernel)

theorem consistent264 : Window (ConsistentMod acceptor dfa residue 3 30590) 264 288 :=
  window (by decide +kernel)

theorem consistent288 : Window (ConsistentMod acceptor dfa residue 3 30590) 288 312 :=
  window (by decide +kernel)

theorem consistent312 : Window (ConsistentMod acceptor dfa residue 3 30590) 312 336 :=
  window (by decide +kernel)

theorem consistent336 : Window (ConsistentMod acceptor dfa residue 3 30590) 336 360 :=
  window (by decide +kernel)

theorem consistent360 : Window (ConsistentMod acceptor dfa residue 3 30590) 360 384 :=
  window (by decide +kernel)

theorem consistent384 : Window (ConsistentMod acceptor dfa residue 3 30590) 384 408 :=
  window (by decide +kernel)

theorem consistent408 : Window (ConsistentMod acceptor dfa residue 3 30590) 408 432 :=
  window (by decide +kernel)

theorem consistent432 : Window (ConsistentMod acceptor dfa residue 3 30590) 432 456 :=
  window (by decide +kernel)

theorem consistent456 : Window (ConsistentMod acceptor dfa residue 3 30590) 456 480 :=
  window (by decide +kernel)

theorem consistent480 : Window (ConsistentMod acceptor dfa residue 3 30590) 480 504 :=
  window (by decide +kernel)

theorem consistent504 : Window (ConsistentMod acceptor dfa residue 3 30590) 504 528 :=
  window (by decide +kernel)

theorem consistent528 : Window (ConsistentMod acceptor dfa residue 3 30590) 528 552 :=
  window (by decide +kernel)

theorem consistent552 : Window (ConsistentMod acceptor dfa residue 3 30590) 552 576 :=
  window (by decide +kernel)

theorem consistent576 : Window (ConsistentMod acceptor dfa residue 3 30590) 576 600 :=
  window (by decide +kernel)

theorem consistent600 : Window (ConsistentMod acceptor dfa residue 3 30590) 600 624 :=
  window (by decide +kernel)

theorem consistent624 : Window (ConsistentMod acceptor dfa residue 3 30590) 624 648 :=
  window (by decide +kernel)

theorem consistent648 : Window (ConsistentMod acceptor dfa residue 3 30590) 648 672 :=
  window (by decide +kernel)

theorem consistent672 : Window (ConsistentMod acceptor dfa residue 3 30590) 672 696 :=
  window (by decide +kernel)

theorem consistent696 : Window (ConsistentMod acceptor dfa residue 3 30590) 696 720 :=
  window (by decide +kernel)

theorem consistent720 : Window (ConsistentMod acceptor dfa residue 3 30590) 720 744 :=
  window (by decide +kernel)

theorem consistent744 : Window (ConsistentMod acceptor dfa residue 3 30590) 744 768 :=
  window (by decide +kernel)

theorem consistent_from0 : Window (ConsistentMod acceptor dfa residue 3 30590) 0 768 :=
  (consistent0
    |>.append consistent24
    |>.append consistent48
    |>.append consistent72
    |>.append consistent96
    |>.append consistent120
    |>.append consistent144
    |>.append consistent168
    |>.append consistent192
    |>.append consistent216
    |>.append consistent240
    |>.append consistent264
    |>.append consistent288
    |>.append consistent312
    |>.append consistent336
    |>.append consistent360
    |>.append consistent384
    |>.append consistent408
    |>.append consistent432
    |>.append consistent456
    |>.append consistent480
    |>.append consistent504
    |>.append consistent528
    |>.append consistent552
    |>.append consistent576
    |>.append consistent600
    |>.append consistent624
    |>.append consistent648
    |>.append consistent672
    |>.append consistent696
    |>.append consistent720
    |>.append consistent744)

end B0029.Words.Three
