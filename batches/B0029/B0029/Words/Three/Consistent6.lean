module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent4608 : Window (ConsistentMod acceptor dfa residue 3 30590) 4608 4632 :=
  window (by decide +kernel)

theorem consistent4632 : Window (ConsistentMod acceptor dfa residue 3 30590) 4632 4656 :=
  window (by decide +kernel)

theorem consistent4656 : Window (ConsistentMod acceptor dfa residue 3 30590) 4656 4680 :=
  window (by decide +kernel)

theorem consistent4680 : Window (ConsistentMod acceptor dfa residue 3 30590) 4680 4704 :=
  window (by decide +kernel)

theorem consistent4704 : Window (ConsistentMod acceptor dfa residue 3 30590) 4704 4728 :=
  window (by decide +kernel)

theorem consistent4728 : Window (ConsistentMod acceptor dfa residue 3 30590) 4728 4752 :=
  window (by decide +kernel)

theorem consistent4752 : Window (ConsistentMod acceptor dfa residue 3 30590) 4752 4776 :=
  window (by decide +kernel)

theorem consistent4776 : Window (ConsistentMod acceptor dfa residue 3 30590) 4776 4800 :=
  window (by decide +kernel)

theorem consistent4800 : Window (ConsistentMod acceptor dfa residue 3 30590) 4800 4824 :=
  window (by decide +kernel)

theorem consistent4824 : Window (ConsistentMod acceptor dfa residue 3 30590) 4824 4848 :=
  window (by decide +kernel)

theorem consistent4848 : Window (ConsistentMod acceptor dfa residue 3 30590) 4848 4872 :=
  window (by decide +kernel)

theorem consistent4872 : Window (ConsistentMod acceptor dfa residue 3 30590) 4872 4896 :=
  window (by decide +kernel)

theorem consistent4896 : Window (ConsistentMod acceptor dfa residue 3 30590) 4896 4920 :=
  window (by decide +kernel)

theorem consistent4920 : Window (ConsistentMod acceptor dfa residue 3 30590) 4920 4944 :=
  window (by decide +kernel)

theorem consistent4944 : Window (ConsistentMod acceptor dfa residue 3 30590) 4944 4968 :=
  window (by decide +kernel)

theorem consistent4968 : Window (ConsistentMod acceptor dfa residue 3 30590) 4968 4992 :=
  window (by decide +kernel)

theorem consistent4992 : Window (ConsistentMod acceptor dfa residue 3 30590) 4992 5016 :=
  window (by decide +kernel)

theorem consistent5016 : Window (ConsistentMod acceptor dfa residue 3 30590) 5016 5040 :=
  window (by decide +kernel)

theorem consistent5040 : Window (ConsistentMod acceptor dfa residue 3 30590) 5040 5064 :=
  window (by decide +kernel)

theorem consistent5064 : Window (ConsistentMod acceptor dfa residue 3 30590) 5064 5088 :=
  window (by decide +kernel)

theorem consistent5088 : Window (ConsistentMod acceptor dfa residue 3 30590) 5088 5112 :=
  window (by decide +kernel)

theorem consistent5112 : Window (ConsistentMod acceptor dfa residue 3 30590) 5112 5136 :=
  window (by decide +kernel)

theorem consistent5136 : Window (ConsistentMod acceptor dfa residue 3 30590) 5136 5160 :=
  window (by decide +kernel)

theorem consistent5160 : Window (ConsistentMod acceptor dfa residue 3 30590) 5160 5184 :=
  window (by decide +kernel)

theorem consistent5184 : Window (ConsistentMod acceptor dfa residue 3 30590) 5184 5208 :=
  window (by decide +kernel)

theorem consistent5208 : Window (ConsistentMod acceptor dfa residue 3 30590) 5208 5232 :=
  window (by decide +kernel)

theorem consistent5232 : Window (ConsistentMod acceptor dfa residue 3 30590) 5232 5256 :=
  window (by decide +kernel)

theorem consistent5256 : Window (ConsistentMod acceptor dfa residue 3 30590) 5256 5280 :=
  window (by decide +kernel)

theorem consistent5280 : Window (ConsistentMod acceptor dfa residue 3 30590) 5280 5304 :=
  window (by decide +kernel)

theorem consistent5304 : Window (ConsistentMod acceptor dfa residue 3 30590) 5304 5328 :=
  window (by decide +kernel)

theorem consistent5328 : Window (ConsistentMod acceptor dfa residue 3 30590) 5328 5352 :=
  window (by decide +kernel)

theorem consistent5352 : Window (ConsistentMod acceptor dfa residue 3 30590) 5352 5376 :=
  window (by decide +kernel)

theorem consistent_from4608 : Window (ConsistentMod acceptor dfa residue 3 30590) 4608 5376 :=
  (consistent4608
    |>.append consistent4632
    |>.append consistent4656
    |>.append consistent4680
    |>.append consistent4704
    |>.append consistent4728
    |>.append consistent4752
    |>.append consistent4776
    |>.append consistent4800
    |>.append consistent4824
    |>.append consistent4848
    |>.append consistent4872
    |>.append consistent4896
    |>.append consistent4920
    |>.append consistent4944
    |>.append consistent4968
    |>.append consistent4992
    |>.append consistent5016
    |>.append consistent5040
    |>.append consistent5064
    |>.append consistent5088
    |>.append consistent5112
    |>.append consistent5136
    |>.append consistent5160
    |>.append consistent5184
    |>.append consistent5208
    |>.append consistent5232
    |>.append consistent5256
    |>.append consistent5280
    |>.append consistent5304
    |>.append consistent5328
    |>.append consistent5352)

end B0029.Words.Three
