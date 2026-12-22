module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem consistent23040 : Window (ConsistentMod acceptor dfa residue 3 30590) 23040 23064 :=
  window (by decide +kernel)

theorem consistent23064 : Window (ConsistentMod acceptor dfa residue 3 30590) 23064 23088 :=
  window (by decide +kernel)

theorem consistent23088 : Window (ConsistentMod acceptor dfa residue 3 30590) 23088 23112 :=
  window (by decide +kernel)

theorem consistent23112 : Window (ConsistentMod acceptor dfa residue 3 30590) 23112 23136 :=
  window (by decide +kernel)

theorem consistent23136 : Window (ConsistentMod acceptor dfa residue 3 30590) 23136 23160 :=
  window (by decide +kernel)

theorem consistent23160 : Window (ConsistentMod acceptor dfa residue 3 30590) 23160 23184 :=
  window (by decide +kernel)

theorem consistent23184 : Window (ConsistentMod acceptor dfa residue 3 30590) 23184 23208 :=
  window (by decide +kernel)

theorem consistent23208 : Window (ConsistentMod acceptor dfa residue 3 30590) 23208 23232 :=
  window (by decide +kernel)

theorem consistent23232 : Window (ConsistentMod acceptor dfa residue 3 30590) 23232 23256 :=
  window (by decide +kernel)

theorem consistent23256 : Window (ConsistentMod acceptor dfa residue 3 30590) 23256 23280 :=
  window (by decide +kernel)

theorem consistent23280 : Window (ConsistentMod acceptor dfa residue 3 30590) 23280 23304 :=
  window (by decide +kernel)

theorem consistent23304 : Window (ConsistentMod acceptor dfa residue 3 30590) 23304 23328 :=
  window (by decide +kernel)

theorem consistent23328 : Window (ConsistentMod acceptor dfa residue 3 30590) 23328 23352 :=
  window (by decide +kernel)

theorem consistent23352 : Window (ConsistentMod acceptor dfa residue 3 30590) 23352 23376 :=
  window (by decide +kernel)

theorem consistent23376 : Window (ConsistentMod acceptor dfa residue 3 30590) 23376 23400 :=
  window (by decide +kernel)

theorem consistent23400 : Window (ConsistentMod acceptor dfa residue 3 30590) 23400 23424 :=
  window (by decide +kernel)

theorem consistent23424 : Window (ConsistentMod acceptor dfa residue 3 30590) 23424 23448 :=
  window (by decide +kernel)

theorem consistent23448 : Window (ConsistentMod acceptor dfa residue 3 30590) 23448 23472 :=
  window (by decide +kernel)

theorem consistent23472 : Window (ConsistentMod acceptor dfa residue 3 30590) 23472 23496 :=
  window (by decide +kernel)

theorem consistent23496 : Window (ConsistentMod acceptor dfa residue 3 30590) 23496 23520 :=
  window (by decide +kernel)

theorem consistent23520 : Window (ConsistentMod acceptor dfa residue 3 30590) 23520 23544 :=
  window (by decide +kernel)

theorem consistent23544 : Window (ConsistentMod acceptor dfa residue 3 30590) 23544 23568 :=
  window (by decide +kernel)

theorem consistent23568 : Window (ConsistentMod acceptor dfa residue 3 30590) 23568 23592 :=
  window (by decide +kernel)

theorem consistent23592 : Window (ConsistentMod acceptor dfa residue 3 30590) 23592 23616 :=
  window (by decide +kernel)

theorem consistent23616 : Window (ConsistentMod acceptor dfa residue 3 30590) 23616 23640 :=
  window (by decide +kernel)

theorem consistent23640 : Window (ConsistentMod acceptor dfa residue 3 30590) 23640 23664 :=
  window (by decide +kernel)

theorem consistent23664 : Window (ConsistentMod acceptor dfa residue 3 30590) 23664 23688 :=
  window (by decide +kernel)

theorem consistent23688 : Window (ConsistentMod acceptor dfa residue 3 30590) 23688 23712 :=
  window (by decide +kernel)

theorem consistent23712 : Window (ConsistentMod acceptor dfa residue 3 30590) 23712 23736 :=
  window (by decide +kernel)

theorem consistent23736 : Window (ConsistentMod acceptor dfa residue 3 30590) 23736 23760 :=
  window (by decide +kernel)

theorem consistent23760 : Window (ConsistentMod acceptor dfa residue 3 30590) 23760 23784 :=
  window (by decide +kernel)

theorem consistent23784 : Window (ConsistentMod acceptor dfa residue 3 30590) 23784 23808 :=
  window (by decide +kernel)

theorem consistent_from23040 : Window (ConsistentMod acceptor dfa residue 3 30590) 23040 23808 :=
  (consistent23040
    |>.append consistent23064
    |>.append consistent23088
    |>.append consistent23112
    |>.append consistent23136
    |>.append consistent23160
    |>.append consistent23184
    |>.append consistent23208
    |>.append consistent23232
    |>.append consistent23256
    |>.append consistent23280
    |>.append consistent23304
    |>.append consistent23328
    |>.append consistent23352
    |>.append consistent23376
    |>.append consistent23400
    |>.append consistent23424
    |>.append consistent23448
    |>.append consistent23472
    |>.append consistent23496
    |>.append consistent23520
    |>.append consistent23544
    |>.append consistent23568
    |>.append consistent23592
    |>.append consistent23616
    |>.append consistent23640
    |>.append consistent23664
    |>.append consistent23688
    |>.append consistent23712
    |>.append consistent23736
    |>.append consistent23760
    |>.append consistent23784)

end B0029.Words.Three
