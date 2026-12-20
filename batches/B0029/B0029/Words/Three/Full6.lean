module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem full4608 : Window (AtPhase acceptor counter phase 3 30590) 4608 4632 :=
  window (by decide +kernel)

theorem full4632 : Window (AtPhase acceptor counter phase 3 30590) 4632 4656 :=
  window (by decide +kernel)

theorem full4656 : Window (AtPhase acceptor counter phase 3 30590) 4656 4680 :=
  window (by decide +kernel)

theorem full4680 : Window (AtPhase acceptor counter phase 3 30590) 4680 4704 :=
  window (by decide +kernel)

theorem full4704 : Window (AtPhase acceptor counter phase 3 30590) 4704 4728 :=
  window (by decide +kernel)

theorem full4728 : Window (AtPhase acceptor counter phase 3 30590) 4728 4752 :=
  window (by decide +kernel)

theorem full4752 : Window (AtPhase acceptor counter phase 3 30590) 4752 4776 :=
  window (by decide +kernel)

theorem full4776 : Window (AtPhase acceptor counter phase 3 30590) 4776 4800 :=
  window (by decide +kernel)

theorem full4800 : Window (AtPhase acceptor counter phase 3 30590) 4800 4824 :=
  window (by decide +kernel)

theorem full4824 : Window (AtPhase acceptor counter phase 3 30590) 4824 4848 :=
  window (by decide +kernel)

theorem full4848 : Window (AtPhase acceptor counter phase 3 30590) 4848 4872 :=
  window (by decide +kernel)

theorem full4872 : Window (AtPhase acceptor counter phase 3 30590) 4872 4896 :=
  window (by decide +kernel)

theorem full4896 : Window (AtPhase acceptor counter phase 3 30590) 4896 4920 :=
  window (by decide +kernel)

theorem full4920 : Window (AtPhase acceptor counter phase 3 30590) 4920 4944 :=
  window (by decide +kernel)

theorem full4944 : Window (AtPhase acceptor counter phase 3 30590) 4944 4968 :=
  window (by decide +kernel)

theorem full4968 : Window (AtPhase acceptor counter phase 3 30590) 4968 4992 :=
  window (by decide +kernel)

theorem full4992 : Window (AtPhase acceptor counter phase 3 30590) 4992 5016 :=
  window (by decide +kernel)

theorem full5016 : Window (AtPhase acceptor counter phase 3 30590) 5016 5040 :=
  window (by decide +kernel)

theorem full5040 : Window (AtPhase acceptor counter phase 3 30590) 5040 5064 :=
  window (by decide +kernel)

theorem full5064 : Window (AtPhase acceptor counter phase 3 30590) 5064 5088 :=
  window (by decide +kernel)

theorem full5088 : Window (AtPhase acceptor counter phase 3 30590) 5088 5112 :=
  window (by decide +kernel)

theorem full5112 : Window (AtPhase acceptor counter phase 3 30590) 5112 5136 :=
  window (by decide +kernel)

theorem full5136 : Window (AtPhase acceptor counter phase 3 30590) 5136 5160 :=
  window (by decide +kernel)

theorem full5160 : Window (AtPhase acceptor counter phase 3 30590) 5160 5184 :=
  window (by decide +kernel)

theorem full5184 : Window (AtPhase acceptor counter phase 3 30590) 5184 5208 :=
  window (by decide +kernel)

theorem full5208 : Window (AtPhase acceptor counter phase 3 30590) 5208 5232 :=
  window (by decide +kernel)

theorem full5232 : Window (AtPhase acceptor counter phase 3 30590) 5232 5256 :=
  window (by decide +kernel)

theorem full5256 : Window (AtPhase acceptor counter phase 3 30590) 5256 5280 :=
  window (by decide +kernel)

theorem full5280 : Window (AtPhase acceptor counter phase 3 30590) 5280 5304 :=
  window (by decide +kernel)

theorem full5304 : Window (AtPhase acceptor counter phase 3 30590) 5304 5328 :=
  window (by decide +kernel)

theorem full5328 : Window (AtPhase acceptor counter phase 3 30590) 5328 5352 :=
  window (by decide +kernel)

theorem full5352 : Window (AtPhase acceptor counter phase 3 30590) 5352 5376 :=
  window (by decide +kernel)

theorem full_from4608 : Window (AtPhase acceptor counter phase 3 30590) 4608 5376 :=
  (full4608
    |>.append full4632
    |>.append full4656
    |>.append full4680
    |>.append full4704
    |>.append full4728
    |>.append full4752
    |>.append full4776
    |>.append full4800
    |>.append full4824
    |>.append full4848
    |>.append full4872
    |>.append full4896
    |>.append full4920
    |>.append full4944
    |>.append full4968
    |>.append full4992
    |>.append full5016
    |>.append full5040
    |>.append full5064
    |>.append full5088
    |>.append full5112
    |>.append full5136
    |>.append full5160
    |>.append full5184
    |>.append full5208
    |>.append full5232
    |>.append full5256
    |>.append full5280
    |>.append full5304
    |>.append full5328
    |>.append full5352)

end B0029.Words.Three
