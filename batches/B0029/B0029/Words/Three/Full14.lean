module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem full10752 : Window (AtPhase acceptor counter phase 3 30590) 10752 10776 :=
  window (by decide +kernel)

theorem full10776 : Window (AtPhase acceptor counter phase 3 30590) 10776 10800 :=
  window (by decide +kernel)

theorem full10800 : Window (AtPhase acceptor counter phase 3 30590) 10800 10824 :=
  window (by decide +kernel)

theorem full10824 : Window (AtPhase acceptor counter phase 3 30590) 10824 10848 :=
  window (by decide +kernel)

theorem full10848 : Window (AtPhase acceptor counter phase 3 30590) 10848 10872 :=
  window (by decide +kernel)

theorem full10872 : Window (AtPhase acceptor counter phase 3 30590) 10872 10896 :=
  window (by decide +kernel)

theorem full10896 : Window (AtPhase acceptor counter phase 3 30590) 10896 10920 :=
  window (by decide +kernel)

theorem full10920 : Window (AtPhase acceptor counter phase 3 30590) 10920 10944 :=
  window (by decide +kernel)

theorem full10944 : Window (AtPhase acceptor counter phase 3 30590) 10944 10968 :=
  window (by decide +kernel)

theorem full10968 : Window (AtPhase acceptor counter phase 3 30590) 10968 10992 :=
  window (by decide +kernel)

theorem full10992 : Window (AtPhase acceptor counter phase 3 30590) 10992 11016 :=
  window (by decide +kernel)

theorem full11016 : Window (AtPhase acceptor counter phase 3 30590) 11016 11040 :=
  window (by decide +kernel)

theorem full11040 : Window (AtPhase acceptor counter phase 3 30590) 11040 11064 :=
  window (by decide +kernel)

theorem full11064 : Window (AtPhase acceptor counter phase 3 30590) 11064 11088 :=
  window (by decide +kernel)

theorem full11088 : Window (AtPhase acceptor counter phase 3 30590) 11088 11112 :=
  window (by decide +kernel)

theorem full11112 : Window (AtPhase acceptor counter phase 3 30590) 11112 11136 :=
  window (by decide +kernel)

theorem full11136 : Window (AtPhase acceptor counter phase 3 30590) 11136 11160 :=
  window (by decide +kernel)

theorem full11160 : Window (AtPhase acceptor counter phase 3 30590) 11160 11184 :=
  window (by decide +kernel)

theorem full11184 : Window (AtPhase acceptor counter phase 3 30590) 11184 11208 :=
  window (by decide +kernel)

theorem full11208 : Window (AtPhase acceptor counter phase 3 30590) 11208 11232 :=
  window (by decide +kernel)

theorem full11232 : Window (AtPhase acceptor counter phase 3 30590) 11232 11256 :=
  window (by decide +kernel)

theorem full11256 : Window (AtPhase acceptor counter phase 3 30590) 11256 11280 :=
  window (by decide +kernel)

theorem full11280 : Window (AtPhase acceptor counter phase 3 30590) 11280 11304 :=
  window (by decide +kernel)

theorem full11304 : Window (AtPhase acceptor counter phase 3 30590) 11304 11328 :=
  window (by decide +kernel)

theorem full11328 : Window (AtPhase acceptor counter phase 3 30590) 11328 11352 :=
  window (by decide +kernel)

theorem full11352 : Window (AtPhase acceptor counter phase 3 30590) 11352 11376 :=
  window (by decide +kernel)

theorem full11376 : Window (AtPhase acceptor counter phase 3 30590) 11376 11400 :=
  window (by decide +kernel)

theorem full11400 : Window (AtPhase acceptor counter phase 3 30590) 11400 11424 :=
  window (by decide +kernel)

theorem full11424 : Window (AtPhase acceptor counter phase 3 30590) 11424 11448 :=
  window (by decide +kernel)

theorem full11448 : Window (AtPhase acceptor counter phase 3 30590) 11448 11472 :=
  window (by decide +kernel)

theorem full11472 : Window (AtPhase acceptor counter phase 3 30590) 11472 11496 :=
  window (by decide +kernel)

theorem full11496 : Window (AtPhase acceptor counter phase 3 30590) 11496 11520 :=
  window (by decide +kernel)

theorem full_from10752 : Window (AtPhase acceptor counter phase 3 30590) 10752 11520 :=
  (full10752
    |>.append full10776
    |>.append full10800
    |>.append full10824
    |>.append full10848
    |>.append full10872
    |>.append full10896
    |>.append full10920
    |>.append full10944
    |>.append full10968
    |>.append full10992
    |>.append full11016
    |>.append full11040
    |>.append full11064
    |>.append full11088
    |>.append full11112
    |>.append full11136
    |>.append full11160
    |>.append full11184
    |>.append full11208
    |>.append full11232
    |>.append full11256
    |>.append full11280
    |>.append full11304
    |>.append full11328
    |>.append full11352
    |>.append full11376
    |>.append full11400
    |>.append full11424
    |>.append full11448
    |>.append full11472
    |>.append full11496)

end B0029.Words.Three
