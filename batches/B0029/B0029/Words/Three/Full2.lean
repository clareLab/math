module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem full1536 : Window (AtPhase acceptor counter phase 3 30590) 1536 1560 :=
  window (by decide +kernel)

theorem full1560 : Window (AtPhase acceptor counter phase 3 30590) 1560 1584 :=
  window (by decide +kernel)

theorem full1584 : Window (AtPhase acceptor counter phase 3 30590) 1584 1608 :=
  window (by decide +kernel)

theorem full1608 : Window (AtPhase acceptor counter phase 3 30590) 1608 1632 :=
  window (by decide +kernel)

theorem full1632 : Window (AtPhase acceptor counter phase 3 30590) 1632 1656 :=
  window (by decide +kernel)

theorem full1656 : Window (AtPhase acceptor counter phase 3 30590) 1656 1680 :=
  window (by decide +kernel)

theorem full1680 : Window (AtPhase acceptor counter phase 3 30590) 1680 1704 :=
  window (by decide +kernel)

theorem full1704 : Window (AtPhase acceptor counter phase 3 30590) 1704 1728 :=
  window (by decide +kernel)

theorem full1728 : Window (AtPhase acceptor counter phase 3 30590) 1728 1752 :=
  window (by decide +kernel)

theorem full1752 : Window (AtPhase acceptor counter phase 3 30590) 1752 1776 :=
  window (by decide +kernel)

theorem full1776 : Window (AtPhase acceptor counter phase 3 30590) 1776 1800 :=
  window (by decide +kernel)

theorem full1800 : Window (AtPhase acceptor counter phase 3 30590) 1800 1824 :=
  window (by decide +kernel)

theorem full1824 : Window (AtPhase acceptor counter phase 3 30590) 1824 1848 :=
  window (by decide +kernel)

theorem full1848 : Window (AtPhase acceptor counter phase 3 30590) 1848 1872 :=
  window (by decide +kernel)

theorem full1872 : Window (AtPhase acceptor counter phase 3 30590) 1872 1896 :=
  window (by decide +kernel)

theorem full1896 : Window (AtPhase acceptor counter phase 3 30590) 1896 1920 :=
  window (by decide +kernel)

theorem full1920 : Window (AtPhase acceptor counter phase 3 30590) 1920 1944 :=
  window (by decide +kernel)

theorem full1944 : Window (AtPhase acceptor counter phase 3 30590) 1944 1968 :=
  window (by decide +kernel)

theorem full1968 : Window (AtPhase acceptor counter phase 3 30590) 1968 1992 :=
  window (by decide +kernel)

theorem full1992 : Window (AtPhase acceptor counter phase 3 30590) 1992 2016 :=
  window (by decide +kernel)

theorem full2016 : Window (AtPhase acceptor counter phase 3 30590) 2016 2040 :=
  window (by decide +kernel)

theorem full2040 : Window (AtPhase acceptor counter phase 3 30590) 2040 2064 :=
  window (by decide +kernel)

theorem full2064 : Window (AtPhase acceptor counter phase 3 30590) 2064 2088 :=
  window (by decide +kernel)

theorem full2088 : Window (AtPhase acceptor counter phase 3 30590) 2088 2112 :=
  window (by decide +kernel)

theorem full2112 : Window (AtPhase acceptor counter phase 3 30590) 2112 2136 :=
  window (by decide +kernel)

theorem full2136 : Window (AtPhase acceptor counter phase 3 30590) 2136 2160 :=
  window (by decide +kernel)

theorem full2160 : Window (AtPhase acceptor counter phase 3 30590) 2160 2184 :=
  window (by decide +kernel)

theorem full2184 : Window (AtPhase acceptor counter phase 3 30590) 2184 2208 :=
  window (by decide +kernel)

theorem full2208 : Window (AtPhase acceptor counter phase 3 30590) 2208 2232 :=
  window (by decide +kernel)

theorem full2232 : Window (AtPhase acceptor counter phase 3 30590) 2232 2256 :=
  window (by decide +kernel)

theorem full2256 : Window (AtPhase acceptor counter phase 3 30590) 2256 2280 :=
  window (by decide +kernel)

theorem full2280 : Window (AtPhase acceptor counter phase 3 30590) 2280 2304 :=
  window (by decide +kernel)

theorem full_from1536 : Window (AtPhase acceptor counter phase 3 30590) 1536 2304 :=
  (full1536
    |>.append full1560
    |>.append full1584
    |>.append full1608
    |>.append full1632
    |>.append full1656
    |>.append full1680
    |>.append full1704
    |>.append full1728
    |>.append full1752
    |>.append full1776
    |>.append full1800
    |>.append full1824
    |>.append full1848
    |>.append full1872
    |>.append full1896
    |>.append full1920
    |>.append full1944
    |>.append full1968
    |>.append full1992
    |>.append full2016
    |>.append full2040
    |>.append full2064
    |>.append full2088
    |>.append full2112
    |>.append full2136
    |>.append full2160
    |>.append full2184
    |>.append full2208
    |>.append full2232
    |>.append full2256
    |>.append full2280)

end B0029.Words.Three
