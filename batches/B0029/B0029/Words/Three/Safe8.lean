module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem safe16896 : Window (Safe acceptor 3 21278 3) 16896 16992 :=
  window (by decide +kernel)

theorem safe16992 : Window (Safe acceptor 3 21278 3) 16992 17088 :=
  window (by decide +kernel)

theorem safe17088 : Window (Safe acceptor 3 21278 3) 17088 17184 :=
  window (by decide +kernel)

theorem safe17184 : Window (Safe acceptor 3 21278 3) 17184 17280 :=
  window (by decide +kernel)

theorem safe17280 : Window (Safe acceptor 3 21278 3) 17280 17376 :=
  window (by decide +kernel)

theorem safe17376 : Window (Safe acceptor 3 21278 3) 17376 17472 :=
  window (by decide +kernel)

theorem safe17472 : Window (Safe acceptor 3 21278 3) 17472 17568 :=
  window (by decide +kernel)

theorem safe17568 : Window (Safe acceptor 3 21278 3) 17568 17664 :=
  window (by decide +kernel)

theorem safe17664 : Window (Safe acceptor 3 21278 3) 17664 17760 :=
  window (by decide +kernel)

theorem safe17760 : Window (Safe acceptor 3 21278 3) 17760 17856 :=
  window (by decide +kernel)

theorem safe17856 : Window (Safe acceptor 3 21278 3) 17856 17952 :=
  window (by decide +kernel)

theorem safe17952 : Window (Safe acceptor 3 21278 3) 17952 18048 :=
  window (by decide +kernel)

theorem safe18048 : Window (Safe acceptor 3 21278 3) 18048 18144 :=
  window (by decide +kernel)

theorem safe18144 : Window (Safe acceptor 3 21278 3) 18144 18240 :=
  window (by decide +kernel)

theorem safe18240 : Window (Safe acceptor 3 21278 3) 18240 18336 :=
  window (by decide +kernel)

theorem safe18336 : Window (Safe acceptor 3 21278 3) 18336 18432 :=
  window (by decide +kernel)

theorem safe18432 : Window (Safe acceptor 3 21278 3) 18432 18528 :=
  window (by decide +kernel)

theorem safe18528 : Window (Safe acceptor 3 21278 3) 18528 18624 :=
  window (by decide +kernel)

theorem safe18624 : Window (Safe acceptor 3 21278 3) 18624 18720 :=
  window (by decide +kernel)

theorem safe18720 : Window (Safe acceptor 3 21278 3) 18720 18816 :=
  window (by decide +kernel)

theorem safe18816 : Window (Safe acceptor 3 21278 3) 18816 18912 :=
  window (by decide +kernel)

theorem safe18912 : Window (Safe acceptor 3 21278 3) 18912 19008 :=
  window (by decide +kernel)

theorem safe_from16896 : Window (Safe acceptor 3 21278 3) 16896 19008 :=
  (safe16896
    |>.append safe16992
    |>.append safe17088
    |>.append safe17184
    |>.append safe17280
    |>.append safe17376
    |>.append safe17472
    |>.append safe17568
    |>.append safe17664
    |>.append safe17760
    |>.append safe17856
    |>.append safe17952
    |>.append safe18048
    |>.append safe18144
    |>.append safe18240
    |>.append safe18336
    |>.append safe18432
    |>.append safe18528
    |>.append safe18624
    |>.append safe18720
    |>.append safe18816
    |>.append safe18912)

end B0029.Words.Three
