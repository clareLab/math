module

public import B0029.Words.Three.Data

@[expose] public section

namespace B0029.Words.Three

theorem safe10560 : Window (Safe acceptor 3 21278 3) 10560 10656 :=
  window (by decide +kernel)

theorem safe10656 : Window (Safe acceptor 3 21278 3) 10656 10752 :=
  window (by decide +kernel)

theorem safe10752 : Window (Safe acceptor 3 21278 3) 10752 10848 :=
  window (by decide +kernel)

theorem safe10848 : Window (Safe acceptor 3 21278 3) 10848 10944 :=
  window (by decide +kernel)

theorem safe10944 : Window (Safe acceptor 3 21278 3) 10944 11040 :=
  window (by decide +kernel)

theorem safe11040 : Window (Safe acceptor 3 21278 3) 11040 11136 :=
  window (by decide +kernel)

theorem safe11136 : Window (Safe acceptor 3 21278 3) 11136 11232 :=
  window (by decide +kernel)

theorem safe11232 : Window (Safe acceptor 3 21278 3) 11232 11328 :=
  window (by decide +kernel)

theorem safe11328 : Window (Safe acceptor 3 21278 3) 11328 11424 :=
  window (by decide +kernel)

theorem safe11424 : Window (Safe acceptor 3 21278 3) 11424 11520 :=
  window (by decide +kernel)

theorem safe11520 : Window (Safe acceptor 3 21278 3) 11520 11616 :=
  window (by decide +kernel)

theorem safe11616 : Window (Safe acceptor 3 21278 3) 11616 11712 :=
  window (by decide +kernel)

theorem safe11712 : Window (Safe acceptor 3 21278 3) 11712 11808 :=
  window (by decide +kernel)

theorem safe11808 : Window (Safe acceptor 3 21278 3) 11808 11904 :=
  window (by decide +kernel)

theorem safe11904 : Window (Safe acceptor 3 21278 3) 11904 12000 :=
  window (by decide +kernel)

theorem safe12000 : Window (Safe acceptor 3 21278 3) 12000 12096 :=
  window (by decide +kernel)

theorem safe12096 : Window (Safe acceptor 3 21278 3) 12096 12192 :=
  window (by decide +kernel)

theorem safe12192 : Window (Safe acceptor 3 21278 3) 12192 12288 :=
  window (by decide +kernel)

theorem safe12288 : Window (Safe acceptor 3 21278 3) 12288 12384 :=
  window (by decide +kernel)

theorem safe12384 : Window (Safe acceptor 3 21278 3) 12384 12480 :=
  window (by decide +kernel)

theorem safe12480 : Window (Safe acceptor 3 21278 3) 12480 12576 :=
  window (by decide +kernel)

theorem safe12576 : Window (Safe acceptor 3 21278 3) 12576 12672 :=
  window (by decide +kernel)

theorem safe_from10560 : Window (Safe acceptor 3 21278 3) 10560 12672 :=
  (safe10560
    |>.append safe10656
    |>.append safe10752
    |>.append safe10848
    |>.append safe10944
    |>.append safe11040
    |>.append safe11136
    |>.append safe11232
    |>.append safe11328
    |>.append safe11424
    |>.append safe11520
    |>.append safe11616
    |>.append safe11712
    |>.append safe11808
    |>.append safe11904
    |>.append safe12000
    |>.append safe12096
    |>.append safe12192
    |>.append safe12288
    |>.append safe12384
    |>.append safe12480
    |>.append safe12576)

end B0029.Words.Three
