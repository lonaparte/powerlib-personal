import theorem.GridTiedConverter.GFM.QVDroopHopfWitnesses

/-! # Grid-forming converter with Q–V droop: the first Lyapunov coefficient on the Hopf surface

Public entry point of the first Lyapunov coefficient of the Q–V droop model on its Hopf surface: it
imports the complete proof chain and declares nothing of its own. The model boundary, the
literature, the complete results and the family conclusions are stated in the header of
`theorem.GridTiedConverter.GFM.QVDroopHopfDataBase`.

Source: the header of `theorem.GridTiedConverter.GFM.QVDroopHopfDataBase` (this module only collects
its proof split).

Results
* Everything of the proof chain `QVDroopHopfDataBase` → `…DataZ2`, `…DataZ3Re`, `…DataZ3Im`,
  `…DataNum1` … `…DataNum3` → `…Algebra` → `…InternalR`, `…InternalZ`, `…InternalFinal` →
  `…Critical` → `…Surface` → `…Complete` → `…Witnesses`; the main results are
  `mem_den_locallyAsymptoticallyStable_iff_complete`, `mem_den_lyapunovStable_iff_complete` and the
  witnesses `hopfSuper`, `hopfSub`.

Scope.
* As stated in `theorem.GridTiedConverter.GFM.QVDroopHopfDataBase`; this module adds no declaration.
-/
