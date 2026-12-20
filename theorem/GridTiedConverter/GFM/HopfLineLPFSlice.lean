import theorem.GridTiedConverter.GFM.HopfLineLPFSliceRows

/-! # The first Lyapunov coefficient of the VSM with a power filter on the zero-current slice

Public entry point of the first Lyapunov coefficient of the five-state VSM with a power filter on
its zero-current slice: it imports the complete proof chain and declares nothing of its own. The
model boundary, the literature, the complete results and the family conclusions are stated in the
header of `theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.

Source: the header of `theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore` (this module only
collects its proof split).

Results
* Everything of the proof chain of the slice (`HopfLineLPFSliceCore`, `…Y1` … `…Y3`, `…BautinData`,
  `…Coefficients`, `…Key`, `…Algebra`, `…ModelData`, `…ModelLyapunov`, `…Membership`, `…Rows`); the
  main results are `Line.VSMLPF.Model.firstLyapunov_slice`,
  `Line.VSMLPF.Model.sign_firstLyapunov_slice` and
  `Line.VSMLPF.mem_den_locallyAsymptoticallyStable_iff_slice`.

Scope.
* As stated in `theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`; this module adds no
  declaration.
-/
