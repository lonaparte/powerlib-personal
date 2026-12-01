import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1Row1BData

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_foundation] theorem cT1_14_val_zero {s : ℝ} (hs : 0 < s) :
    PExpr.val bases cT1_14_val s = 0 :=
  PExpr.val_eq_zero (bases_ne_zero hs) cT1_14_val (by decide +kernel)

end BautinW2
end VSM
end powerlib.GFM.Line
