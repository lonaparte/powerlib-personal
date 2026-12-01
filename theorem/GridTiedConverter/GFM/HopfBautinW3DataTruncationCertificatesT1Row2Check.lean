import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT1Row2Data

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_foundation] theorem cT1_23_val_zero {s : ℝ} (hs : 0 < s) :
    PExpr.val bases cT1_23_val s = 0 :=
  PExpr.val_eq_zero (bases_ne_zero hs) cT1_23_val (by decide +kernel)

end BautinW3
end VSM
end powerlib.GFM.Line

