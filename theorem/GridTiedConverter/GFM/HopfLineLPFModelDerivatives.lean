import theorem.GridTiedConverter.GFM.HopfLineLPF

noncomputable section
namespace powerlib.GFM.Line.VSMLPF
open powerlib.NormalForm.LyapunovCoefficient

namespace Internal

@[tmio M, powerlib_domain] theorem sl_model_hess (m : Model) :
    hess m.field 0 = hess m.g.field m.point := by
  funext k i j
  show iteratedFDeriv ℝ 2 (fun z => m.g.field (z + m.point)) 0 _ _ = _
  simp only [iteratedFDeriv_comp_add_right, zero_add, hess]

@[tmio M, powerlib_domain] theorem sl_model_third (m : Model) :
    third m.field 0 = third m.g.field m.point := by
  funext k i j l
  show iteratedFDeriv ℝ 3 (fun z => m.g.field (z + m.point)) 0 _ _ = _
  simp only [iteratedFDeriv_comp_add_right, zero_add, third]

end Internal
end powerlib.GFM.Line.VSMLPF
