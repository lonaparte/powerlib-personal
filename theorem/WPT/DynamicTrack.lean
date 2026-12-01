import theorem.WPT.Compensation

noncomputable section

namespace powerlib.WPT.Dynamic

def trackCoils (w : Passive.Coupled) (M : ℝ → ℝ) (x : ℝ) : Passive.Coupled :=
  ⟨w.primary, w.secondary, M x⟩

def trackLCC (c : LCC) (M : ℝ → ℝ) (x : ℝ) : LCC :=
  { c with coils := trackCoils c.coils M x }

end powerlib.WPT.Dynamic
