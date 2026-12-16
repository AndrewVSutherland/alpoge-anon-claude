import Mathlib

namespace Arithmetic.E.PosMatrixSubData

def towerImpl : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => 2 ^ towerImpl m n

end Arithmetic.E.PosMatrixSubData
