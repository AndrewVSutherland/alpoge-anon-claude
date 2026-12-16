import P.PureShimuraVarieties.RootsAndWeights.NormedAddCommGroupNormedSpaceAddData

set_option autoImplicit false
namespace PureShimura.LT.R
open CartanMatrix
set_option synthInstance.maxSize 1000
theorem idealKernel_3 : NormedAddCommGroupNormedSpaceAddData (A 5) 24 16 := idealInProof_2 6 [1,3]
  [[5,4,3,2,1],[4,8,6,4,2],[3,6,9,6,3],[2,4,6,8,4],[1,2,3,4,5]] (by decide +kernel)
theorem idealKernel_4 : NormedAddCommGroupNormedSpaceAddData (D 5) 24 16 := idealInProof_2 4 []
  [[4,4,4,2,2],[4,8,8,4,4],[4,8,12,6,6],[2,4,6,5,3],[2,4,6,3,5]] (by decide +kernel)
theorem idealKernel : NormedAddCommGroupNormedSpaceAddData (A 6) 24 16 ∧ NormedAddCommGroupNormedSpaceAddData (A 6) 36 27 := ⟨idealInProof_2 7 []
  [[6,5,4,3,2,1],[5,10,8,6,4,2],[4,8,12,9,6,3],[3,6,9,12,8,4],[2,4,6,8,10,5],[1,2,3,4,5,6]] (by decide +kernel), idealInProof_2 7 []
  [[6,5,4,3,2,1],[5,10,8,6,4,2],[4,8,12,9,6,3],[3,6,9,12,8,4],[2,4,6,8,10,5],[1,2,3,4,5,6]] (by decide +kernel)⟩
theorem idealKernel_8 : NormedAddCommGroupNormedSpaceAddData (D 6) 24 16 ∧ NormedAddCommGroupNormedSpaceAddData (D 6) 36 27 := ⟨idealInProof_2 2 []
  [[2,2,2,2,1,1],[2,4,4,4,2,2],[2,4,6,6,3,3],[2,4,6,8,4,4],[1,2,3,4,3,2],[1,2,3,4,2,3]] (by decide +kernel), idealInProof_2 2 [4,5]
  [[2,2,2,2,1,1],[2,4,4,4,2,2],[2,4,6,6,3,3],[2,4,6,8,4,4],[1,2,3,4,3,2],[1,2,3,4,2,3]] (by decide +kernel)⟩
theorem idealKernel_5 : NormedAddCommGroupNormedSpaceAddData E₆ 24 16 ∧ NormedAddCommGroupNormedSpaceAddData E₆ 36 27 := ⟨idealInProof_2 3 [0,5]
  [[4,3,5,6,4,2],[3,6,6,9,6,3],[5,6,10,12,8,4],[6,9,12,18,12,6],[4,6,8,12,10,5],[2,3,4,6,5,4]] (by decide +kernel), idealInProof_2 3 []
  [[4,3,5,6,4,2],[3,6,6,9,6,3],[5,6,10,12,8,4],[6,9,12,18,12,6],[4,6,8,12,10,5],[2,3,4,6,5,4]] (by decide +kernel)⟩
theorem idealKernel_2 : NormedAddCommGroupNormedSpaceAddData (A 7) 36 27 := idealInProof_2 8 [1,5]
  [[7,6,5,4,3,2,1],[6,12,10,8,6,4,2],[5,10,15,12,9,6,3],[4,8,12,16,12,8,4],[3,6,9,12,15,10,5],[2,4,6,8,10,12,6],[1,2,3,4,5,6,7]] (by decide +kernel)
theorem idealKernel_6 : NormedAddCommGroupNormedSpaceAddData (D 7) 36 27 := idealInProof_2 4 []
  [[4,4,4,4,4,2,2],[4,8,8,8,8,4,4],[4,8,12,12,12,6,6],[4,8,12,16,16,8,8],[4,8,12,16,20,10,10],[2,4,6,8,10,7,5],[2,4,6,8,10,5,7]] (by decide +kernel)
theorem idealKernel_7 : NormedAddCommGroupNormedSpaceAddData E₇ 36 27 := idealInProof_2 2 [6]
  [[4,4,6,8,6,4,2],[4,7,8,12,9,6,3],[6,8,12,16,12,8,4],[8,12,16,24,18,12,6],[6,9,12,18,15,10,5],[4,6,8,12,10,8,4],[2,3,4,6,5,4,3]] (by decide +kernel)

end PureShimura.LT.R
