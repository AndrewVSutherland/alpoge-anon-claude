module
public import P.DiophantineApplications.AbcStatementSettings.Pair

@[expose] public section

namespace AbcStatement.Pair

open MvPolynomial

variable (P : Pair)

def localizationAwayMap (g : MvPolynomial (Fin (P.M + 1)) ℚ) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (insert (aeval P.x g)⁻¹ (Set.range P.x))

theorem subsetAdjoinMemInsertOfMemMem (g : MvPolynomial (Fin (P.M + 1)) ℚ) (i : Fin (P.M + 1)) : P.x i ∈ P.localizationAwayMap g :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem algebraMapMembership_7 (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (aeval P.x g)⁻¹ ∈ P.localizationAwayMap g :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem insertAeval_2 (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (P.localizationAwayMap g).FG := by
  classical
  refine ⟨insert (aeval P.x g)⁻¹ (Finset.univ.image P.x), ?_⟩
  simp [localizationAwayMap]

def SubalgebraPairData.insertAeval {N : ℕ} {f : Fin N → P.K} (g : MvPolynomial (Fin (P.M + 1)) ℚ)
    (hf : ∀ i, f i ∈ P.localizationAwayMap g) : P.SubalgebraPairData f where
  A := P.localizationAwayMap g
  fg := P.insertAeval_2 g
  singleMemAntidiagonalTupleMem := P.subsetAdjoinMemInsertOfMemMem g
  fMembership_4 := hf

end AbcStatement.Pair
