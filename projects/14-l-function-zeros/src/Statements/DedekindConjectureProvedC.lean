import Statements.DedekindConjecture
import P.ArtinLFunctions.ArtinHolomorphy.DedekindCompositum

set_option autoImplicit false

namespace DedekindConjectureProofC

theorem theoremProved : DedekindConjecture.Quotient := by
  first
  | (intro k K _ _ _ _ _
     obtain ⟨g, hg, h⟩ := ArtinLSeries.Dedekind.dedekindQuotient k K
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (intro k K _ _ _ _ _
     obtain ⟨g, hg, h⟩ := ArtinLSeries.Dedekind.dedekindQuotient K k
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | exact ArtinLSeries.Dedekind.dedekindQuotient

end DedekindConjectureProofC
