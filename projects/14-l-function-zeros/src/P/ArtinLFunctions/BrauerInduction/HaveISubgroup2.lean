module

public import P.ArtinLFunctions.BrauerInduction.KeyCharacter
public import P.ArtinLFunctions.BrauerInduction.FinBasisMatrix
public import P.ArtinLFunctions.BrauerInduction.HaveISubgroup
public import P.ArtinLFunctions.BrauerInduction.OrderOfCard
public import P.ArtinLFunctions.BrauerInduction.CardCardPos
public import P.ArtinLFunctions.BrauerInduction.CardCardNeZero
public import P.ArtinLFunctions.BrauerInduction.EndMapOne
public import P.ArtinLFunctions.BrauerInduction.Invariants

@[expose] public section

namespace ArtinLSeries

open scoped Classical

open Module


theorem haveISubgroup : ArtinLSeriesCondition_13 :=
  ⟨keyCharacter, finBasisMatrix, haveISubgroup_2, orderOfCard, cardCardPos_2, cardCardNeZero_2, endMapOne, submoduleCharacterIdentity⟩

end ArtinLSeries
