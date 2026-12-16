import P.PureShimuraBounds.EffectiveWitnesses.SubringConditionMvPolynomial
import P.PureShimuraBounds.EffectiveWitnesses.TopSubringCondition
import P.PureShimuraBounds.EffectiveWitnesses.ForAllDataOverCondition
import P.PureShimuraBounds.EffectiveWitnesses.AckFrameCondition

set_option autoImplicit false
namespace PureShimuraBounds.EffectiveWitnesses
open PureShimura
theorem postCarrier_2 (x : SubmoduleSubringCondition_2) (w : DedekindZetaIsArithFrobAtTheory_2.KeepCondition) (a : X.SubringPderivGtCondition) {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (g : submoduleCompletion F) (k : J.NormedAddCommGroupNormedSpace_8 F) (n : ExplicitInequalitiesImpl F S) (e : TopSubgroupCondition F S)
    (c : X.TopPrimeCondition_3 F) (s : X.PlaceGenusCondition F S) (d : X.subalgebraInProof_28 F) (h : X.topPrime F S) (m : X.PtsTailGtCondition F S) : X.ForAllDataOverCondition (casesZero F) S := fun D R r₀ _ u v r2 l => by
  have l1 := J.idLeG g R
  have u1 := TotalDegreeOneMemRangeSuccIffTheory.submoduleMono u l1
  have l2Impl : ack 8 (F (F R)) ≤ casesZero F R := (k _).trans (TotalDegreeOneMemRangeSuccIffTheory.powBoundInProof_31 g (k := 3) (by decide))
  obtain ⟨⟨c₁, c₂, a1, ζ, a2, a3⟩, b⟩ := x w S D (F (F R)) r₀ v ⟨a _ (u1.1.trans (J.idLeG g _)), e D _ u1 v,
    (n.nm D 3 _ u1 ⟨by decide, dvd_rfl, le_trans (by decide) u1.1⟩).ζ, fun t => ⟨s D _ (c D R u v t), d D _ (c D R u v t), h D _ (c D R u v t),
      fun j => m D _ j u1⟩⟩ r2 (l.trans (l1.trans (J.idLeG g _)))
  exact ⟨⟨c₁, c₂, a1.trans l2Impl, ζ, ValInvImpTheory.coeffGtLePow a2 l2Impl, a3⟩, fun t => (b t).imp fun _ y => y.imp fun _ y => ⟨y.1.trans l2Impl, y.2⟩⟩
end PureShimuraBounds.EffectiveWitnesses
