import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.CastSmulEqNsmulNsmulMem

namespace ComplexTori.T

open CategoryTheory AlgebraicGeometry Matrix AlgebraicNumberSetting ThetaCharacteristics.K ChartsAndUniformization Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : snocLast} {e : AlgebraicNumbers →+* ℂ} {B : OverSpecGrpGaloisData M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AllData.Pt B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}

theorem aMemSubmodule_9 {k : Type} [Field k] {r : ℕ} {E : ℚ → k} {θ : ZmultiplesCarrier (Fin g) → k} (h : EvenSubmoduleCardZmultiplesData r E θ)
    (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : ElimCondition r θ) (he : IsPrimitiveRootCondition E) {a : ZmultiplesCarrier (Fin g)} {m : ℕ}
    (hm : (m : k) ≠ 0) (ha : m • a ∈ submoduleInProof_19 _) {c : k}
    (hc : subIffIdeal (r ^ 2) E θ a = c • subIffIdeal (r ^ 2) E θ 0) : a ∈ submoduleInProof_19 _ :=
  SubSubEqAddSubDvdOfPowEqOneTheory.inj h hr h₀ hs he hm ha hc

end ComplexTori.T
