import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ExpLtMatrix
import P.EffectiveAbelianVarieties.AnalyticCones.SurjectiveNsmulAddMonoidHomCondition

namespace AllData.E3

open NumberField AlgebraicNumberSetting
variable {K : snocLast}

theorem nsmulAddMonoidHomInProof (h : SurjectiveNsmulAddMonoidHomCondition) (X : OverSpecGrpGaloisData K) {n : ℕ} (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := MatrixMvPolynomialMatrixZeroLocus X) n).ker :=
  Nat.finite_of_card_ne_zero (by rw [(h K X n hn).2]; positivity)

theorem pIdentity_2 {X : OverSpecGrpGaloisData K} {s : Set (MatrixMvPolynomialMatrixZeroLocus X)} (hs : s.Finite) :
    ∃ S : Finset AlgebraicNumbers, ∀ g : DualCondition K, (∀ z ∈ S, g.1 z = z) → ∀ P ∈ s, g • P = P := by
  classical
  choose S hS using fun P : MatrixMvPolynomialMatrixZeroLocus X => expLtMatrix P
  exact ⟨hs.toFinset.biUnion S, fun g hg P hP => hS P g fun z hz =>
    hg z (Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP, hz⟩)⟩

variable [NumberField K]
end AllData.E3
