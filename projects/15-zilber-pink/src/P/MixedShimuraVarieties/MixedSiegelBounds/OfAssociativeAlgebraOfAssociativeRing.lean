import P.MixedShimuraVarieties.MixedSiegelBounds.LeAddRightSelfLeFactorial

set_option autoImplicit false

namespace MixedSiegelBounds
open OptimalSubvarieties

def SubringSubCondition_4 (k g : ℕ) (P : ℕ → Prop) : Prop := ∀ M, subringInProof k g M → P M
def OfAssociativeAlgebraCondition (k : ℕ) (P : ∀ (g r M : ℕ) (𝔲 : Sub r), distLeAdd g r M 𝔲 → Prop) : Prop :=
  ∀ g, SubringSubCondition_4 k g fun M => ∀ r 𝔲 D, P g r M 𝔲 D

variable {k g : ℕ} {P Q : ℕ → Prop}
theorem SubringSubCondition_4.depGt (h : SubringSubCondition_4 k g P) (h' : SubringSubCondition_4 k g Q) : SubringSubCondition_4 k g fun M => P M ∧ Q M := fun M l => ⟨h M l, h' M l⟩
theorem SubringSubCondition_4.mono (h : SubringSubCondition_4 k g P) (h' : ∀ M, 0 < M → P M → Q M) : SubringSubCondition_4 k g Q := fun M l => h' M l.1 (h M l)
theorem SubringSubCondition_4.up (h : SubringSubCondition_4 k g P) : SubringSubCondition_4 (k + 1) g P := fun M l => h M (l.mono (Nat.le_succ k) le_rfl)
theorem SubringSubCondition_4.adjoinIdentity_2 (h : SubringSubCondition_4 k (g + g) P) : SubringSubCondition_4 (k + 1) g P := fun M l => h M l.adjoinIdentity_2

end MixedSiegelBounds

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

def InfinitePlaceValuationCondition (infinitePlaceInProof : ℕ) : Prop := ∀ g, SubringSubCondition_4 infinitePlaceInProof g fun M => ∃ c 𝒯, ValuationCondition g M c 𝒯

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

def InfinitePlaceSubCondition (infinitePlaceInProof : ℕ) : Prop := ∀ g, SubringSubCondition_4 infinitePlaceInProof g fun M => ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (distLeAdd g r M 𝔲)

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

def InfinitePlaceSpecCondition (infinitePlaceInProof : ℕ) : Prop := OfAssociativeAlgebraCondition infinitePlaceInProof fun g r M 𝔲 D => F.Spec (detEqUniv g r) D.θ D.subMembershipSubalgebra D.aevalIdentity_2 D.EncArrTopEncData (ex (1 / (2 * M ^ 2))) ∧
  ∀ 𝔥 T, IntegralIdentityLogCondition 𝔥 T → detNeAlgebraMap g 𝔲 ≤ 𝔥 →
    F.dim (detEqUniv g r) D.isHomogeneousIdentity (fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T)) + Module.finrank ℚ 𝔲 = minpolyIdentity 𝔥 T

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

def InfinitePlaceLieCondition_2 (infinitePlaceInProof : ℕ) : Prop := ∀ g, SubringSubCondition_4 infinitePlaceInProof g fun M => ∀ r (𝔮 𝔟 lieInProof_139 : Lie (g + r)) subInProof_23 (a a' : Pt (g + r)), LieSubNormalizerClsData 𝔮 𝔟 lieInProof_139 subInProof_23 → IntegralIdentityLogCondition 𝔮 a →
  a' ∈ submoduleSubmodule 𝔟 a → IntegralIdentityLogCondition lieInProof_139 a' →
    (∀ 𝔲 (D : distLeAdd g r M 𝔲) (D₁ : distLeAdd g r M subInProof_23), detNeAlgebraMap g 𝔲 ≤ 𝔟 → IsAlgebraicDetIdentityCondition F.AlgebraicNumbersImpl (D.θ a) (D₁.θ a')) ∧
    ∃ 𝒬 : Finset (MvPolynomial (elimAddCases g r M × elimAddCases g r M) ℂ), (∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.AlgebraicNumbersImpl) ∧ ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ detEqUniv g r, ∀ p' ∈ detEqUniv g r, (∀ P ∈ 𝒬, eval (fun k => co M p k.1 * co M p' k.2) P = 0) ↔
        ∃ γ ∈ subgroupInProof_5 g r M, ∃ γ' ∈ subgroupInProof_5 g r M, IntegralIdentityLogCondition 𝔮 (arithmeticActionImpl γ.1 p) ∧ IntegralIdentityLogCondition lieInProof_139 (arithmeticActionImpl γ'.1 p') ∧ arithmeticActionImpl γ'.1 p' ∈ submoduleSubmodule 𝔟 (arithmeticActionImpl γ.1 p)

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

def InfinitePlaceMetricCondition (infinitePlaceInProof : ℕ) : Prop := ∀ g, SubringSubCondition_4 infinitePlaceInProof g fun M => ∀ r (T : ℂ → Pt (g + r)) (c₀ : elimAddCases g r M), MetricBallCondition_3 T →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, co M (T t) c₀ ≠ 0) →
  ∃ 𝔩, SubSubmoduleCondition 𝔩 (T 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ submoduleSubmodule 𝔩 (T 0)) ∧
    ∀ a b, MvPolynomialMetricCondition a (existsNeZeroInjective T) → MvPolynomialMetricCondition b (fun t => F.totalDegreeEqAeval (co M) c₀ (T t)) → minpolyIdentity 𝔩 (T 0) + 1 ≤ a + b

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

def InfinitePlaceClosedCondition_7 (infinitePlaceInProof : ℕ) : Prop := ∀ g, SubringSubCondition_4 infinitePlaceInProof g fun M => ∀ r (W : Set (Pt (g + r))), F.Subvariety (detEqUniv g r) (F.isHomogeneousIdentity (co M)) W →
  ∃ (B : Set (Pt (g + r))) (h : Pt (g + r) → ℂ) (𝔩 : Lie (g + r)), B ⊆ W ∧ h ∈ F.isHomogeneousIdentity (co M) ∧ (∃ T ∈ W, h T ≠ 0) ∧
    (∀ T ∈ W, h T ≠ 0 → T ∈ fixedFieldMemIcc (subgroupInProof_5 g r M) B) ∧
    (∀ T ∈ B, SubSubmoduleCondition 𝔩 T ∧ B ⊆ submoduleSubmodule 𝔩 T ∧ ∀ lieInProof_138, B ⊆ submoduleSubmodule lieInProof_138 T → 𝔩 ≤ lieInProof_138) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → submoduleAddSubmonoid (g + r)),
      (∀ i, γ i ∈ subgroupInProof_5 g r M ∧ ∀ T ∈ B, arithmeticActionImpl (γ i).1 T ∈ B) ∧ ∀ Y, LowLieCondition Y →
        A * Y - Y * A = ∑ i, c i • (derivationInProof (γ i).1 * Y * derivationInProof (γ i)⁻¹.1 - Y)

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

def InfinitePlaceClosedCondition_6 (infinitePlaceInProof : ℕ) : Prop := OfAssociativeAlgebraCondition infinitePlaceInProof fun g r M 𝔲 D => ∀ V (Z : mvPowerSeries_2 g r M 𝔲) (T : ℂ → Pt (g + r)), F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity V →
  MetricBallCondition_3 T → T 0 ∈ Z.idealMvPowerSeries → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) → (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) →
  (∀ 𝔩, SubSubmoduleCondition 𝔩 (T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ submoduleSubmodule 𝔩 (T 0)) →
    MvPolynomialMetricCondition (1 + minpolyIdentity (𝔩 ⊓ lieInProof_2 𝔲 (T 0)) (T 0)) (existsNeZeroInjective T)) → D.ClosedConditionDimCondition V (T 0)

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

def InfinitePlaceClosedCondition_5 (infinitePlaceInProof : ℕ) : Prop := OfAssociativeAlgebraCondition infinitePlaceInProof fun g r _ _ D => ∀ V, F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity V → ∀ p ∈ detEqUniv g r,
  (∀ p' ∈ detEqUniv g r, IdealIndRenameBindData (D.θ p) (D.θ p') → D.aevalIdentity_2 p' = D.aevalIdentity_2 p ∧ (D.ClosedConditionDimCondition V p' → D.ClosedConditionDimCondition V p)) ∧
  ∀ γ, baseVarInProof γ → F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity (arithmeticActionImpl γ.1 '' V) ∧ D.aevalIdentity_2 (arithmeticActionImpl γ.1 p) = arithmeticActionImpl γ.1 '' D.aevalIdentity_2 p ∧
    (D.ClosedConditionDimCondition (arithmeticActionImpl γ.1 '' V) (arithmeticActionImpl γ.1 p) → D.ClosedConditionDimCondition V p)

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

def InfinitePlaceClosedCondition_4 (infinitePlaceInProof : ℕ) : Prop := OfAssociativeAlgebraCondition infinitePlaceInProof fun g r _ 𝔲 D => ∀ V (T : ℂ → Pt (g + r)), F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity V → MetricBallCondition_3 T →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → MvPolynomialMetricCondition 1 (existsNeZeroInjective T) →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ∉ submoduleSubmodule (detNeAlgebraMap g 𝔲) (T 0)) → D.ClosedConditionDimCondition V (T 0)

end OptimalSubvarieties
end
end

section
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex SiegelModularVarieties NumberField Filter Topology IsDedekindDomain
open Real (posLog)
variable {g : ℕ}
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

def InfinitePlaceMvPolynomialCondition_2 (infinitePlaceInProof : ℕ) : Prop := OfAssociativeAlgebraCondition infinitePlaceInProof fun g r M 𝔲 D => (∀ T ∈ detEqUniv g r, ∀ (k : snocLast) (e : elimAddCases g r M → ℤ), mvPolynomialInProof_7 M ∈ k →
    (∀ i, rtImpl (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (idealSpan_2 S) = 0) →
      ∏ j, OptimalSubvarieties.co M T j ^ e j ∈ k) ∧
  ∀ i i', (∃ T ∈ detEqUniv g r, D.θ T i * D.θ T i' ≠ 0) → ∑ j, D.α i j = ∑ j, D.α i' j ∧
    ∀ S ∈ 𝔲, ∑ j, ((D.α i j : ℚ) - D.α i' j) * j.1.elim 0 (idealSpan_2 S) = 0

end OptimalSubvarieties.ThetaGaloisOrbits
end
end

