import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelModularVarieties.ThetaCharacteristicMaps.NontrivialTensorProduct

set_option autoImplicit false

namespace SiegelOptimalBounds.G
open SiegelModularVarieties.N Arithmetic.AbelianHeights Arithmetic.AbelianHeights.SpecialLinearGroupData

theorem lamDivLeSelf {j R a b : ℕ} (h : Le j R a) : Le j R (a / b) := Le.lamInProof_2 (Nat.div_le_self _ _) h

def subgroupInProof (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ n R, ContainsSpecialLinearImpl R → n ≤ R → f n ≤ iteratedTower c R

theorem subgroupInProof.isHomogeneousEqMatrix {c : ℕ} {f : ℕ → ℕ} (h : subgroupInProof c f) (k : ℕ) : subgroupInProof (k * c) f^[k] := fun n R hR hn => by
  induction k with
  | zero => rw [zero_mul]; exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply', add_mul, one_mul, add_comm, ← addIdentity_19]
    exact h _ _ (hR.mapDomainEqDegree _) ih

theorem subgroupInProof.up {c : ℕ} {f : ℕ → ℕ} (h : subgroupInProof c f) {n k R : ℕ} (hR : ContainsSpecialLinearImpl R) (hn : n ≤ E k R) (hc : c ≤ E k R) :
    f n ≤ E (k + 1) R := (h n _ (hR.E k) hn).trans (monotoneNatOfLeSuccAddBoundLe hc _)

theorem subgroupInProof_105 : subgroupInProof 99 PosDefIsUnitTheory.algebraMapIdentity := fun n R hR hn => by
  have e : ∀ x, AbcStatement.tower 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
  refine (?_ : Le 99 R _) hR
  rw [PosDefIsUnitTheory.algebraMapIdentity, e]
  repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound

theorem subgroupSize : subgroupInProof (99 * (99 * (99 * 99))) PosDefIsUnitTheory.size := by
  rw [PosDefIsUnitTheory.size]
  exact ((subgroupInProof_105.isHomogeneousEqMatrix 99).isHomogeneousEqMatrix 99).isHomogeneousEqMatrix 99

theorem subgroupInProof.polynomialIdentity_2 {c : ℕ} {f : ℕ → ℕ} (h : subgroupInProof c f) : subgroupInProof (99 + c) (IsLeftHeightTheory.polynomialIdentity_2 f) := fun n R hR hn => by
  have h1 := h n R hR hn
  have h2 := hn.trans (xBound c R)
  rw [← addIdentity_19]
  refine (?_ : Le 99 (iteratedTower c R) _) (hR.mapDomainEqDegree c)
  rw [IsLeftHeightTheory.polynomialIdentity_2]
  repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound

variable {R g M n : ℕ}

theorem mulBoundInProof_14 (hR : ContainsSpecialLinearImpl R) (hg : g ≤ R) : 8 * polynomialIdentity g ≤ E 1 R := integralBoundEqMin hR (by
  unfold polynomialIdentity
  repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound)

theorem mulBoundInProof_126 (hR : ContainsSpecialLinearImpl R) (hg : g ≤ R) (hr : polynomialIdentity g ≤ R) (hn : n ≤ R) : relInProof_3 g n * polynomialIdentityFactorial_2 g ≤ E 1 R := integralBoundEqMin hR (by
  unfold relInProof_3 polynomialIdentityFactorial_2 xLeJ submonoidEnd_5 polynomialIdentityFactorial tsumLeOfSumLe_2 tsumLeOfSumLe
  repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound)

theorem unfoldRepeatLe_2 (hR : ContainsSpecialLinearImpl R) (hg : g ≤ R) (hn : n ≤ R) : mulEqSubring g n ≤ E 1 R := integralBoundEqMin hR (by
  unfold mulEqSubring
  repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound)

theorem unfoldRepeatLe (hR : ContainsSpecialLinearImpl R) (hg : g ≤ R) : dualRel g ≤ E 1 R := integralBoundEqMin hR (by
  unfold dualRel dualInProof_12 factorialInProof_51 factorialInProof_41 arithmeticAbelianHeights_20 arithmeticAbelianHeights_41
  repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound)

theorem expIff {k H e C δ : ℕ} (hR : ContainsSpecialLinearImpl R) (hg : g ≤ R) (hM : M ≤ R) (hk : k ≤ R) (hH : H ≤ R) (he : e ≤ R)
    (hC : C ≤ R) (hδ : δ ≤ R) : arithmeticAllDegreesForm_5 g M k H e C δ ≤ E 2 R := by
  have h0 : evalSubmoduleSubfield g ≤ E 1 R := integralBoundEqMin hR (by
    unfold evalSubmoduleSubfield
    repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound)
  have h1 : factorialInProof_80 g M (evalSubmoduleSubfield g + 2) k C ≤ E 1 R := integralBoundEqMin hR (by
    unfold factorialInProof_80 factorialInProof_90 evalSubmoduleSubfield
    repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound)
  have h2 := cardLeMinpoly 1 hk
  have h3 := cardLeMinpoly 1 hH
  have h4 := cardLeMinpoly 1 he
  have h5 := cardLeMinpoly 1 hC
  have h6Impl := cardLeMinpoly 1 hδ
  refine polynomialIdentity_2 (k := 1) hR ?_
  unfold arithmeticAllDegreesForm_5 ackGt_3 factorialInProof_89 factorialInProof_65
  repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound

theorem relLeLab (hR : ContainsSpecialLinearImpl R) (hg : g ≤ R) (hM : M ≤ R) : rel g M ≤ E 4 R := by
  have k : ∀ {g k H e C δ : ℕ}, Le 99 R g → Le 99 R k → Le 99 R H → Le 99 R e → Le 99 R C → Le 99 R δ →
      arithmeticAllDegreesForm_5 g M k H e C δ ≤ E 3 R := fun a b c d e f => addIdentity_3 2 1 R ▸ expIff (hR.E 1) (integralBoundEqMin hR a) (cardLeMinpoly 1 hM)
        (integralBoundEqMin hR b) (integralBoundEqMin hR c) (integralBoundEqMin hR d) (integralBoundEqMin hR e) (integralBoundEqMin hR f)
  have h1 : arithmeticAllDegreesForm_5 g M 1 (2 ^ g) 0 (max 1 (arithmeticAbelianHeights_13 g M)) 1 ≤ E 3 R := by
    unfold arithmeticAbelianHeights_13 arithmeticAbelianHeights_20
    apply k
    repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound
  have h2 : arithmeticAllDegreesForm_5 g M (arithmeticAbelianHeights_23 g) (factorialInProof_67 g) (arithmeticAbelianHeights_25 g) (max 1 (arithmeticAbelianHeights_13 g M)) (M ^ (2 * evalSubmoduleSubfield g)) ≤
      E 3 R := by
    unfold arithmeticAbelianHeights_13 arithmeticAbelianHeights_20 factorialInProof_67 arithmeticAbelianHeights_25 arithmeticAbelianHeights_23 evalSubmoduleSubfield
    apply k
    repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound
  have h3 : arithmeticAllDegreesForm_5 g M (g + 2) (factorialInProof_69 g) (arithmeticAbelianHeights_27 g) (max 1 (arithmeticAbelianHeights_13 g M)) (M ^ g) ≤ E 3 R := by
    unfold arithmeticAbelianHeights_13 arithmeticAbelianHeights_20 factorialInProof_69 arithmeticAbelianHeights_27 evalSubmoduleSubfield
    apply k
    repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound
  have h4 : arithmeticAllDegreesForm_5 (g + 1) M 1 (2 ^ (g + 1)) 0 (max 1 (arithmeticAbelianHeights_13 (g + 1) M)) 1 ≤ E 3 R := by
    unfold arithmeticAbelianHeights_13 arithmeticAbelianHeights_20
    apply k
    repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound
  have h5 := cardLeMinpoly 3 hM
  refine polynomialIdentity_2 (k := 3) hR ?_
  unfold rel arithmeticExplicitInequalities_2
  repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound

section
open ExplicitAbelianVarieties
variable {c : ℕ} {G : ℕ → ℕ}

theorem factorialBound_35 (hR : ContainsSpecialLinearImpl R) (hg : g ≤ R) : factorialInProof g ≤ E 1 R ∧ denseInProof_4 g (factorialInProof g) ≤ E 1 R := by
  refine ⟨integralBoundEqMin hR ?_, integralBoundEqMin hR ?_⟩
  · unfold factorialInProof
    repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound
  · unfold denseInProof_4 denseInProof factorialInProof
    repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound

theorem factorialBoundPolynomialIdentityLe (h : subgroupInProof c G) (hR : ContainsSpecialLinearImpl R) (hg : g ≤ R) (hc : c ≤ E 1 R) : finiteDimensionalLeDegree G g ≤ E 3 R := by
  obtain ⟨h1, h2⟩ := factorialBound_35 hR hg
  have h3 := cardLeMinpoly 1 hg
  refine (h.polynomialIdentity_2.isHomogeneousEqMatrix _).up (k := 2) hR (polynomialIdentity_2 (k := 1) hR ?_) (polynomialIdentity_2 (k := 1) hR ?_) <;>
    unfold ExplicitAbelianVarieties.size existsMatrixDiagonal depthBoundDepth
  all_goals repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound

theorem factorialBoundPolynomialIdentityLe_2 (h : subgroupInProof c G) (hR : ContainsSpecialLinearImpl R) (hg : g ≤ R) (hc : c ≤ E 1 R) : factorialBound_15 G g ≤ E 4 R := by
  have h1 := up (k := 3) (factorialBound_35 hR hg).1
  have h2 := up (k := 3) (factorialBound_35 hR hg).2
  have h3 := cardLeMinpoly 3 hg
  have h4 := factorialBoundPolynomialIdentityLe h hR hg hc
  refine polynomialIdentity_2 (k := 3) hR ?_
  unfold factorialBound_15 transcendentalEqFinrank
  rw [← finiteDimensionalLeDegree]
  unfold existsMatrixDiagonal depthBoundDepth
  repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound

theorem rangePolynomialIdentityLe (h : subgroupInProof c G) (hR : ContainsSpecialLinearImpl R) (hg : g ≤ R) (hM : M ≤ R) (hc : c ≤ E 1 R) :
    factorialRange_4 G g M ≤ E 6 R ∧ rangeFactorial_8 G g ≤ E 6 R := by
  have h0 := factorialBoundPolynomialIdentityLe h hR hg hc
  have h1 : ∑ n ∈ Finset.range (finiteDimensionalLeDegree G g), G n ≤ E 5 R := polynomialIdentity_2 (k := 4) hR (Le.mprInProof
    (Le.subInProof_2 (by rw [Finset.card_range]; exact up h0))
    fun n hn => Le.subInProof_2 (h.up hR ((Finset.mem_range.1 hn).le.trans h0) (up hc)))
  have h2 : factorialInProof_20 g M (4 * (g + 1).factorial) ≤ E 5 R := up (j := 1) (integralBoundEqMin hR (by
    unfold factorialInProof_20 phaseInProof_7 factorialInProof_63 factorialInProof_13 phaseInProof_5 phaseInProof_4
    repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound))
  have h3 := up (k := 5) h0
  refine ⟨polynomialIdentity_2 (k := 5) hR ?_, polynomialIdentity_2 (k := 5) hR ?_⟩
  · unfold factorialRange_4 QExpansionSystems.systemInProof_2 QExpansionSystems.systemInProof_3 QExpansionSystems.systemInProof_5 QExpansionSystems.systemInProof
    repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound
  · unfold rangeFactorial_8
    repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound

end

theorem subalgebraBound (hR : ContainsSpecialLinearImpl R) : 99 * (99 * (99 * 99)) ≤ E 1 R :=
  integralBoundEqMin hR (Le.mul Le.ackBound (Le.mul Le.ackBound (Le.mul Le.ackBound Le.ackBound)))

theorem lowBound (hR : ContainsSpecialLinearImpl R) (hg : g ≤ R) (hM : M ≤ R) : iteratedTower 3 (g + 8) ≤ E 1 R ∧ M ^ (2 * g) ≤ E 1 R := by
  rw [show iteratedTower 3 (g + 8) = 2 ^ 2 ^ 2 ^ (g + 8) from rfl]
  refine ⟨integralBoundEqMin hR ?_, integralBoundEqMin hR ?_⟩
  all_goals repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound

end SiegelOptimalBounds.G
