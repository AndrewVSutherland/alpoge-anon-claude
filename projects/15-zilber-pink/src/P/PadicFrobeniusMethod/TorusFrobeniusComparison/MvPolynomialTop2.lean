import P.PadicFrobeniusMethod.TorusFrobeniusComparison.LangCommuteDiagonal
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.MvPolynomialTop
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.CommuteDiagonalDiagonalMapTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices PadicFrobenius.K PadicFrobenius.X GMemOfEqOfMemTheory IsLocalRing
open Lie (IsUnitCondition)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over)
open ChevalleyGroups (G T)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime]
theorem subalgebraMvPolynomial_7 {naturalInProof_58 : ℕ} {toLocInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {Q : ∀ {n l : ℕ}, SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l → ℕ → ChevalleyGroups.LtImpl l → Prop} (h : ChevalleyGroups.StdMatrixCondition (naturalInProof_36 := naturalInProof_58) (Sₜ := toLocInProof_3) Q) : ChevalleyGroups.StdMatrixCondition (naturalInProof_36 := (Nat.mul 30 (Nat.add (PureShimuraBounds.Y.mvPolynomialInProof_3 1) naturalInProof_58))) (Sₜ := toLocInProof_3) fun H c _ => Q H c ⊥ :=
  fun n l H σ => (h n l H σ).instMaxInProof fun _ h => ⟨h.1, fun _ => h.2 ⊥⟩
theorem mvPolynomialTop_21 (k : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 4)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) submoduleSubmonoidEnd) (aut : ChevalleyGroups.MvPolynomialTopCondition_3) (lang : ChevalleyGroups.MvPolynomialTopCondition_36) (etaleLam : MvPolynomialTopCondition_107) (subalgebraSubmodule : MvPolynomialTopCondition_99) (autDepGt : MvPolynomialTopCondition_81) : MvPolynomialTopCondition_22 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( ((mvPolynomialTop_7 k aut).depGt
    ((mvPolynomialInProof_252 (subalgebraMvPolynomial_7 lang)).depGt (ExponentiationCondition.depGt etaleLam (ExponentiationCondition.depGt subalgebraSubmodule autDepGt)))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lang⟩, ⟨F, f⟩, subalgebraSubmodule, autDepGt⟩ => by
  obtain ⟨-, θ, l, s, sl⟩ := subalgebraSubmodule F f
  have c1 := Nat.coprime_one_left p
  obtain ⟨a₀, m₀, mvPolynomialInProof_1018, E₀, finiteIndexInProof_14⟩ := e.matrixInProof_50.cover 1 _ c1 (matrixInProof_448 e)
  obtain ⟨g, hg, e₀⟩ := f.withLpEqStar _ a₀ m₀ _ _ _ finiteIndexInProof_14
  have e₁ : g⁻¹ * E₀ = padicIntDistinct e F := by rw [e₀, ← Matrix.mul_assoc, nonsing_inv_mul _ (isUnitDet (κ.submoduleCompletionEval.lieInProof_4 hg).1), Matrix.one_mul]
  obtain ⟨x₀, ε, t, ht, rfl, hDiagonalMap, hInjectiveEvalIdentity, e₂, hs⟩ := autDepGt 1 c1 a₀ m₀ θ _ E₀ l mvPolynomialInProof_1018 _ (emptyMembership κ.submoduleCompletionEval hg) finiteIndexInProof_14 (e₁ ▸ s)
  obtain ⟨P₀, hP⟩ := κ.existsSubmodulePhiReplace m₀ κ.pW κ.liftInProof x₀
  obtain ⟨u, auImpl, isUnitComap, du⟩ := hs P₀ hP
  have δ := (κ.mvPolynomialInProof_10 (.id _)).2
  have inlInr_34 : u ∈ T e.H ⊤ := tor δ auImpl.1 fun i j h => by_contra fun z => (s.2.2.2.2.1 _ _ z).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [sl, mul_comm] using congrFun₂ du i j)))
  obtain ⟨⟨_, -⟩, -, -, -, -, _, -⟩ := κ.elimBound.2 p e.toLoc
  have : IsAdicComplete (maximalIdeal e.W) e.W := κ.maximalIdealEqIdeal ▸ κ.pW.2
  obtain ⟨h, hh, e₃⟩ := lang e.W e.toRingHomSubtype p 1 (mvPolynomialIsHomogeneous (p := p)).two_le (subringInProof_56 κ.elimBound l₁ (.id _) fun _ => trivial) (κ.maximalIdealEqIdeal ▸ κ.liftInProof) (isUnitOneDiagonal (Λ := ⊤)).1
    (fun i j z => by rw [cardPolynomialIdentity (H := e.H) i j z]) _ (emptyMembership κ.subInProof_6 (ChevalleyGroups.gMembership inlInr_34))
  have decreasingByInProof := lieSubmoduleIff κ.subInProof_6 hh
  obtain ⟨h, rfl⟩ := ChevalleyGroups.tEqDiagonal (tor δ decreasingByInProof.1 fun i j z => sub_eq_zero.1 (decreasingByInProof.2 i j z))
  have c₀ : CommuteIsHomogeneousCondition e.toRingHomSubtype P₀ (derivationSubmodule p e.H e.μ _) (diagonal h * ε) := gInProof isUnitComap (by
    obtain ⟨u, rfl⟩ := ChevalleyGroups.tEqDiagonal inlInr_34
    rw [CommuteIsHomogeneousCondition, ← one_mul (Matrix.map _ _), ← e₃, mul_one, derivationSubmodule, commute_diagonal _ u, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet auImpl),
      commute_diagonal])
  have subringInProof_504 := topIffTor decreasingByInProof.1 hDiagonalMap.1
  have f₀ := mulEqSubmodule (diagonalInProof h) hInjectiveEvalIdentity
  refine ⟨padicIntDistinct e (diagonal h * ε) * E₀, ⟨F, _, mul_mem (tor (κ.mvPolynomialInProof_10 (evalInProof e)).2 (mapMatrixInProof_2 decreasingByInProof.1 (evalInProof e)) (by
    rw [diagonal_map (map_zero _)]; exact cardPolynomialIdentity)) ht, f, by rw [mulIdentity_33, e₂, ← e₁]; simp only [Matrix.mul_assoc]; rfl⟩,
    fun M countableMvPolynomial a ha β ξ E ⟨d, cd, hβ⟩ o => ?_⟩
  obtain ⟨a₂, m₂, x₂, η₂, g₂, E₂, lamSubmodule, rfl, o₂⟩ := subringEqOver ha (mul_assoc 3 M _).symm countableMvPolynomial cd hβ (yMembership finiteIndexInProof_14) o
  obtain ⟨a₁, m₁, x₁, η₁, g₁, ⟨E₁, u₁⟩, v₁, o₁⟩ := e.matrixInProof_50.up _ _ expLeNorm (countableMvPolynomial.mul_left (cd.pow_left 2)) a₀ m₀ _ _ _ finiteIndexInProof_14
  obtain ⟨c, m, η, η', q, q', ζ, w₁, w₂, rfl, rfl, E', w⟩ := e.matrixInProof_50.meet _ _ m₁ _ m₂ _ _ _ _ _ u₁ lamSubmodule
  have r₁ := mul_one (1 : FlipCondition D.n ℚ) ▸ κ.comp expLeNorm expLeNorm m₁ w₁ o₁
  have r₂ := mul_one β ▸ κ.comp expLeNorm expLeNorm m₂ w₂ o₂
  generalize Units.map _ g₁ * q = g₁ at r₁
  generalize Units.map _ g₂ * q' = g₂ at r₂
  obtain ⟨z, rfl⟩ := κ.existsBasis m m₀ r₁ v₁
  obtain rfl : z.comp (η.comp η₁) = x₀ := xIdentity_39 v₁
  have i := inv_eq_right_inv g₂.mul_inv
  generalize diagonal h * ε = ε₀ at c₀ subringInProof_504 f₀ ⊢
  refine ⟨z.comp (η'.comp η₂), ε₀ * g₁.1.map z * g₂⁻¹.1.map z, rfl, topIffTor (topIffTor subringInProof_504 (aevalIdentity_7 (isUnitOneSmul r₁) z).1)
    (aevalIdentity_7 (i ▸ isAlgebraicValuation (isUnitOneSmul r₂)) z).1, mulEqSubmodule (mulEqSubmodule f₀ (kerRange (matrixIffOver r₁) z))
    (kerRange (i ▸ insertDistinct (matrixIffOver r₂) (isUnitDet g₂.isUnit)) z), ?_, fun P hP' => ?_⟩
  · obtain ⟨E₃, s, t⟩ := subringEqSubtype κ.submoduleSubgroup expLeNorm r₂ w
    rw [eIdentity_6 κ.submoduleSubgroup expLeNorm s o, Matrix.mul_assoc, t, eIdentity_6 κ.submoduleSubgroup expLeNorm (subringSubtype_2 κ.submoduleSubgroup expLeNorm r₁ w) finiteIndexInProof_14]
    change _ * (padicIntDistinct e (g₂.1.map z) * _) = _ * (padicIntDistinct e (g₁.1.map z) * _)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mulIdentity_33, ← mulIdentity_33, mul_assoc, mulEqOne_18, mul_one]
  obtain ⟨Q, hQ⟩ := κ.existsSubmodulePhiReplace m κ.pW κ.liftInProof z
  exact gInProof (mulNonsingInvCancelRightMulAssoc (mulEqOne_23 z) (κ.matrixNat m κ.pW κ.liftInProof ha cd hβ r₂ hQ hP')) (gInProof (κ.matrixNat m κ.pW κ.liftInProof m₀ c1 botLtIdentity r₁ hQ hP) c₀))
end PureShimura.PadicEtaleCharts.CommuteDiagonalDiagonalMapTheory
