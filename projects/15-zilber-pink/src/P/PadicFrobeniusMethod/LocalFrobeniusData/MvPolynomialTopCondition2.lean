import P.PadicFrobeniusMethod.LocalFrobeniusData.IsRegularDiagonal
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialTopCondition7
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialInstMax
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.adjoinFiniteDimensional
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt MvPowerSeries
open Lie (IsUnitCondition)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open Ideal (mem_span_singleton)
variable {p : ℕ} {A : Type} [CommRing A]
section
variable {n l N : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ ν : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {g u x : FlipCondition n A}
end
def MvPolynomialTopCondition_147 : Prop := SubmoduleMatrixCondition_5 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {p} e _ => (∀ g ∈ ChevalleyGroups.G e.H (ChevalleyGroups.evalGt ⊤ e.μ) (⊤ : Subring e.W), IsUnitCondition e.H.L g) ∧
  (∀ g ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype, ∃ g' ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype, g * g' = 1) ∧ ∀ N, ∀ x ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N, mvPolynomialInProof_6 p e.H ⊤ (2 * N) x ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ x
theorem relInstMax (w : SubringCountableCondition) (rel : ChevalleyGroups.MvPolynomialTopCondition_23) : MvPolynomialTopCondition_147 := fun s => (rel _ _ s.H s.hH.1).instMaxInProof fun c h => ⟨h.1, fun p e u l => by
  subst u
  obtain ⟨a, b, k⟩ := Nat.Coprime.cast (R := e.W) (e.v.hp.1.coprime_factorial_of_lt l)
  obtain ⟨d, o⟩ := (isUnit_of_mul_isUnit_right (isUnitInProof_2 (valuationSubringInProof_3 w e).2.1.2 isUnit_one ⟨-a, by linear_combination k⟩ :
    IsUnit (b * c.factorial))).exists_left_inv
  have r := (h.2 (ChevalleyGroups.evalGt ⊤ e.μ) e.W ⊤ ⟨d, trivial, o⟩).2.1
  refine ⟨fun g m => (r g m).1, fun g m => (r g m.1).2.2.imp fun g' q => ⟨⟨q.1, (r g m.1).1.1.mul_left_cancel ?_⟩, q.2⟩, ?_⟩
  · rw [q.2, ← m.2, ← Matrix.map_mul, q.2, Matrix.map_one _ (map_zero _) (map_one _)]
  · rintro N _ ⟨ν, g, m, q, rfl⟩
    exact ⟨valuationIdentity_14 (mvPolynomialInProof_370 (singleEqAdd e.tosubmoduleInProof_7) q) (mvPolynomialInProof_100 (coeffGt (r g m.1).1)), mulEqSubmodule (diagonalInProof _) (supLeSubmodule m.1)⟩⟩
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {α β : FlipCondition D.n ℚ} {d k M N : ℕ}
def MvPolynomialTopCondition_172 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 22)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {D _ p _} e _ => ∀ N, MatrixLiftCondition_4 e (4 * N + 1) fun {L _ U _} I => U.TrdegOverCondition → ∀ n ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N,
  ∃ a' ∈ e.𝒜 L, ∃ κ ∈ existsSingle D p 3, U.MvPolynomialIsHomogeneousCondition_2 {z | ∃ x' g, IsUnitCondition e.H.L g ∧ SubmonoidExistsSingleCondition N a' κ (z.comp I.x) x' (g * n * I.e.map z)}
theorem integrableGt_7 (w : SubringCountableCondition) (idealMvPolynomial : MvPolynomialTopCondition_147) (rtImpl : MvPolynomialTopCondition_22) (integrableGt : MvPolynomialTopCondition_65) (grImpl : MvPolynomialTopCondition_7) : MvPolynomialTopCondition_172 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( mvPolynomialDepGt (mvPolynomialToLoc idealMvPolynomial) <| mvPolynomialDepGt rtImpl <| mvPolynomialDepGt integrableGt <| mvPolynomialDepGt grImpl <|
    mvPolynomialTop fun D C p _ e _ h3 _ grImpl _ integrableGt _ ⟨E₀, rtImpl⟩ _ idealMvPolynomial N M c a m U φ I l nb zilberPinkConjectureEqToL _ ⟨ν, g₀, m₀, hν, en⟩ => by
  subst en
  obtain ⟨g₁, m₁, i₁⟩ := idealMvPolynomial.2.1 g₀ m₀
  obtain ⟨𝓕, f1, f2, f3Impl⟩ := e.matrixInProof_50.fin M c
  obtain ⟨κ, k1Impl, k2Impl⟩ := idealInclusion (p := p) D (3 * M) (2 * N)
  haveI := f2.to_subtype
  haveI : NeZero (3 * M) := ⟨fun z => by
    obtain rfl : M = 0 := by omega
    simp at c; omega⟩
  refine (logPos_2 zilberPinkConjectureEqToL (integrableGt _ E₀ rtImpl M c a m U φ I l nb g₁ m₁) (fun i : ↥𝓕 × FlipCondition D.n (ZMod (3 * M)) => {z | ∃ x' g, IsUnitCondition e.H.L g ∧
    SubmonoidExistsSingleCondition N i.1.1 (κ i.2) (z.comp I.x) x' (g * (sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W * g₀) * I.e.map z)}) ?_).elim fun i h => ⟨i.1, f1 i.1.2, _, k1Impl i.2, h⟩
  rintro z - ⟨-, β, E, ε, ⟨d, cd, hb⟩, u, e4, cp⟩
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := rtImpl
  obtain ⟨τ, s, hs, ⟨h, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4⟩, v⟩ := f.ty2 N ν hν
  have k := mulApplyOfRealAdd (mulApplyOfRealAdd powBoundInProof (coprimeOneLeftSucc f.del.1 f.del.2 N).1) (addIff hb)
  obtain ⟨d', β', hContDiffOnEqBy, hb', isNonarchimedeanFactorial⟩ := (grImpl.2.2.1 _ (matrixMemSubgroupZMod k)).2
  rw [matrixIdentity_45 hb', ← matrixIdentity_17] at isNonarchimedeanFactorial
  replace hb' := addIff hb'
  generalize β'⁻¹ = β' at hb' isNonarchimedeanFactorial
  have powBoundInProof_18 : β' * (τ * e.δ ^ N * β⁻¹) * β = β' * (τ * e.δ ^ N) := by rw [mul_assoc, mul_assoc, mulEqOne_2 hb, mul_one]
  have ha : DenEqvCondition D D (p ^ (2 * N)) _ := addIffPosOfMulPosLeft (hContDiffOnEqBy.mul_left cd) (by convert mulApplyOfRealAdd hb' k using 1; ring) isNonarchimedeanFactorial
  generalize β' * (τ * e.δ ^ N * β⁻¹) = α at powBoundInProof_18 ha isNonarchimedeanFactorial
  obtain ⟨a', m', finiteIndexInProof, E', u'⟩ := f3Impl _ (e.valuationLePow _ _ _ ha (subringMatrix_2 u))
  obtain ⟨i, hi⟩ := k2Impl α ha isNonarchimedeanFactorial
  obtain ⟨x, ε₀, -, e2, -, e3Impl, -⟩ := r M c a m β _ E ⟨d, cd, hb⟩ u
  obtain rfl : ε₀ = ε := Matrix.map_injective (e.w.V.subtype_injective.comp (injectiveInProof_9 e.toLoc)) (gIdentity u (show padicIntDistinct e ε₀ * E = padicIntDistinct e ε * E by
    simpa only [Matrix.mul_assoc, mulEqOne_7 hb, Matrix.mul_one] using congrArg (fun x : subringInProof_4 e => x * idealEqFinrank β⁻¹) (e3Impl.trans e4.symm)))
  obtain ⟨x', ε', rfl, f2, -, f4, -⟩ := r M c a' (f1 m') β' finiteIndexInProof E' ⟨d', hContDiffOnEqBy, hb'⟩ (mulIdentityMatIdentityEq oneMemPow powBoundInProof_18 ▸ u')
  have b := addMemIsUnitNonsingInvIff (coeffGt (idealMvPolynomial.1 _ m₀.1)) (aevalIdentity_7 (coeffGt I.fr.1.1) z)
  obtain ⟨g, g2, continuousLinearMapInProof⟩ := conj (valuationSubringInProof_3 w _).2.1 (mvPolynomialInProof_370 (singleEqAdd e.tosubmoduleInProof_7) hν) (addMemIsUnitNonsingInvIff (coeffGt e2) (isAlgebraicValuation b)).1 fun i j => by
    rw [← mul_nonsing_inv _ (analyticAtGtDet b), ← sub_mul, ← one_mul ε₀, ← i₁, mul_assoc, ← mul_sub, mul_assoc]
    exact MvPowerSeriesSliceCondition.normLeCard (fun i j => by rw [← neg_sub]; exact neg_mem (cp i j)) _ _ i j
  refine ⟨(⟨a', m'⟩, i), x', _, (addMemIsUnitNonsingInvIff (isAlgebraicValuation (coeffGt f2)) (addMemIsUnitNonsingInvIff (coeffGt (idealMvPolynomial.1 s (Submonoid.mem_sup_left hs.1))) (coeffGt g2))).1, α, _,
    ⟨d * d', β, β', τ, h, cd.mul_left hContDiffOnEqBy, mul_one β ▸ mulApplyOfRealAdd hb (mulOneMatrix hb'.1), one_mul β' ▸ mulApplyOfRealAdd (mulOneMatrix hb.1) hb', rfl, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4, powBoundInProof_18⟩,
    ha, hi, E, E', u, u', ?_⟩
  rw [show ε'⁻¹ * (s * g) * (sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W * g₀) * I.e.map z = ε'⁻¹ * (s * sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W * ε₀) by
    rw [← nonsing_inv_mul_cancel_right _ ε₀ (analyticAtGtDet b), mul_assoc s, ← mul_assoc (sumSubDistribSubEqAddNegGt _ _ _ _ _ _), ← continuousLinearMapInProof]; simp only [mul_assoc]]
  obtain ⟨t, rfl⟩ := gEqDiagonal ht
  obtain ⟨s, rfl⟩ := gEqDiagonal hs.1
  have cm : diagonal t * padicIntDistinct e (diagonal s * sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W) = padicIntDistinct e (diagonal s * sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W) * diagonal t := by
    rw [sumSubDistribSubEqAddNegGt, diagonal_mul_diagonal, show padicIntDistinct e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : padicIntDistinct e ε'⁻¹ * padicIntDistinct e ε' = 1 := by
    rw [← mulIdentity_33, nonsing_inv_mul _ (isUnitDet f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = padicIntDistinct e _ * E
  rw [← mul_one α, ← mulEqOne_3 hb, ← mul_assoc, powBoundInProof_18, ← Matrix.one_mul E', ← i, castEqMatrix, castEqMatrix, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), f4, Matrix.mul_assoc _ (padicIntDistinct e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, mulIdentity_33 _ F, ← Matrix.mul_assoc _ _ (padicIntDistinct e F), cm, Matrix.mul_assoc _ _ (padicIntDistinct e F), ← e4, mulIdentity_33 ε'⁻¹, mulIdentity_33 _ ε₀]
  simp only [Matrix.mul_assoc, mulEqOne_7 hb, Matrix.mul_one])
end PureShimura.PadicEtaleCharts.adjoinFiniteDimensional
