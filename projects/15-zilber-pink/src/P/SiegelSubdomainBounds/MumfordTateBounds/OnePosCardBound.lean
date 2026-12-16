import P.SiegelSubdomainBounds.MumfordTateBounds.ValuationEqAeval
import P.SiegelSubdomainBounds.MumfordTateBounds.SubmoduleCompletionCondition
import P.SiegelSubdomainBounds.SiegelReductionTheory.PNoncommRing
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.Chart
import P.SiegelSubdomainBounds.MumfordTateBounds.ExistsIsPrimitiveRootPowEqOneIffDvd
import P.SiegelSubdomainBounds.MumfordTateBounds.UnivPiFinset

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.InvariantKernel.T
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds SiegelModularVarieties.MumfordTateBounds.T IntermediateField
open W (PowLePowRightOneLeTwoCondition CardCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] PureShimuraBounds.A SiegelOptimalBounds.E
variable {g m N : ℕ} {τ τ' : Pt g} {V : Fin m → matrixSymplecticGroup g ℤ}
theorem addBound_673 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {c : ℝ} (hc : 0 < c) (matrixGeneralLinearGroup_2 : g ≤ submoduleInProof_30) (matrixInProof_11 : c⁻¹ ≤ submoduleInProof_30) : ∃ C ≤ PureShimuraBounds.A 3 submoduleInProof_30, ∀ (τ : Pt g) (A : matrixSymplecticGroup g ℤ) (N : ℕ), MatrixIsSymmHermiteHermiteData c τ → derivationInProof A ∈ subringMatrix_4 τ → traceLeMul A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  obtain ⟨c', β, hc', s4Impl⟩ := cardFactorial_3 g c hc submoduleInProof_30 factorialBoundIdentity matrixGeneralLinearGroup_2 matrixInProof_11
  obtain ⟨C, β', cardGt⟩ := hcCardFactorial (idealMvPowerSeries_2 g) c' hc' _ (SiegelOptimalBounds.ContainsSpecialLinearImpl.E factorialBoundIdentity 2) (SiegelOptimalBounds.up (SiegelOptimalBounds.cardBound_14 factorialBoundIdentity matrixGeneralLinearGroup_2)) β
  refine ⟨⌈C⌉₊, PureShimuraBounds.MatrixNatCastNatAbsTheory.submoduleSubfield_2 factorialBoundIdentity ((Nat.ceil_le.2 β').trans_eq (SiegelOptimalBounds.addIdentity_3 5 2 submoduleInProof_30)), fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, j1Impl, j2Impl, -⟩ := (coefficientNormInProof_2 g).1 τ r.1
  replace j1Impl : _ = _ := j1Impl
  have mvPolynomialInProof_22 : matrixInProof_33 (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have jjImpl := J_squared (Fin g) ℝ
  have ad : ∀ A : matrixSymplecticGroup g ℤ, matrixInProof_33 (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (matrixInProof_33 A)ᵀ * J _ ℝ) := fun A => by
    rw [← mvPolynomialInProof_22, show (matrixInProof_33 A)ᵀ = matrixInProof_33 Aᵀ from rfl, ← mulIdentity_21, ← mulIdentity_21]
    exact Matrix.map_neg _ (by simp) _
  have k1Impl : ∀ A : matrixSymplecticGroup g ℤ, derivationInProof A ∈ subringMatrix_4 τ → derivationInProof (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ subringMatrix_4 τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [toRDerivation, transpose_mul, transpose_mul] at this
    change _ = _
    rw [toRDerivation, ad]
    have gcdCondition_10 : J (Fin g) ℝ * (ofRealIdentity τ)ᵀ + ofRealIdentity τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (ofRealIdentity τ)ᵀ * jjImpl + jjImpl * ofRealIdentity τ * J (Fin g) ℝ -
        J (Fin g) ℝ * j1Impl * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (matrixInProof_33 A)ᵀ * j1Impl - gcdCondition_10 * (matrixInProof_33 A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have k2Impl : ∀ A : matrixSymplecticGroup g ℤ, derivationInProof A ∈ subringMatrix_4 τ → (matrixInProof_17 τ)⁻¹ * (matrixInProof_33 A)ᵀ * matrixInProof_17 τ = matrixInProof_33 (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := k1Impl A h
    rw [toRDerivation] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (matrixInProof_33 (-_)) j2Impl.det_pos.ne'.isUnit, matrixInProof_17, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -jjImpl * (matrixInProof_33 A)ᵀ * J (Fin g) ℝ * ofRealIdentity τ
  refine (cardGt _ _ (N + 1) {A | derivationInProof A ∈ subringMatrix_4 τ ∧ traceLeMul A ≤ N} (s4Impl τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨k1Impl A a1, le_of_eq_of_le ?_ a2⟩, (k2Impl A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, k2Impl A hA.1, ← mulIdentity_21, ← toRDerivation, T.toREqTrace, derivationEqTrace, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [traceLeMul, traceLeMul, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
theorem powBoundInProof_1857 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (base : SiegelModularVarieties.SubringBaseCondition) (liftExistsNatGe : ContainsSpecialLinearLieCondition_3) {c : ℝ} (hc : 0 < c) (matrixGeneralLinearGroup_2 : g ≤ submoduleInProof_30) (matrixInProof_11 : c⁻¹ ≤ submoduleInProof_30) : ∃ κ ≤ PureShimuraBounds.A 12 submoduleInProof_30, ∀ (τ : Pt g) m (V : Fin m → matrixSymplecticGroup g ℤ) (N : ℕ), MatrixIsSymmHermiteHermiteData c τ →
    (∀ k, derivationInProof (V k) ∈ subringMatrix_4 τ ∧ traceLeMul (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    ofRealIdentity τ ∈ Submodule.span ℝ (Set.range fun k => matrixInProof_33 (V k)) → ∃ N', EncArrTopEncData τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, hAevalEqDFunLike, en⟩ := addBound_673 factorialBoundIdentity hc matrixGeneralLinearGroup_2 matrixInProof_11
  obtain ⟨b, hCardEqPolynomialIdentity, Z⟩ := ThetaFunctions.Z.cardMatrix_2 ThetaFunctions.residueIffSub (idealMvPowerSeries_2 g) _ (SiegelOptimalBounds.ContainsSpecialLinearImpl.E factorialBoundIdentity 1) (SiegelOptimalBounds.cardBound_14 factorialBoundIdentity matrixGeneralLinearGroup_2)
  replace hCardEqPolynomialIdentity := PureShimuraBounds.MatrixNatCastNatAbsTheory.submoduleSubfield_2 factorialBoundIdentity (hCardEqPolynomialIdentity.trans_eq (SiegelOptimalBounds.addIdentity_3 2 1 submoduleInProof_30))
  obtain ⟨κ, hCardEqPolynomialIdentity_2, H⟩ := liftExistsNatGe g c hc submoduleInProof_30 factorialBoundIdentity matrixGeneralLinearGroup_2 matrixInProof_11
  replace hCardEqPolynomialIdentity_2 := PureShimuraBounds.MatrixNatCastNatAbsTheory.submoduleSubfield_2 factorialBoundIdentity hCardEqPolynomialIdentity_2
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun τ m V N r h1 h2 h3 => ?_⟩
  clear hAevalEqDFunLike hCardEqPolynomialIdentity hCardEqPolynomialIdentity_2
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (submoduleIdentityLie g).2.1
  have ad : IntegralIdentityLogCondition (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (submoduleIdentity_4 submoduleIdentityLie _ _).ge ⟨a2, (s2 _).2 ((coefficientNormInProof_2 g).1 τ r.1).2.1⟩⟩
  have inlInr_2 : (0 : ℝ) ≤ N := N.cast_nonneg
  have x2Impl : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans x2Impl
  have t2 : ThetaFunctions.MatrixDerivationCondition (mulEqDiagonal 𝔰) ((N + 2) ^ b) := by
    convert (Z N inlInr_2).2.1 _ (jSquaredOneApply coefficientNormInProof_2 base (inrLeCard coefficientNormInProof_2) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * derivationInProof _ + derivationInProof _ * A = 0
    rw [← zero_sub, derivationIdentity_5, T.oneApplyCastInjectiveEq, show derivationInProof (0 : matrixSymplecticGroup g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, SubringIsHomogeneousOneData]
  obtain ⟨N', b1Impl, b2Impl⟩ := (H _ τ ((submoduleCoefficientNorm g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((starRingEndEqPadicAlgCl C 1 x2Impl).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, b1Impl⟩,
    b2Impl.trans (T.up x2Impl (by positivity) (T.up x2Impl (by positivity) le_rfl b) κ)⟩
theorem containsSpecialLinearFactorial (base : SiegelModularVarieties.SubringBaseCondition) (g1 : FromBlocksUCondition) (liftExistsNatGe : ContainsSpecialLinearLieCondition_3) : PureShimuraBounds.MatrixNatCastNatAbsTheory.ValuationConditionInrInlCondition := fun g M c₁ valuationLtOne ht => by
  have factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl c₁ := valuationLtOne.factorialBound
  have hM := valuationLtOne.aIdentity
  have matrixGeneralLinearGroup_2 := valuationLtOne.subalgebraBound_2
  have hc : (0 : ℝ) < 1 / SiegelModularVarieties.N.polynomialIdentity g := one_div_pos.2 (by exact_mod_cast SiegelModularVarieties.N.polynomialIdentityPos g)
  have matrixInProof_11 : (1 / SiegelModularVarieties.N.polynomialIdentity g : ℝ)⁻¹ ≤ c₁ := by rw [one_div, inv_inv]; exact_mod_cast valuationLtOne.red.2.2
  have fractionRingAlgebraMap : ∀ σ ∈ pNeEval g, ∃ γ : SiegelModularVarieties.submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData (1 / SiegelModularVarieties.N.polynomialIdentity g) (SiegelModularVarieties.arithmeticActionImpl γ.1 σ) := fun σ h => (valuationLtOne.red.1 σ h).imp fun _ => valuationLtOne.red.2.1 _
  have b := valuationLtOne.base
  generalize (1 / SiegelModularVarieties.N.polynomialIdentity g : ℝ) = c at hc matrixInProof_11 fractionRingAlgebraMap b
  obtain ⟨M₂, prodEqMul, g1⟩ := g1 g
  obtain ⟨C, hAevalEqDFunLike, en⟩ := addBound_673 factorialBoundIdentity hc matrixGeneralLinearGroup_2 matrixInProof_11
  obtain ⟨κ, hCardEqPolynomialIdentity, cs⟩ := powBoundInProof_1857 factorialBoundIdentity base liftExistsNatGe hc matrixGeneralLinearGroup_2 matrixInProof_11
  obtain ⟨C', hCardEqPolynomialIdentity_2, univPiFinset⟩ := univPiFinset_2 zmultiplesInProof (jSquaredOneApply coefficientNormInProof_2 base (inrLeCard coefficientNormInProof_2)) (ThetaFunctions.pairEqBase ThetaFunctions.finBasisUniv) g M c _ b hM c₁ factorialBoundIdentity valuationLtOne.le.1 valuationLtOne.le.2
  replace hCardEqPolynomialIdentity_2 := PureShimuraBounds.MatrixNatCastNatAbsTheory.submoduleSubfield_2 factorialBoundIdentity hCardEqPolynomialIdentity_2
  have existsEqNegOfNatSmul : IsIntegral ℚ _ := ((isPrimitiveRoot_2 hM).isIntegral (by positivity)).tower_top
  have hFinrankEqBy_7 : Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ ≤ PureShimuraBounds.A 3 c₁ := by
    have := valuationLtOne.le.1
    rw [adjoin.finrank existsEqNegOfNatSmul, ← Polynomial.cyclotomic_eq_minpoly_rat (isPrimitiveRoot_2 hM) (by positivity), Polynomial.natDegree_cyclotomic]
    exact (Nat.totient_le _).trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  have hLeRflIdentity_8 : c₁ ≤ c₁ := le_rfl
  have hFinrankEqRepeat : (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁ ≤ PureShimuraBounds.A 30 c₁ := by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  have hFinrankIdentity_49 : ∀ N, Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * (C' * ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4) ≤ (N + 2) ^ PureShimuraBounds.A 30 c₁ :=
    fun N => by repeat' first | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.xLePow_13 factorialBoundIdentity | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.idealEqFinrank (PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_›) | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.idealEqFinrank (PureShimuraBounds.ValInvImpTheory.up ‹_›) | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.idealEqFinrank (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)) | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.MatrixNatCastNatAbsTheory.matrixInProof_10 factorialBoundIdentity | apply PureShimuraBounds.MatrixNatCastNatAbsTheory.idealSpan_2 factorialBoundIdentity | apply PureShimuraBounds.MatrixNatCastNatAbsTheory.evalEqFderivGt factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity
  clear hAevalEqDFunLike hCardEqPolynomialIdentity hCardEqPolynomialIdentity_2 hFinrankEqBy_7 hLeRflIdentity_8 matrixGeneralLinearGroup_2 matrixInProof_11
  have := adjoin.finiteDimensional existsEqNegOfNatSmul
  refine ⟨_, le_rfl, fun τ N ⟨hτ, U, hU, hs⟩ => ?_⟩
  generalize PureShimuraBounds.A 30 c₁ = ω at hFinrankEqRepeat hFinrankIdentity_49
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : matrixSymplecticGroup g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : matrixSymplecticGroup g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : matrixSymplecticGroup g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : PullBindCondition N τ V := ⟨hτ, fun k => ⟨show _ = _ from toRDerivation (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [toRDerivation]
      exact (mulIdentity_21 _ _).symm.trans ((congrArg matrixInProof_33 (hA k).symm).trans (mulIdentity_21 _ _))) _ hs).eq⟩
  have comapIffValuation_3 : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.countImpl (ι := Fin m × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (C * (N + 1))
    (fun d (σ : Pt g) => PullBindCondition N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.submoduleEqM hp
  obtain ⟨k₁, k1Impl, k2Impl⟩ := univPiFinset τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ prodEqMul dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := fractionRingAlgebraMap τ' mk.tgt
    obtain ⟨u', -, lieLeNorm⟩ := (ThetaGaloisAction.fderivIdentityTgt coefficientNormInProof_2 g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.algebraicIndependentEqZero mk.tgt lieLeNorm (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.integralIdentityIdentity_2 (ThetaGaloisAction.fderivIdentityTgt coefficientNormInProof_2) mk
    obtain ⟨V'', p''⟩ := p'.algebraicIndependentEqZero r.1 (fun n _ => (coreCondition_6 γ n).1) (fun n _ => ⟨1, (coreCondition_6 γ n).2.1⟩) fun φ h =>
      ⟨_, cjImpl γ mk.tgt h, fun n _ => (coreCondition_6 γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := fractionRingAlgebraMap τ hτ
  obtain ⟨N', n1, n2Impl⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨cjImpl γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [traceIdentity_10, traceIdentity_10, aEqB_17 fun n _ => traceIdentity_12 (coreCondition_6 γ n).2.1 (coreCondition_6 γ n).1 ((coreCondition_6 γ n).2.2 _) ((coreCondition_6 γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.mulInvRoot γ * V l - V l * T.mulInvRoot γ * V k + comapIffValuation_3 k l) * γ⁻¹.1) (by
      rw [T.toRIdentity zmultiplesInProof γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (matrixInProof_33 γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixInProof_33 γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (mulIdentity_21 _ _).trans (congrArg (· * _) (mulIdentity_21 _ _))⟩)
  replace n1 := (subgroupInProof_2 zmultiplesInProof isUnitDet_5 g γ⁻¹ _).1 _ n1
  obtain ⟨l1, l2Impl, expLeNorm, logLeMul⟩ := zmultiplesInProof g
  rw [l1, l1, ← ((logLeMul _ (l2Impl γ).1).2 τ hτ).2.2 _ (l2Impl γ⁻¹).1, ← T.mulIdentity_12, T.mulInvRoot, oneIdentity_5, (expLeNorm τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, x2Impl, -⟩ := ht τ k₁ N' k1Impl n1
  · have sc : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
    refine ⟨k₁, k1Impl, k2Impl.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sc)).trans (hFinrankIdentity_49 N)), by positivity, s, s0,
      fun i => ⟨(hs i).1, W.ConsInjectiveIffLinearIndependentTheory.mono (hs i).2 ?_⟩⟩
    have inlInr_2 : (0 : ℝ) ≤ N := N.cast_nonneg
    have x2Impl : (2 : ℝ) ≤ N + 2 := by linarith
    have logLeNatAbs : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    refine (T.up x2Impl (by positivity) (le_trans ?_ (starRingEndEqPadicAlgCl _ _ x2Impl)) _).trans (pow_le_pow_right₀ (by linarith) hFinrankEqRepeat)
    have y1Impl : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      rw [pow_mul]
      exact le_trans (by exact_mod_cast sc) (pow_le_pow_left₀ (by positivity) (starRingEndEqPadicAlgCl (2 * C + 1) 1 x2Impl) _)
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    refine (mul_le_mul (Nat.cast_le.2 k2Impl) y2 logLeNatAbs (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y1Impl C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel comapIffValuation_3 hs
    have le := x2Impl.trans (((submoduleIdentityLie g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)
theorem eqnCutSubIff (hq : ∀ g M, 0 < M → ∀ T, T ∈ univFilter_2 g M ↔ SiegelModularVarieties.GaloisOrbitLemmas.CardSubalgebraCondition T) (good : SiegelOptimalBounds.SubMembershipValuationCondition) (evalMemMul : SiegelOptimalBounds.ValuationConditionSubringCondition_2) (eqn : SiegelOptimalBounds.ValuationConditionSubringCondition) (ht : SiegelOptimalBounds.SubringValuationConditionCondition) :
    PureShimuraBounds.MatrixNatCastNatAbsTheory.SubMembershipValuationCondition_2 := fun g M hM hd => by
  have valuationLtOne := good g M hM hd
  obtain ⟨e1, -⟩ := evalMemMul g M _ valuationLtOne
  have lv : SiegelModularVarieties.GaloisOrbitLemmas.subringInProof g M := ⟨dvd_trans ⟨4, rfl⟩ valuationLtOne.dvd, ⟨_, valuationLtOne.maxIdentity, hq g M hM⟩, valuationLtOne.overSpec, _, e1⟩
  have h := ht g M _ lv ⟨valuationLtOne.mono (SiegelOptimalBounds.rBound 30 _), e1, (eqn g M _ valuationLtOne lv).mono (SiegelOptimalBounds.up le_rfl)⟩
  rw [SiegelOptimalBounds.addIdentity_3, SiegelOptimalBounds.addIdentity_3] at h
  exact ⟨valuationLtOne.mono (SiegelOptimalBounds.up le_rfl), h⟩
end PureShimura.InvariantKernel.T
namespace PureShimura.InvariantKernel.U
open Matrix Complex
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 toR SubringIsHomogeneousOneData coefficientNormInProof_2 zmultiplesInProof matrixInProof_17 spanBound)
open W (matrixInProof_6 aevalIff_2 subgroupRingAut idealEqLog IsStarProjectionCondition)
open AutomorphicForms (cardEqT adjoinEqA)
open AutomorphicForms.Y (grw arithmeticActionImage trdegIdentity mulIdentity_6 gam)
open AutomorphicForms.P (mulEqArithmeticAction)
open R (continuousLinearMapProj_2 castInProof_3)
open H (auImpl Yv G TopIsAlgebraicCondition matrixZModEqEval valuePos_19 oneBound_33)
open N (ComapIdentitySubmoduleCondition)
open FixedLocusForms.ModCastBetaReduceTheory (arithmeticActionIff subgroupEquiv_2)
open scoped N.endInProof
theorem onePosCardBound (red : SubmoduleIsHomogeneousCondition) (sg : AnalyticAtFderivCondition) (up : CoreConditionArithmeticAction) : PureShimuraBounds.MatrixNatCastNatAbsTheory.SubmonoidEndIntermediateField_5 := fun g M 𝒯 L₀ D r τ B q p b 𝒥 s h polynomialMvPolynomial Γ Y k f L hf => by
  have M0 := L₀.1
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := coreConditionEqArithmeticAction up s h one_pos
  obtain ⟨R, -, hR⟩ := cardBound_12 (infLeLeftPosOfNeZero L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using chartImpl h polynomialMvPolynomial L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.subMembership 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (arithmeticActionImage auImpl (subgroupEquiv_2 z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, mvPolynomialInProof⟩ := derivativeInProof_5 L₀
  obtain ⟨C₀, c1, e⟩ := polynomialMvPolynomial.idealEqLog
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, continuousLinearMapInProof⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ continuousLinearMapInProof
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, mulLePow⟩ := u _ d3.2
  have k1Impl := (s2 (arithmeticActionImage auImpl (subgroupEquiv_2 d2) a) (arithmeticAction δ (arithmeticAction γ y)) ⟨t, t0, arithmeticAction δ x, Set.mem_image_of_mem _ a2, (AutomorphicForms.Y.subringExtIdentity auImpl (subgroupEquiv_2 d2) a _).symm.subst
    (motive := fun Z => D.subringInProof_7 Z _ _) (AutomorphicForms.Y.subringExtSubring auImpl (subgroupEquiv_2 d2) a _ (a.existsValuationSubringAlgebraMap.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have k2Impl := (mvPolynomialInProof _ (fMemAdjoin ε' (singleInProof_4 h m))).1 _ (s1 (arithmeticActionImage auImpl (subgroupEquiv_2 d2) a))
  rw [← AutomorphicForms.P.arithmeticActionIdentity, FixedLocusForms.ModCastBetaReduceTheory.arithmeticActionIdentity_17 H.distBound_5 (L.1 d3.1) m ((arithmeticActionIff.1 hf).2 _ d3.1 _ m), mulLePow y m, H.powEqFinrank] at k1Impl
  rw [arithmeticActionEqNorm L₀ _ (singleInProof_4 h m)] at k2Impl
  generalize subgroupEquiv (SiegelModularVarieties.arithmeticActionImpl ε'.1 (τ y)) (S (arithmeticActionImage auImpl (subgroupEquiv_2 d2) a)) = w at k1Impl k2Impl
  haveI : Nonempty (SiegelModularVarieties.toLexInProof g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have g0Impl := valuePos_19 m
  have n0 := (singleInProof_4 h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (belowMax (spanBound M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos g0Impl (p * k))
  calc _ = ‖f y‖ ^ 2 * cardEqT D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * cardEqT D y ^ (p * k) * (isUnitIffEval M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * cardEqT D y ^ (p * k) * w ^ (b * k) * (isUnitIffEval M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (isUnitIffEval M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right k1Impl (by rw [isUnitIffEval]; positivity)
    _ = |C'| * ‖spanBound M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [isUnitIffEval]; ring
    _ = _ := by rw [← e y (aIdentity_5 m)]; ring
end PureShimura.InvariantKernel.U
