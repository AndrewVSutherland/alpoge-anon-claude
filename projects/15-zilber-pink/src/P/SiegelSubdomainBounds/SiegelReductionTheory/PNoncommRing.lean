import P.PureShimuraVarieties.SymplecticEmbeddings.Clear
import P.MumfordTateHeights.ThetaFunctions.StatementEqProofType
import P.MumfordTateHeights.ThetaFunctions.LinearCombinationTraceSingleMul
import P.MumfordTateHeights.ThetaFunctions.FractionRingAlgebraMap
import P.MumfordTateHeights.ThetaFunctions.Shift
import P.MumfordTateHeights.ThetaFunctions.FinBasisUniv
import P.SiegelSubdomainBounds.SiegelReductionTheory.SubmoduleIdentityLie
import P.SiegelSubdomainBounds.SiegelReductionTheory.Submodule
import P.SiegelSubdomainBounds.SiegelReductionTheory.SubmoduleCoefficientNorm
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.IsUnitDet
import P.SiegelSubdomainBounds.SiegelReductionTheory.MvPolynomial
import P.SiegelSubdomainBounds.SiegelReductionTheory.HcMin
import P.SiegelSubdomainBounds.SiegelReductionTheory.MinLtMin

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.T
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds SiegelModularVarieties.MumfordTateBounds.T IntermediateField
open W (PowLePowRightOneLeTwoCondition CardCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g m N : ℕ} {τ τ' : Pt g} {V : Fin m → matrixSymplecticGroup g ℤ}

structure PullBindCondition (N : ℕ) (τ : Pt g) (V : Fin m → matrixSymplecticGroup g ℤ) : Prop where
  pt : τ ∈ pNeEval g
  en : ∀ k, derivationInProof (V k) ∈ subringMatrix_4 τ ∧ traceLeMul (V k) ≤ N
  ce : ∀ A : matrixSymplecticGroup g ℤ, (∀ k, A * V k = V k * A) → derivationInProof A ∈ subringMatrix_4 τ

theorem traceIdentity_10 (x : matrixSymplecticGroup g ℤ) : traceLeMul x = -(xᵀ * J _ ℤ * x * J _ ℤ).trace := by
  rw [traceLeMul, trace_mul_comm _ (J _ _)]
  simp only [mul_assoc]
theorem PullBindCondition.algebraicIndependentEqZero (h : PullBindCondition N τ V) (h' : τ' ∈ pNeEval g) {u u' : ℕ → matrixSymplecticGroup g ℤ} (lieLeNorm : ∀ n, 0 < n → CoreCondition n (u' n * u n) 1)
    (matrixIdentity_5 : ∀ n, 0 < n → ∃ k : ℤ, CoreCondition n ((u n)ᵀ * J _ ℤ * u n) (k • J _ ℤ))
    (prodEqZero : ∀ φ, derivationInProof φ ∈ subringMatrix_4 τ → ∃ ψ, derivationInProof ψ ∈ subringMatrix_4 τ' ∧ ∀ n, 0 < n → CoreCondition n (u n * φ) (ψ * u n)) :
    ∃ V' : Fin m → matrixSymplecticGroup g ℤ, PullBindCondition N τ' V' := by
  classical
  choose V' v1 v2 using fun k => prodEqZero _ (h.en k).1
  refine ⟨V', h', fun k => ⟨v1 k, ?_⟩, fun A' hA => (ThetaFunctions.mvPolynomialInProof (idealMvPowerSeries_2 g)).2 (subringMatrix_4 τ') A' fun n hn => ?_⟩
  · refine le_of_eq_of_le ?_ (h.en k).2
    rw [traceIdentity_10, traceIdentity_10, aEqB_17 fun n n0 => traceIdentity_12 (matrixIdentity_5 n n0).choose_spec (lieLeNorm n n0) (v2 k n n0) (v2 k n n0)]
  have k2Impl : ∀ (t A : matrixSymplecticGroup g ℤ) i j, ((single j i 1 * t - t * single j i 1) * A).trace =
      (t * A - A * t) i j := fun t A i j => by rw [traceIdentity_7, trace_single_mul, one_smul]
  obtain ⟨e, he, H⟩ := (ThetaFunctions.mvPolynomialInProof (idealMvPowerSeries_2 g)).1 (Finset.univ.image fun p : Fin m × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g =>
    single p.2.2 p.2.1 1 * V p.1 - V p.1 * single p.2.2 p.2.1 1)
  simp only [Finset.forall_mem_image, k2Impl] at H
  have hp := Nat.mul_pos he hn
  obtain ⟨A₀, a1, a2⟩ := H n (u' (e * n) * A' * u (e * n)) fun p _ => by
    refine Nat.cast_mul (α := ℤ) e n ▸ (T.matrixIff.2 ?_ : CoreCondition (e * n) _ _) p.2.1 p.2.2
    have j1Impl := T.matrixIff.1 (lieLeNorm _ hp)
    have hValuationSubringGtPowerSeries := T.matrixIff.1 (v2 p.1 _ hp)
    have hPowerSeriesGt := congrArg (polynomialIdentity (e * n)) (hA p.1)
    simp only [map_mul, map_one] at j1Impl hValuationSubringGtPowerSeries hPowerSeriesGt ⊢
    have j2Impl := mul_eq_one_comm.1 j1Impl
    generalize polynomialIdentity (e * n) (u _) = a, polynomialIdentity (e * n) (u' _) = a', polynomialIdentity (e * n) (V _) = s, polynomialIdentity (e * n) (V' _) = s',
      polynomialIdentity (e * n) A' = b at *
    have f2 : s = a' * s' * a := by rw [mul_assoc, ← hValuationSubringGtPowerSeries, ← mul_assoc, j1Impl, one_mul]
    rw [f2]
    linear_combination (norm := noncomm_ring) a' * (s' * j2Impl * b - b * j2Impl * s' - hPowerSeriesGt) * a
  obtain ⟨ψ, q1Impl, q2Impl⟩ := prodEqZero A₀ (h.ce _ fun k => (sub_eq_zero.1 (Matrix.ext fun i j => a1 (Finset.mem_univ (k, i, j)))).symm)
  refine ⟨ψ, q1Impl, T.matrixIff.2 ?_⟩
  have f2 := coreCondition_25 (q2Impl _ hp)
  have f3Impl := coreCondition_25 (lieLeNorm _ hp)
  replace a2 := T.matrixIff.1 a2
  simp only [T.matrixIff, map_mul, map_one] at f2 f3Impl a2
  rw [← mul_one (polynomialIdentity n ψ), ← mul_eq_one_comm.1 f3Impl, ← mul_assoc, ← f2, ← a2, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 f3Impl,
    one_mul, mul_assoc, mul_eq_one_comm.1 f3Impl, mul_one]

theorem cjImpl (γ : SiegelModularVarieties.submoduleAddSubmonoid g) (hτ : τ ∈ pNeEval g) {φ : matrixSymplecticGroup g ℤ} (h : derivationInProof φ ∈ subringMatrix_4 τ) : derivationInProof (γ.1 * φ * γ⁻¹.1) ∈ subringMatrix_4 (SiegelModularVarieties.arithmeticActionImpl γ.1 τ) := by
  change _ = _ at h ⊢
  rw [toRDerivation] at h ⊢
  rw [T.toRIdentity zmultiplesInProof γ hτ, mulIdentity_21, mulIdentity_21]
  linear_combination (norm := noncomm_ring) matrixInProof_33 γ.1 * (ofRealIdentity τ * mulEqOne_13 γ * matrixInProof_33 φ - matrixInProof_33 φ * mulEqOne_13 γ * ofRealIdentity τ + h) * matrixInProof_33 γ⁻¹.1
theorem coreCondition_6 (γ : SiegelModularVarieties.submoduleAddSubmonoid g) (n : ℕ) : CoreCondition n (γ⁻¹.1 * γ.1) 1 ∧ CoreCondition n (γ.1ᵀ * J _ ℤ * γ.1) ((1 : ℤ) • J _ ℤ) ∧
    ∀ φ, CoreCondition n (γ.1 * φ) (γ.1 * φ * γ⁻¹.1 * γ.1) :=
  ⟨T.matrixIff.2 (by rw [T.mulInvRoot]), T.matrixIff.2 (by rw [SymplecticGroup.mem_iff'.1 γ.2, one_smul]),
    fun φ => T.matrixIff.2 (by rw [mul_assoc _ _ γ.1, T.mulInvRoot, mul_one])⟩

theorem PullBindCondition.submoduleEqM (h : PullBindCondition N τ V) (h' : PullBindCondition N τ' V) : τ' = τ := by
  obtain ⟨𝔷, z1Impl, z2Impl⟩ := (submoduleIdentityLie g).2.2.2.1 (Set.range fun k => derivationInProof (V k))
  obtain ⟨j1Impl, -, j2Impl, -⟩ := (coefficientNormInProof_2 g).1 τ h.pt
  obtain ⟨hValuationSubringGtPowerSeries, -, hPowerSeriesGt, -⟩ := (coefficientNormInProof_2 g).1 τ' h'.pt
  have k := mulIdentity_32 (𝔩 := 𝔷) (Z := ofRealIdentity τ) (Y := ofRealIdentity τ') (fun A hA => by
    obtain ⟨c, A', hc, e1⟩ := T.evalIff A
    refine ((subringMatrix_4 τ).smul_mem_iff hc).1 (e1 ▸ h.ce A' fun k => T.injectiveInProof_6 ?_)
    rw [T.mulIdentity_12, T.mulIdentity_12, e1, smul_mul_assoc, mul_smul_comm, (z1Impl A).1 hA _ ⟨k, rfl⟩])
    ((z2Impl _).2 (by rintro _ ⟨k, rfl⟩; exact (h'.en k).1))
  refine (coefficientNormInProof_2 g).2.1 h'.pt h.pt ((j2Impl.add hPowerSeriesGt).isUnit.mul_left_cancel ?_)
  rw [matrixInProof_17, matrixInProof_17]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (j1Impl - hValuationSubringGtPowerSeries - k)

theorem existsNeZeroInjective (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℕ, ∀ (τ : Pt g) (A : matrixSymplecticGroup g ℤ) (N : ℕ), MatrixIsSymmHermiteHermiteData c τ → derivationInProof A ∈ subringMatrix_4 τ → traceLeMul A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  obtain ⟨c', hc', s4Impl⟩ := mvPolynomialInProof_101 g c hc
  obtain ⟨C, cardGt⟩ := hcMin (idealMvPowerSeries_2 g) c' hc'
  refine ⟨⌈C⌉₊, fun τ A N r a1 a2 i j => ?_⟩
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

theorem abel (hV : ∀ k l, V k * V l = V l * V k) (h : ofRealIdentity τ ∈ Submodule.span ℝ (Set.range fun k => matrixInProof_33 (V k))) :
    ∃ 𝔞 : Lie g, 𝔞.toSubmodule = Submodule.span ℚ (Set.range fun k => derivationInProof (V k)) ∧ ofRealIdentity τ ∈ SiegelModularVarieties.submoduleInProof_2 𝔞 ∧
      ∀ A ∈ 𝔞, ∀ B ∈ 𝔞, A * B - B * A = 0 := by
  have k : ∀ A ∈ Submodule.span ℚ (Set.range fun k => derivationInProof (V k)), ∀ B ∈ Submodule.span ℚ (Set.range fun k => derivationInProof (V k)),
      A * B - B * A = 0 := fun A hA B hB => sub_eq_zero.2 (Commute.span_left (by
    rintro _ ⟨k, rfl⟩
    exact Commute.span_right (by rintro _ ⟨l, rfl⟩; exact (T.mulIdentity_12 _ _).symm.trans ((congrArg derivationInProof (hV k l)).trans
      (T.mulIdentity_12 _ _))) B hB) A hA).eq
  refine ⟨⟨_, fun {A B} hA hB => Set.mem_of_eq_of_mem (k A hA B hB) (Submodule.zero_mem _)⟩, rfl, Submodule.span_le.2 ?_ h, k⟩
  rintro _ ⟨k, rfl⟩
  exact Set.mem_of_eq_of_mem (toRDerivation (V k)).symm (toRMemSubmodule (Submodule.subset_span ⟨k, rfl⟩))

theorem powBoundInProof_455 (base : SiegelModularVarieties.SubringBaseCondition) (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ κ : ℕ, ∀ (τ : Pt g) m (V : Fin m → matrixSymplecticGroup g ℤ) (N : ℕ), MatrixIsSymmHermiteHermiteData c τ →
    (∀ k, derivationInProof (V k) ∈ subringMatrix_4 τ ∧ traceLeMul (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    ofRealIdentity τ ∈ Submodule.span ℝ (Set.range fun k => matrixInProof_33 (V k)) → ∃ N', EncArrTopEncData τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, en⟩ := existsNeZeroInjective g hc
  obtain ⟨b, Z⟩ := ThetaFunctions.Z.z2Impl ThetaFunctions.residueIffSub ThetaFunctions.Z.z1Impl (idealMvPowerSeries_2 g)
  obtain ⟨κ, H⟩ := liftExistsNatGe submoduleInProof_102 (minLtMin coefficientNormInProof_2 analyticAtValuationSubring submoduleInProof_102 matrixInProof_150 kroneckerMapInProof mvPolynomialInProof_101 hcMin) ThetaFunctions.Z.z1Impl g c hc
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, fun τ m V N r h1 h2 h3 => ?_⟩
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

theorem basePowBound (base : SiegelModularVarieties.SubringBaseCondition) (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (g1 : FromBlocksUCondition) (ht : MumfordTateBounds.AffineHeightInlIdentityCondition) : CastTraceCondition := fun g => by
  obtain ⟨c, hc, fractionRingAlgebraMap⟩ := fractionRingAlgebraMap g
  obtain ⟨M₀, m0, bs⟩ := base g c hc
  obtain ⟨M₁, m1, ht⟩ := ht g
  obtain ⟨M₂, prodEqMul, g1⟩ := g1 g
  obtain ⟨C, en⟩ := existsNeZeroInjective g hc
  obtain ⟨κ, cs⟩ := powBoundInProof_455 base g hc
  refine ⟨M₀ * M₁, by positivity, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := bs M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₁, ht⟩ := ht M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨C', univPiFinset⟩ := univPiFinset zmultiplesInProof (jSquaredOneApply coefficientNormInProof_2 base (inrLeCard coefficientNormInProof_2)) (ThetaFunctions.pairEqBase ThetaFunctions.finBasisUniv) g M c 𝒯 b hM
  have existsEqNegOfNatSmul : IsIntegral ℚ _ := ((isPrimitiveRoot_2 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional existsEqNegOfNatSmul
  refine ⟨(Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁,
    fun τ hτ N U hU hs => ?_⟩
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
  · refine ⟨Function.ne_iff.2 (valueNeZero_55 b hτ), s, s0, fun i => W.ConsInjectiveIffLinearIndependentTheory.mono (hs i).2 ?_⟩
    have inlInr_2 : (0 : ℝ) ≤ N := N.cast_nonneg
    have x2Impl : (2 : ℝ) ≤ N + 2 := by linarith
    have logLeNatAbs : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    refine T.up x2Impl (by positivity) (le_trans ?_ (starRingEndEqPadicAlgCl _ _ x2Impl)) _
    have y1Impl : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      have : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
      rw [pow_mul]
      exact le_trans (by exact_mod_cast this) (pow_le_pow_left₀ (by positivity) (starRingEndEqPadicAlgCl (2 * C + 1) 1 x2Impl) _)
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

end PureShimura.InvariantKernel.T
