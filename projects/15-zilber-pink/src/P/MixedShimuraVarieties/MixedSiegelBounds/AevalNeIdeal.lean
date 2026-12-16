import P.MumfordTateHeights.ThetaFunctions.PosSemidefIffDotProductMulVecTraceNeg
import P.MixedShimuraVarieties.MixedSiegelBounds.CutOutInWeight
import P.SiegelSubdomainBounds.MumfordTateBounds.PowBoundCardMembership

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MumfordTateBounds.T
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem traceIdentity_77 (h3 : SubmoduleFinrankCondition) (continuousLinearMapInProof : CoreConditionToRCondition) (mvPolynomialInProof : ThetaFunctions.submoduleMatrix_5) {σ} {τ₁ τ₁' : Pt g} {v} (m₁ : SrcTgtCoreConditionToRData σ τ₁ τ₁' v) {t : matrixSymplecticGroup g ℤ}
    (p : IntermediateFieldMatrixSubmoduleData ⊤ t τ₁) (hs : SubringIsHomogeneousOneData t) : ∃ t', SubringIsHomogeneousOneData t' ∧ IntermediateFieldMatrixSubmoduleData ⊤ t' τ₁' ∧ (t' * t').trace = (t * t).trace := by
  obtain ⟨v', -, hvImpl⟩ := (continuousLinearMapInProof g σ τ₁ τ₁' v m₁).1
  obtain ⟨t', -, dvdRflAlg⟩ := integralIdentityIdentity_2 continuousLinearMapInProof m₁ (p.2 _ p.1 rfl)
  have i1Impl : ∀ N, 0 < N → polynomialIdentity N (v' N) * polynomialIdentity N (v N) = 1 := fun N hN => by
    rw [← map_mul, matrixIff.1 (hvImpl N hN), map_one]
  have i2Impl := fun N hN => mul_eq_one_comm.1 (i1Impl N hN)
  have dvdRflMk := fun N hN => matrixIff.1 (dvdRflAlg N hN)
  simp only [map_mul] at dvdRflMk
  have ofNatCond : SupportMonomialCondition v' (mulEqDiagonal ⊤) (mulEqDiagonal ⊤) := fun N hN A _ => ⟨v' N * A * v N, trivial, matrixIff.2 (by
    simp only [map_mul, mul_assoc, i2Impl N hN, mul_one])⟩
  refine ⟨t', Matrix.ext fun i j => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (?_ : ((Int.natAbs _).succ : ℤ) ∣ _)
    (Nat.lt_succ_self _), ⟨trivial,
    fun A hA e => ?_⟩, sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (traceDivisibility (hvImpl _ (Nat.succ_pos _))
      (dvdRflAlg _ (Nat.succ_pos _)) (matrixIff.2 ?_)) (Nat.lt_succ_self _))⟩
  · generalize Int.natAbs _ = n
    obtain ⟨k, -, hk⟩ := m₁.mul _ n.succ_pos
    have tr : ∀ A : matrixSymplecticGroup g ℤ, polynomialIdentity n.succ Aᵀ = (polynomialIdentity n.succ A)ᵀ := fun _ => rfl
    have j0Impl := congrArg (polynomialIdentity n.succ) hs
    have j2Impl := i2Impl _ n.succ_pos
    have hValuationSubringGtPowerSeries := dvdRflMk _ n.succ_pos
    have hPowerSeriesGt := congrArg transpose j2Impl
    have gcdCondition_10 := congrArg transpose hValuationSubringGtPowerSeries
    rw [← sub_zero (_ + _)]
    refine matrixIff.2 ?_ i j
    simp only [matrixIff, map_mul, map_add, map_zsmul, map_zero, tr, transpose_mul, transpose_one] at hk j0Impl hPowerSeriesGt gcdCondition_10 ⊢
    generalize polynomialIdentity _ (v _) = a, polynomialIdentity _ (v' _) = a', polynomialIdentity _ t = s, polynomialIdentity _ t' = s', polynomialIdentity _ (J _ ℤ) = w at *
    have : aᵀ * (s'ᵀ * w + w * s') * a = 0 := by
      rw [mul_add, add_mul, ← mul_assoc, ← gcdCondition_10, ← mul_assoc, mul_assoc _ s', ← hValuationSubringGtPowerSeries, ← mul_assoc, hk, mul_assoc sᵀ,
        mul_assoc sᵀ, hk, mul_smul_comm, smul_mul_assoc, ← smul_add, j0Impl, smul_zero]
    rw [← mul_one (_ + _), ← one_mul (_ + _), ← j2Impl]
    nth_rw 1 [j2Impl, ← hPowerSeriesGt]
    rw [← mul_assoc, mul_assoc a'ᵀ, mul_assoc a'ᵀ, this, mul_zero, zero_mul]
  · obtain ⟨c, A', hc, e1⟩ := evalIff A
    refine ((subringMatrix_4 τ₁').smul_mem_iff hc).1 (e1 ▸ (mvPolynomialInProof (idealMvPowerSeries_2 g)).2 (subringMatrix_4 τ₁') A' fun N hN => ?_)
    obtain ⟨e, he, H⟩ := isOpenMemTarget h3 mvPolynomialInProof ⊤ t
    have hp := Nat.mul_pos he hN
    obtain ⟨B, hB, e2⟩ := ofNatCond _ hp A' trivial
    obtain ⟨A₀, n1, n2Impl, toNNRealSubmodule⟩ := H N B hB (by
      have e3Impl := congrArg (polynomialIdentity (e * N)) (injectiveInProof_6 (A := A' * t') (B := t' * A') (by
        rw [mulIdentity_12, mulIdentity_12, e1, smul_mul_assoc, mul_smul_comm, ‹A * _ = _›]))
      have j1Impl := i1Impl _ hp
      have j2Impl := i2Impl _ hp
      have hValuationSubringGtPowerSeries := dvdRflMk _ hp
      simp only [matrixIff, map_mul] at e2 e3Impl ⊢
      generalize polynomialIdentity (e * N) (v _) = a, polynomialIdentity (e * N) (v' _) = a', polynomialIdentity (e * N) t = s, polynomialIdentity (e * N) t' = s',
        polynomialIdentity (e * N) B = b, polynomialIdentity (e * N) A' = b' at *
      have f1 : b = a' * b' * a := by rw [e2, mul_assoc, j1Impl, mul_one]
      have f2 : s = a' * s' * a := by rw [mul_assoc, ← hValuationSubringGtPowerSeries, ← mul_assoc, j1Impl, one_mul]
      rw [f1, f2]
      linear_combination (norm := noncomm_ring) a' * (s' * j2Impl * b' - b' * j2Impl * s' - e3Impl) * a)
    obtain ⟨ψ, q1Impl, q2Impl⟩ := integralIdentityIdentity_2 continuousLinearMapInProof m₁ (p.2 _ n1 (by rw [← mulIdentity_12, n2Impl, mulIdentity_12]))
    refine ⟨ψ, q1Impl, matrixIff.2 ?_⟩
    have f1 := coreCondition_25 e2
    have f2 := coreCondition_25 (q2Impl _ hp)
    have f3Impl := coreCondition_25 (hvImpl _ hp)
    simp only [matrixIff, map_mul, map_one] at f1 f2 f3Impl toNNRealSubmodule
    rw [← one_mul (polynomialIdentity N A'), ← mul_eq_one_comm.1 f3Impl, mul_assoc, f1, toNNRealSubmodule, ← mul_assoc, f2, mul_assoc,
      mul_eq_one_comm.1 f3Impl, mul_one]
  · rw [map_mul, map_mul, ← mul_one (polynomialIdentity _ t'), ← i2Impl _ (Nat.succ_pos _), ← mul_assoc (polynomialIdentity _ t'),
      ← dvdRflMk _ (Nat.succ_pos _), ← mul_assoc, ← mul_assoc, i1Impl _ (Nat.succ_pos _), one_mul]

theorem matrixIff_18 {t : matrixSymplecticGroup g ℤ} : SubringIsHomogeneousOneData (matrixInProof_33 t) ↔ SubringIsHomogeneousOneData t := by
  rw [SubringIsHomogeneousOneData, SubringIsHomogeneousOneData, ← toRIdentity_7, ← oneApplyCastInjectiveEq, toRDerivation, show (matrixInProof_33 t)ᵀ = matrixInProof_33 tᵀ from rfl, ← mulIdentity_21, ← mulIdentity_21, ← Matrix.ext_iff,
    ← Matrix.ext_iff]
  exact forall₂_congr fun i j => by simp only [matrixInProof_33, Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply]; norm_cast

theorem matrixEqTrace_8 (A : matrixSymplecticGroup g ℤ) : (matrixInProof_33 A * matrixInProof_33 A).trace = (A * A).trace := by
  rw [← mulIdentity_21, ← toRDerivation, toREqTrace, derivationEqTrace, Rat.cast_intCast]

def aevalNeIdeal (t : matrixSymplecticGroup g ℚ) : Lie g := { Submodule.span ℚ {t} with
  lie_mem' := fun hx hy => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp }

theorem derivationInProof_88 {t : matrixSymplecticGroup g ℤ} {X : ℝ} (h : ∀ i j, |(t i j : ℝ)| ≤ X) : ThetaFunctions.MatrixDerivationCondition (mulEqDiagonal (aevalNeIdeal (derivationInProof t))) X :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self _, t, rfl, h⟩)

theorem cardSubMul (h1 : coefficientNormImpl) {W : matrixSymplecticGroup g ℝ} {τ : Pt g} (s : SubringIsHomogeneousOneData W) (f : SubIffCondition_2 W τ) {D b : ℝ} (hD : 1 ≤ D) {i j : idealMvPowerSeries_2 g}
    (k1Impl : ((D • single j i 1 - W) * ofRealIdentity τ).trace = 0) (k3 : ∀ a c, |W a c| ≤ b) :
    |ofRealIdentity τ i j| ≤ Fintype.card (idealMvPowerSeries_2 g) + Fintype.card (idealMvPowerSeries_2 g) * (Fintype.card (idealMvPowerSeries_2 g) * (b * b)) := by
  have k2Impl := submatrixLeTrace h1 s f
  rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, trace_single_mul, one_smul, smul_eq_mul, trace_mul_comm,
    sub_eq_zero] at k1Impl
  rw [← k1Impl, abs_mul, abs_of_pos (one_pos.trans_le hD)] at k2Impl
  have k4 : |(W * W).trace| ≤ Fintype.card (idealMvPowerSeries_2 g) * (Fintype.card (idealMvPowerSeries_2 g) * (b * b)) :=
    (Finset.abs_sum_le_sum_abs (fun a => (W * W) a a) Finset.univ).trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ =>
      MixedSiegelBounds.ProjectiveVarietiesImpl.spanLeCard_2 k3 k3 a a).trans_eq (nsmul_eq_mul _ _))
  linarith [le_mul_of_one_le_left (abs_nonneg (ofRealIdentity τ i j)) hD, neg_abs_le (W * W).trace, abs_nonneg (ofRealIdentity τ i j)]

theorem logBound_519 {R d N : ℕ} (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (h : d ≤ SiegelOptimalBounds.E 9 R) (h' : (N : ℝ) ≤ SiegelOptimalBounds.E 16 R) :
    (d * Real.log (3 * N) + 2 : ℝ) ^ R ≤ SiegelOptimalBounds.E 17 R := by
  refine le_trans (b := (d * (3 * N) + 2 : ℝ) ^ R) ?_
    (SiegelOptimalBounds.xLeAdd (k := 16) hR (by have := SiegelOptimalBounds.rBound 16 R; have := SiegelOptimalBounds.up (k := 16) h; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
  clear h h'
  have := Real.log_natCast_nonneg (3 * N)
  push_cast at this
  gcongr
  exact Real.log_le_self (by positivity)

variable (f : Frame)
include f

theorem polynomialIdentityBound_3 {M R : ℕ} (G : SiegelOptimalBounds.ValuationCondition g M R) : ∀ t : matrixSymplecticGroup g ℤ, ∀ τ ∈ pNeEval g, SubringIsHomogeneousOneData t → IntermediateFieldMatrixSubmoduleData ⊤ t τ → |(t * t).trace| ≤ R → ∃ (γ : submoduleAddSubmonoid g) (t' : matrixSymplecticGroup g ℤ),
      MatrixIsSymmHermiteHermiteData (1 / N.polynomialIdentity g) (arithmeticActionImpl γ.1 τ) ∧ SubringIsHomogeneousOneData t' ∧ IntermediateFieldMatrixSubmoduleData ⊤ t' (arithmeticActionImpl γ.1 τ) ∧ ∀ i j, |(t' i j : ℝ)| ≤ SiegelOptimalBounds.E 8 R := by
  obtain ⟨hR, hκ⟩ := SiegelOptimalBounds.containsSpecialLinearLeR G
  obtain ⟨c, -, -, polynomialEqMvPolynomial, c0, hcR, B, red, -⟩ := SiegelOptimalBounds.spanBoundLeExp G
  obtain ⟨c', hAevalEqDFunLike, c1, s4Impl⟩ := cardFactorial_3 g c c0 R hR hκ hcR
  obtain ⟨C, hCardEqPolynomialIdentity, cardGt⟩ := mulBoundInProof_200 (κ := idealMvPowerSeries_2 g) c1 (hR.E 2) (SiegelOptimalBounds.up (SiegelOptimalBounds.cardBound_14 hR hκ)) hAevalEqDFunLike
  rw [SiegelOptimalBounds.addIdentity_3] at hCardEqPolynomialIdentity
  rw [← polynomialEqMvPolynomial]
  · skip
    intro t τ h hs p hY
    obtain ⟨γ, r⟩ := red τ h
    have p' := arithmeticActionInProof_6 f.hL2 (γ := γ) (lieInProof_138 := ⊤) (fun _ => Iff.rfl) h p
    have s' : SubringIsHomogeneousOneData (matrixInProof_33 (γ.1 * t * γ⁻¹.1)) := by rw [mulIdentity_21, mulIdentity_21]; exact conjIdentity_2 γ (matrixIff_18.2 hs)
    refine ⟨γ, _, r, matrixIff_18.1 s', p', fun i j => (cardGt _ _ _ (-1) (R + 1) (s4Impl _ r).1 (by positivity) ?_ ?_ i j).trans
      (SiegelOptimalBounds.mulLeAdd_6 (k := 7) hR (SiegelOptimalBounds.castLeRBound hCardEqPolynomialIdentity) (by positivity) (by have := SiegelOptimalBounds.rBound 7 R; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))⟩
    · have := p'.2 _ trivial rfl
      rw [toRDerivation] at this
      rw [SubringIsHomogeneousOneData] at s'
      rw [matrixInProof_17, neg_one_smul]
      linear_combination (norm := noncomm_ring) -s' * ofRealIdentity (arithmeticActionImpl γ.1 τ) - J (Fin g) ℝ * this
    · rw [matrixEqTrace_8, mul_assoc, ← mul_assoc γ⁻¹.1, ← mul_assoc γ⁻¹.1, mulInvRoot, one_mul, ← mul_assoc, trace_mul_comm,
        ← mul_assoc, ← mul_assoc, mulInvRoot, one_mul]
      exact_mod_cast (by have := abs_le.1 hY; omega)

theorem subalgebraBound_22 {M R : ℕ} (G : SiegelOptimalBounds.ValuationCondition g M R) {t : matrixSymplecticGroup g ℤ} {τ : Pt g} (h : τ ∈ pNeEval g)
    (hs : SubringIsHomogeneousOneData t) (p : IntermediateFieldMatrixSubmoduleData ⊤ t τ) (hY : |(t * t).trace| ≤ R) :
    ∃ k, subalgebraInProof M k τ ∧ Module.finrank ℚ k ≤ SiegelOptimalBounds.E 9 R := by
  obtain ⟨hR, hκ⟩ := SiegelOptimalBounds.containsSpecialLinearLeR G
  obtain ⟨c, -, -, -, c0, hcR, B, red, -⟩ := SiegelOptimalBounds.spanBoundLeExp G
  have hM := G.maxIdentity.1
  have d1 := cardMembership.coefficientNormInProof_12 f.hL1Impl f.frameInProof_26 (cardMembership.hD1 f.hL1Impl)
  have liftExistsNatGe := leRfl_6 f.frameInProof_10 (cBoundImp f.hL1Impl f.frameInProof_10)
  have mv := polynomialIdentityBound_3 f G
  obtain ⟨S, S1, S2Impl⟩ := countImpl (SiegelOptimalBounds.E 8 R) (fun (d : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → ℤ) (q : Pt g) =>
    q ∈ pNeEval g ∧ IntermediateFieldMatrixSubmoduleData ⊤ (of fun i j => d (i, j)) q) fun d p q a b => by
      obtain ⟨𝔷, z1Impl, z2Impl⟩ := (f.frameInProof_5 g).2.2.2.1 {derivationInProof (of fun i j => d (i, j))}
      exact isUnitMulLeftCancelEq f.hL1Impl b.1 a.1 (mulIdentity_32 (fun A hA => b.2.2 A trivial ((z1Impl A).1 hA _ rfl))
        ((z2Impl _).2 fun B hB => hB ▸ a.2.2 _ trivial rfl))
  obtain ⟨C₄, hCardEqPolynomialIdentity_2, univPiFinset⟩ := univPiFinset_2 f.hL2 d1 (cardMembership.hF1Impl cardMembership.hcomapImpl) g M c _ B hM R hR G.le.1 G.le.2
  have z := isPrimitiveRoot_2 hM
  have existsEqNegOfNatSmul : IsIntegral ℚ _ := (z.isIntegral (by positivity)).tower_top
  obtain ⟨k, i1Impl, i2Impl⟩ := univPiFinset τ _ S (IntermediateField.adjoin.finiteDimensional existsEqNegOfNatSmul)
    (IntermediateField.mem_adjoin_simple_self _ _) fun σ _ => by
      obtain ⟨τ', u, m, -⟩ := G.overSpec σ τ h
      obtain ⟨t', a1, a2, a3⟩ := traceIdentity_77 f.hL3 f.frameInProof_31 (cardMembership.hK0 cardMembership.hR1) m p hs
      obtain ⟨γ, t'', r, -, b1Impl, b2Impl⟩ := mv t' τ' m.tgt a1 a2 (a3 ▸ hY)
      exact ⟨τ', u, γ, m, S2Impl (fun q => t'' q.1 q.2) _ (fun q => b2Impl _ _) ⟨r.1, b1Impl⟩⟩
  rw [IntermediateField.adjoin.finrank existsEqNegOfNatSmul, ← Polynomial.cyclotomic_eq_minpoly_rat z (by positivity),
    Polynomial.natDegree_cyclotomic] at i2Impl
  replace i2Impl := (i2Impl.trans (Nat.mul_le_mul (Nat.totient_le _) (Nat.mul_le_mul_left _ S1))).trans (SiegelOptimalBounds.polynomialIdentity_2 (k := 8) hR (by
    have := le_refl (SiegelOptimalBounds.E 8 R); have := SiegelOptimalBounds.cardLeMinpoly 8 G.le.1; have := SiegelOptimalBounds.up (k := 8) hCardEqPolynomialIdentity_2; have := SiegelOptimalBounds.up (k := 8) (SiegelOptimalBounds.cardBound_43 hR hκ); repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
  exact ⟨k, i1Impl, i2Impl⟩

theorem subalgebraBound_20 {M R : ℕ} (G : SiegelOptimalBounds.ValuationCondition g M R) (H : SiegelOptimalBounds.SubalgebraSubIffCondition_2 g M R) {t : matrixSymplecticGroup g ℤ} {τ : Pt g} (h : τ ∈ pNeEval g)
    (hs : SubringIsHomogeneousOneData t) (p : IntermediateFieldMatrixSubmoduleData ⊤ t τ) (hY : |(t * t).trace| ≤ R) :
    ∃ k, subalgebraInProof M k τ ∧ Module.finrank ℚ k ≤ SiegelOptimalBounds.E 9 R ∧ DerivationMvPolynomialCondition M k τ (SiegelOptimalBounds.E 17 R) := by
  obtain ⟨hR, hκ⟩ := SiegelOptimalBounds.containsSpecialLinearLeR G
  obtain ⟨c, -, -, polynomialEqMvPolynomial, c0, hcR, B, red, -⟩ := SiegelOptimalBounds.spanBoundLeExp G
  have hM := G.maxIdentity.1
  have d1 := cardMembership.coefficientNormInProof_12 f.hL1Impl f.frameInProof_26 (cardMembership.hD1 f.hL1Impl)
  have liftExistsNatGe := leRfl_6 f.frameInProof_10 (cBoundImp f.hL1Impl f.frameInProof_10)
  have mv := polynomialIdentityBound_3 f G
  rw [← polynomialEqMvPolynomial] at mv
  obtain ⟨k, i1Impl, i2Impl⟩ := subalgebraBound_22 f G h hs p hY
  refine ⟨k, i1Impl, i2Impl, ?_⟩
  obtain ⟨γ, t', r, b0Impl, b1Impl, b2Impl⟩ := mv t τ h hs p hY
  obtain ⟨κ, hFinrankEqBy_7, hWithReducible_9⟩ := liftExistsNatGe g c c0 R hR hκ hcR
  obtain ⟨a, hLeRflIdentity_8, cn⟩ := submoduleLePow_12 f.hL1Impl f.hL3 f.frameInProof_5 d1 cardMatrixCardMembership liftExistsNatGe c0 hR hκ hcR
  have m0 : derivationInProof t' ∈ aevalNeIdeal (derivationInProof t') := Submodule.mem_span_singleton_self _
  have sq : SubringIsHomogeneousOneData (derivationInProof t') := by
    have := congrArg derivationInProof b0Impl
    rwa [derivationIdentity_9, mulIdentity_12, mulIdentity_12, oneApplyCastInjectiveEq, show derivationInProof 0 = 0 from Matrix.map_zero _ Int.cast_zero] at this
  have n0 : SubSubmoduleCondition (aevalNeIdeal (derivationInProof t')) (arithmeticActionImpl γ.1 τ) := ⟨r.1, fun A hA => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    rw [SubringIsHomogeneousOneData, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, show _ = _ from sq, smul_zero],
    fun A hA => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    rw [b1Impl.2 _ trivial (by simp), sub_self]; exact zero_mem _⟩
  obtain ⟨X, x1, x2Impl⟩ := (hWithReducible_9 _ _ n0).2 _ (Nat.cast_nonneg _) (derivationInProof_88 b2Impl)
  obtain ⟨𝔶, D, y1Impl, y2, hRLeY, maxInProof, ofRealInv⟩ := cn _ _ X _ le_rfl r n0 x1
  obtain ⟨𝔷, N, z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts, connInProof⟩ := cn _ _ D _ le_rfl r y1Impl maxInProof
  have q := ((f.hL3 g).2.2 𝔶).2.1
  have differentiableOnIdentity : ∀ A ∈ 𝔷, ∀ B ∈ 𝔷, A * B = B * A := fun A hA => z2Impl A ((q A).1 (hRLeY _ (submoduleIffLinearMap z1Impl.2.1 (toRMemSubmodule hA)) fun B hB => by
    rw [← toRIdentity_2, ← toRIdentity_2, z2Impl B ((q B).1 (hRLeY _ (submoduleIffLinearMap n0.2.1 (toRMemSubmodule hB)) fun B' hB' => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hB
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hB'
      rw [← toRIdentity_2, ← toRIdentity_2, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a])) A hA]))
  have ad := powMemAddSubmonoid _ ((f.hL1Impl g).1 _ r.1).2.1 fun A hA => b1Impl.2 A trivial (y2 _ m0 A hA).symm
  have subgroupInProof_2 := cardMembership.subgroupInProof_13 f.hL2 f.frameInProof_20 g
  have i3Impl := ((subgroupInProof_2 γ τ).2 M c _ k B hM i1Impl).1
  replace x2Impl := x2Impl.trans (SiegelOptimalBounds.xLeAdd (k := 13) hR (by have := SiegelOptimalBounds.up (k := 13) (le_refl (SiegelOptimalBounds.E 8 R)); repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
  replace ofRealInv := ofRealInv.trans (SiegelOptimalBounds.xLeAdd (k := 14) hR (by repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
  replace connInProof := connInProof.trans (SiegelOptimalBounds.xLeAdd (k := 15) hR (by have := SiegelOptimalBounds.up (k := 15) hLeRflIdentity_8; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
  obtain ⟨hValuePos_3, s, s0, hs⟩ | ⟨𝔫, -, n1, n2Impl, toNNRealSubmodule, -⟩ := H _ k N i3Impl ⟨𝔷, ⟨⟨r.1, z1Impl.2.1, ad⟩, fun A hA B hB => by
    rw [differentiableOnIdentity A hA B hB, sub_self]; exact zero_mem _⟩, finCasesExacts⟩
  · refine arithmeticActionIdentity_2 f.hL2 γ h ▸ ((subgroupInProof_2 γ⁻¹ _).2 M c _ k B hM i3Impl).2 _ ⟨Nat.cast_nonneg _, s, s0, fun i =>
      ⟨(hs i).1, (hs i).2.1, fun σ => ((hs i).2.2 σ).trans (Real.exp_le_exp.2 (logBound_519 hR i2Impl connInProof))⟩⟩
  · have := toNNRealSubmodule.trans (((f.frameInProof_5 g).2.2.2.2 _ r.1).2 𝔷 ad)
    refine absurd (le_bot_iff.1 fun A hA => (Submodule.span_le (p := ⊥)).2 ?_ (n2Impl hA)) n1
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact sub_eq_zero.2 (differentiableOnIdentity x (this hx) y (this hy))

theorem wittVectorSingleLe {c : ℝ} (c0 : 0 < c) {R : ℕ} (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (hκ : g ≤ R) (hcR : c⁻¹ ≤ R) {𝔩 : Lie g} {τ : Pt g}
    (a3 : IntegralIdentityLogCondition 𝔩 τ) (r' : MatrixIsSymmHermiteHermiteData c τ) {D : ℕ} (e : MatrixSubmoduleCondition (mulEqDiagonal 𝔩) D) (e' : (D : ℝ) ≤ SiegelOptimalBounds.E 17 R)
    (p' : ∀ A ∈ 𝔩, ofRealIdentity τ * toR A = toR A * ofRealIdentity τ) (i j) : |ofRealIdentity τ i j| ≤ SiegelOptimalBounds.E 21 R := by
  obtain ⟨u, u1, primrecGtUnpair⟩ := cBoundImp f.hL1Impl f.frameInProof_10 g c R hR hκ c0 hcR 𝔩 _ D r' ((f.frameInProof_16 g _).2.1 _ a3).1 e
  obtain ⟨wittVector, u4⟩ := primrecGtUnpair (single j i 1)
  have k1Impl := traceEqZero_4 (Z := toR _) (fun A hA => by rw [← toRIdentity_2, toREqTrace, u4 A hA, Rat.cast_zero]) a3.2.2
  have k3 : ∀ a b, |toR (derivationInProof (eNNRealIdentity u (single j i 1))) a b| ≤ SiegelOptimalBounds.E 12 R * D ^ 2 := fun a b => by
    rw [toRDerivation, matrixInProof_33, Matrix.map_apply]; rw [show eNNRealIdentity u (single j i 1) a b = _ from singleEqMatrix u (a, b) (j, i)]; exact u1 _ _
  rw [toRIdentity_5, toRIdentity_3, Rat.cast_natCast, show toR (derivationInProof (single j i 1)) = single j i 1 by
    ext; simp only [toR, derivationInProof, Matrix.map_apply, single, of_apply]; split_ifs <;> simp] at k1Impl
  refine (cardSubMul f.hL1Impl (submoduleIffLinearMap a3.2.1 (toRMemSubmodule wittVector)) ⟨r'.1, p' _ wittVector⟩
    (Nat.one_le_cast.2 e.1) k1Impl k3).trans (SiegelOptimalBounds.xLeAdd (k := 20) hR ?_)
  replace e' := SiegelOptimalBounds.castLeRBound (k := 20) e'
  have hCardEqPolynomialIdentity_2 := SiegelOptimalBounds.up (k := 20) (le_refl (SiegelOptimalBounds.E 12 R))
  have io := SiegelOptimalBounds.up (k := 20) (SiegelOptimalBounds.cardBound_14 hR hκ)
  clear * - e' hCardEqPolynomialIdentity_2 io
  generalize SiegelOptimalBounds.E 12 R = x, SiegelOptimalBounds.E 20 R = y, Fintype.card (idealMvPowerSeries_2 g) = z at *
  repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound

theorem algebraMapIdentity {c : ℝ} (c0 : 0 < c) {R : ℕ} (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (hκ : g ≤ R) (hcR : c⁻¹ ≤ R) {𝔥 : Lie g} {τ : Pt g}
    (h : IntegralIdentityLogCondition 𝔥 τ) (r : MatrixIsSymmHermiteHermiteData c τ) (smImpl : ThetaFunctions.MatrixDerivationCondition (mulEqDiagonal 𝔥) R) : ∃ τ₁, IntegralIdentityLogCondition 𝔥 τ₁ ∧ ∀ γ : submoduleAddSubmonoid g,
      MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ₁) → ∀ i j, |ofRealIdentity (arithmeticActionImpl γ.1 τ₁) i j| ≤ SiegelOptimalBounds.E 21 R := by
  have liftInProof_8 := cBoundImp f.hL1Impl f.frameInProof_10 g c R hR hκ c0 hcR
  obtain ⟨κ, hAevalEqDFunLike, liftExistsNatGe⟩ := leRfl_6 f.frameInProof_10 (cBoundImp f.hL1Impl f.frameInProof_10) g c c0 R hR hκ hcR
  obtain ⟨b, hCardEqPolynomialIdentity, Z⟩ := cardMatrixCardMembership (idealMvPowerSeries_2 g) _ (hR.E 1) (SiegelOptimalBounds.cardBound_14 hR hκ)
  rw [SiegelOptimalBounds.addIdentity_3] at hCardEqPolynomialIdentity
  have hCardEqPolynomialIdentity_2 := le_refl (SiegelOptimalBounds.E 12 R)
  have n := ((f.frameInProof_16 g τ).2.1 𝔥 h).1
  obtain ⟨N, d, d'⟩ := (liftExistsNatGe 𝔥 τ n).2 _ (Nat.cast_nonneg _) smImpl
  replace d' := d'.trans (SiegelOptimalBounds.xLeAdd (k := 13) hR (by have := SiegelOptimalBounds.rBound 13 R; clear * - this hAevalEqDFunLike; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
  obtain ⟨v, v1, v2⟩ := liftInProof_8 𝔥 τ N r n d
  obtain ⟨τ₁, w, p⟩ := linearIndependentIff f.hL1Impl f.hL3 f.frameInProof_10 f.frameInProof_14 f.frameInProof_24 f.frameInProof_29 f.frameInProof_13 g 𝔥 τ N _ n d.1 (v2 _).1 (v2 _).2
  have ht : ∀ i j, |((eNNRealIdentity v (J (Fin g) ℤ) i j : ℤ) : ℝ)| ≤ SiegelOptimalBounds.E 15 R := fun i j => by
    rw [eNNRealIdentity, of_apply, Int.cast_sum]
    simp only [Int.cast_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (SiegelOptimalBounds.E 12 R * N ^ 2 : ℝ) fun q _ =>
      (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) ?_).trans (v1 (i, j) q))).trans ?_)
    · obtain ⟨i | i, j | j⟩ := q <;> simp [J, one_apply] <;> split_ifs <;> simp
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact SiegelOptimalBounds.xLeAdd (k := 14) hR (by clear * - d' hCardEqPolynomialIdentity_2 hR hκ; have := SiegelOptimalBounds.up (k := 14) hCardEqPolynomialIdentity_2; have := SiegelOptimalBounds.up (k := 14) (SiegelOptimalBounds.cardBound_43 hR hκ); repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)
  generalize eNNRealIdentity v (J (Fin g) ℤ) = t at p ht
  obtain ⟨𝔷, z1Impl, z2Impl⟩ := (f.frameInProof_5 g).2.2.2.1 (mulEqDiagonal (aevalNeIdeal (derivationInProof t)))
  have m0 : derivationInProof t ∈ aevalNeIdeal (derivationInProof t) := Submodule.mem_span_singleton_self _
  have a1 : ofRealIdentity τ₁ ∈ submoduleInProof_2 𝔥 := sub_add_cancel (ofRealIdentity τ₁) (ofRealIdentity τ) ▸ add_mem w.2 h.2.2
  have a2 : IntegralIdentityLogCondition (𝔥 ⊓ 𝔷) τ₁ := ⟨w.1, fun A hA => h.2.1 A hA.1, (submoduleIdentity_4 f.frameInProof_5 _ _).ge ⟨a1, (z2Impl _).2 fun B hB => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hB
    exact p.2 _ (𝔥.smul_mem a p.1) (by simp)⟩⟩
  have s1 : ThetaFunctions.MatrixDerivationCondition (mulEqDiagonal 𝔷) ((SiegelOptimalBounds.E 15 R + 2) ^ b) := by
    convert ((Z _ (Nat.cast_nonneg (SiegelOptimalBounds.E 15 R))).2.2 (aevalNeIdeal (derivationInProof t)).toSubmodule ⊥ (derivationInProof_88 ht)
      fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (z1Impl A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have s2 : (SiegelOptimalBounds.E 15 R + 2 : ℝ) ^ b ≤ SiegelOptimalBounds.E 16 R :=
    SiegelOptimalBounds.xLeAdd (k := 15) hR (by clear * - hCardEqPolynomialIdentity; have := le_refl (SiegelOptimalBounds.E 15 R); have := SiegelOptimalBounds.up (k := 15) hCardEqPolynomialIdentity; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)
  have s3Impl := ((Z _ (Nat.cast_nonneg (SiegelOptimalBounds.E 16 R))).2.2 𝔥.toSubmodule 𝔷.toSubmodule
    ((Z _ R.cast_nonneg).1 _ _ (Nat.cast_le.2 (SiegelOptimalBounds.rBound 16 R)) smImpl)
    ((Z _ (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) _)).1 _ _ s2 s1)).2.1
  obtain ⟨D, e, e'⟩ := (liftExistsNatGe _ τ₁ ((f.frameInProof_16 g τ₁).2.1 _ a2).1).2 _
    (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) _) s3Impl
  replace e' := e'.trans (SiegelOptimalBounds.xLeAdd (k := 16) hR (by clear * - hAevalEqDFunLike hCardEqPolynomialIdentity; have := le_refl (SiegelOptimalBounds.E 16 R); have := SiegelOptimalBounds.up (k := 16) hAevalEqDFunLike; have := SiegelOptimalBounds.up (k := 16) hCardEqPolynomialIdentity; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
  refine ⟨τ₁, ⟨w.1, h.2.1, a1⟩, fun γ r' i j => ?_⟩
  obtain ⟨b1Impl, -, b2Impl⟩ := f.frameInProof_20 g _ ((f.hL2 g).2.1 γ).1
  obtain ⟨𝔩, cjImpl⟩ := b1Impl (𝔥 ⊓ 𝔷)
  have a3 := ((b2Impl _ _ cjImpl).2.2 τ₁ w.1).2.2.1 a2
  rw [← (f.hL2 g).1] at a3
  have z0 : derivationInProof (0 : matrixSymplecticGroup g ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have p' := (arithmeticActionInProof_6 f.hL2 cjImpl (t := 0) w.1 ⟨z0 ▸ zero_mem _, fun A hA _ => p.2 A hA.1 ((z1Impl A).1 hA.2 _ m0)⟩).2
  exact wittVectorSingleLe f c0 hR hκ hcR a3 r' ((b2Impl _ _ cjImpl).2.1 γ rfl D e) e' (fun A hA => p' A hA (by
    rw [mul_zero, zero_mul, z0, mul_zero, zero_mul])) i j

end SiegelModularVarieties.MumfordTateBounds.T
