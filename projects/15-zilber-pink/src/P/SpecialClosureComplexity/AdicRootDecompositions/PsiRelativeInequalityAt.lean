import P.SpecialClosureComplexity.AdicCongruenceSubgroups.PsiSl
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.RootSetMapsToSlTheory
open Matrix Finset NumberField IntermediateField Polynomial DivisorsPrimePowOneMemDivisorsTheory ProdFilterNotMulProdFilterMemPrimeTheory ToValInvZpowTheory TendstoImplicitFunctionOfProdTheory
open Module (finrank)
open E (snocLast)
open SpecialClosureComplexity (EvalElimCondition)
open InvariantKernel (matrixInProof_8)
set_option maxHeartbeats 800000 in
theorem psiRelativeInequalityAt [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.SizedImpl Dt] [SizedSubringUnivDescPochhammerClass] (cardEqNatDegree : PureShimura.AdicIndexBounds.T.PolynomialIsIntegralCondition) (vEqZero_5 : PureShimura.AdicIndexBounds.T.MatrixSubringCondition_8) (psi : PureShimura.AdicIndexBounds.T.RangeAlgebraMapCondition) (mvPolynomialInProof_5 : PureShimura.AdicIndexBounds.T.MatrixTopCondition) (valuationBound_5 : PureShimura.AdicIndexBounds.T.IntermediateFieldIsAlgClosed) (pl : MatrixSubalgebraCondition) : PureShimura.AdicIndexBounds.T.LieFullCondition := by
  intro D D' sD
  obtain ⟨c₁, cardEqNatDegree⟩ := cardEqNatDegree D sD
  obtain ⟨c₂, vEqZero_5⟩ := vEqZero_5 D
  obtain ⟨c₃, H₀, F₀, g₀, f₀, t₀, psi⟩ := psi D D'
  have i₀ := PureShimuraBounds.T.RelativeInequalityAt.differentiableOnGtEval g₀.1
  have i₁ := PureShimuraBounds.T.RelativeInequalityAt.differentiableOnGtEval subgroupInProof_72.1
  obtain ⟨c₄, mvPolynomialInProof_5⟩ := mvPolynomialInProof_5
  obtain ⟨d, hd⟩ : ∃ d, d = (D.n + 1) ^ D.n := ⟨_, rfl⟩
  have hRelativeInequalityAtIdentity_17 := PureShimuraBounds.T.RelativeInequalityAt.differentiableOnGtEval hd.le
  obtain ⟨d', hd'⟩ : ∃ x, x = d * finrank ℚ ℚ⟮Complex.I⟯ * finrank ℚ F₀ := ⟨_, rfl⟩
  have hRelativeInequalityAtIdentity_14 := PureShimuraBounds.T.RelativeInequalityAt.differentiableOnGtEval hd'.le
  refine ⟨D.n + D'.n + 2 + d' * d + d' * c₄, fun c hc f => ?_⟩
  obtain ⟨H', F', g', f', hf, t', mvPolynomialInProof_5⟩ := mvPolynomialInProof_5 f
  have i₂ := PureShimuraBounds.T.RelativeInequalityAt.differentiableOnGtEval g'.1
  have := adjoin.finiteDimensional (K := ℚ) isIntegralInProof_73.tower_top
  obtain ⟨H, hIntegrableOnIdentity, -, hH⟩ : ∃ H, H ≤ 5 * (H₀ * H' + (H₀ + H')) + (5 + (H₀ * H' + (H₀ + H'))) ∧ subgroupInProof_3 H _ :=
    ⟨_, le_rfl, subgroupInProof_72.submoduleEqTop (g₀.submoduleEqTop g')⟩
  replace hIntegrableOnIdentity := PureShimuraBounds.T.RelativeInequalityAt.differentiableOnGtEval hIntegrableOnIdentity
  obtain ⟨diagonalInProof_6, valuationBound_5⟩ := valuationBound_5 (d' * finrank ℚ F')
  obtain ⟨k, hk⟩ : ∃ x, x = (2 * c).factorial * (isKillingDistinct D.L ℤ).det.natAbs := ⟨_, rfl⟩
  have hRelativeInequalityAtIdentity_2 := PureShimuraBounds.T.RelativeInequalityAt.differentiableOnGtEval hk.le
  obtain ⟨k', hk'⟩ : ∃ x, x = (2 * c).factorial * (isKillingDistinct D'.L ℤ).det.natAbs := ⟨_, rfl⟩
  have hRelativeInequalityAtIdentity_15 := PureShimuraBounds.T.RelativeInequalityAt.differentiableOnGtEval hk'.le
  obtain ⟨a₁, h₁⟩ : ∃ x, x = (c₁ + (H + 2) + 1) * diagonalInProof_6 := ⟨_, rfl⟩
  have hRelativeInequalityAtIdentity_6 := PureShimuraBounds.T.RelativeInequalityAt.differentiableOnGtEval h₁.le
  obtain ⟨a₂, h₂⟩ : ∃ x, x = c₁ + (c₁ + 1 + 1) * c₂ + (c₃ + 3) + k + k' + 5 + (a₁ + a₁ + 1) := ⟨_, rfl⟩
  have hRelativeInequalityAtIdentity_13 := PureShimuraBounds.T.RelativeInequalityAt.differentiableOnGtEval h₂.le
  refine ⟨(d' + 1) * finrank ℚ F', a₂ * 11, fun P => ?_⟩
  by_cases hP : P.natDegree ≤ D.n
  swap
  · exact ⟨F', ⟨⟩, Nat.le_mul_of_pos_left _ d'.succ_pos, hf, fun y U t E x 𝔱 δ e h =>
      let ⟨_, _, _, _, o, _⟩ := cardEqNatDegree y U t E x 𝔱 δ h; (hP (e ▸ o)).elim⟩
  obtain ⟨mvPolynomialPowerSeries, toLocInProof_2⟩ := finiteDimensionalLePow hP
  obtain ⟨L, hL⟩ : ∃ L : snocLast, L = adjoin ℚ (P.rootSet ℂ) ⊔ ℚ⟮Complex.I⟯ ⊔ F₀ := ⟨_, rfl⟩
  have fL : FiniteDimensional ℚ L := hL ▸ inferInstance
  have continuousLinearMapProj_2 : finrank ℚ L ≤ d' := hL ▸ hd' ▸ (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ ((finrank_sup_le _ _).trans
    (Nat.mul_le_mul_right _ (hd ▸ toLocInProof_2))))
  have fr : FiniteDimensional ℚ ↥(L ⊓ existsEncArr) := .of_injective (inclusion inf_le_left).toLinearMap (inclusion_injective inf_le_left)
  have hFinrankSupLeIdentity := (finrank_sup_le L F').trans (Nat.mul_le_mul_right _ continuousLinearMapProj_2)
  have hSupLeSupRightIdentity : L ⊓ existsEncArr ⊔ F' ≤ L ⊔ F' := sup_le_sup_right inf_le_left _
  have hAbsNormMulFinprodFinitePlaceEqOne : NumberField ↥(L ⊓ existsEncArr ⊔ F') := ⟨⟩
  have hNumberFieldIdentity_3 : NumberField ↥(L ⊔ F') := ⟨⟩
  have idealInProof_5 : NumberField ↥(L ⊔ (L ⊓ existsEncArr ⊔ F')) := ⟨⟩
  refine ⟨L ⊓ existsEncArr ⊔ F', hAbsNormMulFinprodFinitePlaceEqOne, ((finrank_le_of_le_right hSupLeSupRightIdentity).trans hFinrankSupLeIdentity).trans (Nat.mul_le_mul_right _ d'.le_succ),
    hf.trans (finrank_le_of_le_right le_sup_right), fun y U t E x 𝔱 δ ePImpl tr => ?_⟩
  subst ePImpl
  obtain ⟨R, q₁, b₁, rtImpl, -, hχ⟩ := cardEqNatDegree y U t E x 𝔱 δ tr
  have memOfValuationLeOne : adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ≤ L := hL ▸ le_sup_left.trans le_sup_left
  have addSubmonoidInProof_2 : ∀ (K : snocLast) [NumberField K], K ≤ L ⊔ F' → (discr K).natAbs ≤ (E + 2) ^ a₁ := fun K _ l =>
    (valuationBound_5 _ K {z ∈ L ⊔ F' | IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ (q₁ + H : ℕ)} _ hFinrankSupLeIdentity (le_antisymm (by
      have e : L ⊔ F' = adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ⊔ (ℚ⟮Complex.I⟯ ⊔ (F₀ ⊔ F')) := by rw [hL, sup_assoc, sup_assoc]
      refine e.trans_le (sup_le (adjoin_le_iff.2 fun χ m => ?_) (hH.trans (adjoin.mono _ _ _ fun z m =>
        ⟨(le_sup_right.trans e.ge) m.1, m.2.1, fun σ => (m.2.2 σ).trans (Nat.cast_le.2 (by omega))⟩)))
      rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 rtImpl.pt.2.1.ne') χ]
      refine mul_mem (inv_mem (_root_.natCast_mem _ _)) (subset_adjoin _ _ ⟨mul_mem (_root_.natCast_mem _ _) ((memOfValuationLeOne.trans le_sup_left)
        (subset_adjoin _ _ m)), (hχ χ m).1, fun σ => ?_⟩)
      rw [map_mul, map_natCast, norm_mul, (hχ (σ χ) (rootSet_mapsTo σ.toRingHom.toRatAlgHom m)).2, mul_one, Complex.norm_natCast]
      exact Nat.cast_le.2 (by omega)) (adjoin_le_iff.2 fun z m => m.1)) l fun z m => m.2).trans
        (h₁ ▸ derivIdealSheafIterate_pow_le ((add_assoc q₁ H 2).trans_le (addLePow_3 (W := E + 2) (by omega) b₁ (addBound_15 (by omega) (H + 2)))) _)
  refine ⟨(addSubmonoidInProof_2 _ hSupLeSupRightIdentity).trans (Nat.pow_le_pow_right (by omega) (by omega)), fun y' U' B β e e' ψ p p' x' divisorsInProof_3 δ' N gp ex ⟨M', m', hAddEqCastLe⟩
    mapDomainEqDegree pp hMulEqSubEqZero c3Impl ⟨g, g1, g0Impl, j, grImpl⟩ lamGt_3 ⟨g', subalgebraCoreCondition, mInProof_2, j', hClsIdentity⟩ ir hN => ?_⟩
  obtain ⟨R', q₂, b₂, valuePosCastPosEq, kLeFinrank, -⟩ := cardEqNatDegree y U t E x' divisorsInProof_3 δ' lamGt_3
  obtain ⟨sl, eL, mvPolynomialSubring, ε, μ, w, q₃, b₃, detBound⟩ := vEqZero_5 y U t B E q₁ e x 𝔱 δ R _ gp mapDomainEqDegree.fac.1 tr rtImpl
  obtain ⟨sl', -, -, _, _, _, _, -, hSlFac⟩ := vEqZero_5 y U t B E q₂ e x' divisorsInProof_3 δ' R' _ gp mapDomainEqDegree.fac.1 lamGt_3 valuePosCastPosEq
  obtain ⟨M, m, totalDegreeIffEval⟩ := gp.evalInProof_2.2
  obtain ⟨psImpl, hPowEqMapPow_2, primrecGtEncode⟩ := psi y y' U U' β e e' ψ M M' gp.evalInProof_2.1.1 ex.1 mapDomainEqDegree totalDegreeIffEval hAddEqCastLe
  obtain ⟨c0, subringInProof_18, hSubring_10⟩ := primrecGtEncode _ R sl
  obtain ⟨l, hl⟩ : ∃ l, l = [q₁, q₂, q₃, c₃ * M ^ 2, c₃ * M' ^ 2 * g, c₃ * M' ^ 2 * g', k, k', 5, p * p',
    (discr ↥(L ⊓ existsEncArr ⊔ F')).natAbs + (discr ↥(L ⊔ (L ⊓ existsEncArr ⊔ F'))).natAbs] := ⟨_, rfl⟩
  have mvPolynomialIff : ∀ D : Dt, 0 < (2 * c).factorial * (isKillingDistinct D.L ℤ).det.natAbs := fun D => mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2
    fun z => PureShimura.L.detNeZero (R := ℚ) D.mem (by rw [← WeilRestrictionEmbeddings.aevalMatrixEq (Int.castRingHom ℚ), ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero]))
  have q0 : 0 < l.prod := List.prod_pos (by
    have := totalDegreeIffEval.1
    have := hAddEqCastLe.1
    simp only [hl, List.forall_mem_cons]
    exact ⟨rtImpl.pt.2.1, valuePosCastPosEq.pt.2.1, detBound.ww.2.2.2.1, by positivity, by positivity, by positivity, hk ▸ mvPolynomialIff D, hk' ▸ mvPolynomialIff D', by omega,
      mul_pos pp.pos hMulEqSubEqZero.pos, Nat.add_pos_left (Int.natAbs_pos.2 (discr_ne_zero _)) _, by simp⟩)
  have natDegreeBound : ∀ a ∈ l, a ∣ l.prod := fun a => List.dvd_prod
  generalize hq : l.prod = q at q0 natDegreeBound
  simp only [hl, List.forall_mem_cons] at natDegreeBound
  obtain ⟨v1, v2, v3, gLePow, isDedekindDomainHeightOneSpectrum, v6, hCardEqCardFin, hAlgebraMapIdentity_21, hResidue, v10, coreInProof_22, -⟩ := natDegreeBound
  have algebraMapInProof : Lie.FiniteDimensionalStarCondition L := hL ▸ lieInProof_20 (lieInProof_62 rtImpl.pt.2.2) ⟨f₀, t₀⟩
  have eK : IntegralBoundLieCondition (L ⊓ existsEncArr) e := fun a b => ⟨memOfValuationLeOne (eL a b), congrFun₂ mvPolynomialSubring a b⟩
  have iK : ∀ {a b : Type} (A : Matrix a b ℂ), (∀ σ : ℂ ≃+* ℂ, ValuationAlgebraMapCondition F₀ σ (.refl ℂ) → e.map σ = e → A.map σ = A) →
      IntegralBoundLieCondition (L ⊓ (L ⊓ existsEncArr ⊔ F')) A := fun A h a b => (le_inf inf_le_left le_sup_left : L ⊓ existsEncArr ≤ L ⊓ (L ⊓ existsEncArr ⊔ F')) (zMemF fun σ elimMono => congrFun₂ (h σ (fun z o => elimMono z
    ⟨(hL ▸ le_sup_right : F₀ ≤ L) o, (t₀ z o σ).2⟩) (ext fun a b => elimMono _ (eK a b))) a b)
  have hMulIdentity_169 : ∀ σ : ℂ ≃+* ℂ, e.map σ = e → ε * ε.map σ = ε := fun σ o => by
    obtain ⟨z, hz⟩ := detBound.fa.2.2.2 _ (WeilRestrictionEmbeddings.aevalGtEval σ detBound.fa.2.2.1)
    have := congrArg (· * e) hz
    simp only [mul_assoc, smul_mul_assoc, show ε.map σ * e = e by rw [← o, ← Matrix.map_mul, detBound.fa.2.1], detBound.fa.2.1] at this
    rw [hz, ← smul_left_injective ℂ (fun z => detBound.mu.2.2.2.1 (by rw [z, zero_mulVec])) ((one_smul _ _).trans this), one_smul]
  have pi : ∀ (T : Submodule ℂ _) (R : MemLineSpanInclData D.L T) i, R.π i * R.π i = R.π i := fun T R i => WeilRestrictionEmbeddings.aEqB_2 fun y => by
    obtain ⟨s, o⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
    rw [← mulVec_mulVec, ← o, mulVec_smul, (R.continuousLinearMapProj i).2.1]
  refine ⟨q, hq ▸ (List.prod_le_pow_card l ((B + E + p + p' + 2) ^ a₂) ?_).trans_eq (by rw [hl, pow_mul]; rfl),
    ⟨⟨δ, δ', R, R', L, _, ε, μ, w, (3 + 4 * Complex.I) / 5, ⟨sD, gp.evalInProof_2.1.1, mapDomainEqDegree, pp, hMulEqSubEqZero, c3Impl, v10, ir, hN⟩,
    ⟨⟨⟨rtImpl.pt.1, q0, algebraMapInProof⟩, fun i => let ⟨a, b, c, d, e⟩ := rtImpl.pr i; ⟨a, xMemZmultiples b v1, fun x y => memOfValuationLeOne (c x y), fun x => memOfValuationLeOne (d x), e⟩,
      fun c a m z => ⟨(rtImpl.grImpl c a m z).1, fun j => memOfValuationLeOne ((rtImpl.grImpl c a m z).2 j)⟩⟩, ⟨⟨valuePosCastPosEq.pt.1, q0, valuePosCastPosEq.pt.2.2⟩, fun i =>
      ⟨(valuePosCastPosEq.pr i).1, xMemZmultiples (valuePosCastPosEq.pr i).2.1 v2, (valuePosCastPosEq.pr i).2.2⟩, valuePosCastPosEq.grImpl⟩, (finrank_sup_le _ _).trans
        ((Nat.mul_le_mul continuousLinearMapProj_2 (hd ▸ (finiteDimensionalLePow kLeFinrank).2)).trans (by omega))⟩,
    ⟨⟨detBound.fa, detBound.mu, let ⟨a, b, c, _, e, f, g⟩ := detBound.ww; ⟨a, b, c, q0, xMemZmultiples e v3, xMemZmultiples f v3, g⟩⟩, hSlFac.mu.2.2.2.2.2, psImpl, sl, sl',
      xMemZmultiples subringInProof_18 gLePow⟩, fun v o => ?_, ⟨⟨inferInstance, fun z m σ => ⟨supLeComapMem (L := L ⊓ existsEncArr) (σ := σ) (fun z m => ⟨(algebraMapInProof.2.2 σ z m.1).1,
        (algebraMapInProof.2.2 σ z m.1).2.symm.trans (congrArg σ m.2)⟩) (fun z m => (t' z m σ).1) z m,
      sup_le (c := existsEncArr) inf_le_right (fun z m => (t' z m σ).2) m⟩⟩, fun z m o => (le_sup_left : L ⊓ existsEncArr ≤ _) ⟨m, o⟩, iK e fun _ _ => id,
      iK ε fun σ _ o => ?_, iK ψ hPowEqMapPow_2, fun l v => ?_, hAbsNormMulFinprodFinitePlaceEqOne, idealInProof_5, Nat.le_of_dvd q0 coreInProof_22⟩, ?_, by
        simp only [star_div₀, star_add, star_mul', star_ofNat, Complex.star_def, Complex.conj_I]
        linear_combination (-16 / 25) * Complex.I_mul_I, ?_, fun _ o _ => powNeOne_2 o⟩⟩⟩
  · obtain ⟨W, hW⟩ : ∃ W, W = B + E + p + p' + 2 := ⟨_, rfl⟩
    have IsOpenConvexCondition : 2 ≤ W := by omega
    have up : ∀ {x a}, x ≤ W ^ a → a ≤ a₂ → x ≤ W ^ a₂ := fun h o => h.trans (Nat.pow_le_pow_right (by omega) o)
    have subInProof_14 : ∀ {x a}, x ≤ (E + 2) ^ a → x ≤ W ^ a := fun h => h.trans (Nat.pow_le_pow_left (by omega) _)
    have wittVector : ∀ {x y}, x ≤ W → y ≤ W → c₃ * x ^ 2 * y ≤ W ^ a₂ := fun h o => up (a := c₃ + 2 + 1) (by
      rw [pow_succ W, pow_add W]; exact Nat.mul_le_mul (Nat.mul_le_mul (addBound_15 IsOpenConvexCondition _) (Nat.pow_le_pow_left h 2)) o) (by omega)
    simp only [hl, List.forall_mem_cons, ← hW]
    exact ⟨up (subInProof_14 b₁) (by omega), up (subInProof_14 b₂) (by omega), up (b₃.trans (derivIdealSheafIterate_pow_le ((by omega : B + q₁ + 2 ≤ q₁ + W).trans
      (addLePow_3 IsOpenConvexCondition (subInProof_14 b₁) (pow_one W).ge)) _)) (by omega), mul_one (c₃ * _) ▸ wittVector (by omega) (by omega), wittVector (by omega) (by omega),
      wittVector (by omega) (by omega), up (addBound_15 IsOpenConvexCondition _) (by omega), up (addBound_15 IsOpenConvexCondition _) (by omega), up (addBound_15 IsOpenConvexCondition _) (by omega),
      up (a := 2) ((Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq W).symm) (by omega), up (addLePow_3 IsOpenConvexCondition (subInProof_14 (addSubmonoidInProof_2 _ hSupLeSupRightIdentity))
        (subInProof_14 (addSubmonoidInProof_2 _ (sup_le le_sup_left hSupLeSupRightIdentity)))) (by omega), by simp⟩
  · have n1 : ∀ a : ℕ, v.ν a ≤ 1 := fun a => (pl 2).2.1 v _ (isIntegral_natCast a)
    replace o : v.ν p * v.ν p' = 1 := (map_mul _ _ _).symm.trans o
    exact ⟨⟨factorialDet pl v D q0 (by omega) (hk ▸ hCardEqCardFin), factorialDet pl v D' q0 (by omega) (hk' ▸ hAlgebraMapIdentity_21)⟩, ⟨psImpl, sl, sl'⟩,
      matrixInProof_180 v pl q0 (.refl ℂ) (xMemZmultiples subringInProof_18 gLePow), matrixInProof_180 v pl q0 (.refl ℂ) (xMemZmultiples hSubring_10 ((dvd_mul_right _ _).trans isDedekindDomainHeightOneSpectrum)),
      fun i => matrixInProof_180 v pl q0 (.refl ℂ) (xMemZmultiples (rtImpl.pr i).2.1 v1), fun i => matrixInProof_180 v pl q0 (.refl ℂ) (xMemZmultiples (valuePosCastPosEq.pr i).2.1 v2),
      fun i => valuationLtOne pl v q0 isDedekindDomainHeightOneSpectrum ((n1 p).antisymm (o.ge.trans (mul_le_of_le_one_right (v.ν.nonneg _) (n1 p')))) psImpl.2.1.1 psImpl.2.2.2.1 hSubring_10
        (grImpl _ (rtImpl.pr i).1 (pi _ R i)), fun i => valuationLtOne pl v q0 v6 ((n1 p').antisymm (o.ge.trans (mul_le_of_le_one_left (v.ν.nonneg _)
          (n1 p)))) psImpl.2.1.1 psImpl.2.2.2.1 hSubring_10 (hClsIdentity _ (valuePosCastPosEq.pr i).1 (pi _ R' i))⟩
  · have := congrArg (·.map σ) (hMulIdentity_169 σ.symm (ext fun a b => σ.symm_apply_eq.2 (congrFun₂ o a b).symm))
    simp only [Matrix.map_mul, Matrix.map_map, show ⇑σ ∘ ⇑σ.symm = id from funext σ.apply_symm_apply, Matrix.map_id] at this
    rw [← this, NormNatCastEqOneIffPadicTheory.mulIdentity_468 D.mem (WeilRestrictionEmbeddings.aevalGtEval σ detBound.fa.2.2.1) detBound.fa.2.2.1, hMulIdentity_169 σ o]
  · obtain ⟨s, s1, s2⟩ := mvPolynomialLeFinrank L
    obtain ⟨s', s1', s2'⟩ := mvPolynomialInProof_5 l v
    classical
    refine ⟨(s ×ˢ s').image fun a => Classical.epsilon fun σ => ValuationAlgebraMapCondition L σ a.1 ∧ ValuationAlgebraMapCondition F' σ a.2, card_image_le.trans ((card_product _ _).trans_le
      ((Nat.mul_le_mul (s1.trans continuousLinearMapProj_2) s1').trans (by omega))), fun σ supportEqUpdate => ?_⟩
    obtain ⟨τ, m, a⟩ := s2 σ
    obtain ⟨τ', m', a'⟩ := s2' σ supportEqUpdate
    have := Classical.epsilon_spec (p := fun σ => ValuationAlgebraMapCondition L σ τ ∧ ValuationAlgebraMapCondition F' σ τ') ⟨σ, a, a'⟩
    exact ⟨_, mem_image_of_mem _ (mk_mem_product m m'), supLeRingHom (fun z o => (a z o.1).trans (this.1 z o.1).symm)
      fun z o => (a' z o).trans (this.2 z o).symm⟩
  · exact div_mem (add_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) ((hL ▸ le_sup_right.trans le_sup_left : _ ≤ L)
      (mem_adjoin_simple_self _ _)))) (ofNat_mem _ _)
  · obtain ⟨z, rfl⟩ := hResidue
    convert (isIntegral_natCast z).mul ((isIntegral_natCast 3).add ((isIntegral_natCast 4).mul isIntegralInProof_73)) using 1
    push_cast; ring
end PureShimura.AdicIndexBounds.RootSetMapsToSlTheory
