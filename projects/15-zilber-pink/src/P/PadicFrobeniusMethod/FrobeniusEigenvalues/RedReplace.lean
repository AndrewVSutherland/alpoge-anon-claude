import P.PadicFrobeniusMethod.FrobeniusEigenvalues.GrpRed
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowLtCoprime

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.hMap_11
open Matrix Polynomial
open L (MvPolynomialIsHomogeneousCondition)
open SubgroupZModCondition (subringInProof isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open SpecialPointFrobenius (rtImpl finiteRangeSubset)
open PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory (ofRealIdentity_4 subringMvPowerSeries_2)
theorem redReplace (derivationCondition_2 : E.DerivationCondition) (aut : SpecialPointFrobenius.DetMatrixCondition_2) : PureShimuraBounds.EvalNodalAtNodeSpectralNormEqNormTheory.SubringRelativeInequalityAtCondition_2 := fun D C p hp e h3 ofNatCond c2 c3Impl r₀ c₁ c' notBallCountable logLeFinrank red withLpEqStar tendstoGtAtTop hc
    P b γ u E f x W 𝔱 δ₀ δ bs mk lieSubalgebraLieSpan prodEqZero => by
  replace withLpEqStar := withLpEqStar.2
  have smImpl := powLtCoprime D.n (ofRealIdentity_4 D.n) (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  generalize subringMvPowerSeries_2 D.n (ofRealIdentity_4 D.n) = ofNatCond_2 at smImpl hc
  obtain ⟨pairIdentity, -, hδ, hSubmoduleZModArrGt, ⟨N, -, hSmulVecMul⟩, ⟨-, -, A, -, dA, -⟩, nonunitsCondition_3, fr⟩ := prodEqZero.frob
  have expLeNorm : ∀ M, 0 < M → M.Coprime p → subringInProof p (3 * M) := fun M a b => ⟨by omega, dvd_mul_right _ _, (K.c3Impl h3).mul_left b⟩
  obtain ⟨w, lw⟩ := K.mvPolynomialIffHyperfilter hp.out (fun M => matrixInProof_10 p (isAlgebraicIff (W (3 * M)).1)) fun M M' a b c => expSymIffCastRingHom hp.out fun i j => (Int.natCast_dvd_natCast.2
    (dvd_mul_left M 3)).trans ((prodEqZero.zModIdentity _ (expLeNorm M (Nat.pos_of_dvd_of_pos c a) (b.coprime_dvd_left c))).2 _ (expLeNorm M' a b) (mul_dvd_mul_left 3 c) i j)
  have wK := K.kMemExistsSingle h3 fun M a b => ⟨_, (prodEqZero.zModIdentity _ (expLeNorm M a b)).1, lw M a b⟩
  replace lw : ∀ M, subringInProof p M → SubfieldCoprimeCondition M (matrixInProof_10 p (isAlgebraicIff (W M).1)) w := fun M l => normIff_2.2 fun q =>
    (normIff_2.1 (expSymIffCastRingHom hp.out ((prodEqZero.zModIdentity M l).2 _ (expLeNorm M l.1 l.2.2) (dvd_mul_left _ _))) q).trans (normIff_2.1 (lw M l.1 l.2.2) q)
  obtain ⟨⟨w, rfl⟩, subringInProof_25⟩ := (withLpEqStar _ wK.1).1
  obtain ⟨γ, rfl⟩ := (withLpEqStar _ bs.2.2.2.1.1).1.1
  have mulIdentity_9 := coeUnitsInvGrp wK
  have c3Impl : SpecialPointFrobenius.PosLinMonLinData 3 δ 1 := by
    obtain ⟨d, B, a, k⟩ := prodEqZero.one 0
    obtain ⟨-, -, w1Impl, w2Impl, -⟩ := C.wf _ _ _ _ mk
    simp only [zero_add, pow_one] at k
    choose Z hZImpl using fun i j => dvd_sub (w1Impl i j) (w2Impl 3 _ (by omega) (dvd_mul_right 3 r₀) i j)
    generalize u (3 * r₀) = v at *
    generalize W (3 * r₀) = V at *
    have z : v - 1 = (3 : ℤ) • of Z := Matrix.ext fun i j => (by simp : _ = _).trans (hZImpl i j)
    refine ⟨d, V⁻¹.1 * ((r₀ : ℤ) • B + (d : ℤ) • ((∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1)), a.coprime_mul_right_right, ?_⟩
    rw [eq_add_of_sub_eq (geom_sum_mul v c₁).symm, z, mul_smul_comm, add_mul, one_mul, smul_mul_assoc] at k
    generalize (∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1 = Y at k
    rw [mulIdentity_7, ← mul_smul_comm]
    refine ((evalGtIdentity (Int.castRingHom ℚ) V).inv_mul_cancel_left _).symm.trans (congrArg (isAlgebraicIff V⁻¹.1 * ·) (show isAlgebraicIff V.1 * _ = _ from ?_))
    rw [mul_smul_comm, mul_sub, mul_one]
    generalize isAlgebraicIff V.1 * δ = T at k
    ext i j
    have := congrFun₂ k i j
    simp only [isAlgebraicIff, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at this ⊢
    push_cast at this ⊢
    linear_combination this
  obtain ⟨-, s, n1, mp⟩ := aut D x prodEqZero.tor.1.1 δ hδ.1 hSmulVecMul.2.1 (matIdentity prodEqZero.tor.1.2.2 hSubmoduleZModArrGt)
  have fr : w.1 * matrixInProof_10 p δ ^ f = γ.1 ^ (c₁ * f) * w.1 := aEqB_6 hp.out h3 fun M l => normIff_2.2 fun q => by
    have i := matrixInProof_327 (q := q) (N := 1) (fun k => q.2 ((Nat.prime_dvd_prime_iff_eq q.1.2 hp.out).1 (q.1.2.dvd_of_dvd_pow k)))
      ⟨A, by rwa [Nat.cast_one, one_smul]⟩
    have k := normIff_2.1 (matrixInProof_124 hp.out (fr M l)) q
    rw [matrixIdentity_17, mulIdentity_7, matrixIdentity_17, powIdentity_76, matrixIdentity_103, matrixIdentity_103] at k
    rw [Nat.cast_one, one_smul, matrixIdentity_103] at i
    have a := normIff_2.1 (lw M l) q
    exact ((a.symm.coeffMemW (haPowZero (norm_nonneg _)) (norm_nonneg _) (iffDualNumberOnePos.1 mulIdentity_9 q).1 i).trans k).trans (((normIff_2.1 (lieSubalgebraLieSpan M l.1 l.2.2) q).computableGtPow
      (norm_nonneg _) (matrixInProof_126 _) lieSubalgebraLieSpan.int _).coeffMemW a (norm_nonneg _) ((matrixInProof_126 _).pow _) (iffDualNumberOnePos.1 mulIdentity_9 q).1)
  have cm : ∀ y : (FlipCondition D.n ℚ)ˣ, y.1 ∈ Algebra.adjoin ℚ {δ} → ∀ η, η = 1 ∨ ZsImpl e γ 1 η → Commute (w⁻¹ * η * w) (aLePow p y) := fun y m η c =>
    Units.ext (hcmImpl s c3Impl pairIdentity (by
      rw [← w.inv_mul_cancel_left (_ ^ f), fr, ← mul_assoc]
      exact Commute.units_val (((c.elim (· ▸ .one_left _) (·.2.1)).pow_right (c₁ * f)).map (MulAut.conj w⁻¹))) m)
  have polynomialMvPolynomial : (1 : U D.n p).1 ∈ subgroupZMod D p ∧ KillingFormToSubmoduleCondition P (P.existsDetNatAbs (1 : U D.n p).1) ∧ Commute γ 1 := by
    obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact ⟨K.kMemSubgroupZMod K.powZeroTransLeMem, (pIdentity_4 (P := P)).symm ▸ (red.1 P ok).1, .one_right _⟩
  have finrankEqSubmodule : ∀ {i j}, i ≤ j → p ^ i ≤ p ^ j := Nat.pow_le_pow_right hp.out.pos
  refine ⟨fun _ => ⟨δ, Algebra.self_mem_adjoin_singleton _ _, Algebra.self_mem_adjoin_singleton _ _, hδ, ?_, p ^ c₁, finrankEqSubmodule (by omega),
    pow_pos hp.out.pos _, Nat.cast_pow (α := ℚ) p c₁ ▸ nonunitsCondition_3⟩, trivial⟩
  have iR : ∀ b ∈ SubmoduleMatrixCondition δ, ‖b‖ = 1 ∧ IsIntegral ℤ ((p ^ c₁ : ℕ) * b) := fun b m => ⟨n1 b (matrixInProof_60.1 m), by
    have := SpecialPointFrobenius.isIntegralCard (P := (p : ℚ) ^ c₁ • X) (matrixInProof_60.1 m) (by rwa [map_smul, aeval_X])
    rwa [map_smul, aeval_X, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, ← Nat.cast_pow] at this⟩
  obtain ⟨N₁, n0, hN⟩ := SpecialPointFrobenius.den s
  replace smImpl := fun Q valuationSubringInProof_4 => smImpl p _ ((1 * p) ^ ofNatCond) Q δ s c3Impl (pow_pos hp.out.pos c₁) (by positivity) valuationSubringInProof_4 iR fun t y F a l => by
    obtain ⟨i, auxTerm, j, measurableGtMvPolynomial, ne, k⟩ := existsDerivationConditionMulIdentity derivationCondition_2 notBallCountable h3 logLeFinrank wK.1 mulIdentity_9 (g := w) (N₁ := N₁) ⟨⟨b, bs⟩, polynomialMvPolynomial, subringInProof_25, ((aEqZero_5 (α := 1) (rightNeZeroOfMulDet (K.mulOneMatrix n0))).mul mulIdentity_9).subringLinearMap
      (by rw [map_one, one_mul]), fun q => (iffDualNumberOnePos.1 ((mulIdentity_9.fderivIdentity.mul (coeUnitsInvGrp bs.2.2.2.1)).mul mulIdentity_9) q).1, (mulIdentity_9.fderivIdentity.mul mulIdentity_9).subringLinearMap (by rw [mul_one])⟩ wK.1 (submonoidInProof_24 δ)
      (by rintro _ ⟨y, hy, rfl⟩; exact (hN y fun b m => Submonoid.mem_iInf.1 hy ⟨b, matrixInProof_60.2 m⟩).imp fun _ => Eq.symm) t y F (fun i m =>
        let ⟨⟨pairIdentity, P, a', b⟩, c⟩ := a i m; ⟨⟨b ▸ (mp P a').1.2.2, (aut D x prodEqZero.tor.1.1 _ (b ▸ (mp P a').1.2.2.1)
          ((isUnit_iff_isUnit_det _).1 (y i).isUnit).ne_zero (matIdentity prodEqZero.tor.1.2.2 fun z k => b ▸ (mp P a').2 z (hSubmoduleZModArrGt z k))).2.1, pairIdentity, fun j m' =>
          let ⟨⟨_, P', _, b'⟩, _⟩ := a j m'
          (show Commute (y j) (y i) from Units.ext (show (y j).1 * (y i).1 = (y i).1 * (y j).1 by
            rw [b, b', ← map_mul, mul_comm, map_mul])).map (aLePow p)⟩, cm _ (b ▸ aeval_mem_adjoin_singleton _ _), c⟩) l
    exact ⟨i, auxTerm, j, measurableGtMvPolynomial, ne, fun q a => (by group : w⁻¹ * (w * aLePow p ((y i ^ ofRealIdentity_4 D.n)⁻¹ * y j ^ ofRealIdentity_4 D.n) * w⁻¹) * w = aLePow p ((y i ^ ofRealIdentity_4 D.n)⁻¹ * y j ^ ofRealIdentity_4 D.n)) ▸ (k q a).1⟩
  obtain ⟨F, Δ, a1, -, a2, a3, a4Impl, ackBound_2⟩ := smImpl p (by omega)
  obtain ⟨F', Δ', -, b1Impl, -, b3Impl, b4Impl, pointSubmoduleLePow⟩ := smImpl (p * F) (by nlinarith)
  have k : ∀ o ∈ submonoidInProof_24 δ, ∃ j, ∀ i, ∃ A, isAlgebraicIff A = ((Δ * Δ' * p ^ (j + i) : ℕ) : ℚ) • o := fun o m => by
    obtain ⟨j, A, k⟩ := eqvInProof_5 (p := p) (α := ((Δ * Δ' : ℕ) : ℚ) • o) (β := 0) one_pos (by
      rw [matrixEqSubringMonomial 0, map_zero, matrixIdentity_83, Nat.cast_mul]
      refine iffMatrixMatrix.2 fun q => ?_
      by_cases c : q.1.1 ∣ F
      · rw [mul_smul]
        exact ((sMODIffPow a3).2 (pointSubmoduleLePow q (fun c' => q.1.2.not_dvd_one (b1Impl.gcd_eq_one ▸ Nat.dvd_gcd c' (c.mul_left p))) o m)).mono
          ((mul_one _).trans_le (normLeHouse q _))
      · rw [mul_comm, mul_smul]
        exact ((sMODIffPow b3Impl).2 (ackBound_2 q c o m)).mono ((mul_one _).trans_le (normLeHouse q _)))
    rw [sub_zero, Nat.cast_one, one_smul] at k
    exact ⟨j, fun i => ⟨_, (matrixMapInjectiveEq (p ^ i) A).trans (by rw [← k, smul_smul, smul_smul]; congr 1; push_cast; ring)⟩⟩
  obtain ⟨y, P', y1Impl, y2, hRLeY⟩ := mvPolynomialIdentity s (x := (·.1)) (P := X) (fun _ _ _ => id)
    (fun b => norm_ne_zero_iff.1 ((iR b b.2).1 ▸ one_ne_zero)) fun _ => aeval_X _
  obtain ⟨j, k1Impl⟩ := k _ (aevalMembership (P := X) fun b => (aeval_X (R := ℚ) b.1).symm ▸ (iR b b.2).2)
  obtain ⟨j', k2Impl⟩ := k _ (aevalMembership (P := P') fun b => by
    rw [hRLeY, Complex.inv_eq_conj (iR b b.2).1]; exact (iR _ (matrixInProof_60.2 (SpecialPointFrobenius.onePointSubfield_5 starRingAut (matrixInProof_60.1 b.2)))).2)
  obtain ⟨A, k1Impl⟩ := k1Impl j'
  obtain ⟨B, k2Impl⟩ := k2Impl j
  rw [← y2, coe_units_inv, y1Impl, add_comm] at k2Impl
  rw [aeval_X, smul_smul, ← Nat.cast_mul, mul_assoc, ← pow_add] at k1Impl k2Impl
  refine ⟨Δ * Δ', ?_, _, by positivity, hSmulVecMul.2.1, A, B, k1Impl, k2Impl⟩
  rw [show p * F * (1 * p) ^ ofNatCond * p ^ c₁ = F * p ^ (1 + ofNatCond + c₁) by ring] at b4Impl
  rw [show p * (1 * p) ^ ofNatCond * p ^ c₁ = p ^ (1 + ofNatCond + c₁) by ring] at a2 a4Impl
  refine (Nat.mul_le_mul a4Impl (b4Impl.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a2) _))).trans ?_
  rw [← pow_succ, ← pow_mul _ (ofNatCond_2 + 1), ← pow_add, ← pow_mul]
  exact finrankEqSubmodule (by omega)

end PureShimura.PadicFrobenius.hMap_11
