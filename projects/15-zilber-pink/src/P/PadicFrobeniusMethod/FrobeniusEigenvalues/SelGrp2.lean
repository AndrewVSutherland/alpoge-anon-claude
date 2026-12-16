import P.PadicFrobeniusMethod.FrobeniusEigenvalues.GroupCoeUnitsInv

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.hMap_11
open Matrix Dt
open L (MvPolynomialIsHomogeneousCondition)
open SubgroupZModCondition (subringInProof isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
variable {D : Dt} {p n : ℕ}
theorem matrixEqZero_121 (hp : p.Prime) (h3 : 3 < p) {Φ : FlipCondition n ℚ} {z : MatrixMvPolynomialCondition n ℚ} {a : FlipCondition n (expAevalIdentity p)}
    (h : ∀ M, subringInProof p M → ∃ v, SubfieldCoprimeCondition M (matrixInProof_10 p v) a ∧ (Φ * v) *ᵥ z = 0) : (matrixInProof_10 p Φ * a) *ᵥ isAdicCompleteIdeal_2 p z = 0 := by
  let Z : FlipCondition n ℚ := .of fun i _ => z i
  obtain ⟨d, A, d0, -, e⟩ := finitePlaceEqAlgebraMap (p := p) ∅ one_pos (α := Φ) nofun
  obtain ⟨d', A', hslInProof, -, e'⟩ := finitePlaceEqAlgebraMap (p := p) ∅ one_pos (α := Z) nofun
  rw [Nat.cast_one, one_smul] at e e'
  have : ((d * d' : ℕ) : expAevalIdentity p) • (matrixInProof_10 p Φ * a * matrixInProof_10 p Z) = 0 := aEqB_6 hp h3 fun M l => normIff_2.2 fun q => by
    obtain ⟨v, c, k⟩ := h M l
    have := ((outIdentity ⟨A, e.symm⟩).mul (normIff_2.1 c q).symm one_pos.le (norm_nonneg _)).mul (outIdentity ⟨A', e'.symm⟩) (by positivity) one_pos.le
    rwa [one_mul, mul_one, smul_mul_assoc, smul_mul_smul_comm, ← Nat.cast_mul, mul_sub, sub_mul, ← matrixIdentity_17, ← matrixIdentity_17,
      show Φ * v * Z = 0 from Matrix.ext fun i j => congrFun k i, matrixEqSubringMonomial 0, map_zero, smul_sub, smul_zero] at this
  exact funext fun i => funext fun q => norm_le_zero_iff.1 ((sMODIffPow (r := 0) (mul_pos d0 hslInProof)).1 (mulPosCastMul this fun _ _ => by simp) i i)
theorem matrixEqY_3 {t θ N y} (h : intermediateFieldInProof D t θ N) (e : ad D.L ℝ y *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0) : matrixInProof_3.algebraicIndependentEqZero θ y = y := by
  have f := fun a => (pow_one θ ▸ (h.2.2 1 one_pos).2 a).2
  by_cases z : zeroLocusGt t = 0
  · exact matIdentity (yMemSubmodule y) fun a _ => f a (by rw [z, L.valueEqZero, zero_mulVec])
  have k : ∀ α ∈ Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt t)}, ∃ c : ℚ, matrixInProof_3.algebraicIndependentEqZero α y = c • y ∧ α *ᵥ zeroLocusGt t = c • zeroLocusGt t := fun α m => by
    induction m using Algebra.adjoin_induction with
    | mem x m =>
      rw [L.mulVecDotProductEq, neg_eq_zero, TorCondition.matrixIdentity_12] at e
      exact ⟨0, m ▸ e.trans (zero_smul _ _).symm, m ▸ (L.valueEqZero_5 _).trans (zero_smul _ _).symm⟩
    | algebraMap r => exact ⟨r, funext fun i => by simp [matrixInProof_3.algebraicIndependentEqZero, algebraMap_eq_diagonal, diagonal_map, mulVec_diagonal, Rat.smul_def],
        by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add x y _ _ a b =>
      obtain ⟨c, a, a'⟩ := a; obtain ⟨d, b, b'⟩ := b
      exact ⟨c + d, by rw [add_smul, ← a, ← b, matrixInProof_3.algebraicIndependentEqZero, Matrix.map_add _ Rat.cast_add, add_mulVec]; rfl, by rw [add_mulVec, add_smul, a', b']⟩
    | mul x y _ _ a b =>
      obtain ⟨c, a, a'⟩ := a; obtain ⟨d, b, b'⟩ := b
      exact ⟨d * c, by rw [mulIdentity_6, b, mul_smul, ← a]; exact mulVec_smul _ _ _, by rw [← mulVec_mulVec, b', mulVec_smul, a', mul_smul]⟩
  obtain ⟨c, a, b⟩ := k θ h.2.1
  rw [a, smul_left_injective ℚ z (b.symm.trans ((f _ (L.valueEqZero_5 _)).trans (one_smul _ _).symm)), one_smul]
theorem selGrp_7 (logLeFinrank : SubgroupTopCondition_2 fun e c => addSubgroupLam e c) (grp : AddSubgroupMatrixCondition) (red : SubmoduleIsHomogeneousCondition) (withLpEqStar : SubsemiringDepCoprimeCondition) (evalEqSum : CoreConditionSpanInsertCondition) (vIdentityToLin : GroundNumberFieldCondition_5) : SubringRelativeInequalityAtCondition := fun D C g₀ selImpl => by
  obtain ⟨c1, -, grp⟩ := grp D C g₀ selImpl
  obtain ⟨c2, -, red⟩ := red D C g₀ selImpl
  obtain ⟨c3Impl, oneBound, withLpEqStar⟩ := withLpEqStar D C g₀ selImpl
  obtain ⟨ofNatCond, -, logLeFinrank⟩ := logLeFinrank D C g₀ selImpl
  refine ⟨c1 + c2 + c3Impl + ofNatCond + 3, by omega, fun p hp e eg hc P b γ u t θ N W w 𝔱 V x bs mk lieSubalgebraLieSpan cN polynomialMvPolynomial isSymmOneUnivIdentity lw ⟨wK, ⟨x₀, valuationBound⟩, tg⟩ hx tV hw => ?_⟩
  have h3 : 3 < p := by omega
  have ga := (grp p e eg (by omega)).2.1
  obtain ⟨r1, r2, -⟩ := red p e eg (by omega)
  replace withLpEqStar := (withLpEqStar p e eg (by omega)).2
  obtain ⟨w, rfl⟩ := isUnit_nonsing_inv_iff.1 (withLpEqStar _ wK.1).1.1
  have hAlgEqDivMem := (withLpEqStar _ bs.2.2.2.1.1).1
  obtain ⟨γ, rfl⟩ := hAlgEqDivMem.1
  obtain ⟨θ, rfl⟩ := MvPolynomialIsHomogeneousCondition_2.mvPolynomialIdentity (rightNeZeroOfMulDet polynomialMvPolynomial.1)
  simp only [subalgebraExpSym, ← coe_units_inv, inv_inv] at wK tg
  have mulIdentity_9 : AddSubgroupCondition 1 w := (coeUnitsInvGrp wK).fderivIdentity
  have subringInProof_25 : MvPolynomialIsHomogeneousCondition D.L w.1 := MvPolynomialIsHomogeneousCondition.fderivIdentity (withLpEqStar _ wK.1).1.2 w.inv_mul
  have hCommuteEqUnits : Commute γ (aLePow p θ) := Units.ext (matrixIdentity_138 polynomialMvPolynomial.2.1 hAlgEqDivMem (matrixNormNonnegEq hp.out h3 lieSubalgebraLieSpan (evalEqSum D C _ _ _ mk t isSymmOneUnivIdentity)))
  have padicIntDistinct : Commute w (aLePow p θ) := Units.ext (matrixIdentity_138 polynomialMvPolynomial.2.1 ⟨w.isUnit, subringInProof_25⟩ (by
    have := matrixEqZero_121 hp.out h3 (Φ := 1) (z := zeroLocusGt t) (a := w.1 - 1) fun M l => ⟨isAlgebraicIff (W M).1 - 1, normIff_2.2 fun q => by
      rw [matrixIdentity_198, matrixIdentity_22, sub_sub_sub_cancel_right]; exact normIff_2.1 (lw M l.1 l.2.2) q, by
      rw [one_mul, sub_mulVec, one_mulVec, sub_eq_zero]; exact (TorCondition.castInProof _ _).symm.trans (congrArg zeroLocusGt (hw M l).1)⟩
    rwa [matrixIdentity_22, one_mul, sub_mulVec, one_mulVec, sub_eq_zero] at this))
  have hGrp := K.matrixMemSubgroupZMod (p := p) polynomialMvPolynomial.1
  have fx : ∀ η, ZsImpl e γ (aLePow p θ) η → ∀ z ∈ 𝔱, (w⁻¹ * η * w).1 *ᵥ isAdicCompleteIdeal_2 p z = isAdicCompleteIdeal_2 p z := fun η a z m =>
    (mulVec_mulVec _ _ _).symm.trans ((tg _ a.1).1.1 ⟨congrArg Units.val a.2.1, congrArg Units.val a.2.2⟩ z m)
  refine ⟨hx, fun z m => by_contra fun k => ?_, hw, fun N₁ g lv hg gt dg inlInrSubmodule => (fixedFieldMemIcc (θ := aLePow p θ) (logLeFinrank p e eg (by omega)) subringInProof_25 mulIdentity_9 bs ⟨hGrp, ?_, hCommuteEqUnits⟩
    (aEqZero_5 (rightNeZeroOfMulDet polynomialMvPolynomial.1)) lieSubalgebraLieSpan (fun M l => lw M l.1 l.2.2) _ (fun s a b η c => ?_) lv hg (matrixIdentity_138 polynomialMvPolynomial.2.1
      ⟨(MvPolynomialIsHomogeneousCondition_2.mvPolynomialIdentity dg).map (subringMonomial p).mapMatrix, mapMatrixInProof (subringMonomial p) hg.1⟩ (by rw [matrixIdentity_136, gt])) dg inlInrSubmodule).trans
    (Nat.cast_le.2 (Nat.pow_le_pow_right (mul_pos polynomialMvPolynomial.1.1 hp.out.pos) (by omega)))⟩
  · obtain ⟨φ, a, b⟩ := V.exists_dual_map_eq_bot_of_notMem k inferInstance
    have := (Submodule.span_le (p := LinearMap.ker (matrixInProof_10 p (LinearMap.toMatrix' (φ.smulRight z)) * w⁻¹.1).mulVecLin)).2 (by
      rintro _ ⟨v, mv, rfl⟩
      refine matrixEqZero_121 hp.out h3 fun M l => ⟨isAlgebraicIff (W M)⁻¹.1, normIff_2.2 fun q => K.onePosOneMul (normIff_2.1 (lw M l.1 l.2.2) q) (norm_nonneg _)
        (aLePow p (evalGtIdentity (Int.castRingHom ℚ) (W M))).inv_mul w.mul_inv (matrixInProof_126 _) (iffDualNumberOnePos.1 mulIdentity_9 q).2, ?_⟩
      have i : ∀ v, isAlgebraicIff (W M)⁻¹.1 *ᵥ isAlgebraicIff (W M).1 *ᵥ v = v := fun v => by
        rw [mulVec_mulVec, ← mulIdentity_7, Units.inv_mul, K.matrixEqOne_5, one_mulVec]
      obtain ⟨v', e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((isAlgebraicIff (W M).1).mulVecLin.restrict (hw M l).2) from
        fun _ _ e => Subtype.ext ((i _).symm.trans ((congrArg (_ *ᵥ ·.1) e).trans (i _)))) ⟨v, mv⟩
      rw [← mulVec_mulVec, ← show isAlgebraicIff (W M).1 *ᵥ v'.1 = v from congrArg Subtype.val e, i, LinearMap.toMatrix'_mulVec,
        LinearMap.smulRight_apply, show φ v' = 0 from b.le ⟨_, v'.2, rfl⟩, zero_smul]) (tV z m)
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Units.inv_mul_cancel_right, matrixIdentity_136, LinearMap.toMatrix'_mulVec] at this
    exact smul_ne_zero a (fun e : z = 0 => k (e ▸ V.zero_mem)) (injectiveInProof_64 (this.trans (funext fun _ => funext fun _ => Rat.cast_zero.symm)))
  · obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact (((r2 _ _).2 (r1 P ok).1).2.1 ⟨P.y, P.a * matrixInProof_10 p θ, P.E * matrixInProof_3.idealEqFinrank θ⁻¹.1⟩ (.inr ⟨N, cN, θ, polynomialMvPolynomial.1, (matrixEqY_3 polynomialMvPolynomial isSymmOneUnivIdentity).symm,
      by rw [a1, one_mul, mul_one], by rw [Matrix.mul_assoc, ← castEqMatrix, θ.inv_mul, singleIdentity_4, Matrix.mul_one]⟩)).fieldIdentity _
  obtain ⟨t₀, m, k⟩ := vIdentityToLin D 𝔱 x₀ s valuationBound ⟨a, ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero, b⟩
  refine Units.ext (matrixIdentity_138 k ⟨Units.isUnit _, ((subringInProof_25.fderivIdentity w.mul_inv).mul (withLpEqStar _ (c.elim (· ▸ hGrp) (ga ·.1))).1.2).mul subringInProof_25⟩
    (c.elim (fun c => ?_) (fx _ · _ m)))
  have := fx (aLePow p θ ^ c3Impl) ⟨(withLpEqStar _ hGrp).2, hCommuteEqUnits.symm.pow_left _, .pow_self _ _⟩ _ m
  rw [(padicIntDistinct.pow_right _).inv_mul_cancel, ← map_pow] at this
  rw [c, padicIntDistinct.inv_mul_cancel]
  exact (matrixIdentity_136 _ _).trans (congrArg _ ((pow_one θ.1 ▸ (polynomialMvPolynomial.2.2 1 one_pos).2 _).2 (((polynomialMvPolynomial.2.2 _ oneBound).2 _).1 (injectiveInProof_64 ((matrixIdentity_136 _ _).symm.trans this)))))

end PureShimura.PadicFrobenius.hMap_11
