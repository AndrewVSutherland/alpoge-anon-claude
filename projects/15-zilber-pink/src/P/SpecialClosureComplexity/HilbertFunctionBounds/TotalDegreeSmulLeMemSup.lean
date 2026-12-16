import P.SpecialClosureComplexity.HilbertFunctionBounds.StatementEqProofType
import P.SpecialClosureComplexity.HilbertFunctionBounds.MatroidMatroid
import P.PureShimuraVarieties.GaloisActionOnPoints.SinCos
import P.PureShimuraVarieties.GaloisActionOnPoints.BijDenNeZero

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory
open Matrix PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open W (aevalIff_2 RankMatrixCondition)
open GaloisActionOnPoints.CosAddSinAddTheory (subsemiringDepIffMvPolynomial)
variable {D : Dt} {U V : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ} {t : MatrixMvPolynomialCondition D.n ℚ} {γ : memPts D.n} {δ : FlipCondition D.n ℚ} {M N d : ℕ} {f g : ℕ → ℕ}

def HFCondition (f : ℕ → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ T, f T = p.eval T
theorem HFCondition.idImpl : HFCondition fun T => T := ⟨.X, fun _ => Polynomial.eval_X.symm⟩
theorem HFCondition.coeffEqSupport (a : ℕ) : HFCondition fun _ => a := ⟨.C a, fun _ => Polynomial.eval_C.symm⟩
theorem HFCondition.add (a : HFCondition f) (b : HFCondition g) : HFCondition fun T => f T + g T := by
  exact a.elim fun p a => b.elim fun q b => ⟨p + q, fun T => by rw [Polynomial.eval_add, ← a, ← b]⟩
theorem HFCondition.mul (a : HFCondition f) (b : HFCondition g) : HFCondition fun T => f T * g T := by
  exact a.elim fun p a => b.elim fun q b => ⟨p * q, fun T => by rw [Polynomial.eval_mul, ← a, ← b]⟩
theorem HFCondition.pow (a : HFCondition f) (k : ℕ) : HFCondition fun T => f T ^ k := by
  exact a.elim fun p a => ⟨p ^ k, fun T => by rw [Polynomial.eval_pow, ← a]⟩
theorem HFCondition.le (a : HFCondition f) : ∃ c : ℕ, ∀ (T : ℕ) (s : ℝ), 0 ≤ s → T ≤ s + 1 → f T ≤ (s + 2) ^ c := by
  obtain ⟨p, a⟩ := a
  obtain ⟨c, h⟩ := isPullbackSpec p
  refine ⟨2 * c, fun T s s0 l => (Nat.cast_le.2 (a T ▸ h T)).trans ?_⟩
  rw [pow_mul, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; nlinarith) c

theorem minpolyIdentityLeFinrank : D.minpolyIdentity U x ≤ D.n := by
  exact (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem idealIsGeneral (h : D.Hom D δ) (d : MvPolynomialIsHomogeneousCondition_2 N δ) : D.subsemiringDep D δ := by
  exact ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.2.1.isUnit)).trans (Fintype.card_fin _), rfl, h⟩
theorem evalIdentity_81 (h : ∀ b, ad D.L ℚ t *ᵥ b = 0 → δ *ᵥ b = b) (k : HdImpl D x t) : aevalIff_2 δ x = x := by
  exact (submoduleIff (W := LinearMap.eqLocus (matrixInProof_4 δ).mulVecLin .id)).2 (fun b m => (matrixIdentity_8 δ b).trans (congrArg isAdicCompleteIdeal (h b m)))
    (GaloisActionOnPoints.CosAddSinAddTheory.cardEqLinearMap.2 x k)
theorem matrixIdentity_276 (δ : FlipCondition D.n ℚ) : InvariantKernel.matrixInProof_8 δ = (matrixInProof_4 δ).map Complex.ofReal := by
  exact Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm
theorem valuationIdentity_10 (cn : AutomorphicForms.BasisAevalIdentityCondition) (lv : F.CanonicalHeightsImpl) (h : D.subsemiringDep D δ) (d : MvPolynomialIsHomogeneousCondition_2 N δ) (g : γ ∈ D.subMembership (3 * N ^ 2)) :
    ∃ γ' ∈ D.subMembership 3, SubgroupZModCondition.isAlgebraicIff γ'.1 * δ = δ * SubgroupZModCondition.isAlgebraicIff γ.1 := by
  obtain ⟨-, d0, A, B, a, b⟩ := d
  have u := mul_nonsing_inv δ d0.isUnit
  have u' := nonsing_inv_mul δ d0.isUnit
  have k : ∀ β ∈ D.subMembership (3 * N ^ 2), ∃ T : FlipCondition D.n ℤ, expSym 3 T 1 ∧ (Int.castRingHom ℚ).mapMatrix T = δ * idealIdentity ℚ β * δ⁻¹ := fun β m => by
    choose S s using (((lv D _).1 β).1 m).2
    have e : idealIdentity ℚ β = 1 + (3 * N ^ 2 : ℚ) • (Int.castRingHom ℚ).mapMatrix (of S) := Matrix.ext fun i j => by
      simpa [sub_eq_iff_eq_add', one_apply] using congrArg (Int.cast : ℤ → ℚ) (s i j)
    refine ⟨1 + 3 • (A * of S * B), fun i j => ⟨(A * of S * B) i j, by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩, ?_⟩
    rw [map_add, map_one, map_nsmul, map_mul, map_mul, show (Int.castRingHom ℚ).mapMatrix A = _ from a,
      show (Int.castRingHom ℚ).mapMatrix B = _ from b, e, mul_add, add_mul, mul_one, u]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨T, c, e⟩ := k γ g
  obtain ⟨T', -, e'⟩ := k _ (inv_mem g)
  have i : T * T' = 1 := map_injective (Int.castRingHom ℚ).injective_int (show (Int.castRingHom ℚ).mapMatrix _ =
    (Int.castRingHom ℚ).mapMatrix _ by
      rw [map_mul, map_one, e, e']
      linear_combination (norm := noncomm_ring) δ * idealIdentity ℚ γ * u' * idealIdentity ℚ γ⁻¹ * δ⁻¹ + δ * (idealIdentityIdentity (R := ℚ) γ).1 * δ⁻¹ + u)
  refine ⟨⟨T, T', i, mul_eq_one_comm.1 i⟩, ((lv D 3).1 _).2 ⟨GaloisActionOnPoints.K.invMemNonunitsIff cn ?_, c⟩, (congrArg (· * δ) e).trans (by
    rw [mul_assoc, u', mul_one]; rfl)⟩
  have r := subsemiringDepIffMvPolynomial.1 h
  rw [show idealIdentity ℝ _ = matrixInProof_4 ((Int.castRingHom ℚ).mapMatrix T) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, e, mulIdentity_4, mulIdentity_4,
    ← inv_eq_right_inv (GaloisActionOnPoints.K.matrixEqOne_35 h)]
  exact AutomorphicForms.G.StarCastGtCondition.mul (AutomorphicForms.G.StarCastGtCondition.mul r (subsemiringDepIffMvPolynomial.1 ((lv D 1).2 γ (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg g)))) ((cn D).2.1 _ r).1
theorem subMembership_22 (cn : AutomorphicForms.BasisAevalIdentityCondition) (mulBoundInProof : AutomorphicForms.SubalgebraCastGtCondition) (lv : F.CanonicalHeightsImpl) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (g : γ ∈ D.subMembership 3) (o : D.SubSubmoduleCondition V y)
    (h : endInProof_3 D (D.subMembership M) (V.map (algebraMapIffMul γ).mulVecLin) (arithmeticAction γ y) d) : endInProof_3 D (D.subMembership M) V y d := by
  obtain ⟨-, a, b⟩ := TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg g) o
  have g' := MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (inv_mem g)
  rw [endInProof_3, b, ← a] at h
  refine fun k f m => (h k _ fun i => ((mulBoundInProof D).2.2 _ k _ g').2.1 M (m i)).imp fun s e => ⟨e.1, fun z q => ?_⟩
  have := e.2 _ ⟨z, q, rfl⟩
  simp only [AutomorphicForms.idealInProof, ← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval, ← mul_div_assoc, ← Finset.sum_div] at this
  exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (AutomorphicForms.P.valuationSubringValuation cn g' (TorCondition.aevalMemO (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg g) q.1)).1)
theorem lo {M' : ℕ} (a : M ∣ M') : D.subMembership M' ≤ D.subMembership M := by
  exact Subgroup.closure_mono fun _ h => ⟨h.1, expSym_4 a h.2⟩
theorem arithmeticInProof_99 {M' d' : ℕ} (h : endInProof_3 D (D.subMembership M') V y d) (a : M ∣ M') (b : d ≤ d') : endInProof_3 D (D.subMembership M) V y d' := by
  exact fun k => BallDifferentiableOnCondition.sumDistinctLtSuccOfLe (h k) (fun f m => ⟨m.1, fun γ c => m.2 γ (lo a c)⟩) le_rfl (Nat.mul_le_mul_right _ b)
theorem supIdentity {S : EvenAevalIdentityValuationData} (polynomialMvPolynomial : InvariantKernel.EtaleCoordinatesCondition S) (c : InvariantKernel.PlaceValuationIdentityCondition D) : ∃ w r z Δ, RankMatrixCondition D 3 w (r := r) z Δ := by
  obtain ⟨_, _, _, h⟩ := polynomialMvPolynomial D c D.n
  obtain ⟨_, _, _, _, _, _, _, _, c⟩ := c
  obtain ⟨w, e, -⟩ := (h D 1 ((isKillingDistinct D.L ℤ).det.natAbs + 3) 3 c.cut.existsMvPolynomialIdeal.1 le_rfl ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, by simp, by simp, fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) matrixEqOne).trans
      (one_mulVec y)) m, by simp, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ three_pos dvd_rfl le_add_self).1
  exact ⟨w, _, _, _, e⟩
theorem gen (addBound_3 : F.LieSubmoduleCondition) (o : D.SubSubmoduleCondition U y) (m : E.CoreConditionGeneralPosition D U) : ∃ P : MvPolynomial (Fin D.n) ℚ, P.totalDegree ≤ D.n ∧
    (∃ a ∈ U, MvPolynomial.eval a P ≠ 0) ∧ ∀ t ∈ U, MvPolynomial.eval t P ≠ 0 → ∀ b, ad D.L ℚ t *ᵥ b = 0 → b ∈ U ⊔ D.cenImpl U := by
  have optionEquivLeftEqPolynomial := (addBound_3 D U y o).2.2.2.1
  have st : ∀ a ∈ U, ∀ b ∈ U ⊔ D.cenImpl U, ad D.L ℚ a *ᵥ b ∈ U := fun a h => (sup_le (c := U.comap (ad D.L ℚ a).mulVecLin) (o.2.1 a h)
    fun b k => show ad D.L ℚ a *ᵥ b ∈ U from (cenIff.1 k a h).symm ▸ U.zero_mem :)
  obtain ⟨N, totalDegreeIffEval⟩ := (addBound_3 D (U ⊔ D.cenImpl U) y ⟨o.1, fun a h b k => by
    obtain ⟨a, p, a', q, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨b, p', b', q', rfl⟩ := Submodule.mem_sup.1 k
    rw [addIdentity_2, add_mulVec, mulVec_add (ad D.L ℚ a'), mulVecDotProductEq a' b, cenIff.1 q b p', neg_zero, zero_add]
    exact Submodule.add_mem_sup (st a p _ k) (optionEquivLeftEqPolynomial.2.1 _ q _ q'), fun a h => by
    obtain ⟨a, p, a', q, rfl⟩ := Submodule.mem_sup.1 h
    rw [addIdentity_26, mulVec_add, submoduleIdentity_9]
    exact Submodule.add_mem_sup (o.2.2 a p) (optionEquivLeftEqPolynomial.2.2 a' q)⟩).1
  obtain ⟨v, idealSpan⟩ := existsSingleMatrixIff totalDegreeIffEval
  have z := fun b p q => matrixLeBot idealSpan (x := b) ⟨p, q⟩
  obtain ⟨inlInr_2, pj⟩ := matrixIff_13.1 idealSpan
  replace st := fun a h b k => Submodule.mem_sup_left (T := D.cenImpl U) (st a h b k)
  rw [E.CoreConditionGeneralPosition] at m
  generalize U ⊔ D.cenImpl U = W at *
  generalize AdelicGaloisAction.isAlgebraicIff v = π at pj
  have sp : ∀ a ∈ U, ∀ b ∈ matrixInProof_78 D W, ad D.L ℚ a *ᵥ b ∈ matrixInProof_78 D W := fun a h b k => matrixIff_16.2 fun w q =>
    (vecMulTransposeDotProductMulVecEq a b w).trans (neg_eq_zero.2 (matrixIff_16.1 k _ (st a h w q)))
  have e : ∀ b, ((N : ℚ) • (1 : FlipCondition D.n ℚ) - π) *ᵥ b = (N : ℚ) • b - π *ᵥ b := fun b => by rw [sub_mulVec, smul_mulVec, one_mulVec]
  simp only [e] at pj
  obtain ⟨G, g1, g2⟩ : ∃ G : FlipCondition D.n (MvPolynomial (Fin D.n) ℚ), (∀ i j, (G i j).totalDegree ≤ 1) ∧ ∀ a b,
      G.map (MvPolynomial.eval a) *ᵥ b = ad D.L ℚ a *ᵥ ((N : ℚ) • b - π *ᵥ b) + π *ᵥ b := by
    refine ⟨of fun i j => ∑ l, ((D.L.c l).map Int.cast * ((N : ℚ) • 1 - π) : FlipCondition D.n ℚ) i j • .X l + .C (π i j), fun i j =>
      (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_finsetSum_le fun l _ =>
        (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X l).le) (by simp)), fun a b => ?_⟩
    rw [← e, mulVec_mulVec, ← add_mulVec, ad, Finset.sum_mul]
    exact congrArg (· *ᵥ b) (Matrix.ext fun i j => by simp [Matrix.sum_apply, mul_comm])
  have k : ∀ a, MvPolynomial.eval a G.det ≠ 0 ↔ ∀ b, ad D.L ℚ a *ᵥ ((N : ℚ) • b - π *ᵥ b) + π *ᵥ b = 0 → b = 0 := fun a => by
    rw [RingHom.map_det, Ne, ← exists_mulVec_eq_zero_iff]
    simp only [RingHom.mapMatrix_apply, g2, not_exists, not_and', not_not]
  refine ⟨G.det, ?_, m.imp fun a h => ⟨h.1, (k a).2 fun b q => ?_⟩, fun t h n b q => ?_⟩
  · rw [det_apply]
    exact MvPolynomial.totalDegree_finsetSum_le fun s _ => (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => g1 _ i).trans (by simp)))
  · have r : π *ᵥ b = 0 := z _ (pj b).1 (eq_neg_of_add_eq_zero_right q ▸ neg_mem (sp a h.1 _ (pj b).2))
    have s := (pj b).2
    rw [r, sub_zero] at q s
    exact (smul_eq_zero.1 (z _ (h.2 _ ((add_zero _).symm.trans q)) s)).resolve_left (Nat.cast_ne_zero.2 inlInr_2.ne')
  · have s := (pj b).2
    have r : ad D.L ℚ t *ᵥ _ = 0 := z _ (by
      rw [mulVec_sub, mulVec_smul, q, smul_zero, zero_sub]; exact neg_mem (st t h _ (pj b).1)) (sp t h _ s)
    have r' : π *ᵥ _ = 0 := z _ (pj _).1 (sub_sub_cancel ((N : ℚ) • _) (π *ᵥ _) ▸ sub_mem (Submodule.smul_mem _ _ s) (pj _).2)
    exact (iffSmulMemIffCastNeZero inlInr_2).1 (sub_eq_zero.1 ((k t).1 n _ (by rw [r', sub_zero, mulVec_smul, r, smul_zero, add_zero])) ▸ (pj b).1)
theorem matrixEqCard (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (o : D.SubSubmoduleCondition U x) {a : MatrixMvPolynomialCondition D.n ℤ} (p : AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D U a x) (aevalMembership : D.SubSubmoduleCondition V x)
    (z : ∀ b, b ∈ V ↔ ad D.L ℚ (zeroLocusGt a) *ᵥ b = 0) (h : V ≤ U ⊔ D.cenImpl U) : D.submoduleSubmodule (D.cenImpl U) x = D.submoduleSubmodule V x ∧ D.minpolyIdentity (D.cenImpl U) x = D.minpolyIdentity V x := by
  have optionEquivLeftEqPolynomial := (addBound_3 D U x o).2.2.2.1
  have le : D.cenImpl U ≤ V := fun b m => (z b).2 (cenIff.1 m _ p.1)
  obtain ⟨s, t⟩ := (dimInProof_3 D _ x optionEquivLeftEqPolynomial).2.1 V aevalMembership fun w m => ⟨m.1, submoduleIff_2.2 le m.2⟩
  have k : D.minpolyIdentity V x ≤ D.minpolyIdentity (D.cenImpl U) x := Nat.div_le_div_right (Submodule.finrank_mono fun w m => ⟨by
    refine neg_mem_iff.1 (mulVecLinApplyMulVecMulVecEq o.1 m.2 ▸ wMembership optionEquivLeftEqPolynomial.2.2 _ (wMembership (fun b q => ?_) w m.1))
    obtain ⟨u, q1Impl, v, q2Impl, rfl⟩ := Submodule.mem_sup.1 (h q)
    rw [addIdentity_26, mulVec_add, p.2 u q1Impl (by
      rw [mulVecDotProductEq, neg_eq_zero, ← z]; exact (add_mem_cancel_right (le q2Impl)).1 q), zero_add]
    exact optionEquivLeftEqPolynomial.2.2 v q2Impl, m.2⟩)
  exact ⟨t k, le_antisymm s k⟩

theorem supIdentityPowBound (cn : AutomorphicForms.BasisAevalIdentityCondition) (mulBoundInProof : AutomorphicForms.SubalgebraCastGtCondition) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (re : SubmoduleIsHomogeneousCondition) (leCiSupBddAboveRangeLe : LieDerivationCondition) (S : EvenAevalIdentityValuationData) :
    TopSubalgebraCondition_2 S := by
  intro polynomialMvPolynomial existsIsUnitFactorial_2 el fx evalEqSuccAbove D cr
  obtain ⟨w, r, z, Δ, E⟩ := supIdentity polynomialMvPolynomial cr
  obtain ⟨c, PP, c0, re⟩ := re D
  choose C leCiSupBddAboveRangeLe using fun P => powBoundInProof_36 (D := D) leCiSupBddAboveRangeLe P c0
  obtain ⟨c1, existsIsUnitFactorial_2⟩ := existsIsUnitFactorial_2 D
  obtain ⟨c2, el⟩ := el D
  obtain ⟨c3Impl, fx⟩ := fx D.n 1
  obtain ⟨s, hs⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => (isKillingDistinct D.L ℤ p.1 p.2).natAbs
  obtain ⟨Y, hY, pYImpl⟩ : ∃ Y : ℕ → ℕ, (∀ T, Y T = (PP.sup C * T ^ 2 + D.n + 2) ^ c1) ∧ HFCondition Y := ⟨_, fun _ => rfl, by
    repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply HFCondition.add | apply HFCondition.mul | apply HFCondition.pow⟩
  obtain ⟨e, he⟩ := HFCondition.le (f := fun T => (Δ + D.n) ^ (4 * D.n) * (Δ + T * (3 * ((D.n * (Y T * (D.n * (s * Y T))) + 2) ^ c2) ^ 2) + 2) ^ c3Impl)
    (by repeat' first | exact pYImpl | exact .idImpl | exact .coeffEqSupport _ | apply HFCondition.add | apply HFCondition.mul | apply HFCondition.pow)
  refine ⟨e, fun y U B M o de matrixInProof_6 M0 M3Impl => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg hγ
  refine subMembership_22 cn mulBoundInProof lv mulVecLinArithmeticAction hγ (addBound_3 D U y o).2.2.2.1 ?_
  replace o := (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g o).1
  replace de := TorCondition.mulVecLinInProof g de
  replace matrixInProof_6 : PureShimura.E.CoreConditionGeneralPosition D (U.map (algebraMapIffMul γ).mulVecLin) := matrixInProof_6.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : idealIdentity ℚ γ *ᵥ idealIdentity ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (idealIdentityIdentity γ).1, one_mulVec]
    rw [← aevalGtEval g, ← Submodule.map_sup]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (idealIdentityIdentity γ).2, ← mulVec_mulVec, MvPolynomialIsHomogeneousCondition.colIdentity (idealIdentityIdentity_3 g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  rw [aevalGtEval g]
  generalize U.map (algebraMapIffMul γ).mulVecLin = U at o de matrixInProof_6
  generalize arithmeticAction γ y = y at o hr
  obtain ⟨G, g1, g2, continuousLinearMapInProof⟩ := gen addBound_3 o matrixInProof_6
  obtain ⟨t, x, m, p, n, b⟩ := existsIsUnitFactorial_2 U y _ _ G o (FiniteDimensionalMatrixCondition.mono (leCiSupBddAboveRangeLe P U y B hr o de).1 (Nat.mul_le_mul (Finset.le_sup hP)
    (Nat.pow_le_pow_left (Nat.le_add_right B M) 2))) g1 g2
  replace b : ∀ i, |t i| ≤ Y (B + M) := fun i => by rw [hY]; exact_mod_cast b i
  obtain ⟨δ, N, n1, n2Impl, toNNRealSubmodule, -, powBoundInProof_3⟩ := (el x m.1 t _ (polynomialNeEval p)).2 (valuationLePow b fun i => valuationLePow (fun j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b)
  obtain ⟨d, d1, d2⟩ := fx D w r z Δ N (M * (3 * N ^ 2)) 1 (fun _ => x) (fun _ _ => δ) le_rfl E (by have := toNNRealSubmodule.1; positivity)
    (dvd_mul_left _ _) (fun _ => ⟨m.1, fun _ => ⟨n2Impl, toNNRealSubmodule, evalIdentity_81 (fun b => (powBoundInProof_3 b).2) (polynomialNeEval p)⟩⟩) (Function.injective_of_subsingleton _)
  have z : ∀ b, b ∈ linearMapKer (fun _ : Fin 1 => δ) ↔ _ := fun b => Iff.trans (by simp [linearMapKer, sub_mulVec, sub_eq_zero]) (powBoundInProof_3 b)
  obtain ⟨l1, l2Impl⟩ := matrixEqCard addBound_3 dimInProof_3 ((dimInProof_3 D U y o).1 x m).1 p (submoduleSpanInduction (d2 0).1) z fun b q => continuousLinearMapInProof _ p.1 n b ((z b).1 q)
  have k := (d2 0).2
  rw [endInProof_3, ← l1, ← l2Impl] at k
  rw [Fin.sum_univ_one] at d1
  refine arithmeticInProof_99 (evalEqSuccAbove D w r _ Δ M _ y x _ E M0 M3Impl (addBound_3 D U y o).2.2.2.1 ⟨m.1, submoduleIff_2.2 (cenBound le_rfl) m.2⟩
    (arithmeticInProof_99 k (dvd_mul_right _ _) d1)) dvd_rfl (le_trans ?_ (by
      exact_mod_cast he (B + M) (B + M : ℕ) (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)))
  have := Nat.le_add_left M B
  gcongr

end PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory
