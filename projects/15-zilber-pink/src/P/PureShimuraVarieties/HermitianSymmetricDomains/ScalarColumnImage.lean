import P.PureShimuraVarieties.ProjectiveEmbeddings.CutOutInWeight
import P.MumfordTateHeights.ThetaFunctions.Count

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory
open Matrix PureShimura.L PureShimura.Dt PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition
open PureShimura.TorCondition (castInProof traceIdentity_2)
open SiegelModularVarieties (matrixInProof_33)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 evalEqZero traceLeCard countImpl)
variable {n : ℕ} {D : Dt} {U W : CoeffConstantZeroCondition D.n} {x y w z : MatrixMvPolynomialCondition D.n ℝ} {N : ℕ} {v : FlipCondition D.n ℤ} {t : MatrixMvPolynomialCondition D.n ℤ} {γ : memPts D.n}

theorem matrixEqTrace_2 (A : FlipCondition n ℤ) : (matrixInProof_33 A).trace = (A.trace : ℤ) := by simp [trace, matrixInProof_33]
theorem spanLeCard_2 {A B : FlipCondition n ℤ} {a b : ℝ} (h : ∀ i j, |(A i j : ℝ)| ≤ a) (k : ∀ i j, |(B i j : ℝ)| ≤ b) (i j : Fin n) :
    |((A * B) i j : ℝ)| ≤ Fintype.card (Fin n) * (a * b) := ThetaFunctions.Z.sumLeCard_3 (h i) fun l => k l j
theorem subIsSymm (h : y ∈ D.X) : (D.summableGtExp y)ᵀ = D.summableGtExp y := (TorCondition.posDefInProof h).1
theorem powIdentity_2 (s1 : SiegelModularVarieties.matrixInProof_59) (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) : BSImpl := fun D P P' c hc => by
  obtain ⟨C, H⟩ := evalEqZero (κ := Fin D.n) s1 s3Impl cardGt hc
  obtain ⟨p, hp⟩ := Finite.exists_le fun q : Fin D.n × Fin D.n => |(P'.1 q.1 q.2 : ℝ)|
  obtain ⟨p', hp'⟩ := Finite.exists_le fun q : Fin D.n × Fin D.n => |(P⁻¹.1 q.1 q.2 : ℝ)|
  refine ⟨Fintype.card (Fin D.n) * (Fintype.card (Fin D.n) * (p * (C * 2)) * p'),
    fun x x' A B ν ⟨hx, χ, w⟩ ⟨hx', χ', w'⟩ e n0 t i j => ?_⟩
  have b := H _ _ χ χ' (P'⁻¹.1 * A * P.1) (P⁻¹.1 * B * P'.1) (2 * ν) w w' (by positivity) (by
    have c : ∀ (γ : memPts D.n) (Z : FlipCondition D.n ℝ), matrixInProof_33 γ.1 * (matrixInProof_33 γ⁻¹.1 * Z) = Z := fun γ Z => by
      rw [← mul_assoc, show matrixInProof_33 γ.1 * matrixInProof_33 γ⁻¹.1 = 1 from (idealIdentityIdentity γ).1, one_mul]
    change (matrixInProof_33 P.1)ᵀ * _ * matrixInProof_33 P.1 * _ = ((matrixInProof_33 P'.1)ᵀ * _ * matrixInProof_33 P'.1 * _)ᵀ
    simp only [mulIdentity_21, mul_assoc, c]
    simp only [transpose_mul, transpose_transpose, subIsSymm hx', mul_assoc]
    rw [← mul_assoc (D.summableGtExp x), ← e, mul_assoc]) (by
    rw [← mulIdentity_21, matrixEqTrace_2, ← mul_assoc, trace_mul_comm]
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    linarith)
  have := spanLeCard_2 (B := P⁻¹.1) (spanLeCard_2 (A := P'.1) (fun i j => hp (i, j)) b) (fun i j => hp' (i, j)) i j
  rw [show P'.1 * (P'⁻¹.1 * A * P.1) * P⁻¹.1 = A by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]] at this
  exact this.trans_eq (by ring)

theorem all {W : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)} (h : ∀ i, isAdicCompleteIdeal (zeroLocusGt (Pi.single i 1)) ∈ W) (w : MatrixMvPolynomialCondition n ℝ) : w ∈ W := by
  rw [pi_eq_sum_univ' w]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  convert h i using 1
  funext j; simp only [isAdicCompleteIdeal, zeroLocusGt, Pi.single_apply]; split_ifs <;> simp
theorem algebraMapEqSingle (v : FlipCondition n ℤ) (a : MatrixMvPolynomialCondition n ℤ) : matrixInProof_33 v *ᵥ isAdicCompleteIdeal (zeroLocusGt a) = isAdicCompleteIdeal (zeroLocusGt (v *ᵥ a)) := by
  funext i; simp [matrixInProof_33, isAdicCompleteIdeal, zeroLocusGt, mulVec, dotProduct]
theorem scalarColumnImage (h : ∀ i, zeroLocusGt (v *ᵥ Pi.single i 1) ∈ W) (w : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_33 v *ᵥ w ∈ submoduleInProof_2 W :=
  all (W := (submoduleInProof_2 W).comap (matrixInProof_33 v).mulVecLin) (fun i => by
    rw [Submodule.mem_comap, mulVecLin_apply, algebraMapEqSingle]; exact submoduleMembership (h i)) w
theorem mulEqZero (o : D.SubSubmoduleCondition U y) (m : w ∈ submoduleInProof_2 U) (k : ∀ z ∈ submoduleInProof_2 U, w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ z = 0) : w = 0 := by_contra fun ne => by
  have := (TorCondition.posDefInProof o.1).dotProduct_mulVec_pos ne
  rw [star_trivial, traceIdentity_2, k _ (TorCondition.matrixMemSubmodule o m), neg_zero] at this
  exact this.false
section
variable (p : D.AddSubmonoidFormIsHomogeneousData U N v)
include p
theorem valuationBound_7 : (0 : ℝ) < N := Nat.cast_pos.2 p.1
theorem valuationEqOne_3 (w : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_33 v *ᵥ w ∈ submoduleInProof_2 U := scalarColumnImage (fun _ => (p.2 _).1) w
theorem subInProof_7 (w : MatrixMvPolynomialCondition D.n ℝ) (hz : z ∈ submoduleInProof_2 U) : (matrixInProof_33 v *ᵥ w) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ z = N * (w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ z) := by
  rw [eq_comm, ← sub_eq_zero, ← smul_eq_mul, ← smul_dotProduct, ← sub_dotProduct]
  refine all (W := LinearMap.ker ((dotProductBilin ℝ ℝ).flip (isKillingDistinct D.L ℝ *ᵥ z) ∘ₗ ((N : ℝ) • LinearMap.id - (matrixInProof_33 v).mulVecLin)))
    (fun i => ?_) w
  change ((N : ℝ) • isAdicCompleteIdeal _ - matrixInProof_33 v *ᵥ _) ⬝ᵥ _ = 0
  rw [algebraMapEqSingle, show ∀ a b : MatrixMvPolynomialCondition D.n ℚ, (N : ℝ) • isAdicCompleteIdeal a - isAdicCompleteIdeal b = isAdicCompleteIdeal ((N : ℚ) • a - b) from fun a b => funext fun i => by simp [isAdicCompleteIdeal]]
  exact TorCondition.submoduleIdentity_3 (dotProductBilin ℝ ℝ (isAdicCompleteIdeal ((N : ℚ) • zeroLocusGt (Pi.single i 1) - zeroLocusGt (v *ᵥ Pi.single i 1))) ∘ₗ (isKillingDistinct D.L ℝ).mulVecLin) ⊥
    (fun b m => (Submodule.mem_bot ℝ).2 ((TorCondition.mulVecDotProductEq_3 _ b).trans (by rw [(p.2 _).2 b m, Rat.cast_zero]))) hz
variable (o : D.SubSubmoduleCondition U y)
include o
theorem p3Impl (m : w ∈ submoduleInProof_2 U) : matrixInProof_33 v *ᵥ w = (N : ℝ) • w := sub_eq_zero.1 (mulEqZero o (sub_mem (valuationEqOne_3 p w) (Submodule.smul_mem _ _ m))
  fun _ k => by rw [sub_dotProduct, subInProof_7 p w k, smul_dotProduct, smul_eq_mul, sub_self])
theorem primrecGtPair : (matrixInProof_33 v)ᵀ * D.summableGtExp y = D.summableGtExp y * matrixInProof_33 v := mvPolynomialIdentity_4 fun a b => by
  have k : ∀ a b, N * (a ⬝ᵥ D.summableGtExp y *ᵥ matrixInProof_33 v *ᵥ b) = (matrixInProof_33 v *ᵥ a) ⬝ᵥ D.summableGtExp y *ᵥ matrixInProof_33 v *ᵥ b := fun a b => by
    rw [traceIdentity_2, traceIdentity_2, subInProof_7 p a (TorCondition.matrixMemSubmodule o (valuationEqOne_3 p b)), mul_neg]
  have s : ∀ a b, a ⬝ᵥ D.summableGtExp y *ᵥ b = b ⬝ᵥ D.summableGtExp y *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, subIsSymm o.1, dotProduct_comm]
  refine mul_left_cancel₀ (valuationBound_7 p).ne' ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, k, dotProduct_mulVec a, vecMul_transpose, s _ b, k, s]
theorem primrecGt : (((v * v).trace : ℤ) : ℝ) ≤ (D.n * N ^ 2 + 1 : ℕ) := by
  have q : matrixInProof_33 v * matrixInProof_33 v = (N : ℝ) • matrixInProof_33 v := Matrix.ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, p3Impl p o (valuationEqOne_3 p _), smul_mulVec]
  have := traceLeCard (P := (N : ℝ)⁻¹ • matrixInProof_33 v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ (valuationBound_7 p).ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ (valuationBound_7 p), Fintype.card_fin] at this
  rw [← matrixEqTrace_2, mulIdentity_21, q, trace_smul, smul_eq_mul]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left this (valuationBound_7 p).le]
theorem idealBound (h : ∀ i, zeroLocusGt (v *ᵥ Pi.single i 1) ∈ W) : U ≤ W := fun _ m =>
  submoduleIff_8.1 (((submoduleInProof_2 W).smul_mem_iff (valuationBound_7 p).ne').1 (p3Impl p o (submoduleMembership m) ▸ scalarColumnImage h _))
end
theorem ofRealIdentity_6 {s C : ℝ} {m : ℕ} (h : s ≤ C * m) : s ≤ (⌈C⌉₊ * m : ℕ) :=
  h.trans (Nat.cast_mul (α := ℝ) _ m ▸ mul_le_mul_of_nonneg_right (Nat.le_ceil C) m.cast_nonneg)
theorem powBoundInProof_36 (leCiSupBddAboveRangeLe : LieDerivationCondition) (P : memPts D.n) {c : ℝ} (hc : 0 < c) : ∃ C : ℕ, ∀ U y N, D.KillingFormToSubmoduleCondition P c y → D.SubSubmoduleCondition U y → D.MatrixSubmoduleCondition U N →
    SubmoduleSpanCondition U (C * N ^ 2) ∧ ∃ v, D.AddSubmonoidFormIsHomogeneousData U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  obtain ⟨C, H⟩ := leCiSupBddAboveRangeLe D P c hc
  refine ⟨⌈C⌉₊, fun U y N r o d => ?_⟩
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' := fun i j => ofRealIdentity_6 (m := N ^ 2) ((b i j).trans_eq (by rw [Nat.cast_pow]))
  refine ⟨idealBound ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i

theorem polynomialNeEval (a : IntermediateFieldMatrixSubmoduleData D U t x) : ad D.L ℝ x *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0 := a.2 _ a.1 (valueEqZero_5 _)
theorem xEqY_17 (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (o : D.SubSubmoduleCondition U y) (m : x ∈ D.submoduleSubmodule U y) (a : IntermediateFieldMatrixSubmoduleData D U t x) (b : IntermediateFieldMatrixSubmoduleData D U t y) : x = y := by
  let Z := U ⊓ Submodule.comap (ad D.L ℚ (zeroLocusGt t)).mulVecLin ⊥
  have z : ∀ w ∈ Z, ad D.L ℚ (zeroLocusGt t) *ᵥ w = 0 := fun _ => And.right
  have h : ∀ w ∈ Z, ad D.L ℝ y *ᵥ isAdicCompleteIdeal w = 0 := fun w k => b.2 w k.1 (by rw [mulVecDotProductEq, z w k, neg_zero])
  have e := ((dimInProof_3 D ⊥ y (TorCondition.submoduleMemBot o.1)).2.1 Z ⟨o.1, fun u k w l => ⟨o.2.1 u k.1 w l.1, (arithmeticEqMvPolynomial _ _ _).trans (by
      rw [z u k, z w l, valueEqZero, zero_mulVec, mulVec_zero, add_zero])⟩, fun w k => by rw [h w k]; exact zero_mem _⟩
    fun _ k => ⟨k.1, TorCondition.submoduleBound bot_le k.2⟩).2 (Nat.div_le_div_right (Submodule.finrank_mono fun w k => by
      have := mulVecLinApplyMulVecMulVecEq o.1 k.2
      rw [show ad D.L ℝ y *ᵥ w = 0 from wMembership (W := ⊥) h w k.1, mulVec_zero, zero_eq_neg] at this
      exact this ▸ zero_mem _))
  refine sub_eq_zero.1 ((submoduleIff (W := ⊥)).2 (fun w (k : w = 0) => k ▸ funext fun _ => Rat.cast_zero)
    (e.ge ⟨m.1, submoduleIdentity_4.ge ⟨m.2, submoduleIffMatrix.2 ?_⟩⟩).2)
  rw [← matrixIdentity_12, mulVec_sub, mulVecDotProductEq _ x, mulVecDotProductEq _ y, polynomialNeEval a, polynomialNeEval b, sub_self]
  exact zero_mem _
theorem mulVecLinArithmeticAction_2 (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (a : IntermediateFieldMatrixSubmoduleData D U t x) : IntermediateFieldMatrixSubmoduleData D (U.map (algebraMapIffMul γ).mulVecLin) (γ.1 *ᵥ t) (arithmeticAction γ x) := by
  refine ⟨⟨_, a.1, (castInProof _ _).symm⟩, ?_⟩
  rintro _ ⟨b, m, rfl⟩ e
  rw [castInProof] at e
  have e' : ad D.L ℝ x *ᵥ isAdicCompleteIdeal b = 0 := a.2 b m (by
    rw [← one_mulVec (ad D.L ℚ b *ᵥ _), ← (idealIdentityIdentity γ).2, ← mulVec_mulVec, (MvPolynomialIsHomogeneousCondition.colIdentity (idealIdentityIdentity_3 h) b (zeroLocusGt t)).trans e, mulVec_zero])
  rw [HdImpl, mulVecLin_apply, TorCondition.matrixIdentity_113, TorCondition.matrixEqArithmeticAction]
  exact (MvPolynomialIsHomogeneousCondition.colIdentity (idealIdentityIdentity_3 h) x (isAdicCompleteIdeal b)).symm.trans (by rw [e', mulVec_zero])
theorem matrixIdentity_77 (h : ArithmeticActionCondition_2 D.L D.y₀ γ) : (matrixInProof_33 γ.1)ᵀ * D.summableGtExp (arithmeticAction γ x) = D.summableGtExp x * matrixInProof_33 γ⁻¹.1 := by
  change (idealIdentity ℝ γ)ᵀ * -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L (idealIdentity ℝ γ *ᵥ x)) = -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L x) * idealIdentity ℝ γ⁻¹
  rw [MvPolynomialIsHomogeneousCondition.matrixInProof_21 (idealIdentityIdentity_3 h) (idealIdentityIdentity γ).1, mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, idealIdentityIdentity_4 h]
theorem equivPerm_3 (h : ad D.L ℝ x *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0) : (matrixInProof_33 (ad D.L ℤ t))ᵀ * D.summableGtExp x = D.summableGtExp x * matrixInProof_33 (-ad D.L ℤ t) := by
  have c : Commute (ad D.L ℝ x) (ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt t))) := sub_eq_zero.1 (by rw [← mulIdentity_3, h, valueEqZero])
  have e : matrixInProof_33 (ad D.L ℤ t) = ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt t)) := by
    rw [matrixIdentity_12, matrixSumApplyEq]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  rw [show matrixInProof_33 (-ad D.L ℤ t) = -matrixInProof_33 (ad D.L ℤ t) from Matrix.ext fun _ _ => Int.cast_neg _, e, Dt.summableGtExp, neg_mul_neg, mul_neg,
    ← mul_assoc, mulIdentity_13, neg_mul, neg_neg, mul_assoc, mul_assoc,
    ((Commute.one_left _).add_left ((c.pow_left 2).smul_left (2 : ℝ))).eq]

open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
theorem t3Impl (leCiSupBddAboveRangeLe : LieDerivationCondition) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (oneLtLog : MvPolynomialSubgroupCondition) (smImpl : MatrixCondition_3) (bs : BSImpl) :
    SpanBoundArithmeticActionCondition := fun D P P' c hc => by
  obtain ⟨a, ha⟩ := smImpl D
  obtain ⟨C1, h1⟩ := powBoundInProof_36 leCiSupBddAboveRangeLe P hc
  obtain ⟨C2Impl, h2⟩ := powBoundInProof_36 leCiSupBddAboveRangeLe P' hc
  obtain ⟨fEqFinrank, h3⟩ := bs D P P' c hc
  obtain ⟨logHeightDistinct, h4⟩ := bs D P' P' c hc
  obtain ⟨k, hk⟩ := isPullbackSpec ((2 * (C C2Impl * .X ^ 2 + C ⌈logHeightDistinct⌉₊ * (.X + 1) + C ⌈fEqFinrank⌉₊ * (C D.n * (((C C1 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun y U X Y r tiImpl d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, optionEquivLeftEqPolynomial, -⟩ := addBound_3 D U y tiImpl.1
  obtain ⟨N, nb, totalDegreeEqElim⟩ := (ha (D.cenImpl U) _ ((ha U _ (h1 U y X r tiImpl.1 d).1).2 ⊥ (show (⊥ : CoeffConstantZeroCondition D.n) ≤ _ from bot_le)).2).1 y optionEquivLeftEqPolynomial
  obtain ⟨v, idealSpan⟩ := ((addBound_3 D _ y optionEquivLeftEqPolynomial).2.1 N).1 totalDegreeEqElim
  obtain ⟨S, S1, S2Impl⟩ := countImpl (C2Impl * X ^ 2 + ⌈logHeightDistinct⌉₊ * (Y + 1) + ⌈fEqFinrank⌉₊ * (D.n * N ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : MatrixMvPolynomialCondition D.n ℝ) => ∃ V t, D.SubSubmoduleCondition V p ∧ D.AddSubmonoidFormIsHomogeneousData V X (of fun i j => d (0, i, j)) ∧
      IntermediateFieldMatrixSubmoduleData D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (N : ℝ) • p - matrixInProof_33 (of fun i j => d (2, i, j)) *ᵥ y ∈ submoduleInProof_2 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, a4Impl, ackBound_2⟩ ⟨V', t', b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩
    obtain rfl := le_antisymm (idealBound a2 a1 fun _ => (b2Impl.2 _).1) (idealBound b2Impl b1Impl fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (injectiveLieAlgebra D.mem
      (by rw [matrixSumApplyEq, matrixSumApplyEq, a4Impl, b4Impl] : ad D.L ℚ (zeroLocusGt t) = ad D.L ℚ (zeroLocusGt t'))) i)
    refine xEqY_17 dimInProof_3 b1Impl ⟨a1.1, ((submoduleInProof_2 V).smul_mem_iff (valuationBound_7 idealSpan).ne').1 ?_⟩ a3 b3Impl
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem ackBound_2 pointSubmoduleLePow)
  refine ⟨S, S1.trans (le_trans ?_ (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  · have := X.le_add_right Y
    have := Y.le_add_left X
    have : N ≤ ((C1 * (X + Y) ^ 2 + 2) ^ a + 2) ^ a := nb.trans (by gcongr)
    gcongr
  have g := (((lv D 3).1 γ).1 hγ).1
  have hSubringIdentity_2 := ((dimInProof_3 D U y tiImpl.1).1 x m).1
  have o' := (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g hSubringIdentity_2).1
  obtain ⟨-, v', hSubringEqIdealSpan, b1Impl⟩ := h2 _ _ X r' o' (TorCondition.mulVecLinInProof g d)
  have p' := mulVecLinArithmeticAction_2 g pi
  have b2Impl := h4 _ _ _ _ (Y + 1 : ℕ) r' r' (equivPerm_3 (polynomialNeEval p')) (by positivity) (by
    have : (γ.1 *ᵥ t) ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ γ.1 *ᵥ t = lamNeZero_2 D t t := by
      conv_rhs => rw [lamNeZero_2, ← idealIdentityIdentity_4 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [neg_mul, trace_neg, ← traceIdentity, this]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have b3Impl := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * N ^ 2 + 1 : ℕ) r r' (by
    rw [mulIdentity_21, mulIdentity_21, transpose_mul, mul_assoc, matrixIdentity_77 g, ← mul_assoc, primrecGtPair idealSpan (addBound_3 D U x hSubringIdentity_2).2.2.2.1, ← mul_assoc]
    refine congrArg (· * _) (mvPolynomialIdentity_4 fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, traceIdentity_2, traceIdentity_2, TorCondition.matrixIdentity_241 optionEquivLeftEqPolynomial m.2 (valuationEqOne_3 idealSpan b)]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact primrecGt idealSpan optionEquivLeftEqPolynomial)
  refine S2Impl (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', hSubringEqIdealSpan, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(b1Impl i j).trans (Nat.cast_le.2 (by omega)), (ofRealIdentity_6 (b2Impl i j)).trans (Nat.cast_le.2 (by omega)),
      (ofRealIdentity_6 (b3Impl i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := p3Impl idealSpan optionEquivLeftEqPolynomial hz
    rw [mulVec_sub, mulEqZero optionEquivLeftEqPolynomial (valuationEqOne_3 idealSpan u) fun z k => (subInProof_7 idealSpan u k).trans (mul_eq_zero_of_right _
      (((oneLtLog D).2 y tiImpl.1.1).2.2 U ((dimInProof_2 D U y).2 tiImpl).2.1 u hu z k)), sub_zero] at e
    change (N : ℝ) • matrixInProof_33 γ.1 *ᵥ x - matrixInProof_33 (γ.1 * v) *ᵥ y ∈ _
    rw [mulIdentity_21, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add]
    exact TorCondition.arithmeticActionMemSubmodule (Submodule.smul_mem _ _ (add_mem m.2 hu))

theorem subIff_2 {V : CoeffConstantZeroCondition D.n} (o : D.SubSubmoduleCondition U x) (hy : y ∈ D.X) (hm : U ≤ D.subDep y) (m : x - y ∈ submoduleInProof_2 U) (a : D.IntegralIdentityLogCondition V x)
    (b : ∀ u ∈ V, ∀ u' ∈ V, ad D.L ℚ u *ᵥ u' ∈ D.subDep x) : D.IntegralIdentityLogCondition (U ⊔ V ⊓ matrixInProof_96 D U U) y ∧
      ∀ u ∈ U ⊔ V ⊓ matrixInProof_96 D U U, ∀ u' ∈ U ⊔ V ⊓ matrixInProof_96 D U U, ad D.L ℚ u *ᵥ u' ∈ D.subDep y := by
  have key : ∀ W, U ≤ W → (∀ u ∈ V ⊓ matrixInProof_96 D U U, ∀ u' ∈ V ⊓ matrixInProof_96 D U U, ad D.L ℚ u *ᵥ u' ∈ W) →
      ∀ u ∈ U ⊔ V ⊓ matrixInProof_96 D U U, ∀ u' ∈ U ⊔ V ⊓ matrixInProof_96 D U U, ad D.L ℚ u *ᵥ u' ∈ W := fun W l k u p u' p' => by
    obtain ⟨c, hc, e, he, rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨c', hc', e', heImpl, rfl⟩ := Submodule.mem_sup.1 p'
    rw [addIdentity_2, add_mulVec, mulVec_add, mulVec_add, mulVecDotProductEq e c']
    exact add_mem (l (add_mem (o.2.1 c hc c' hc') (submoduleIffMul.1 heImpl.2 c hc)))
      (add_mem (l (neg_mem (submoduleIffMul.1 he.2 c' hc'))) (k e he e' heImpl))
  refine ⟨⟨hy, key _ le_sup_left fun u p u' p' => Submodule.mem_sup_right ⟨a.2.1 u p.1 u' p'.1, submoduleIffMul.2 fun c k => ?_⟩, ?_⟩,
    key _ hm fun u p u' p' => (sInf_le ⟨(subDep_2 hy).2.1, ?_⟩ : D.subDep x ≤ D.subDep y) (b u p.1 u' p'.1)⟩
  · rw [arithmeticEqMvPolynomial, mulVecDotProductEq u]
    exact add_mem (submoduleIffMul.1 p'.2 _ (submoduleIffMul.1 p.2 c k)) (neg_mem (submoduleIffMul.1 p.2 _ (submoduleIffMul.1 p'.2 c k)))
  · rw [← sub_sub_cancel x y]
    refine sub_mem (TorCondition.submoduleBound le_sup_right (submoduleIdentity_4.ge ⟨a.2.2, toRMemSubmodule.2 fun φ => submoduleIffMul.2 fun c k => ?_⟩))
      (TorCondition.submoduleBound le_sup_left m)
    rw [mulVecDotProductEq, ← matrixIdentityMapNegEq]
    exact neg_mem (toRMemSubmodule.1 (o.2.2 c k) φ)
  · rw [← sub_add_cancel x y]
    exact add_mem (TorCondition.submoduleBound hm m) (subDep_2 hy).2.2

theorem powBoundInProof_10 (fractionRingAlgebraMap : SubmoduleIsHomogeneousCondition) (leCiSupBddAboveRangeLe : LieDerivationCondition) (lv : F.CanonicalHeightsImpl) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (smImpl : MatrixCondition_3) (ltOfLeOfNeSubAddCancel : PrimesIntegralIdentityCondition) : PrimesSubCondition := fun D => by
  obtain ⟨c, PP, hc, R⟩ := fractionRingAlgebraMap D
  obtain ⟨a, ha⟩ := smImpl D
  choose C1 h1 using fun P : memPts D.n => powBoundInProof_36 leCiSupBddAboveRangeLe P hc
  obtain ⟨k, hk⟩ := isPullbackSpec ((((C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun U y x X N₁ o hm m d ofRealIdentity => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R x m.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g ((dimInProof_3 D U y o).1 x m).1).1
  have e := (mulVecLinArithmeticAction D D _ U y ((lv D 1).2 γ g) o).2.2.2.1
  rw [TorCondition.matrixEqArithmeticAction] at e
  obtain ⟨V, a1, a2, d'⟩ := (((ltOfLeOfNeSubAddCancel D).2 x m.1).2 N₁ ofRealIdentity).1 γ hγ
  obtain ⟨b1Impl, b2Impl⟩ := subIff_2 o' (TorCondition.aevalMemO g o.1) (e ▸ Submodule.map_mono hm) ((TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g o).2.1.le ⟨x, m, rfl⟩).2 a1 a2
  have l := Finset.le_sup (f := C1) hP
  have s1 := mono (Y := PP.sup C1 * (X + N₁) ^ 2) (h1 P _ _ X r o' (TorCondition.mulVecLinInProof g d)).1 (by gcongr; omega)
  have s2 := mono (Y := PP.sup C1 * (X + N₁) ^ 2) (h1 P _ _ N₁ r (submoduleSpanInduction a1) d').1 (by gcongr; omega)
  obtain ⟨N, nb, totalDegreeIffEval⟩ := (ha _ _ (submoduleEqTop (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ (mono s2 (Nat.le_add_left _ _))).2 _
    (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))).1 (Nat.le_add_right _ _)))).1 _ (submoduleSpanInduction b1Impl)
  have := (((ltOfLeOfNeSubAddCancel D).2 _ b1Impl.1).2 N ⟨_, b1Impl, b2Impl, totalDegreeIffEval⟩).1 γ⁻¹ (inv_mem hγ)
  rw [← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval] at this
  exact ⟨N, this, nb.trans (hk _)⟩

end PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory
