import P.PureShimuraVarieties.AdelicGaloisAction.TransposeMulEquivFun
import P.PureShimuraVarieties.HermitianSymmetricDomains.SqPosOfNeZeroExpSeriesHasSumExp
import P.PureShimuraVarieties.RootsAndWeights.DiagonalEqZero
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
open NormedSpace (exp)
variable {n m r : ℕ} {L : LieLattice n} {L' : LieLattice m} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : MatrixMvPolynomialCondition n ℝ}
  {J' : MatrixMvPolynomialCondition m ℝ} {U : CoeffConstantZeroCondition n}

theorem comapIdentityIffSubmodule {y : MatrixMvPolynomialCondition n ℝ} : comapIdentity y ∈ integralBound U ↔ y ∈ submoduleInProof_2 U :=
  ⟨fun a => toRMemSubmodule.2 fun φ => toCMemIntegralBound.1 a (φ ∘ₗ reLm.restrictScalars ℚ),
    fun a => toCMemIntegralBound.2 fun φ => toRMemSubmodule.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩
theorem integralBoundMembership_3 (σ : valuationSubringArithmeticAction) : ∀ v ∈ integralBound U, S σ v ∈ integralBound U := fun _ u => Submodule.mem_comap.1 ((Submodule.span_le (p := (integralBound U).comap (S σ))).2
  (by rintro _ ⟨x, a, rfl⟩; exact Submodule.mem_comap.2 (Submodule.subset_span ⟨x, a, (mapRatCastMatrixEq σ x).symm⟩)) u)
open scoped Matrix.Norms.Operator in
theorem expIdentity_16 {φ : Matrix (Fin n) (Fin m) ℝ} {M : FlipCondition m ℝ} {N : FlipCondition n ℝ} (h : φ * M = N * φ) : φ * exp M = exp N * φ := by
  have p : ∀ s : ℕ, φ * M ^ s = N ^ s * φ := fun s => by
    induction s with
    | zero => simp
    | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h, pow_succ, Matrix.mul_assoc]
  have a := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map (Matrix.addMonoidHomMulLeft φ)
    (continuous_const.matrix_mul continuous_id)
  refine a.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) N).map (Matrix.addMonoidHomMulRight φ)
    (continuous_id.matrix_mul continuous_const) using 1
  exacts [funext fun s => by simp [p], rfl]

theorem addEqSub {Φ : Matrix (Fin n) (Fin m) ℝ} (h : J ∈ pts L) (h' : J' ∈ pts L') (inj : Function.Injective Φ.mulVec)
    (hr : ∀ x, Φ * ad L' ℝ x = ad L ℝ (Φ *ᵥ x) * Φ) (z : ad L ℝ (J - Φ *ᵥ J') * Φ = 0) {q : ℝ} (q0 : 0 < q)
    (k : Φᵀ * isKillingDistinct L ℝ * Φ = q • isKillingDistinct L' ℝ) {V : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)} (powIdentity_6 : ∀ x, x ∈ V ↔ ∃ y, Φ *ᵥ y = x) :
    (fun y => J + Φ *ᵥ (y - J')) '' hermitianDomain L' J' = {x ∈ hermitianDomain L J | x - J ∈ V} := by
  have hb : ∀ x y, Φ *ᵥ ad L' ℝ x *ᵥ y = ad L ℝ (Φ *ᵥ x) *ᵥ Φ *ᵥ y := fun x y => by rw [mulVec_mulVec, hr, mulVec_mulVec]
  have z' : ∀ x, ad L ℝ (Φ *ᵥ x) *ᵥ (J - Φ *ᵥ J') = 0 := fun x => by rw [mulVecDotProductEq, mulVec_mulVec, z, zero_mulVec, neg_zero]
  have e : Φ * ad L' ℝ J' = ad L ℝ J * Φ := by rwa [subIdentity, Matrix.sub_mul, sub_eq_zero, ← hr, eq_comm] at z
  have etaleLam : Φ * matrixInProof_21 L' J' = matrixInProof_21 L J * Φ := by
    rw [matrixInProof_21, matrixInProof_21, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, e, Matrix.mul_assoc,
      e, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  refine Set.Subset.antisymm ?_ fun x ⟨a, b⟩ => ?_
  · rintro _ ⟨y, a, rfl⟩
    obtain ⟨b, c, rfl⟩ := (isClosedIdentity h').1.le a
    obtain ⟨Y, -, d, -⟩ := expIdentity_27 h' c
    refine ⟨?_, (powIdentity_6 _).2 ⟨_, (add_sub_cancel_left _ _).symm⟩⟩
    have := normedSpaceEqExp ((z' Y).trans (zero_smul ℝ _).symm)
    rw [Real.exp_zero, one_smul, mulVec_sub, mulVec_mulVec, ← expIdentity_16 (hr Y), ← mulVec_mulVec, ← d] at this
    convert expMembership (Φ *ᵥ Y) (mem_connectedComponentIn h : J ∈ hermitianDomain L J) using 1
    beta_reduce
    rw [mulVec_sub, eq_add_of_sub_eq this]; abel
  · obtain ⟨c, d, rfl⟩ := (isClosedIdentity h).1.le a
    obtain ⟨c, rfl⟩ := (powIdentity_6 c).1 ((subIff_25 (D := ⟨n, L, J, h⟩) h d (fun u s v t => by
      obtain ⟨u, rfl⟩ := (powIdentity_6 u).1 s
      obtain ⟨v, rfl⟩ := (powIdentity_6 v).1 t
      exact (powIdentity_6 _).2 ⟨_, hb u v⟩) fun u s => by
      obtain ⟨u, rfl⟩ := (powIdentity_6 u).1 s
      exact (powIdentity_6 _).2 ⟨ad L' ℝ J' *ᵥ u, by rw [mulVec_mulVec, e, mulVec_mulVec]⟩).1 b)
    obtain ⟨w, hw⟩ := (powIdentity_6 _).1 b
    have m : c ∈ fromBlocksIdentity L' J' := ⟨inj (by rw [mulVec_mulVec, etaleLam, ← mulVec_mulVec, d.1, mulVec_neg]), by
      have := (d.2.conjTranspose_mul_mul_same inj).smul (inv_pos.2 q0)
      rwa [conjTranspose_eq_transpose_of_trivial, PureShimura.L.matrixInProof_17, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.sub_mul, ← hr, Matrix.one_mul,
        show Φ - Φ * ad L' ℝ c = Φ * (1 - ad L' ℝ c) by rw [Matrix.mul_sub, Matrix.mul_one], ← Matrix.mul_assoc _ Φ, Matrix.neg_mul,
        Matrix.mul_assoc _ _ Φ, ← etaleLam, ← Matrix.mul_assoc, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k, smul_mul_assoc,
        ← smul_neg, smul_mul_assoc, inv_smul_smul₀ q0.ne'] at this⟩
    refine ⟨J' + w, (isClosedIdentity h').1.ge ⟨c, m, ((evalIff_5 m).2 (inj ?_)).symm⟩, by simp [hw]⟩
    have s := (evalIff_5 (z := J) d).1 rfl
    have t := z' c
    simp only [sub_mulVec, add_mulVec, one_mulVec, mulVec_add, mulVec_sub, hb, hw] at s t ⊢
    linear_combination (norm := module) s + (2 : ℝ) • t

theorem mulVecDotProductEq_14 (σ : valuationSubringArithmeticAction) (x y : MatrixMvPolynomialCondition n ℂ) : S σ x ⬝ᵥ isKillingDistinct L ℂ *ᵥ S σ y = σ (x ⬝ᵥ isKillingDistinct L ℂ *ᵥ y) :=
  show (σ ∘ x) ⬝ᵥ isKillingDistinct L ℂ *ᵥ (σ ∘ y) = _ by simp [isKillingDistinct, mulVec, dotProduct]
theorem comapIdentityIdentity_13 (x y : MatrixMvPolynomialCondition n ℝ) : ((x ⬝ᵥ isKillingDistinct L ℝ *ᵥ y : ℝ) : ℂ) = comapIdentity x ⬝ᵥ isKillingDistinct L ℂ *ᵥ comapIdentity y := by simp [comapIdentity, isKillingDistinct, mulVec, dotProduct]
theorem matrixIdentity_3 (P : IntermediateFieldMatrixSubmoduleData L' J' E A ⊤) {φ : Matrix (Fin n) (Fin m) ℤ} (inj : Function.Injective (matrixInProof_49 φ).mulVec)
    (hm : ∀ x y, matrixInProof_49 φ *ᵥ B L' x y = B L (matrixInProof_49 φ *ᵥ x) (matrixInProof_49 φ *ᵥ y)) : ∃ q : ℚ, 0 < q ∧ (matrixInProof_65 φ)ᵀ * isKillingDistinct L ℝ * matrixInProof_65 φ = q • isKillingDistinct L' ℝ := by
  have t := triImpl P
  let o : Fin r := ⟨0, P.aevalIff_3.2⟩
  have hf : B L' (B L' (P.e o) (P.f o)) (P.f o) = -(2 : ℂ) • P.f o := by rw [t.relIndexIdentity, t.two]; simp
  obtain ⟨N', a⟩ := addIdentity_238 rfl (t.evalIdentity_22 o) hf (t.e0 o)
  obtain ⟨N, b⟩ := addIdentity_238 (hm (P.e o) (P.f o)).symm (by rw [← hm, t.evalIdentity_22, mulVec_smul]) (by rw [← hm, hf, mulVec_smul])
    fun z => t.e0 o (inj (z.trans (mulVec_zero _).symm))
  obtain ⟨q, q0, hq⟩ : ∃ q : ℚ, 0 < q ∧ (q : ℂ) * (N' + 4 : ℕ) = (N + 4 : ℕ) := ⟨(N + 4 : ℕ) / (N' + 4 : ℕ), by positivity, by
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]⟩
  obtain ⟨β, hβ⟩ : ∃ β : MatrixMvPolynomialCondition m ℂ →ₗ[ℂ] MatrixMvPolynomialCondition m ℂ →ₗ[ℂ] ℂ, ∀ x y,
      β x y = (matrixInProof_49 φ *ᵥ x) ⬝ᵥ isKillingDistinct L ℂ *ᵥ matrixInProof_49 φ *ᵥ y - q * x ⬝ᵥ isKillingDistinct L' ℂ *ᵥ y :=
    ⟨toBilin' ((matrixInProof_49 φ)ᵀ * isKillingDistinct L ℂ * matrixInProof_49 φ - (q : ℂ) • isKillingDistinct L' ℂ), fun x y => by
      rw [toBilin'_apply', sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec x, vecMul_transpose, smul_eq_mul]⟩
  have := diagonalEqZero (β := β) (fun x u v => by rw [hβ, hβ, hm, hm, fderivIdentityEvalEq, fderivIdentityEvalEq, fderivIdentityEvalEq, fderivIdentityEvalEq, vecMulTransposeDotProductMulVecEq, vecMulTransposeDotProductMulVecEq]; ring) P
    (fun x y => by rw [hβ, hβ, traceIdentityTraceMulCommEq, traceIdentityTraceMulCommEq x]) (fun σ x z => LinearMap.ext fun y => by
      rw [← xIdentity_8 σ y, hβ, ← matrixIdentity_326, ← matrixIdentity_326, mulVecDotProductEq_14, mulVecDotProductEq_14, ← map_ratCast σ q, ← map_mul, ← map_sub, ← hβ, z]; simp) (o := o)
    (by rw [hβ, a, b, hq, sub_self])
  refine ⟨q, q0, PureShimura.L.mvPolynomialIdentity_4 fun u v => ofReal_injective ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, smul_mulVec, dotProduct_smul, Rat.smul_def, ofReal_mul,
    comapIdentityIdentity_13, comapIdentityIdentity_13, comapIdentityEqMatrix_2, comapIdentityEqMatrix_2, ofReal_ratCast, ← sub_eq_zero, ← hβ, this, LinearMap.zero_apply]

theorem existsMatrixMatrix_4 (s : Lie.Sub L (integralBound U)) : ∃ (m : ℕ) (L' : LieLattice m) (φ : Matrix (Fin n) (Fin m) ℤ) (ψ : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition m ℂ),
    (∀ x y, matrixInProof_49 φ *ᵥ B L' x y = B L (matrixInProof_49 φ *ᵥ x) (matrixInProof_49 φ *ᵥ y)) ∧ (∀ x, zeroLocusGt x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧ (∀ x, matrixInProof_49 φ *ᵥ x ∈ integralBound U) ∧
      (∀ x, ψ (matrixInProof_49 φ *ᵥ x) = x) ∧ (∀ v ∈ integralBound U, matrixInProof_49 φ *ᵥ ψ v = v) ∧ (∀ σ v, S σ (ψ v) = ψ (S σ v)) ∧ ∀ v, subalgebraInProof E v → subalgebraInProof E (ψ v) := by
  let ι : MatrixMvPolynomialCondition n ℤ →ₗ[ℤ] MatrixMvPolynomialCondition n ℂ := ((Int.castAddHom ℂ).compLeft (Fin n)).toIntLinearMap
  have isAlgebraicIff : ∀ x : MatrixMvPolynomialCondition n ℤ, adjoinEqA x ∈ integralBound U ↔ zeroLocusGt x ∈ U := fun x => by
    rw [← submoduleIff_8, ← comapIdentityIffSubmodule, show comapIdentity (isAdicCompleteIdeal (zeroLocusGt x)) = adjoinEqA x from funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt, adjoinEqA]]
  obtain ⟨m, L', Θ, a, b, c⟩ := weierstrassPIdentity (L' := L) (Λ := (((integralBound U).restrictScalars ℤ).comap ι).map ι)
    ((IsNoetherian.noetherian _).map _) (by
      rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
      exact ⟨_, show adjoinEqA (ad L ℤ x *ᵥ y) ∈ integralBound U by rw [mulVecDotProductEq_8]; exact s _ u _ v, mulVecDotProductEq_8 x y⟩)
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (singleIdentity_12 j)⟩
  obtain ⟨φ, hφ⟩ := algebraMapLeMul (Θ := 1) Θ.mulVecLin fun j => (d j).imp fun x u => (one_mulVec _).trans u.2
  obtain rfl : matrixInProof_49 φ = Θ := ext_iff_mulVec.2 fun v => (one_mulVec _).symm.trans (hφ v)
  have existsEqNegOfNatSmul : Function.Injective (adjoinEqA (n := n)) := fun _ _ e => funext fun i => Int.cast_injective (congrFun e i)
  have la : ∀ x, zeroLocusGt x ∈ U ↔ ∃ y, x = φ *ᵥ y := fun x => ⟨fun u => ((b _).1 ⟨x, (isAlgebraicIff x).2 u, rfl⟩).imp fun y e =>
    existsEqNegOfNatSmul (e.symm.trans (mulIdentity_14 φ y).symm), fun ⟨y, e⟩ => by
      obtain ⟨z, u, v⟩ := (b _).2 ⟨y, rfl⟩
      exact (isAlgebraicIff x).1 (by rw [e, mulIdentity_14, ← v]; exact u)⟩
  obtain ⟨ψ, hψ⟩ := (φ.map (Int.cast : ℤ → ℚ)).mulVecLin.exists_leftInverse_of_injective (eq_bot_iff.2 fun x (u : _ *ᵥ x = 0) => by
    obtain ⟨e, y, e0, y1Impl, y2⟩ := den x
    obtain rfl : y = 0 := a (show matrixInProof_49 φ *ᵥ adjoinEqA y = matrixInProof_49 φ *ᵥ adjoinEqA 0 by
      rw [y2, mulVec_smul, ← castEqMatrix, u, ← mulIdentity_14, mulVec_zero]; exact funext fun i => by simp [idealEqFinrank, adjoinEqA])
    exact funext fun i => by simpa [zeroLocusGt, e0] using congrFun y1Impl i)
  have k : ∀ x, (LinearMap.toMatrix' ψ).map (Rat.castHom ℂ) *ᵥ matrixInProof_49 φ *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, show matrixInProof_49 φ = (φ.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℂ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm,
      ← Matrix.map_mul, ← LinearMap.toMatrix'_toLin' (φ.map _), ← LinearMap.toMatrix'_comp, toLin'_apply', hψ]
    simp
  refine ⟨m, L', φ, mulVecLin _, c, la, fun x => ?_, k, fun v u => ?_, fun σ v => (mulVecDotProductEq_5 σ v _).trans
    (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast σ _)), fun v u i => show ∑ j, ((_ : ℚ) : ℂ) * v j ∈ E from
      sum_mem fun j _ => mul_mem (SubfieldClass.ratCast_mem E _) (u j)⟩
  · exact wMembership_3 (fun j => (d j).elim fun _ u => Set.mem_of_eq_of_mem u.2.symm u.1) x
  · obtain ⟨x, rfl⟩ := (Submodule.span_le (p := LinearMap.range (matrixInProof_49 φ).mulVecLin)).2 (Set.image_subset_iff.2 fun x u => by
      obtain ⟨e, y, e0, y1Impl, y2⟩ := den x
      obtain ⟨z, rfl⟩ := (la y).1 (y1Impl ▸ U.smul_mem _ u)
      exact (Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 e0)).1 ⟨adjoinEqA z, (mulIdentity_14 φ z).symm.trans y2⟩) u
    exact congrArg _ (k x)

theorem fullEqMatrix (h : J ∈ pts L) (P : IntermediateFieldMatrixSubmoduleData L J E A U) : ∃ (m : ℕ) (L' : LieLattice m) (φ : Matrix (Fin n) (Fin m) ℤ), ∃ J' ∈ pts L',
    (RankMatrixCondition L L' φ ∧ ad L ℝ (J - matrixInProof_65 φ *ᵥ J') * matrixInProof_65 φ = 0 ∧ (∀ x, zeroLocusGt x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧
      (fun y => J + matrixInProof_65 φ *ᵥ (y - J')) '' hermitianDomain L' J' = {x ∈ hermitianDomain L J | x - J ∈ submoduleInProof_2 U} ∧
      (∃ q : ℚ, 0 < q ∧ (matrixInProof_65 φ)ᵀ * isKillingDistinct L ℝ * matrixInProof_65 φ = q • isKillingDistinct L' ℝ) ∧ ∃ P' : IntermediateFieldMatrixSubmoduleData L' J' E A ⊤, P'.μ = P.μ ∧ (P.FullImpl → P'.FullImpl)) ∧
    Function.Injective (matrixInProof_49 φ).mulVec ∧ (∀ x y, matrixInProof_49 φ *ᵥ B L' x y = B L (matrixInProof_49 φ *ᵥ x) (matrixInProof_49 φ *ᵥ y)) ∧
      (∀ y, matrixInProof_49 φ *ᵥ B L' (comapIdentity J') y = B L (comapIdentity J) (matrixInProof_49 φ *ᵥ y)) ∧ ∀ v, v ∈ integralBound U ↔ ∃ x, matrixInProof_49 φ *ᵥ x = v := by
  have t := triImpl P
  have s : Lie.Sub L (integralBound U) := P.gen.1.1
  have toSubmoduleInProof_2 := fun σ i => integralBoundMembership_3 σ _ (submoduleLeIntegralBound P (submoduleMembership_5 i))
  have memSupportIffCoeffSum := fun i => submoduleLeIntegralBound P (submoduleMembership_9 i)
  have matrixCons : ∀ w ∈ integralBound U, B L (comapIdentity J) w ∈ integralBound U := fun w a => (gen P (aevalEqPolynomial s s (comapIdentity J)) (fun σ i => ⟨toSubmoduleInProof_2 σ i,
    Submodule.mem_comap.2 (by rw [torsionPoints]; exact Submodule.smul_mem _ _ (toSubmoduleInProof_2 σ i))⟩) a).2
  have cenImpl : ∀ w ∈ integralBound U, (∀ x ∈ integralBound U, B L w x = 0) → w = 0 := fun w a b => mulEqZero h (integralBoundMembership_3 cjImpl) matrixCons w a fun x c => by
    have k : ∀ x ∈ integralBound U, ∀ y, toBilin' (isKillingDistinct L ℂ) w (B L x y) = 0 := fun x c y => by
      rw [toBilin'_apply', fderivIdentityEvalEq, ← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, ← fderivIdentityEvalEq, evalEqCoeff_2, b x c, neg_zero, zero_dotProduct]
    refine (toBilin'_apply' _ _ _).symm.trans (gen P (W := integralBound U ⊓ LinearMap.ker (toBilin' (isKillingDistinct L ℂ) w))
      (fun u d v e => ⟨s u d.1 v e.1, k u d.1 v⟩) (fun σ i => ⟨toSubmoduleInProof_2 σ i, ?_⟩) c).2
    have := k _ (integralBoundMembership_3 σ _ (submoduleLeIntegralBound P (submoduleMembership_11 (submoduleMembership_5 i) (submoduleMembership_9 i)))) (S σ (P.e i))
    rw [← mulVecDotProductEq_2, t.evalIdentity_22, mapMulMulVecEq, map_smul, map_ofNat] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  obtain ⟨u, u1, primrecGtUnpair⟩ := mulEqSubring h (integralBoundMembership_3 cjImpl) matrixCons s matrixCons
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at primrecGtUnpair
  obtain ⟨m, L', φ, ψ, hm, la, mU, natAddIdentity, natAddIdentity_2, natAddEqAppend, hToBilin⟩ := existsMatrixMatrix_4 (E := E) s
  have inj : Function.Injective (matrixInProof_49 φ).mulVec := Function.LeftInverse.injective natAddIdentity
  obtain ⟨J', hJImpl⟩ := isNonarchimedeanIff ((natAddEqAppend cjImpl u).trans (congrArg ψ (sub_eq_zero.1 (cenImpl _ (sub_mem (integralBoundMembership_3 cjImpl u u1) u1) fun x a => by
    rw [map_sub, LinearMap.sub_apply, ← primrecGtUnpair x a, ← xIdentity_31 x, ← mulVecDotProductEq_2, ← primrecGtUnpair _ (integralBoundMembership_3 cjImpl x a), mulVecDotProductEq_2, comapIdentityIdentity_9, sub_self]))))
  have hj : ∀ y, matrixInProof_49 φ *ᵥ B L' (comapIdentity J') y = B L (comapIdentity J) (matrixInProof_49 φ *ᵥ y) := fun y => by rw [hm, hJImpl, natAddIdentity_2 u u1, primrecGtUnpair _ (mU y)]
  have h' : J' ∈ pts L' := jMemPts {()} (Θ := fun _ => matrixInProof_49 φ) h (fun _ _ _ => star_intCast _) (fun _ => hm) (fun _ => hj)
    (fun x a => inj ((a _ (Finset.mem_singleton_self _)).trans (mulVec_zero _).symm)) fun x a => inj ((cenImpl _ (mU x) fun v b => by
      rw [← natAddIdentity_2 v b, ← hm, a, mulVec_zero]).trans (mulVec_zero _).symm)
  have be : ∀ σ i, matrixInProof_49 φ *ᵥ S σ (ψ (P.e i)) = S σ (P.e i) := fun σ i => by rw [natAddEqAppend, natAddIdentity_2 _ (toSubmoduleInProof_2 σ i)]
  have b1Impl : ∀ i, matrixInProof_49 φ *ᵥ ψ (P.e i) = P.e i := be (.refl ℂ)
  have b2Impl := fun i => natAddIdentity_2 _ (memSupportIffCoeffSum i)
  have i0 : ∀ x, matrixInProof_49 φ *ᵥ x = 0 → x = 0 := fun x a => inj (a.trans (mulVec_zero _).symm)
  have smImpl : ∀ W : Submodule ℂ (MatrixMvPolynomialCondition m ℂ), Lie.Sub L' W → Lie.Sub L (W.map (matrixInProof_49 φ).mulVecLin) := by
    rintro W w _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, w x a y b, hm x y⟩
  have bkImpl : ∀ (W : Submodule ℂ (MatrixMvPolynomialCondition m ℂ)) x, matrixInProof_49 φ *ᵥ x ∈ W.map (matrixInProof_49 φ).mulVecLin → x ∈ W := fun W x ⟨y, a, b⟩ => inj b ▸ a
  have evalEqSuccAbove : ∀ x, x ∈ integralBound (⊤ : CoeffConstantZeroCondition m) := fun x => toCMemIntegralBound.2 fun _ => trivial
  let P' : IntermediateFieldMatrixSubmoduleData L' J' E A ⊤ := ⟨ψ ∘ P.e, ψ ∘ P.f, P.c, P.μ, P.aevalIff_3, fun i => ⟨fun z => t.e0 i ((b1Impl i).symm.trans
      ((congrArg _ z).trans (mulVec_zero _))), fun k => ⟨hToBilin _ (t.toSubmoduleInProof_2 i) k, hToBilin _ (t.memSupportIffCoeffSum i) k⟩,
      (natAddEqAppend cjImpl _).trans ((congrArg ψ (t.starIdentity_2 i)).trans (map_smul _ _ _))⟩, fun i j => ⟨(inj (show _ *ᵥ B L' (B L' (ψ _) (ψ _)) (ψ _) = _ *ᵥ _ • ψ _ by
        rw [hm, hm, mulVec_smul, b1Impl, b1Impl, b2Impl, t.he])).trans (Int.cast_smul_eq_zsmul ℂ _ _),
      fun d => i0 (B L' (ψ _) (ψ _)) (by rw [hm, b1Impl, b2Impl, t.efImpl i j d])⟩,
    fun σ i => inj (show _ *ᵥ B L' _ (S σ (ψ _)) = _ *ᵥ _ • S σ (ψ _) by rw [hj, mulVec_smul, be, torsionPoints]),
    fun σ i j => i0 (B L' (S σ (B L' (ψ _) (ψ _))) (B L' (ψ _) (ψ _))) (by
      rw [hm, ← matrixIdentity_326, hm, hm, b1Impl, b1Impl, b2Impl, b2Impl]; exact P.tor σ i j), ⟨⟨fun _ _ _ _ => evalEqSuccAbove _, fun _ _ => evalEqSuccAbove _⟩,
    fun W w x _ => bkImpl W x (gen P (smImpl W w.1) (fun σ i => ⟨_, w.2 σ i, be σ i⟩) (mU x))⟩,
    fun W w1Impl w2Impl σ i j => bkImpl W (B L' (S σ (ψ _)) (ψ _)) (by
      rw [hm, be, b1Impl]; exact P.colLeSpan _ (smImpl W w1Impl) (fun i => ⟨⟨_, (w2Impl i).1, b1Impl i⟩, _, (w2Impl i).2, b2Impl i⟩) σ i j)⟩
  obtain ⟨q, q0, hq⟩ := matrixIdentity_3 P' inj hm
  have existsEqNegOfNatSmul : ∀ k, Function.Injective (adjoinEqA (n := k)) := fun _ _ _ e => funext fun i => Int.cast_injective (congrFun e i)
  have z : ad L ℝ (J - matrixInProof_65 φ *ᵥ J') * matrixInProof_65 φ = 0 := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, subIdentity, sub_mulVec, zero_mulVec, sub_eq_zero]
    exact injectiveComapIdentity (by simp only [comapIdentityIdentity_3, comapIdentityEqMatrix_2, ← hm, hj])
  refine ⟨m, L', φ, J', h', ?_, inj, hm, hj, fun v => ⟨fun a => ⟨_, natAddIdentity_2 v a⟩, fun ⟨x, a⟩ => by rw [← a]; exact mU x⟩⟩
  exact ⟨⟨(LinearMap.finrank_range_of_inj (f := φ.mulVecLin) fun x y e => existsEqNegOfNatSmul _ (inj ((mulIdentity_14 φ x).symm.trans
    ((congrArg adjoinEqA e).trans (mulIdentity_14 φ y))))).trans (Module.finrank_fin_fun ℤ), fun x => ext_iff_mulVec.2 fun y => existsEqNegOfNatSmul _ (by
      simp only [← mulVec_mulVec, mulVecDotProductEq_8, mulIdentity_14 φ, hm])⟩, z, la, addEqSub h h' (fun x y e => injectiveComapIdentity (inj ((comapIdentityEqMatrix_2 φ x).symm.trans
    ((congrArg comapIdentity e).trans (comapIdentityEqMatrix_2 φ y))))) (fun x => ext_iff_mulVec.2 fun y => injectiveComapIdentity (by simp only [← mulVec_mulVec, comapIdentityIdentity_3, comapIdentityEqMatrix_2, hm]))
    z (Rat.cast_pos.2 q0) (hq.trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm) fun x => ⟨fun a => (isNonarchimedeanIff ((natAddEqAppend cjImpl _).trans
      (congrArg ψ (comapIdentityIdentity_9 x)))).imp fun y e => injectiveComapIdentity (by rw [comapIdentityEqMatrix_2, e, natAddIdentity_2 _ (comapIdentityIffSubmodule.2 a)]), fun ⟨y, e⟩ => comapIdentityIffSubmodule.1 (by rw [← e, comapIdentityEqMatrix_2]; exact mU _)⟩,
    ⟨q, q0, hq⟩, P', rfl, fun F σ => (F σ).imp_right fun a i j => ⟨i0 (B L' (S σ (ψ _)) (ψ _)) (by rw [hm, be, b1Impl]; exact (a i j).1),
      i0 (B L' (S σ (ψ _)) (ψ _)) (by rw [hm, be, b2Impl]; exact (a i j).2)⟩⟩
theorem valueEqZero_126 : PtsMatrixCondition_3 := fun _ _ _ h _ _ _ _ P _ =>
  let ⟨m, L', φ, J', a, b, _⟩ := fullEqMatrix h P
  ⟨m, L', φ, J', a, b⟩

end PureShimura.LT.A
