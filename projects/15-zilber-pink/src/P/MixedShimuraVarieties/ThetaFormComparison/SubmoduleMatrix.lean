import P.MixedShimuraVarieties.ThetaFormComparison.ImLmToC

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.ProjectiveVarietiesImpl
open Matrix Complex PureShimura PureShimura.L MixedShimura.S Kronecker
open SiegelModularVarieties (idealMvPowerSeries_2 SubringIsHomogeneousOneData matrixSymplecticGroup ofRealIdentity derivationInProof submoduleAddSubmonoid PrimesPminLogPminData)
open OptimalSubvarieties (analyticAtIdentity bkImpl detEqFromCols mulMembership e3Impl subringInProof_9 subalgebraInProof_3 rankLeMinpoly matrixInProof_12 baseVarInProof mapMatrixIdentity_2)
variable {n g r : ℕ} {D : Datum n} {μ₀ μ μ' : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲)

theorem mvPolynomialDistinct_10 {β δ} (h : ∀ x, ∃ y, e.ρ y * β = β * e.ρ x ∧ e.α *ᵥ y = δ *ᵥ e.α *ᵥ x) : ∃ γ, ValuationSubmonoidCondition e β δ γ := by
  choose y p q using h
  have c : ∀ k, (of fun i k => y (Pi.single k 1) i) *ᵥ Pi.single k 1 = y (Pi.single k 1) := fun k => mulVec_single_one _ k
  refine ⟨of fun i k => y (Pi.single k 1) i, toLin'.injective ((Pi.basisFun ℚ _).ext fun k => ?_), fun x =>
    LinearMap.congr_fun (f := LinearMap.mulRight ℚ β ∘ₗ e.ρ ∘ₗ mulVecLin _) (g := LinearMap.mulLeft ℚ β ∘ₗ e.ρ)
      ((Pi.basisFun ℚ _).ext fun k => ?_) x⟩
  · simp only [Pi.basisFun_apply, toLin'_apply, ← mulVec_mulVec, c, q]
  · simp only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, c]; exact p _
theorem evalEqZero_7 : PrimesPminLogPminData fun M => ∀ β β' δ γ, ValuationSubmonoidCondition e β δ γ → β * β' = 1 → subalgebraInProof M (β - 1) → subalgebraInProof 2⁻¹ β' → subalgebraInProof M (δ - 1) → subalgebraInProof 1 γ := by
  obtain ⟨l, hl⟩ := (e.ρ.prod e.α.mulVecLin).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun x y h => inj e (congrArg Prod.fst h) (congrArg Prod.snd h))
  obtain ⟨N, hN, h1⟩ := valuePos_95 (subalgebraInProof_83 (f := fun X => of fun i (_ : Unit) => (l ∘ₗ .inl ℚ _ _) X i)
    ⟨fun _ _ => by rw [map_add]; rfl, fun _ _ => by rw [map_smul]; rfl⟩ one_pos)
  refine supportedBound (dvdMulRightDvdMulLeftGt (subalgebraInProof_83 (f := fun X : FlipCondition B.D.n ℚ => LinearMap.toMatrix' (l ∘ₗ .inr ℚ _ _) * X * e.α)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos) (onePosAbsurdLt fun k => subalgebraInProof_83
      (f := fun X => X * e.ρ (Pi.single k 1) - e.ρ (Pi.single k 1) * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ (Nat.mul_pos hN two_pos)))
    ?_
  rintro M - ⟨h2, h3⟩ β β' δ γ h i p p' q
  suffices subalgebraInProof (1 : ℕ) (γ - 1) by simpa using this.ackMembership.add submoduleEqElim
  intro j k
  have := LinearMap.congr_fun hl ((γ - 1) *ᵥ Pi.single k 1)
  change l (e.ρ _, e.α.mulVecLin _) = _ at this
  rw [← Prod.fst_add_snd (_, _), map_add] at this
  convert add_mem (h1 _ (((h3 k _ p).mul p').mono 1 (by simp)) j ()) (h2 _ q j k) using 1
  have c1 : ∀ v, e.ρ ((γ - 1) *ᵥ v) = ((β - 1) * e.ρ v - e.ρ v * (β - 1)) * β' := fun v => by
    rw [show (β - 1) * e.ρ v - e.ρ v * (β - 1) = (e.ρ (γ *ᵥ v) - e.ρ v) * β by rw [sub_mul (e.ρ _), h.2]; noncomm_ring, mul_assoc, i, mul_one,
      sub_mulVec, one_mulVec, map_sub]
  have c2 : ∀ v, (LinearMap.toMatrix' (l ∘ₗ .inr ℚ _ _) * (δ - 1) * e.α) *ᵥ v = l (0, e.α *ᵥ (γ - 1) *ᵥ v) := fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← toLin'_apply (LinearMap.toMatrix' _), toLin'_toMatrix', sub_mulVec, sub_mulVec, mulVec_sub, h.coeffGt,
      one_mulVec, one_mulVec]; rfl
  exact .trans (by simp) ((congrFun this j).symm.trans (congrArg₂ (· + ·) (congrArg (fun X => l (X, 0) j) (c1 _))
    ((congrFun (c2 _) j).symm.trans (congrFun (mulVec_single_one _ k) j))))
def submoduleMatrix_10 : Matrix (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (Fin n) ℚ :=
  LinearMap.toMatrix' (⟨⟨vec, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ primrecEqAdd e)
theorem submoduleMatrixEqVec (x : MatrixMvPolynomialCondition n ℚ) : submoduleMatrix_10 e *ᵥ x = vec (primrecEqAdd e x * J (Fin g) ℚ) := by rw [← toLin'_apply, submoduleMatrix_10, toLin'_toMatrix']; rfl
theorem mvPolynomialEqFromBlocks {a b : Type} (X : Matrix a a ℚ) (Y : Matrix b b ℚ) :
    mvPolynomialInProof_5 ℝ (fromBlocks (X ⊗ₖ X) 0 0 Y) = fromBlocks (mvPolynomialInProof_5 ℝ X ⊗ₖ mvPolynomialInProof_5 ℝ X) 0 0 (mvPolynomialInProof_5 ℝ Y) := by
  ext (i | i) (j | j) <;> simp [mvPolynomialInProof_5]
theorem subalgebraFromBlocks {a b : Type} [DecidableEq a] [DecidableEq b] {q} {X : Matrix a a ℚ} {Y : Matrix b b ℚ} (p : subalgebraInProof q (X - 1)) (p' : subalgebraInProof 1 X)
    (h : subalgebraInProof q (Y - 1)) : subalgebraInProof q (fromBlocks (X ⊗ₖ X) 0 0 Y - 1) := by
  rw [← fromBlocks_one, ← one_kronecker_one]
  rintro (i | i) (j | j)
  · convert add_mem (xMemZmultiples (q' := q) 1 (by simp) (mulMemZmultiples (p i.1 j.1) (p' i.2 j.2)))
      (xMemZmultiples 1 (by simp) (mulMemZmultiples (submoduleEqElim i.1 j.1) (p i.2 j.2))) using 1
    change X i.1 j.1 * X i.2 j.2 - (1 : Matrix a a ℚ) i.1 j.1 * (1 : Matrix a a ℚ) i.2 j.2 = _
    simp only [Matrix.sub_apply]; ring
  exacts [sub_mem (zero_mem _) (zero_mem _), sub_mem (zero_mem _) (zero_mem _), h i j]
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (h₀ : μ₀ ∈ pts D)
include a
section
variable {e} {F : Fin r → Matrix (Fin n) (idealMvPowerSeries_2 g) ℚ} (hF : submonoidInProof_6 e F)
include hF
theorem submonoidInProof_6.singleEqDiagonal {A : matrixSymplecticGroup g ℚ} : (∃ u : FlipCondition n ℚ, ∀ j, A * isAlgClosedIsLocalRing e j = isAlgClosedIsLocalRing e j * u) ↔ ∀ i j, A * (isAlgClosedIsLocalRing e i * F j) = isAlgClosedIsLocalRing e i * F j * A := by
  refine ⟨fun ⟨u, h⟩ i j => ?_, fun h => ?_⟩
  · rw [← mul_one (_ * A), ← hF.1, Finset.mul_sum, ← Matrix.mul_assoc, h, Finset.sum_eq_single j (fun k _ o => ?_) (by simp)]
    all_goals rw [mul_assoc, ← Matrix.mul_assoc A, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (isAlgClosedIsLocalRing e i) (F j), hF.2.2]
    exacts [by rw [if_pos rfl, mulIdentity_321 e a], by simp [o.symm]]
  · rcases isEmpty_or_nonempty (Fin r) with o | ⟨⟨k⟩⟩
    · exact ⟨0, o.elim⟩
    · refine ⟨F k * A * isAlgClosedIsLocalRing e k, fun j => ?_⟩
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, Matrix.mul_assoc, hF.2.2, if_pos rfl, mulIdentity_321 e a]
include h₀
theorem submonoidInProof_6.mvPolynomialIdentity_103 (m : μ ∈ hermitianDomain D μ₀) (i j) : mvPolynomialInProof_5 ℝ (isAlgClosedIsLocalRing e i * F j) * ofRealIdentity (rankLeMinpoly (e.σ μ).1) = ofRealIdentity (rankLeMinpoly (e.σ μ).1) * mvPolynomialInProof_5 ℝ (isAlgClosedIsLocalRing e i * F j) :=
  mEqN fun φ => by
    rw [algebraMapEqMul_2, algebraMapEqMul_3, mvPolynomialIdentity_70 e a m]
    refine ((hF.singleEqDiagonal a).1 ⟨(ad D.L ℚ (φ ∘ mvPolynomialInProof_22 μ) - mapDomainEqDegree D ℚ (φ ∘ mvPolynomialInProof_22 μ) • 1) * colIdentityMemValuationSubring D ℚ, fun j => aEqB_2 fun v => ?_⟩ i j).symm
    conv_lhs => rw [← mulIdentity_321 e a]
    simp only [← mulVec_mulVec, (closedIffMvPolynomial e).1 (avImpl e a h₀ _ (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 v)).1), sub_mulVec, smul_mulVec, one_mulVec]
end
theorem mvPolynomialPosDef (m : μ ∈ hermitianDomain D μ₀) : (mvPolynomialInProof_5 ℝ (-J (Fin g) ℚ) * ofRealIdentity (rankLeMinpoly (e.σ μ).1)).PosDef := by
  rw [show mvPolynomialInProof_5 ℝ (-J (Fin g) ℚ) = -mvPolynomialInProof_5 ℝ (J (Fin g) ℚ) from Matrix.ext fun _ _ => Rat.cast_neg _, mvPolynomialIdentity_177, neg_mul]
  exact ((a.G.f.coefficientNormInProof_4 g).1 _ (vMembership_4 e m).1.1.2).2.2.1
include h₀
theorem mvPolynomialIdentity_282 (m : μ ∈ hermitianDomain D μ₀) {θ} (h : θ = fromBlocks (ofRealIdentity (rankLeMinpoly (e.σ μ).1) ⊗ₖ ofRealIdentity (rankLeMinpoly (e.σ μ).1)) 0 0 (matrixInProof_21 B.D.L (e.σ μ).2)) :
    (mvPolynomialInProof_5 ℝ (fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-isKillingDistinct B.D.L ℚ)) * θ).PosDef ∧
      θ * mvPolynomialInProof_5 ℝ (fromRows (submoduleMatrix_10 e) e.α) = mvPolynomialInProof_5 ℝ (fromRows (submoduleMatrix_10 e) e.α) * (1 + (2 : ℝ)⁻¹ • ad D.L ℝ (mvPolynomialInProof_22 μ) ^ 2) := by
  subst h
  have sq : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} {A : Matrix ι (Fin n) ℝ}, N * A = A * ad D.L ℝ (mvPolynomialInProof_22 μ) →
      (1 + (2 : ℝ)⁻¹ • N ^ 2) * A = A * (1 + (2 : ℝ)⁻¹ • ad D.L ℝ (mvPolynomialInProof_22 μ) ^ 2) := fun h => by
    simp only [pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  constructor
  · simp only [mvPolynomialEqFromBlocks, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul]
    refine fromBlocksPosDef_2 ((mvPolynomialPosDef e a m).kronecker (mvPolynomialPosDef e a m)) ?_
    rw [show mvPolynomialInProof_5 ℝ (-isKillingDistinct B.D.L ℚ) = -mvPolynomialInProof_5 ℝ (isKillingDistinct B.D.L ℚ) from Matrix.ext fun _ _ => Rat.cast_neg _, S.mvPolynomialIdentity_79, neg_mul]
    exact (connectedComponentIn_subset _ _ (vMembership_4 e m).1.2).2
  · rw [show mvPolynomialInProof_5 ℝ (fromRows (submoduleMatrix_10 e) e.α) = fromRows (mvPolynomialInProof_5 ℝ (submoduleMatrix_10 e)) (mvPolynomialInProof_5 ℝ e.α) by ext (i | i) j <;> rfl, fromBlocks_mul_fromRows, fromRows_mul]
    simp only [Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [← sq (N := 1 ⊗ₖ ofRealIdentity (rankLeMinpoly (e.σ μ).1) + ofRealIdentity (rankLeMinpoly (e.σ μ).1) ⊗ₖ 1) (mEqN fun φ => ?_)]
      · congr 1
        simp only [pow_two, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one, ((a.G.f.coefficientNormInProof_4 g).1 _ (vMembership_4 e m).1.1.2).1, rankLeMinpoly]
        rw [← neg_one_smul ℝ (1 : matrixSymplecticGroup g ℝ), kronecker_smul, smul_kronecker, one_kronecker_one]
        module
      · rw [algebraMapEqMul_2, algebraMapEqMul_3, S.matrixIdentityMapNegEq, show Matrix.map _ φ = 1 ⊗ₖ (ofRealIdentity (rankLeMinpoly (e.σ μ).1)).map φ + (ofRealIdentity (rankLeMinpoly (e.σ μ).1)).map φ ⊗ₖ 1 by
          ext; simp [one_apply, apply_ite φ], mvPolynomialIdentity_70 e a m]
        refine aEqB_2 fun v => ?_
        simp only [← mulVec_mulVec, submoduleMatrixEqVec, add_mulVec, kronecker_mulVec_vec, (idealSpanIdentity_10 e a h₀ _ _).1, mul_assoc, mulIdentity_253 (idealSpanIdentity_4 e a _).2.1, ← vec_add]
        congr 1
        simp [sub_mul, sub_eq_add_neg, add_mul, mul_assoc]
    · rw [← sq (N := ad B.D.L ℝ (mvPolynomialInProof_5 ℝ e.α *ᵥ mvPolynomialInProof_22 μ)) (mEqN fun φ => by rw [algebraMapEqMul_2, algebraMapEqMul_3, S.matrixIdentityMapNegEq, S.matrixIdentityMapNegEq, castHomIdentity_2, (e.colIdentity _).2.1]),
        iioInProof e m, matrixMapSmulEq, smul_pow, smul_smul, matrixInProof_21]
      norm_num
theorem polynomialIdentity_2 : PrimesPminLogPminData fun M => ∀ μ ∈ hermitianDomain D μ₀, ∀ μ' ∈ hermitianDomain D μ₀, ∀ (γ : submoduleAddSubmonoid g) δ, PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ → SiegelModularVarieties.CoreCondition M γ.1 1 → expSym M δ.1 1 →
    mvPolynomialInProof_5 ℝ (derivationInProof γ.1) * ofRealIdentity (rankLeMinpoly (e.σ μ).1) = ofRealIdentity (rankLeMinpoly (e.σ μ').1) * mvPolynomialInProof_5 ℝ (derivationInProof γ.1) → (e.σ μ').2 = arithmeticAction δ (e.σ μ).2 → ∀ x,
      (∃ y, primrecEqAdd e y = derivationInProof γ.1 * primrecEqAdd e x * (derivationInProof γ.1)⁻¹ ∧ e.α *ᵥ y = algebraMapIffMul δ *ᵥ e.α *ᵥ x) ∧ derivationInProof γ.1 * idealSpan e x ∈ LinearMap.range (idealSpan e) := by
  obtain ⟨F, hF⟩ := projectiveVarieties e a
  refine supportedBound (dvdMulRightDvdMulLeftGt (mulIdentity_680 (fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-isKillingDistinct B.D.L ℚ)) ?_ (fromRows (submoduleMatrix_10 e) e.α))
    (onePosAbsurdLt fun i => onePosAbsurdLt fun j => mvPolynomialIdentity_30 (-J (Fin g) ℚ) (isAlgClosedIsLocalRing e i * F j))) ?_
  · rw [fromBlocks_transpose, ← kroneckerMap_transpose, transpose_neg, transpose_neg, matrixCastEq, J_transpose]
    ext (i | i) (j | j) <;> simp
  rintro M - ⟨h, h'⟩ μ m μ' m' γ δ d p q c y x
  have s := ((a.G.f.coeffX g).2.1 γ).1
  have s' : (derivationInProof γ.1)ᵀ * -J (Fin g) ℚ * derivationInProof γ.1 = -J (Fin g) ℚ := by rw [mul_neg, neg_mul, SymplecticGroup.mem_iff'.1 s]
  have p : subalgebraInProof M (derivationInProof γ.1 - 1) := subalgebraCast_2 p
  constructor
  · obtain ⟨u, hu⟩ := h (fromBlocks (derivationInProof γ.1 ⊗ₖ derivationInProof γ.1) 0 0 (algebraMapIffMul δ)) (fromBlocks (derivationInProof γ⁻¹.1 ⊗ₖ derivationInProof γ⁻¹.1) 0 0 (algebraMapIffMul δ⁻¹)) _ _ _ _
      (by simp [fromBlocks_multiply, ← mul_kronecker_mul, (logBoundEqOne γ).1, (invEqRightInvMemPtsEq δ).1, -SymplecticGroup.coe_inv]) (subalgebraFromBlocks p (subalgebraCast _) (subalgebraCast_2 q))
      (.detEqFromCols (((subalgebraCast _).kroneckerMapEqTrace (subalgebraCast _)).mono 1 (by simp)) subalgebraMatrix_5 subalgebraMatrix_5 (subalgebraCast _))
      (by simp only [fromBlocks_transpose, ← kroneckerMap_transpose, fromBlocks_multiply, ← mul_kronecker_mul, s', transpose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rw [mul_neg, neg_mul, (charZeroSubEqZero d).isKillingDistinct (invEqRightInvMemPtsEq δ).1])
      (mvPolynomialIdentity_282 e a h₀ m rfl).1 (mvPolynomialIdentity_282 e a h₀ m' rfl).1 (mvPolynomialIdentity_282 e a h₀ m rfl).2 (mvPolynomialIdentity_282 e a h₀ m' rfl).2 (by
        simp only [mvPolynomialEqFromBlocks, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, c]
        rw [y, arithmeticAction, ← mvPolynomialEqCast, (hmqImpl.1 (charZeroSubEqZero d)).matrixInProof_21 (g' := mvPolynomialInProof_5 ℝ (algebraMapIffMul δ⁻¹)) (by rw [← mvPolynomialIdentity_15, (invEqRightInvMemPtsEq δ).1, mvPolynomialEqOne]), mul_assoc, ← mvPolynomialIdentity_15,
          (invEqRightInvMemPtsEq δ).2, mvPolynomialEqOne, mul_one])
    rw [fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at hu
    simp only [Matrix.zero_mul, add_zero, zero_add] at hu
    refine ⟨u *ᵥ x, ?_, by rw [mulVec_mulVec, ← hu.2, mulVec_mulVec]⟩
    have := congrArg (· *ᵥ x) hu.1
    simp only [← mulVec_mulVec, submoduleMatrixEqVec, kronecker_mulVec_vec, vec_inj] at this
    rw [SymplecticGroup.inv_eq_symplectic_inv _ s]
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ + primrecEqAdd e (u *ᵥ x) * J_squared (Fin g) ℚ
  · obtain ⟨u, hu⟩ := (hF.singleEqDiagonal a).2 fun i j => h' i j _ _ _ _ (logBoundEqOne γ).1 p (subalgebraCast _) s' (mvPolynomialPosDef e a m') (hF.mvPolynomialIdentity_103 a h₀ m i j) (hF.mvPolynomialIdentity_103 a h₀ m' i j) c
    exact ⟨u *ᵥ x, ((closedIffMvPolynomial e).2 fun j => by rw [mulVec_mulVec, hu, mulVec_mulVec]).symm⟩
theorem mulMembership_39 {s} (h : s ∈ G D ℚ 2) : ValuationSubmonoidCondition e (mulMembership 1 0 (psImpl e s)) 1 (1 + ad D.L ℚ s) := by
  refine ⟨by rw [Matrix.mul_add, (e.colIdentity s).2.1, valueEqZero_280 e h, valueEqZero]; simp, fun x => ?_⟩
  rw [add_mulVec, one_mulVec, mulVecDotProductEq, mulIdentity_77 (idealSpanBinaryPolynomial h₀) x h, ← neg_smul, map_add, map_smul, natDegreeIdentity e a h₀ x, univIdentity_2 e a h,
    ((a.l.extInProof_7 g r).1 ℚ _ _ _ _ _ _ _ _ _).1, cjImpl a (one_mem _) _ _ _ _ _ (idealSpanIdentity_4 e a x).2.1]
  simp [bkImpl]
theorem algebraMapIdentity_4 : PrimesPminLogPminData fun M => ∀ μ ∈ hermitianDomain D μ₀, ∀ μ' ∈ hermitianDomain D μ₀, ∀ (β : submoduleAddSubmonoid (g + r)) δ, baseVarInProof β → PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ →
    SiegelModularVarieties.CoreCondition M (OptimalSubvarieties.coeffMembership β.1) 1 → (∀ i j, (M : ℤ) ∣ β.1 (e3Impl g r (.inl i)) (.inr (Fin.natAdd g j))) → expSym M δ.1 1 →
      e.σ μ' = (SiegelModularVarieties.arithmeticActionImpl β.1 (e.σ μ).1, arithmeticAction δ (e.σ μ).2) → ∃ γ, subalgebraInProof 1 γ ∧ ValuationSubmonoidCondition e (derivationInProof β.1) (algebraMapIffMul δ) γ := by
  refine supportedBound (dvdMulRightDvdMulLeftGt (dvdMulRightDvdMulLeftGt (polynomialIdentity_2 e a h₀) (evalEqZero_7 e)) (Q := (2 ∣ ·)) ⟨2, two_pos, fun _ _ h => h⟩)
    ?_
  rintro M - ⟨⟨h, h'⟩, k, hk⟩ μ m μ' m' β δ p d c1 c2 c3Impl w
  obtain ⟨-, γ, b, c, e1, e2⟩ := (a.l.extInProof_10 g r).2.2.1 β p
  have s := ((a.G.f.coeffX g).2.1 γ).1
  have hb : subalgebraInProof M (b.map (Int.cast : ℤ → ℚ)) := by
    rw [← (congrArg (matrixInProof_328 _ _) e2).trans (submatrixEqV ..)]
    exact subalgebraCast_3 (Z := β.1.submatrix _ _) c2
  have hc := subalgebraCast c
  generalize b.map (Int.cast : ℤ → ℚ) = b, c.map (Int.cast : ℤ → ℚ) = c at e2 hb hc
  have key := fun (φ : ℂ →ₗ[ℚ] ℚ) t A v S (u : e.ρ (φ ∘ ((2 * I) • μ)) = analyticAtIdentity t A v S) (i : SubringIsHomogeneousOneData A) => evalEqUniv_2 e a (x := φ ∘ ((2 * I) • μ'))
    ((IsUnit.of_mul_eq_one _ (e2 ▸ (logBoundEqOne β).1)).mul_right_cancel (.trans (by
      have := congrArg (Matrix.map · φ) (arithmeticActionEqMvPolynomial a p (vMembership_4 e m).1.1).2
      simp only [algebraMapEqMul_2, algebraMapEqMul_3, show SiegelModularVarieties.arithmeticActionImpl β.1 (e.σ μ).1 = _ from (congrArg Prod.fst w).symm, (vMembership_4 e m).2.2, (vMembership_4 e m').2.2, piEqSumUnivMapSumEq] at this
      rwa [← e2, ← u]) (cjImpl a s b ((2 : ℚ)⁻¹ • c) t v S i)))
  replace h := h μ m μ' m' γ δ d (e1 ▸ c1) c3Impl (mEqN fun φ => by
    rw [algebraMapEqMul_2, algebraMapEqMul_3, mvPolynomialIdentity_70 e a m, mvPolynomialIdentity_70 e a m', show primrecEqAdd e (φ ∘ mvPolynomialInProof_22 μ') = _ from (key (φ ∘ₗ reLm.restrictScalars ℚ) _ _ _ _ (natDegreeIdentity e a h₀ _)
      (idealSpanIdentity_4 e a _).2.1).1, inv_eq_right_inv (logBoundEqOne γ).1, mul_assoc, (logBoundEqOne γ).2, mul_one]; rfl) (congrArg Prod.snd w)
  have r1 : ∀ x, ∀ v ∈ LinearMap.range (idealSpan e), primrecEqAdd e x * v ∈ LinearMap.range (idealSpan e) := by
    rintro x _ ⟨y, rfl⟩
    exact ⟨_, by rw [← avImpl e a h₀ x (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 y)).1, (pPImpl e a y).2.1]⟩
  have r2 : ∀ v ∈ LinearMap.range (idealSpan e), ∀ v' ∈ LinearMap.range (idealSpan e), bkImpl v v' ∈ LinearMap.range (psImpl e) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, by rw [← sumLeIsNonarchimedean e a h₀ (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 x)).1 (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 y)).1, (pPImpl e a y).2.1, (pPImpl e a x).2.1]⟩
  obtain ⟨φ, q⟩ := mvPolynomialEqMul e a
  obtain ⟨-, k1Impl, k2Impl⟩ := key φ _ _ _ _ (q μ m _ rfl).1 (by simp [SubringIsHomogeneousOneData])
  simp only [mul_zero, zero_mul, Matrix.zero_mul, sub_zero, one_smul, (valueEqZero_104 _).2.1, smul_zero, mul_one, smul_smul] at k1Impl k2Impl
  have submoduleInProof_8 : b ∈ LinearMap.range (idealSpan e) := by
    rw [← sub_eq_iff_eq_add'.2 k1Impl]; exact sub_mem ⟨_, rfl⟩ (h _).2
  obtain ⟨z, hz⟩ : (2 : ℚ)⁻¹ • c ∈ LinearMap.range (psImpl e) := Submodule.smul_mem _ _ (by
    rw [mul_inv_cancel₀ two_ne_zero, one_smul] at k2Impl
    rw [← sub_eq_iff_eq_add'.2 k2Impl]; exact sub_mem ⟨_, rfl⟩ (add_mem ⟨_, rfl⟩ (r2 _ submoduleInProof_8 _ (h _).2)))
  rw [← (pPImpl e a z).2.2] at hz
  have prodEqMul := prodEqMul (D := D) z
  generalize BinaryPolynomialImpl D ℚ *ᵥ z = z at hz prodEqMul
  obtain ⟨u, hu⟩ := mvPolynomialDistinct_10 e (β := mulMembership (derivationInProof γ.1) b 0) (δ := algebraMapIffMul δ) fun x => by
    obtain ⟨⟨y, y1Impl, y2⟩, hRLeY⟩ := h x
    obtain ⟨v, hvImpl⟩ := add_mem (sub_mem hRLeY (r1 y _ submoduleInProof_8)) (Submodule.smul_mem _ (-mapDomainEqDegree D ℚ x) submoduleInProof_8)
    obtain ⟨t, ht⟩ := sub_mem (add_mem (LinearMap.mem_range_self _ x) (r2 _ submoduleInProof_8 _ hRLeY)) (Submodule.smul_mem _ (2 : ℚ)⁻¹ (r2 _ submoduleInProof_8 _ (r1 y _ submoduleInProof_8)))
    obtain ⟨u, u1, primrecGtUnpair⟩ := mk e a (-mapDomainEqDegree D ℚ x) y v t
    exact ⟨u, by rw [natDegreeIdentity e a h₀ x, cjImpl a s _ _ _ _ _ (idealSpanIdentity_4 e a x).2.1, u1, hvImpl, ht, y1Impl, smul_zero, add_zero], primrecGtUnpair.trans y2⟩
  have e3Impl : mulMembership 1 0 (psImpl e z) * mulMembership (derivationInProof γ.1) b 0 = derivationInProof β.1 := by
    rw [(((a.l.extInProof_10 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, e2, hz]; simp [bkImpl]
  have i1Impl : subalgebraInProof 2⁻¹ (mulMembership 1 (0 : subringInProof_9 g r ℚ) (psImpl e z) - 1) :=
    subalgebraMulMembership (by simpa using subalgebraMatrix_5) subalgebraMatrix_5 (by simpa using subalgebraMatrix_5) (by simpa [hz] using hc.smImpl 2⁻¹)
  have isIntegralInProof : subalgebraInProof 1 (ad D.L ℚ z) := by
    have := e.weierstrassPIdentity z prodEqMul fun i j => by
      obtain ⟨k, hk⟩ := i1Impl i j
      rw [univIdentity_2 e a prodEqMul, show analyticAtIdentity 0 0 0 (psImpl e z) i j = (mulMembership 1 (0 : subringInProof_9 g r ℚ) (psImpl e z) - 1) i j by
        obtain ⟨i, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective i
        obtain ⟨j, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective j
        rcases i with i | i | i <;> rcases j with j | j | j <;> simp [mulMembership, analyticAtIdentity, detEqFromCols, one_apply], ← hk]
      simp [mul_left_comm]
    intro i j
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mem fun k _ => ⟨(z k).num * D.L.c k i j, by simp [Rat.coe_int_num_of_den_eq_one (this k)]⟩
  refine ⟨_, (submoduleEqElim.add isIntegralInProof).matrixInProof_6 (h' _ (derivationInProof β⁻¹.1 * mulMembership 1 0 (psImpl e z)) _ _ hu (mul_eq_one_comm.1 (by rw [mul_assoc, e3Impl, (logBoundEqOne β).2]))
    (subalgebraMulMembership (subalgebraCast_2 (e1 ▸ c1)) hb ((hb.algebraicIndependentEqZero.matrixInProof_6 subalgebraInProof_68).matrixInProof_6 (subalgebraCast _)) (subalgebraMatrix_5.intermediateFieldGt ((((hb.algebraicIndependentEqZero.matrixInProof_6 subalgebraInProof_68).mul hb).smImpl _).mono k ?_)))
    ((subalgebraCast _).matrixIdentity_5 ?_) (subalgebraCast_2 c3Impl)), by simpa [e3Impl] using (mulMembership_39 e a h₀ prodEqMul).mul hu⟩
  · rw [hk]; push_cast; ring
  · simpa using i1Impl.add (submoduleEqElim.mono 2 (by simp))
end MixedShimura.ProjectiveVarietiesImpl
