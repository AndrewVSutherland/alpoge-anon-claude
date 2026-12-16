import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ExLeTrans2
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.MatrixGt
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.Ab.H
open Matrix Complex PureShimura.L PureShimura.InvariantKernel PureShimura.AutomorphicForms.P PureShimura.FixedLocusForms.Bc
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut subgroupInProof_4 CardCondition PowLePowRightOneLeTwoCondition)
open AutomorphicForms (adjoinEqA BasisAevalIdentityCondition)
open SiegelModularVarieties (Pt matrixSymplecticGroup)
def ContainsSpecialLinearMatrixCondition_12 (g M : ℕ) : Prop := ∀ D₀ n q p b c₁, IsStarProjectionCondition D₀ → ContainsSpecialLinearImpl D₀ → 0 < b → 0 < p → ArithmeticActionDenCondition g M b → PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 M).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 p).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 b).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c₁)))))))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 64) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) =>
  ∀ D ι r τ B 𝒥 Γ d k, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι B B → submonoidEnd_2 (g := g) D 1 r τ B q → intermediateFieldInProof D 1 τ p b 𝒥 → MatrixZModCondition D Γ B → d ≤ B →
    SubmoduleLiftCondition D 1 τ (fun _ => Γ) D.X d → ModelEmbZetaZetaData D τ M p b 𝒥 Γ B c₁ → MvPolynomialMemEvalIsPrimeData D τ M p b 𝒥 Γ B c 1 k
def MvPolynomialSubringCondition_22 (g M : ℕ) : Prop := ∀ q p b c₁, 0 < b → ArithmeticActionDenCondition g M b → CutOutInWeightTopCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 88)) (Sₜ := (PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 M).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 p).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 b).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c₁)))))) fun c D B _ t => ∀ r τ 𝒥 Γ k,
  submonoidEnd_2 (g := g) D 1 r τ B q → intermediateFieldInProof D 1 τ p b 𝒥 → MatrixZModCondition D Γ B → ModelEmbZetaZetaData D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, KInProof D B' (t i) l → MvPolynomialMemEvalIsPrimeData D τ M p b 𝒥 Γ (B + B') c₁ l k) → MvPolynomialMemEvalIsPrimeData D τ M p b 𝒥 Γ B c 1 k
variable {D₀ : Dt} {y₀ : MatrixMvPolynomialCondition D₀.n ℝ} {t₀ : Fin 2 → FlipCondition D₀.n ℚ} (W : subgroupInProof D₀ t₀)
variable (mulNonsingInvCancelLeftDetSmul : SubsemiringDepMatrixCondition_6) (expMemC_2 : MatrixSubringCondition_12) (addBoundMvPolynomial : MvPolynomialSubringCondition_10) (C : CutOutInWeightImpl D₀ y₀ t₀) (n : ℕ)
include mulNonsingInvCancelLeftDetSmul expMemC_2 addBoundMvPolynomial C
theorem matrixSubring_38 (i : Fin 2) : PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 68) PureShimuraBounds.SizeBounds.subringInProof_5 fun π => π > 0 ∧ ∀ g M N q a b c, ContainsSpecialLinearMatrixCondition_12 g M → MvPolynomialSubringCondition_22 g M → SubmonoidEndIntermediateField_4 n g N → 0 < N → 0 < a → 0 < b → ArithmeticActionDenCondition g M (N * b) → PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 M).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 N).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 a).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 b).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c))))))))))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 89) PureShimuraBounds.SizeBounds.subringInProof_5 fun e =>
    ∀ D ι X (t : Fin 2 → _) α l r τ 𝒥 M' k, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → submonoidInProof_4 D X α → l * α = α * t i → 0 < M' →
      M' ≤ X → SubringLamCondition (g := g) M N b c (π * a) q D l r τ 𝒥 (D.subMembership M') X → AevalIffMatrixCondition W i (α * ι) l τ X c →
        MvPolynomialMemEvalIsPrimeData D τ M (N * (π * a)) (N * b) (𝒥 ^ N) (D.subMembership M') X e l k := by
  obtain ⟨u₀, C', u₁⟩ := W.ok i
  obtain ⟨q₁, b1Impl, d1⟩ := (matrixGt_57 mulNonsingInvCancelLeftDetSmul expMemC_2 addBoundMvPolynomial C.existsMvPolynomialIdeal.1 (C.inv i).1 (C.inv i).2.1 u₀ n).ex
  obtain ⟨p₁, b2Impl, d1⟩ := d1.ex
  obtain ⟨p₁', b3Impl, oneMemPow, powBoundInProof, d1⟩ := d1.ex
  choose H₀ φ₀ z₀ u₁ zzImpl using fun j => PureShimuraBounds.SizeBounds.existsRelativeInequalityAtSized (u₁ j)
  have : ∀ j, PureShimuraBounds.SizeBounds.RelativeInequalityAt (PureShimuraBounds.SizeBounds.subringInProof_5 W) (PureShimuraBounds.SizeBounds.subringInProof_5 (H₀ j)) 0 := fun j => ⟨fun R s => ((zzImpl j).le R ((s i).2 j)).1⟩
  have : ∀ j, PureShimuraBounds.SizeBounds.RelativeInequalityAt (PureShimuraBounds.SizeBounds.subringInProof_5 W) (PureShimuraBounds.SizeBounds.subringInProof_5 (φ₀ j)) 0 := fun j => ⟨fun R s => ((zzImpl j).le R ((s i).2 j)).2.1⟩
  clear zzImpl
  have : PureShimuraBounds.SizeBounds.RelativeInequalityAt (PureShimuraBounds.SizeBounds.subringInProof_5 W) (PureShimuraBounds.SizeBounds.subringInProof_5 (W.H i)) 0 := ⟨fun R s => (s i).1.1.1.1⟩
  have : PureShimuraBounds.SizeBounds.RelativeInequalityAt (PureShimuraBounds.SizeBounds.subringInProof_5 W) (PureShimuraBounds.SizeBounds.matrixLie (W.H i)) 0 := ⟨fun R s => (s i).1.1.1.2⟩
  have : PureShimuraBounds.SizeBounds.RelativeInequalityAt (PureShimuraBounds.SizeBounds.subringInProof_5 W) (PureShimuraBounds.SizeBounds.Za (W.y i)) 0 := ⟨fun R s => (s i).1.1.2.1⟩
  have : PureShimuraBounds.SizeBounds.RelativeInequalityAt (PureShimuraBounds.SizeBounds.subringInProof_5 W) (PureShimuraBounds.SizeBounds.subringInProof_5 (W.s i)) 0 := ⟨fun R s => (s i).1.1.2.2⟩
  have : PureShimuraBounds.SizeBounds.RelativeInequalityAt (PureShimuraBounds.SizeBounds.subringInProof_5 W) (PureShimuraBounds.SizeBounds.subringInProof_5 (W.φ i)) 0 := ⟨fun R s => (s i).1.2.2.1⟩
  have : ∀ j, PureShimuraBounds.SizeBounds.RelativeInequalityAt (PureShimuraBounds.SizeBounds.subringInProof_5 W) (PureShimuraBounds.SizeBounds.subringInProof_5 (W.s i j)) 0 := fun j => ⟨fun R s => (s i).1.1.2.2 j⟩
  have : PureShimuraBounds.SizeBounds.RelativeInequalityAt (PureShimuraBounds.SizeBounds.subringInProof_5 t₀) (PureShimuraBounds.SizeBounds.subringInProof_5 (t₀ i)) 0 := ⟨fun R s => s i⟩
  choose q₂ b4Impl d2 using fun j => (matrixGt_57 mulNonsingInvCancelLeftDetSmul expMemC_2 addBoundMvPolynomial C'.existsMvPolynomialIdeal.1 (C'.inv j).1 (C'.inv j).2.1 (u₁ j) n).ex
  choose p₂ pointSubmoduleLePow d2 using fun j => (d2 j).ex
  choose p₂' phiInProof oneBound mulBoundInProof_4 d2 using fun j => (d2 j).ex
  replace b1Impl : PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)))) (PureShimuraBounds.SizeBounds.subringInProof_5 q₁) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 66) := inferInstance
  replace b2Impl : PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)))) (PureShimuraBounds.SizeBounds.subringInProof_5 p₁) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 66) := inferInstance
  replace b3Impl : PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)))) (PureShimuraBounds.SizeBounds.subringInProof_5 p₁') (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 66) := inferInstance
  replace b4Impl : ∀ j, PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)))) (PureShimuraBounds.SizeBounds.subringInProof_5 (q₂ j)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 66) := fun j => inferInstance
  replace pointSubmoduleLePow : ∀ j, PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)))) (PureShimuraBounds.SizeBounds.subringInProof_5 (p₂ j)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 66) := fun j => inferInstance
  replace phiInProof : ∀ j, PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)))) (PureShimuraBounds.SizeBounds.subringInProof_5 (p₂' j)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 66) := fun j => inferInstance
  have : PureShimuraBounds.SizeBounds.Bd ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)))) (PureShimuraBounds.SizeBounds.subringInProof_5 (∏ j, p₂ j)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 67) := ⟨PureShimuraBounds.SizeBounds.RelativeInequalityAt.le⟩
  have pp := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => oneBound j
  refine ⟨p₁ * ∏ j, p₂ j, mul_pos oneMemPow pp, fun g M N q a b c minpolyIdentity withLpEqStar mapMulMulNeZeroEq inlInr_2 a0 b0Impl submoduleInProof_8 => ?_⟩
  choose a₂ singleIdentity using fun j => (((Finset.dvd_prod_of_mem p₂ (Finset.mem_univ j)).mul_right a).mul_left p₁')
  have a1 : ∀ j, 0 < a₂ j := fun j => Nat.pos_of_mul_pos_left (singleIdentity j ▸ mul_pos powBoundInProof (mul_pos pp a0))
  have : PureShimuraBounds.SizeBounds.Bd ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 M).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 N).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 a).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 b).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c))))))))))) (PureShimuraBounds.SizeBounds.subringInProof_5 (∏ j, p₂ j)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 67) := ⟨PureShimuraBounds.SizeBounds.RelativeInequalityAt.le⟩
  have phiInProof_2 := fun j => PureShimuraBounds.SizeBounds.RelativeInequalityAt.differentiableOnGtEval ((Nat.le_mul_of_pos_left _ (oneBound j)).trans (singleIdentity j).ge)
  replace phiInProof_2 : ∀ j, PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 M).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 N).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 a).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 b).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c))))))))))) (PureShimuraBounds.SizeBounds.subringInProof_5 (a₂ j)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 68) := fun j => inferInstance
  obtain ⟨e₁, aclInProof, d1⟩ := (d1 g q c).ex
  replace aclInProof : PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 M).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 N).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 a).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 b).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c))))))))))) (PureShimuraBounds.SizeBounds.subringInProof_5 e₁) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 68) := inferInstance
  choose e₂ reindexFromBlocks d2 using fun j => (d2 j g (q * q₁) e₁).ex
  replace reindexFromBlocks : ∀ j, PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 M).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 N).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 a).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 b).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c))))))))))) (PureShimuraBounds.SizeBounds.subringInProof_5 (e₂ j)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 69) := fun j => inferInstance
  choose m hMulEqMulLeMul_2 minpolyIdentity using fun j => (minpolyIdentity (H₀ j) n (q * q₁ * q₂ j) (N * (p₂' j * a₂ j)) (N * b) (e₂ j) (u₁ j).hom.1 (factorialBound C'.existsMvPolynomialIdeal.1 C'.existsMvPolynomialIdeal.2.1 (u₁ j))
    (mul_pos inlInr_2 b0Impl) (mul_pos inlInr_2 (mul_pos (mulBoundInProof_4 j) (a1 j))) submoduleInProof_8).ex
  replace hMulEqMulLeMul_2 : ∀ j, PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 M).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 N).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 a).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 b).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c))))))))))) (PureShimuraBounds.SizeBounds.subringInProof_5 (m j)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 70) := fun j => inferInstance
  obtain ⟨v, hvImpl⟩ := PureShimuraBounds.SizeBounds.matrixSubring_4 (P := fun e => ∀ X : ℕ, X + (X * 2 + 2) ^ c * X ≤ (X + 2) ^ e) (by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using traceLePow (.X + (.X * 2 + 2) ^ c * .X))
  simp only [mul_comm _ 2] at hvImpl
  have : PureShimuraBounds.SizeBounds.Bd ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 M).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 N).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 a).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 b).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c))))))))))) (PureShimuraBounds.SizeBounds.subringInProof_5 v) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 70) := ⟨PureShimuraBounds.SizeBounds.RelativeInequalityAt.le⟩
  have : PureShimuraBounds.SizeBounds.Bd ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 M).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 N).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 a).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 b).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c))))))))))) (PureShimuraBounds.SizeBounds.subringInProof_5 (∑ j, (v + 2) * ((e₂ j + 2) * m j))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 71) := ⟨PureShimuraBounds.SizeBounds.RelativeInequalityAt.le⟩
  have : PureShimuraBounds.SizeBounds.Bd ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 M).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 N).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 a).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 b).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c))))))))))) (PureShimuraBounds.SizeBounds.subringInProof_5 (N * (p₁' * ((∏ j, p₂ j) * a)))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 71) := ⟨PureShimuraBounds.SizeBounds.RelativeInequalityAt.le⟩
  obtain ⟨e₃, _, -, withLpEqStar⟩ := withLpEqStar (q * q₁) (N * (p₁' * ((∏ j, p₂ j) * a))) (N * b) (e₁ + ∑ j, (v + 2) * ((e₂ j + 2) * m j)) (mul_pos inlInr_2 b0Impl)
    submoduleInProof_8 _ _ _ C' n
  refine ⟨(e₁ + 2) * e₃, fun D ι X t α l r τ 𝒥 M' k s totalDegreeIffEval toAffinePoint ex ia la M0 MX o starIdentity_2 => ?_⟩
  rw [mul_assoc p₁] at o ⊢
  obtain ⟨H, φ, ι', r', zetaInProof_4, Γ', u, f1, f2, hn, x1, hToBlocks, -, o', g1, up⟩ :=
    d1 M N b _ D ι X _ α l l r τ 𝒥 _ s totalDegreeIffEval toAffinePoint (fun _ => ex i) ia la (.inl rfl) o
  generalize (X + 2) ^ e₁ = Y at *
  obtain ⟨t', ex'⟩ := mulIdentityFlipCondition _ H ι' _ _ (W.s i) C'.existsMvPolynomialIdeal.1 u.hom.1 hToBlocks fun j => (C'.inv j).2.2.1
  refine up k e₃ (withLpEqStar H ι' Y t' u.hom.1 hn hToBlocks ex' r' _ _ Γ' k o'.comapIffValuation (mapMulMulNeZeroEq H 1 r' _ _ _ _ _ _ hn u.hom.1 o'.comapIffValuation ⟨_, _, _, valuationLeFinrank u.hom.1⟩ o'.finrankEqProd)
    o'.lv (o'.mono le_rfl (Nat.le_add_right _ _)).vEqZero fun j B l' natDegreeEqQ => ?_)
  obtain ⟨d, dl, d0, starIdentity_2⟩ := starIdentity_2 H φ ι' t' (Y + B) j l' u f1 f2 (impOfNatLe_3 hToBlocks (by omega)) ex' (infLeInfFilterIdentityLe natDegreeEqQ (by omega))
  have h1 := hvImpl (Y + B)
  have h2 : d * M' ≤ (2 * (Y + B) + 2) ^ c * (Y + B) := Nat.mul_le_mul (dl.trans (Nat.pow_le_pow_left (by omega) _)) (by omega)
  obtain ⟨α', hLa_9, la'⟩ := infLeInfFilterIdentityLe natDegreeEqQ (show B ≤ (Y + B + 2) ^ v by omega)
  rw [singleIdentity j] at o' ⊢
  obtain ⟨G, χ, ι₂, r₂, hGenIdentity_13, Γ₂, w, -, -, genIdentity, x2Impl, hMatrixMembershipLie, ilImpl, o₂, g2, hGenIdentity_12⟩ := d2 j M N b _ H ι' _ _ α' l' 1 r' _ zetaInProof_4 Γ' u.hom.1 hn
    (impOfNatLe_3 hToBlocks (by omega)) (fun _ => ex' j) hLa_9 la' (.inr rfl) (o'.mono (by omega) le_rfl)
  refine powLePowLeftZeroLe (hGenIdentity_12 k _ (minpolyIdentity j G ι₂ r₂ _ _ _ Γ₂ (d * M') k w.hom.1 genIdentity hMatrixMembershipLie o₂.comapIffValuation (mapMulMulNeZeroEq G 1 r₂ _ _ _ _ _ _ genIdentity w.hom.1 o₂.comapIffValuation
    ⟨_, _, _, valuationLeFinrank w.hom.1⟩ o₂.finrankEqProd) o₂.lv (by omega) ⟨mul_pos d0 M0, fun K K0 subgroupInProof_7 x hx x' hx' δ cg e => ?_⟩ o₂.vEqZero)) le_rfl
      ((Finset.single_le_sum (f := fun j => (v + 2) * ((e₂ j + 2) * m j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_add_left _ _))
  have fx := fun x hx => w.evalDistinct.le ⟨x, hx, rfl⟩
  obtain ⟨γ, m1, c1, a1, a2, a3⟩ := starIdentity_2 (M' * K) (mul_pos M0 K0) (subgroupInProof_7.mul_left _) _ ⟨_, fx x hx, rfl⟩ _ ⟨_, fx x' hx', rfl⟩ δ
    (mul_assoc d M' K ▸ cg) e
  obtain ⟨γ', prodEqMul, b1Impl⟩ := g1 γ (subMembershipLePow (dvd_mul_right _ _) m1) c1
  have inj : ∀ {D H : Dt} {l φ z}, MatrixRankEvalDistinctSpanData D l H φ z → Function.Injective fun x => aevalIff_2 φ x + z := fun u =>
    let ⟨_, k⟩ := mulEqOne_8 u; Function.LeftInverse.injective (g := fun x => aevalIff_2 _ x + _) k
  obtain ⟨γ₂, maxLeMaxRightMap, b2Impl⟩ := g2 γ' prodEqMul (mvPolynomialNeAeval u.hom.1 ilImpl.1 ilImpl.2 (o'.lv.1 prodEqMul) ((inj u).image_injective (by
    rw [← a1, Set.image_image, Set.image_image]; simp only [b1Impl])) (fx x hx))
  refine ⟨γ₂, maxLeMaxRightMap, by rw [mul_one, one_mul], (subgroupEquiv_2 (o₂.lv.1 maxLeMaxRightMap)).2, inj w (inj u ?_), fun y hy => ?_⟩
  · exact (congrArg (aevalIff_2 φ · + _) (b2Impl x)).trans ((b1Impl _).trans a2)
  · exact (congrArg τ ((congrArg (aevalIff_2 φ · + _) (b2Impl y)).trans (b1Impl _))).trans (a3 _ (u.evalDistinct.le ⟨_, (fx y hy.1).1, rfl⟩))
theorem matrixGt_90 (cn : BasisAevalIdentityCondition) (mu : MvPolynomialSubringCondition_5) (withLpEqStar : SubsemiringDepCoprimeCondition) (maxNumInProof : MatrixSubringCondition_18) (onePosOneMul_2 : MatrixSubringCondition_16) (inlIdentity_10 : PureShimura.AevalIdentityDenseConditionCondition.MvPolynomialSubringCondition_13) (dvdOfMulRightDvdDvdOfMulLeftDvdMap : PureShimura.AevalIdentityDenseConditionCondition.MvPolynomialSubringCondition_11) (minpolyIdentity : PureShimura.AevalIdentityDenseConditionCondition.MvPolynomialSubringCondition_20) (inr : PureShimura.AevalIdentityDenseConditionCondition.MvPolynomialSubringCondition_19)
    (c g : ℕ) (q : ℚ) : PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 c).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 q))))))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 89) PureShimuraBounds.SizeBounds.subringInProof_5 fun w => w > 0 ∧ PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 W).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 c).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 q))))))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 90) PureShimuraBounds.SizeBounds.subringInProof_5 fun (e : ℕ) => ∀ η D ι X t B (α : Fin 2 → FlipCondition D.n ℚ → FlipCondition D.n ℚ) (r : Fin 2 → FlipCondition D.n ℚ → Fin D.n → matrixSymplecticGroup g ℚ)
      (τ : Fin 2 → FlipCondition D.n ℚ → MatrixMvPolynomialCondition D.n ℝ → Pt g) M k T, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → 0 < M → 3 ∣ M →
      (∀ l T x, (∀ i, KInProof D B (t i) (l i)) → AevalIffSubgroupCondition D (aevalIff_2 ι y₀) t η T l x → ∃ φ, DetToRCondition ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) →
      (∀ i l, KInProof D B (t i) l → submonoidInProof_4 D B (α i l) ∧ l * α i l = α i l * t i ∧ submonoidEnd_2 D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧
        (∀ γ ∈ D.subMembership 3, ∀ T y, aevalIff_2 l y = y → SecNilIsNilpotentSecData D T y → ∃ φ, DetToRCondition ((X + B + T + 2) ^ c) (τ i l y)
          (τ i (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹) (arithmeticAction γ y)) φ) ∧ AevalIffMatrixCondition W i (α i l * ι) l (τ i l) (X + B) c) →
      ∀ β : ℝ, ((X + M + k + B + T + 2 : ℕ) : ℝ) ^ e ≤ β → ∃ F, FamImpl D (aevalIff_2 ι y₀) t η (D.subMembership M) B T (w * k) β F := by
  choose π _ hAlgebraMapNeZero_2 matrixSubring_38 using fun i => (matrixSubring_38 W mulNonsingInvCancelLeftDetSmul expMemC_2 addBoundMvPolynomial C n i).ex
  obtain ⟨M₀, m0, h⟩ := PureShimuraBounds.SizeBounds.PrimesPminLogPminData.depGt (PureShimuraBounds.SizeBounds.PrimesPminLogPminData.depGt (mu g) (dvdOfMulRightDvdDvdOfMulLeftDvdMap g)) (PureShimuraBounds.SizeBounds.PrimesPminLogPminData.depGt (minpolyIdentity g) (inr g))
  obtain ⟨⟨⟨⟨b₁, b1Impl, submoduleInProof_8⟩, -⟩, dvdOfMulRightDvdDvdOfMulLeftDvdMap⟩, minpolyIdentity, inr⟩ := h M₀ m0 dvd_rfl
  obtain ⟨p₀, b₀, p0, b0Impl, maxNumInProof⟩ := maxNumInProof n g q
  obtain ⟨N, inlInr_2, onePosOneMul_2⟩ := onePosOneMul_2 n g
  replace onePosOneMul_2 : SubmonoidEndIntermediateField_4 n g N := fun D l r τ B q p b 𝒥 a s h u ⟨v, C, C0, e⟩ => onePosOneMul_2 D l r τ B q p b 𝒥 C a s h v u C0 e
  have pp := mul_pos b1Impl (Finset.prod_pos fun j (_ : j ∈ Finset.univ) => hAlgebraMapNeZero_2 j)
  choose a singleIdentity using fun j => (((Finset.dvd_prod_of_mem π (Finset.mem_univ j)).mul_left b₁).mul_left p₀)
  replace submoduleInProof_8 : ArithmeticActionDenCondition g M₀ (N * (b₀ * (b₁ * ∏ j, π j))) := fun δ s τ u v w => by
    rw [show N * (b₀ * (b₁ * ∏ j, π j)) = b₁ * (N * b₀ * ∏ j, π j) by ring, ← mul_assoc, pow_mul, submoduleInProof_8 δ s τ u v w, ← pow_mul]
  generalize hε : b₁ * ∏ j, π j = ε at pp singleIdentity submoduleInProof_8
  have := PureShimuraBounds.SizeBounds.RelativeInequalityAt.differentiableOnGtEval hε.ge
  have := fun j => PureShimuraBounds.SizeBounds.RelativeInequalityAt.differentiableOnGtEval ((Nat.le_mul_of_pos_left _ (hAlgebraMapNeZero_2 j)).trans (singleIdentity j).ge)
  clear hε
  have p1 := mul_pos p0 pp
  obtain ⟨c₁, inlIdentity_10⟩ := inlIdentity_10 (N * (p₀ * ε)) (N * (b₀ * ε)) n g q
  obtain ⟨c₂, dvdOfMulRightDvdDvdOfMulLeftDvdMap⟩ := dvdOfMulRightDvdDvdOfMulLeftDvdMap n q (N * (p₀ * ε)) (N * (b₀ * ε)) c₁
  choose e _ matrixSubring_38 using fun i => (matrixSubring_38 i g M₀ N q (a i) (b₀ * ε) ((c + 2) * c₂ + c) minpolyIdentity inr onePosOneMul_2 inlInr_2 (Nat.pos_of_mul_pos_left (singleIdentity i ▸ p1))
    (mul_pos b0Impl pp) submoduleInProof_8).ex
  simp only [← singleIdentity] at matrixSubring_38
  obtain ⟨u, hu⟩ := PureShimuraBounds.SizeBounds.matrixSubring_4 (P := fun e => ∀ X : ℕ, X + X ^ n ^ 2 + (X + 2) ^ c ≤ (X + 2) ^ e) (by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using traceLePow (.X + .X ^ n ^ 2 + (.X + 2) ^ c))
  obtain ⟨v, hvImpl⟩ := PureShimuraBounds.SizeBounds.matrixSubring_4 (P := fun e' => ∀ X : ℕ, (X + 1) * ((X + 2) ^ u + X + 2) ^ ((c + 2) * c₂ + c + ∑ i, e i) ≤ (X + 2) ^ e') (by
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] using traceLePow ((.X + 1) * ((.X + 2) ^ u + .X + 2) ^ ((c + 2) * c₂ + c + ∑ i, e i)))
  refine ⟨_, mul_pos inlInr_2 p1, v, fun η D ι X t B α r τ M k T s totalDegreeIffEval toAffinePoint ex M0 M3Impl topEquivFin pl β hβ => ?_⟩
  obtain ⟨Y, x1, x2Impl, powBoundInProof_2, powBoundInProof_8⟩ : ∃ Y, X + M + B ≤ Y ∧ M ^ D.n ^ 2 ≤ Y ∧ (X + B + 2) ^ c ≤ Y ∧
      ∀ j ≤ k + 1, ∀ f ≤ (c + 2) * c₂ + c + ∑ i, e i, (j : ℝ) * ((Y : ℝ) + T + k + 2) ^ f ≤ β := by
    have := hu (X + M + B)
    refine ⟨(X + M + B + 2) ^ u, by omega, le_trans (by gcongr <;> omega) (show (X + M + B) ^ n ^ 2 ≤ _ by omega),
      le_trans (by gcongr; omega) (show (X + M + B + 2) ^ c ≤ _ by omega), fun j a f b => le_trans ?_ hβ⟩
    have : (X + M + B + 2) ^ u ≤ (X + M + k + B + T + 2) ^ u := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast le_trans (by gcongr ?_ * ?_ ^ ?_ <;> omega) (hvImpl (X + M + k + B + T))
  obtain ⟨B₀, fr⟩ := fieldIdentity (D := D)
  have comapIffValuation := fun i l h => submonoidEnd_6 (pl i l h).2.2.1 powBoundInProof_2
  have hToBlocks := impOfNatLe_3 toAffinePoint (show X ≤ Y by omega)
  have : ∀ i l, KInProof D B (t i) l → ∃ 𝒥, subringInProof_13 (b₀ * ε) (p₀ * ε) D l (τ i l) 𝒥 ∧ (∀ y ∈ subgroupRingAut D (matrixInProof_6 l), (𝒥 ^ N) y ≠ 0) ∧
      ∀ T y, aevalIff_2 l y = y → submoduleAddSubmonoid D T y → ∀ T' ≥ (Y + T + 2) ^ c₁,
        BtImpl D (τ i l) B₀ (N * (p₀ * ε)) (N * (b₀ * ε)) (𝒥 ^ N) y T' ((T' + 2) ^ c₁) := fun i l h => by
    obtain ⟨𝒥, j1Impl, j2Impl⟩ := maxNumInProof D l _ _ _ totalDegreeIffEval s (comapIffValuation i l h)
    obtain ⟨_, _, ld⟩ := mulNonsingInvCancelLeftDetSmul D₀ _ _ _ _ C.existsMvPolynomialIdeal.1 (C.inv i).1 (C.inv i).2.1 (W.ok i).1 n
    obtain ⟨H, φ, -, u, -⟩ := ld D ι X _ B _ l s totalDegreeIffEval toAffinePoint (fun _ => ex i) (pl i l h).1 (pl i l h).2.1
    have finrankEqProd : ∀ ζ : ℂ, ζ ≠ 0 → subringInProof_13 (b₀ * ε) (p₀ * ε) D l (τ i l) fun x => ζ * 𝒥 x ^ ε := fun ζ z =>
      ⟨hfMulApply ((subalgebraInProof_6 D).algebraMap_mem ζ).1 j1Impl ε, ‖ζ‖ ^ 2, by positivity, fun y m => by
        rw [pow_mul, pow_mul, ← j2Impl y m, norm_mul, norm_pow]; ring⟩
    obtain ⟨σ, hValueNonneg_29, prodEvalIdentity⟩ := inlIdentity_10 D l _ _ Y totalDegreeIffEval s hToBlocks.2.2.2.2.1 (comapIffValuation i l h) _ B₀ fr (onePosOneMul_2 D l _ _ _ _ _ _ _ totalDegreeIffEval s (comapIffValuation i l h) ⟨H, φ, _, u⟩
      (finrankEqProd 1 one_ne_zero))
    obtain ⟨ζ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq σ inlInr_2
    have z := ne_zero_pow inlInr_2.ne' hValueNonneg_29
    obtain ⟨_, _, -, -, sg⟩ := (comapIffValuation i l h).cenImpl
    refine ⟨_, finrankEqProd ζ z, fun y m => pow_ne_zero N (mul_ne_zero z (pow_ne_zero _ fun o => (pow_pos (sg y m).1.2.det_pos b₀).ne (by
      rw [← j2Impl y m, o]; simp))), ?_⟩
    simpa only [Pi.pow_def, mul_pow, one_mul] using prodEvalIdentity
  choose! 𝒥 finrankEqProd j0Impl prodEvalIdentity using this
  have ackGt : ∀ i i' l l' γ T y φ, KInProof D B (t i) l → KInProof D B (t i') l' → γ ∈ D.subMembership 3 → aevalIff_2 l y = y → aevalIff_2 l' (arithmeticAction γ y) = arithmeticAction γ y → submoduleAddSubmonoid D T y →
      DetToRCondition ((X + B + T + 2) ^ c) (τ i l y) (τ i' l' (arithmeticAction γ y)) φ → CardCondition ((Y + T + 2) ^ ((c + 2) * c₂ + c)) (Sum.elim
        (fderivEqAdd D (τ i' l') M₀ (N * (b₀ * ε)) (𝒥 i' l' ^ N) (arithmeticAction γ y)) (D.castGt (adjoinEqA D γ) y ^ (N * (p₀ * ε)) •
          fderivEqAdd D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y)) := fun i i' l l' γ T y φ h h' m f f' sp is => by
    have o : (X + B + T + 2) ^ c ≤ (X + B + T + 2) ^ c + (Y + T) := Nat.le_add_right _ _
    refine cardCondition_5 (dvdOfMulRightDvdDvdOfMulLeftDvdMap D l l' _ _ _ _ ((X + B + T + 2) ^ c + (Y + T)) B₀ _ _ γ φ y totalDegreeIffEval s (impOfNatLe_3 hToBlocks (by omega)).2.2.2.2.1 fr
      (submonoidEnd_6 (comapIffValuation i l h) (by omega)) (submonoidEnd_6 (comapIffValuation i' l' h') (by omega)) m f f' (impGcongrSubset sp (by omega)) ⟨is.1, is.2.1.imp fun _ a =>
        ⟨a.1, a.2.1.trans o, a.2.2⟩, is.2.2.1.trans (Nat.cast_le.2 o), is.2.2.2⟩ (j0Impl i l h y ⟨sp.1.1, f⟩)
      (j0Impl i' l' h' _ ⟨(arithmeticActionInProof m sp).1.1, f'⟩) fun T' a => ?_) ?_ one_ne_zero one_ne_zero fun _ => rfl
    · replace a := (Nat.pow_le_pow_left (show Y + T + 2 ≤ _ by omega) c₁).trans a
      exact ⟨prodEvalIdentity i l h T y f sp T' a, prodEvalIdentity i' l' h' T _ f' (arithmeticActionInProof m sp) T' a⟩
    · exact_mod_cast logHeightLeFinrank_2 (t := Y + T) (Nat.pow_le_pow_left (show X + B + T + 2 ≤ _ by omega) c) (Nat.zero_le _) le_rfl (Nat.le_add_right _ c)
  have expLeNorm := subMembershipLePow (D := D) M3Impl
  have ok : ∀ i l, KInProof D B (t i) l → SubringLamCondition M₀ N (b₀ * ε) ((c + 2) * c₂ + c) (p₀ * ε) q D l (r i l) (τ i l) (𝒥 i l) (D.subMembership M) Y :=
    fun i l h => ⟨comapIffValuation i l h, finrankEqProd i l h, (maxIdentity M0 M3Impl).imp_right (.imp_right (le_trans' x2Impl)), fun γ m a T y f sp => by
      obtain ⟨φ, is⟩ := (pl i l h).2.2.2.1 γ (expLeNorm m) T y f sp.1
      have := (arithmeticActionMemMatrix (expLeNorm m) ⟨sp.1.1, f⟩).2
      rw [ofRealIdentity_8 a] at is this
      exact ackGt i i l l γ T y φ h h (expLeNorm m) f this sp is⟩
  choose mulIdentity_5 polynomialInProof_18 using fun x : SiegelModularVarieties.toLexInProof g M₀ → ℂ => show ∃ a, x ≠ 0 → a ≠ 0 ∧ ∃ j, a = x j from
    (em (x = 0)).elim (fun o => ⟨0, absurd o⟩) fun o => (Function.ne_iff.1 o).elim fun j h => ⟨_, fun _ => ⟨h, j, rfl⟩⟩
  replace polynomialInProof_18 := fun i l h y f (sp : submoduleAddSubmonoid D T y) => polynomialInProof_18 (fderivEqAdd D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y) fun o =>
    ((ok i l h).fr 1 (one_mem _) (by simp [isAlgebraicIff]) T y f sp).1 (by
    rw [AutomorphicForms.P.arithmeticActionEqEval, o]; simp)
  have valuePos_6 := (mul_le_mul_of_nonneg_left (powBoundInProof_205 (by positivity) (le_add_of_nonneg_right k.cast_nonneg) le_rfl) k.cast_nonneg).trans
    (powBoundInProof_8 k (by omega) _ (Nat.le_add_right _ _))
  refine ⟨fun i l y => mulIdentity_5 (fderivEqAdd D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y) ^ k, fun l x h kt => ?_, fun i l h => ?_⟩
  · obtain ⟨φ, is⟩ := topEquivFin l T x h kt
    have := ackGt 0 1 _ _ 1 T x φ (h 0) (h 1) (one_mem _) (kt.2.1 0) (by rw [AutomorphicForms.P.arithmeticActionEqEval, kt.2.1]) kt.1 (by rwa [AutomorphicForms.P.arithmeticActionEqEval])
    rw [AutomorphicForms.P.arithmeticActionEqEval, show adjoinEqA D 1 = 1 from idealIdentityEqOne, castGtEqOne cn kt.1.1.1, one_pow, one_smul] at this
    have o := fun i => polynomialInProof_18 i _ (h i) x (kt.2.1 i) kt.1
    exact cardCondition_8 this k valuePos_6 (Function.ne_iff.2 ⟨0, pow_ne_zero _ (o 0).1⟩) (Fin.forall_fin_two.2
      ⟨(o 0).2.elim fun j a => ⟨.inr j, congrArg (· ^ k) a⟩, (o 1).2.elim fun j a => ⟨.inl j, congrArg (· ^ k) a⟩⟩)
  obtain ⟨i1Impl, i2Impl, -, i3Impl, i4Impl⟩ := pl i l h
  obtain ⟨m, o, φ, sp, hφ⟩ := matrixSubring_38 i D ι Y t _ l _ _ _ M k s totalDegreeIffEval hToBlocks ex ⟨i1Impl.1, i1Impl.2.1, impDenIdentity i1Impl.2.2 (by omega)⟩ i2Impl M0 (by omega) (ok i l h)
    fun H φ ι' s B' j l' a b d e f h => (i4Impl H φ ι' s B' j l' a b d e f h).imp fun _ => .imp_left (le_trans' (by gcongr <;> omega))
  have powBoundAddBoundLe := powBoundInProof_8 1 (by omega) _ ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  refine ⟨m, φ, le_trans (by exact_mod_cast o.trans (by rw [one_mul]; gcongr; omega)) powBoundAddBoundLe, sp, fun y f s' => ?_⟩
  obtain ⟨n1, j, a⟩ := polynomialInProof_18 i l h y f s'
  refine ⟨pow_ne_zero _ n1, cardCondition_8 (hφ T y f s') 1 powBoundAddBoundLe (Function.ne_iff.2 ⟨none, pow_ne_zero _ n1⟩) ?_, fun γ m => ?_⟩
  · rintro (_ | j')
    exacts [⟨.inl j, (congrArg (· ^ k) a).trans (pow_one _).symm⟩, ⟨.inr j', (pow_one _).symm⟩]
  obtain ⟨ψ, is⟩ := i3Impl γ (expLeNorm m) T y f s'.1
  have h' := matrixMulIdentity A.mvPolynomialIdentity_8 withLpEqStar s (expLeNorm m) h
  have f' := (arithmeticActionMemMatrix (expLeNorm m) ⟨s'.1.1, f⟩).2
  obtain ⟨n2Impl, j', a'⟩ := polynomialInProof_18 i _ h' _ f' (arithmeticActionInProof (expLeNorm m) s')
  exact cardCondition_8 (ackGt i i _ _ γ T y ψ h h' (expLeNorm m) f f' s' is) k valuePos_6 (Function.ne_iff.2 ⟨0, pow_ne_zero _ n2Impl⟩) (Fin.forall_fin_two.2
    ⟨⟨.inl j', congrArg (· ^ k) a'⟩, .inr j, (congrArg₂ (· * · ^ k) (pow_mul _ _ _) a).trans (mul_pow _ _ _).symm⟩)
omit C in
theorem evalIdentityMatrixGt (cn : BasisAevalIdentityCondition) (mu : MvPolynomialSubringCondition_5) (withLpEqStar : SubsemiringDepCoprimeCondition) (evalIdentity_61 : AddSubgroupMatrixCondition_7) (maxNumInProof : MatrixSubringCondition_18) (onePosOneMul_2 : MatrixSubringCondition_16) (inlIdentity_10 : PureShimura.AevalIdentityDenseConditionCondition.MvPolynomialSubringCondition_13) (dvdOfMulRightDvdDvdOfMulLeftDvdMap : PureShimura.AevalIdentityDenseConditionCondition.MvPolynomialSubringCondition_11) (minpolyIdentity : PureShimura.AevalIdentityDenseConditionCondition.MvPolynomialSubringCondition_20)
    (inr : PureShimura.AevalIdentityDenseConditionCondition.MvPolynomialSubringCondition_19) : PureShimura.AevalIdentityDenseConditionCondition.MvPolynomialTopCondition_133 := fun D₀ y₀ t₀ cr n => by
  obtain ⟨W, evalIdentity_61⟩ := evalIdentity_61 D₀ y₀ t₀ cr
  obtain ⟨c, q, η, hValuePos_3, evalIdentity_61⟩ := evalIdentity_61 n
  obtain ⟨_, _, _, _, _, _, C⟩ := cr
  choose w _ finsuppStrictBound h using fun g => (matrixGt_90 W mulNonsingInvCancelLeftDetSmul expMemC_2 addBoundMvPolynomial C.cut n cn mu withLpEqStar maxNumInProof onePosOneMul_2 inlIdentity_10 dvdOfMulRightDvdDvdOfMulLeftDvdMap minpolyIdentity inr c g q).ex
  choose e _ h using fun g => (h g).ex
  have p := Finset.prod_pos fun g (_ : g ∈ Finset.range (c + 1)) => finsuppStrictBound g
  refine ⟨(∏ g ∈ Finset.range (c + 1), w g + 1 + 2) * ∑ g ∈ Finset.range (c + 1), e g, .intro (∏ g ∈ Finset.range (c + 1), w g, η)
    (b := show PureShimuraBounds.SizeBounds.RelativeInequalityAt _ ((PureShimuraBounds.SizeBounds.subringInProof_5 (∏ g ∈ Finset.range (c + 1), w g)).depGt (PureShimuraBounds.SizeBounds.idealMvPolynomial_2 η)) _ from inferInstance) ⟨⟨p, hValuePos_3⟩,
    fun D ι X t s totalDegreeIffEval toAffinePoint ex M k B T M0 M3Impl => ?_⟩⟩
  obtain ⟨g, gc, α, r, τ, topEquivFin, pl⟩ := evalIdentity_61 D ι X t B s totalDegreeIffEval toAffinePoint ex
  replace gc := Finset.mem_range_succ_iff.2 gc
  obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem w gc
  have l : u ≤ ∏ g ∈ Finset.range (c + 1), w g := Nat.le_of_dvd p (Dvd.intro_left _ hu.symm)
  have := logHeightLeFinrank_2 (x := u * k) (t := X + M + k + B + T) (by
    rw [pow_succ]; exact Nat.mul_le_mul (l.trans (bLePow_2 _ _)) (by omega)) (Nat.zero_le _) le_rfl (Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) gc))
  refine (congrArg (fun a => ∃ F, FamImpl D _ t η _ B T a _ F) ((congrArg (· * k) hu).trans (mul_assoc _ _ _))).mpr
    (h g η D ι X t B α r τ M (u * k) T s totalDegreeIffEval toAffinePoint ex M0 M3Impl topEquivFin pl _ (le_trans ?_ (this.trans_eq (by push_cast; rfl))))
  exact_mod_cast Nat.pow_le_pow_left (by omega) _
end PureShimura.FixedLocusForms.Ab.H
