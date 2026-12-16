import P.MumfordTateHeights.SymplecticBlockEmbeddings.Submodule
import P.MumfordTateHeights.SymplecticBlockEmbeddings.FromBlocksApplyTgt
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.G
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.ThetaGaloisAction (intermediateFieldInProof_2 L SSImpl subalgebraInProof_6 onePoint_2 MatrixDetCondition MvPolynomialIdealCondition OfFunCondition_2 M3Impl zeroLocusGt fderivEqZero matrixInProof_8 idealMvPolynomial addSubgroupInProof_5 subalgebraIffIdeal idealIff_2 subgroupGtArithmeticAction iffPosOfDvdOfPosCastNeZero subringInProof_5 Bd matrixInProof_154 matrixInProof_157 jTransposeJSquared)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : Pt (g + r)} {u : ℕ → matrixSymplecticGroup (g + r) ℤ}
variable {B : Submodule ℚ (subringInProof_9 g r ℚ)} {L₀ 𝔲 : Sub r}

theorem fromBlocksFromColsEq (c : ℚ) (a : matrixSymplecticGroup g ℚ) (v : subringInProof_9 g r ℚ) (S : subalgebraInProof_3 r ℚ) :
    s3Impl (idealEqFinrank (analyticAtIdentity c a v S)) = ThetaGaloisAction.E3 (J (Fin g) ℤ) c (idealEqFinrank a) (idealEqFinrank v) (idealEqFinrank S) := by
  have : s3Impl (analyticAtIdentity c a v S) = fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℚ)) 0)
      (fromBlocks (-c • 1) S 0 (c • 1)) := by rw [analyticAtIdentity, detEqFromCols, reindexEqA]
  refine (congrArg idealEqFinrank this).trans ?_
  rw [ThetaGaloisAction.E3, ← matrixIdentity_587]
  ext (i | i | i) (j | j | j) <;> simp [idealEqFinrank, mul_apply, one_apply, apply_ite (Rat.cast : ℚ → ℂ)]
theorem submatrixApplyEquiv {X : ℕ → matrixSymplecticGroup (g + r) ℂ} (h : Bd fun K => s3Impl (X K)) : Bd X := by
  have := h.smImpl (fun i _ => (e3Impl g r).symm i) fun _ j => (e3Impl g r).symm j
  simp only [s3Impl, submatrix_apply, Equiv.apply_symm_apply] at this; exact this
theorem fromBlocksMatrixGt (c : ℚ) {a : ℕ → matrixSymplecticGroup g ℚ} {v : ℕ → subringInProof_9 g r ℚ} {S : ℕ → subalgebraInProof_3 r ℚ} (h1 : Bd fun K => idealEqFinrank (a K))
    (h2 : Bd fun K => idealEqFinrank (v K)) (h3 : Bd fun K => idealEqFinrank (S K)) : Bd fun K => idealEqFinrank (analyticAtIdentity c (a K) (v K) (S K)) := by
  have := (ThetaGaloisAction.mvPolynomialMatGt h1 h2 (h2.T.mul (ThetaGaloisAction.matrixGt_17 fun _ => J (Fin g) ℤ)).existsCharZeroIsAlgClosed h3).add
    (matrixGt_34 (fromBlocks 0 0 0 (fromBlocks ((-c - 1) • 1) 0 0 ((c - 1) • 1))))
  refine submatrixApplyEquiv ((congrArg Bd (funext fun K => ?_)).mpr this)
  rw [fromBlocksFromColsEq, ThetaGaloisAction.E3]
  generalize -((idealEqFinrank (v K))ᵀ * matrixInProof_8 (J (Fin g) ℤ)) = q
  ext (i | i | i) (j | j | j) <;> simp [MatrixDetCondition, idealEqFinrank, one_apply, apply_ite (Rat.cast : ℚ → ℂ)] <;> split_ifs <;> simp
theorem mulEqAdd_128 {R : Type} [Ring R] {P E A G E' d : R} (h : G * E' = A * G) :
    P * E - A * P = (P - G * d) * E - A * (P - G * d) + G * (d * E - E' * d) := by
  rw [mul_sub G, ← mul_assoc G E', h]; noncomm_ring
theorem mulMemOfReal (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (dimInProof_2 : LieValuationPrimesCondition) (impLieMem : MumfordTateBounds.MinpolyIdentitySubDepCondition) (cjImpl : LieValuationPrimesCondition_2) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (hF : IdealMvPolynomialCondition_3)
    (b1Impl : B1Impl) (m : SrcTgtPureClsData σ T T' u) (s : submoduleInProof_7 𝔲 T B L₀) : ∃ β B', mapMatrixIdentity_2 β ∧ rankLeMinpoly (castToBlocks β T') = rankLeMinpoly T' ∧ submoduleInProof_7 𝔲 (castToBlocks β T') B' L₀ ∧
      Module.finrank ℚ B' = Module.finrank ℚ B ∧ subalgebraInProof_7 (fun K => idealEqFinrank β * matrixInProof_8 (u K)) (sMemEval (mk true (SiegelModularVarieties.subDep (rankLeMinpoly T)) B L₀))
        (sMemEval (mk true (SiegelModularVarieties.subDep (rankLeMinpoly T')) B' L₀)) := by
  obtain ⟨b₀, c₀, B', 𝒯, b, c, d, h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl, h10Impl, h11Impl, h12⟩ := ThetaGaloisAction.mulMemOfReal (subgroupGtArithmeticAction l1 m.pure.src)
    (subgroupGtArithmeticAction l1 m.pure.tgt) (arithmeticAllDegreesForm_2 hF m.pure.src) (arithmeticAllDegreesForm_2 hF m.pure.tgt) (valuationBound b1Impl m) ((maxLeMaxRightMap g r).1 _ m.src).2.1
    ((maxLeMaxRightMap g r).1 _ m.tgt).2.1 (by rw [ThetaGaloisAction.matrixIdentity_122]; exact ((l1 g).1 _ m.pure.src).2.2.1) ThetaGaloisAction.oneApplyCastInjectiveEq.symm s.1.2.1 s.1.2.2.2
    (fun x hx => by
      have := ((logLeMul g).2.2.2.2 _ m.pure.src).1.2.2
      generalize ofRealIdentity (rankLeMinpoly T) = Y at this
      induction this using Submodule.span_induction with
      | mem y hy => obtain ⟨y, hy, rfl⟩ := hy; exact Submodule.subset_span ⟨_, s.1.2.2.1 y hy x hx, ThetaGaloisAction.idealSpanIdentity _ _⟩
      | zero => rw [Matrix.zero_mul]; exact zero_mem _
      | add x y _ _ p q => rw [Matrix.add_mul]; exact add_mem p q
      | smul t x _ p => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ p) s.2.2.1 s.2.2.2
  obtain ⟨-, a2, a3, a4Impl⟩ := mulMembershipEqMorGt l2Impl maxLeMaxRightMap m.tgt (one_mem _) b₀ h1
  rw [((l2Impl g).2.2.1 _).1] at a2
  rw [singleIdentity_4, Matrix.one_mul] at a3 a4Impl
  have t' : ConstVarSaturationData (SiegelModularVarieties.subDep (rankLeMinpoly T')) B' L₀ := ⟨((logLeMul g).2.2.2.2 _ m.pure.tgt).1.2.1, s.1.2.1,
    fun a ha => h4 a (mulIdentity_691 logLeMul m.pure.tgt h3 a ha), h5⟩
  refine ⟨_, B', mulMembership_25 prodEqMul b₀ h1, a2, ⟨a2.symm ▸ t', s.2.1, ?_, a4Impl.symm ▸ h7⟩, h2, fun A hA => ?_⟩
  · rw [injectiveMatrix_5 (a3.trans (show _ = matrixInProof_12 (morGt T' + matrixInProof_4 b₀) by ext; simp [matrixInProof_12, matrixInProof_4, idealEqFinrank]))]; exact h6Impl
  obtain ⟨t, a, ha, x, hx, S, hS, rfl⟩ := (iffSubringCoeffMembership m1 s.1).1 hA
  obtain ⟨a', p1, p2, p3Impl⟩ := subalgebraGtMatrix logLeMul dimInProof_2 impLieMem cjImpl m.pure a ha
  obtain ⟨x', k, q1Impl, q2Impl, q3Impl⟩ := h12 x hx
  have c1 := fun K => mulMembershipIdentity_2 prodEqMul (b K) (c K) t (t'.1 _ (evalLeAevalIdentity (p1 K))) (x' K) ((k K : ℚ) • S)
  have c2 : ∀ K, mulMembership 1 (b K) (c K) * mulMembership 1 (-b K) (-c K) = 1 := fun K => by
    rw [(((prodEqMul g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((prodEqMul g r).1 ℚ).2.1]; simp [bkImpl]
  have n1 : ∀ {a b : Type} (X : Matrix a b ℚ), idealEqFinrank (-X) = -idealEqFinrank X := fun X => by ext; simp [idealEqFinrank]
  have factorialBoundIdentity : ∀ {b : ℕ → subringInProof_9 g r ℚ} {c : ℕ → subalgebraInProof_3 r ℚ}, (Bd fun K => idealEqFinrank (b K)) → (Bd fun K => idealEqFinrank (c K)) →
      Bd fun K => idealEqFinrank (mulMembership 1 (b K) (c K)) := fun p q => submatrixApplyEquiv (by simp only [mulMembershipIdentity_5]; exact ThetaGaloisAction.matrixGtTwoPosGt (matrixGt_34 1) p q)
  have bAImpl := ((factorialBoundIdentity h9Impl h10Impl).mul (fromBlocksMatrixGt t p2 q2Impl (S := fun K => (k K : ℚ) • S)
    (by simp only [matrixSubIdentityEq, Rat.cast_intCast]; exact (matrixGt_34 S).natAbsInProof_5 k))).mul
      (factorialBoundIdentity (b := fun K => -b K) (c := fun K => -c K) (by simp only [n1]; exact h9Impl.existsCharZeroIsAlgClosed) (by simp only [n1]; exact h10Impl.existsCharZeroIsAlgClosed))
  simp only [← castEqMatrix, c1] at bAImpl
  simp only [mul_assoc, c2, mul_one] at bAImpl
  have differentiableOnIdentity := fun K => t'.2.2.1 _ (evalLeAevalIdentity (p1 K)) _ (h8Impl K).1
  refine ⟨_, fun K => (iffSubringCoeffMembership m1 t').2 ⟨t, _, p1 K, _, add_mem (sub_mem (q1Impl K) (differentiableOnIdentity K)) (B'.smul_mem t (h8Impl K).1), _,
    add_mem (sub_mem (add_mem (L₀.smul_mem _ hS) (t'.2.2.2 _ (h8Impl K).1 _ (q1Impl K)))
      (L₀.smul_mem _ (t'.2.2.2 _ (h8Impl K).1 _ (differentiableOnIdentity K))))
      (L₀.smul_mem _ (h8Impl K).2), rfl⟩, bAImpl, ?_⟩
  have E1Impl : subringInProof_5 fun K => idealEqFinrank (mulMembership 1 b₀ c₀) * matrixInProof_8 (u K) - idealEqFinrank (mulMembership 1 (b K) (c K)) * reindex (e3Impl g r) (e3Impl g r) (matrixInProof_8 (d K)) :=
    subringInProof_326 (h11Impl.congr fun K _ => (mulIdentity_739 _ _ _ _).trans (by
      rw [mulMembershipIdentity_5, mulMembershipIdentity_5, reindexEqA, singleIdentity_4]; rfl))
  have E2 : subringInProof_5 fun K => reindex (e3Impl g r) (e3Impl g r) (matrixInProof_8 (d K)) * idealEqFinrank (analyticAtIdentity t a x S) -
      idealEqFinrank (analyticAtIdentity t (a' K) (x' K) ((k K : ℚ) • S)) * reindex (e3Impl g r) (e3Impl g r) (matrixInProof_8 (d K)) :=
    subringInProof_326 ((q3Impl t (idealEqFinrank a) (fun K => idealEqFinrank (a' K)) (idealEqFinrank S) (by simp only [← coeffMembershipEqToBlocks]; exact p3Impl)).congr fun K _ =>
      (mulIdentity_739 _ _ _ _).trans (by rw [fromBlocksFromColsEq, fromBlocksFromColsEq, reindexEqA, matrixSubIdentityEq, Rat.cast_intCast]; rfl))
  refine (((E1Impl.mul (matrixGt_34 (analyticAtIdentity t a x S))).intermediateFieldGt (bAImpl.mulMemToSubmodule_2 E1Impl)).add ((factorialBoundIdentity h9Impl h10Impl).mulMemToSubmodule_2 E2)).congr fun K _ => ?_
  have := congrArg idealEqFinrank (c1 K)
  rw [castEqMatrix, castEqMatrix] at this
  exact mulEqAdd_128 this
theorem subIsSymm_2 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (dimInProof_2 : LieValuationPrimesCondition) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) (g1 : FromBlocksUCondition) (impLieMem : MumfordTateBounds.MinpolyIdentitySubDepCondition) (cjImpl : LieValuationPrimesCondition_2) (m1 : SubringSubalgebraCondition)
    (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) (hF : IdealMvPolynomialCondition_3) (b1Impl : B1Impl) (ga : CoeffMembershipSingleCondition) (g2 : TUCondition)
    (continuousLinearMapInProof : CoreConditionTCondition) : SubIsSymmCondition := by
  intro g r
  have main : ∀ σ (T T' : Pt (g + r)) u (𝔲 : Sub r), SrcTgtPureClsData σ T T' u → (∀ S ∈ 𝔲, S.IsSymm) →
      minpolyIdentity (lieInProof_2 𝔲 T') T' ≤ minpolyIdentity (lieInProof_2 𝔲 T) T ∧ (minpolyIdentity (lieInProof_2 𝔲 T) T ≤ minpolyIdentity (lieInProof_2 𝔲 T') T' →
        subalgebraInProof_7 (fun K => matrixInProof_8 (u K)) (sMemEval (lieInProof_2 𝔲 T)) (sMemEval (lieInProof_2 𝔲 T'))) := fun σ T T' u 𝔲 m hu => by
    have mv : ∀ {α X}, mapMatrixIdentity_2 α → X ∈ detEqUniv g r → castToBlocks α X ∈ detEqUniv g r ∧ minpolyIdentity (lieInProof_2 𝔲 (castToBlocks α X)) (castToBlocks α X) = minpolyIdentity (lieInProof_2 𝔲 X) X ∧
        (∀ A ∈ sMemEval (lieInProof_2 𝔲 X), α * A * α⁻¹ ∈ sMemEval (lieInProof_2 𝔲 (castToBlocks α X))) ∧
        ∀ A ∈ sMemEval (lieInProof_2 𝔲 (castToBlocks α X)), α⁻¹ * A * α ∈ sMemEval (lieInProof_2 𝔲 X) := fun {α X} p q => by
      obtain ⟨c0, -, c1, c2⟩ := modelInProof_3 g r α p
      have a := ((modelInProof g r X q).2.2.2 α p).1
      have i := nonsing_inv_nonsing_inv α (SymplecticGroup.symplectic_det p.1)
      refine ⟨a, ((c2 _ _ (c1 𝔲 X q)).2.2 X q).2.2.2, fun A h => (c2 _ _ (c1 𝔲 X q)).2.1 A h
        (((sizeInProof g r).2.2 X q).2.2.2.2.2 𝔲 hu).1.2.1, fun A h => ?_⟩
      have := ((modelInProof_3 g r _ c0).2.2.2 _ (lieInProof_2 𝔲 X) fun Y => by
        rw [c1 𝔲 X q, i, ← mul_assoc, ← mul_assoc, (mulIdentity_446 p).2, one_mul, mul_assoc, (mulIdentity_446 p).2, mul_one]).2.1 A h
        (((sizeInProof g r).2.2 _ a).2.2.2.2.2 𝔲 hu).1.2.1
      rwa [i] at this
    obtain ⟨b, c, hc, w⟩ := (lieInProof_5 g r T m.src).1
    have pα := mulMembership_25 prodEqMul b hc
    obtain ⟨a1, a2, a3, -⟩ := mv pα m.src
    obtain ⟨M, hM, G⟩ := g1 g
    obtain ⟨τ', u₀, m₀, -⟩ := G M hM dvd_rfl σ _ a1.2
    obtain ⟨T₁, u₁, m₁, -⟩ := ga g r σ _ τ' u₀ a1 m₀ 1 one_pos
    obtain ⟨β, pβ, prodEqZero, rfl⟩ := g2 g r σ _ _ _ _ _ _ pα m m₁
    obtain ⟨B, L₀, s, e⟩ := cNePolynomial logLeMul m1 sizeInProof lieInProof_5 a1 hu w
    obtain ⟨γ, B', hCone, t1, s', t2, t3Impl⟩ := mulMemOfReal l1 l2Impl logLeMul dimInProof_2 impLieMem cjImpl m1 prodEqMul maxLeMaxRightMap hF b1Impl m₁ s
    obtain ⟨-, c2, -, ofNatCond⟩ := mv pβ m.tgt
    obtain ⟨d1, d2, -, mulLePow⟩ := mv hCone m₁.tgt
    obtain ⟨f1, f2⟩ := lieEqFinrank logLeMul m1 sizeInProof lieInProof_5 d1 s'
    have f3Impl := (lieEqFinrank logLeMul m1 sizeInProof lieInProof_5 a1 s).2
    have f4 := (congrArg sd t1).trans (cjImpl g σ _ _ _ m₁.pure).1
    have f5 : minpolyIdentity (lieInProof_2 𝔲 _) (castToBlocks γ (castToBlocks β T')) ≤ minpolyIdentity _ _ := Submodule.finrank_mono (Submodule.span_mono (Set.image_mono f1))
    rw [← e] at f3Impl t3Impl
    refine ⟨by omega, fun h => ?_⟩
    rw [← t1, ← submoduleMembership_2 l2Impl logLeMul mulVecLinArithmeticAction m1 prodEqMul maxLeMaxRightMap sizeInProof modelInProof_3 lieInProof_5 d1 hu s' (by omega)] at t3Impl
    exact subalgebraInProof_53 (mulIdentity_446 pα).1 (mulIdentity_446 pβ).1 (subringGtMatrix_3 prodEqZero) (subalgebraInProof_53 (α := 1) (α' := 1) (one_mul 1) (mulIdentity_446 hCone).1
      (fun N _ => ⟨1, one_pos, fun K _ _ => ⟨0, by simp [singleIdentity_4, idealMvPolynomial]⟩⟩) t3Impl (fun A h => by simpa using h) mulLePow) a3 ofNatCond
  intro σ T T' u 𝔲 m hu
  obtain ⟨w, m', hw⟩ := ((continuousLinearMapInProof g r).1 σ T T' u m).1
  have a := (main _ _ _ _ 𝔲 m' hu).1
  exact ⟨le_antisymm (main _ _ _ _ 𝔲 m hu).1 a, torZModMapMul m.zModIdentity hw ((main _ _ _ _ 𝔲 m hu).2 a)⟩

end OptimalSubvarieties.G
