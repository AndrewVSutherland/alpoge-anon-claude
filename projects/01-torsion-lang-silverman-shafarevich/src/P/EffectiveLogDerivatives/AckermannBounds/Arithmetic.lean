module
public import P.ThetaNullHeights.SiegelMatrices.Positivity
public import P.ThetaNullHeights.SymmetricForms.LiftCondition
public import P.ThetaNullHeights.PDerivationLifts.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open Arithmetic.V.EffectiveForm SizedThetaPresentations

structure SectionsConesFramesSeparatesData (M₁ : ℕ → ℕ) (M₂ M₃ : ℕ → ℕ → ℕ) (G : ℕ → ℕ) : Prop where
  hGGIndepHspanHsize : BallEtaleSizedIteratesData G
  evalEqZero_6 : LinearOrderFamCondition G
  sections : ConeConditionCondition_4 G
  algebraicIndependentIdentity : V.EffectiveLogDerivatives.ArithmeticCondition_69 G
  cones : ArithmeticAbelianHeightsCondition_130 G M₁
  frames : ArithmeticAbelianHeightsCondition_32 M₂ fun g n M d => G (g + n + M) * d
  separates : MvPolynomialTotalDegreeCondition_20 M₃
  harmonic : NumberFieldAlgebraMapCondition_8 M₃ G
  submoduleInProof_202 : EvenCarrierMatrixDetCondition M₃ G

structure BirationalData : Prop where
  bGt : ValuationConditionJumpCondition
  diagonal : MatrixSiegelCondition_47
  invertible : CharZeroMatrixCondition_3
  volume : LiftBelowConditionCondition_2
  form : LiftCondition_18
  liftCondition_183 : LiftCondition_139
  point : LiftCondition_11
  chain : PrimeMvPolynomialCondition_8
  minor : CharZeroRelCondition
  supportMemIdeal : LiftCondition_128
  natDegreeNatDegreePos : IsDomainUniqueFactorizationMonoid
  formsImpl : LiftCondition_14
  projection : LiftCondition_3
  levelZero : LiftCondition_20
  sections : LiftCondition_165
  kernel : LiftCondition_5
  algebraicIndependentIdentity : LiftBelowConditionCondition
  specIdentity : LiftBelowConditionCondition_3
  step : LiftCondition
  all : PairConditionCondition
  evaluation : PrimeCharPCondition_94
  fieldDerivation : PrimeCharPCondition_109
  algebraicIndependentGtIdeal : RankConditionCondition
  shape : RankConditionCondition_2
  change : ArithmeticAbelianHeightsCondition_105
  flat : ArithmeticAbelianHeightsCondition_185
  rank : ArithmeticAbelianHeightsCondition_152
  separatesInProof : IsNoetherianRingCharZeroCondition
  roots : ConeCondition_6
  positivity : LiftPositivityCondition
  degreeLeGenus : LiftSizedConditionCondition_3
  sized : LiftSizedConditionCondition_2
  neron_3 : ModelConditionCondition
  matrixDim_3 : LiftPositivityCondition_4
  matrixInProof_75 : LiftPositivityCondition_5
  complex : DerivationMvPolynomialCondition_3
  points : LiftPositivityCondition_2
  top : LiftSizedConditionCondition

def arithmeticInProof_12 (M₁ : ℕ → ℕ) (M₂ M₃ : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  let N := powLeAdd (max g 2) n
  M₁ (max g 2) * (M₂ (max g 2) N * M₃ (max g 2) N * M₃ (max g 2) (arithmeticAbelianHeights_60 (max g 2) N))

theorem jumpGt_3 (S : BirationalData) {M₁ : ℕ → ℕ} {M₂ M₃ : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hG : ValuationCondition G)
    (h : ChainLiftValidData G (SectionsConesFramesSeparatesData M₁ M₂ M₃)) :
    MatrixSiegelCondition_20 (arithmeticInProof_12 M₁ M₂ M₃) fun g n M d => jump^[6] G (g + n + M + d) := by
  have good : ∀ i, ValuationCondition (jump^[i] G) := fun i => by
    induction i with
    | zero => exact hG
    | succ i ih => rw [Function.iterate_succ_apply']; exact (S.bGt _ ih).2.2.1
  have J : ∀ i j, ClosedConditionDimCondition 1 (jump^[i] G) (jump^[1 + j + i] G) := fun i j => by
    rw [Function.iterate_add_apply]; exact (S.bGt _ (good i)).2.2.2.2.2.2.2.2.2.1 1 j
  have L : ∀ i j, Lift (jump^[i] G) (jump^[1 + j + i] G) := fun i j =>
    ((S.bGt _ (good i)).2.2.2.2.2.2.2.2.2.2 0 _ (J i j)).1
  have I : ∀ i, SectionsConesFramesSeparatesData M₁ M₂ M₃ (jump^[i] G) := fun i =>
    h _ (by simpa using ((S.bGt _ hG).2.2.2.2.2.2.2.2.2.1 0 i).2)
  have A : ∀ i, ArithmeticAbelianHeightsCondition_8 (jump^[i] G) := fun i => ⟨(I i).hGGIndepHspanHsize.1, (I i).hGGIndepHspanHsize.2.1, (I i).hGGIndepHspanHsize.2.2.1⟩
  have zero := S.levelZero (S.formsImpl (S.supportMemIdeal S.chain) S.natDegreeNatDegreePos) _ _ (L 1 0) (I 1).hGGIndepHspanHsize (I 1).sections
    (S.projection S.minor _ _ (J 0 0) (I 0).hGGIndepHspanHsize)
  have point := S.point _ _ (L 2 0) (S.volume _ _ (L 0 1)) (S.liftCondition_183 _ _ (L 1 0) (S.form S.invertible _ _ (L 0 0)))
  have step := S.step _ _ (L 3 0) (I 3).hGGIndepHspanHsize point (S.kernel (S.sections S.chain) _ _ (L 2 0) (I 2).hGGIndepHspanHsize zero)
    (S.algebraicIndependentIdentity _ _ (L 0 2) (I 0).hGGIndepHspanHsize (I 0).algebraicIndependentIdentity) (S.specIdentity _ _ (L 0 2) (I 0).hGGIndepHspanHsize)
  have matrixInProof_75 := S.matrixInProof_75 S.separatesInProof (arithmeticAbelianHeights_209 (S.algebraicIndependentGtIdeal S.evaluation) (S.shape S.evaluation) S.change
    (S.flat S.fieldDerivation) S.rank) S.roots _ _ (L 1 3) (A 1) (S.matrixDim_3 _ _ (L 0 0) (A 0) (I 0).evalEqZero_6)
  have points := S.points S.complex _ _ _ _ _ (L 1 3) (I 1).frames (I 1).submoduleInProof_202
    (S.positivity _ _ _ (L 0 0) (I 0).separates (I 0).harmonic (I 0).submoduleInProof_202)
  exact S.top S.diagonal S.neron_3 _ _ _ _ (L 5 0) (fun g n hg => Nat.mul_pos (Nat.mul_pos ((I 0).frames g hg n).1
    ((I 0).separates g n hg).1) ((I 0).separates g _ hg).1) (I 5).cones (S.degreeLeGenus _ _ (L 0 4)) (S.sized _ _ (L 0 4))
    matrixInProof_75 points (S.all _ _ (J 4 0) step)

end Arithmetic.AbelianHeights.ThetaNullHeight
