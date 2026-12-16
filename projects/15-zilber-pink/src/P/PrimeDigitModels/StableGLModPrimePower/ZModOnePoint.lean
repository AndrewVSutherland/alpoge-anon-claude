module
public import P.PrimeDigitModels.StableGLModPrimePower.Cone
public import P.PrimeDigitModels.StableGLModPrimePower.CardMapLeOfEqGt
public import P.PrimeDigitModels.StableGLModPrimePower.HgOnePoint
public import P.PrimeDigitModels.StableGLModPrimePower.MaxLtIffExport
import P.PrimeDigitModels.StableGLModPrimePower.Base

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.InftyIsDenseTheory
open _root_.ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 ResidueGeometry OnePointIcoTheory
variable {p : ℕ} [Fact p.Prime]

open Classical in
def onePointZMod_26 (p : ℕ) [Fact p.Prime] : Finset (OnePoint (ZMod p)) :=
  {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
open Classical in
def comapEqValuation {α : Type} (a b c : α) (v : OnePoint (PrimeFieldClosure p)) : α :=
  if v = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then a
  else if v = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) then b else c

theorem zModEqOnePoint :
    onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
  congrArg Option.some (map_zero _)

theorem evalIdentity_34 :
    onePointEmbedding (K := PrimeFieldClosure p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
  congrArg Option.some (map_one _)

private theorem onePointIdentity_4 : onePointEmbedding (K := PrimeFieldClosure p) p OnePoint.infty = OnePoint.infty := rfl

theorem mapInsertMapSingletonEq : onePointZMod_3 p = (onePointZMod_26 p).map (onePointEmbedding p) := by
  ext v; simp [onePointZMod_3, onePointZMod_26, zModEqOnePoint, evalIdentity_34, onePointIdentity_4, eq_comm]

theorem cardIdentity_21 : (onePointZMod_26 p).card = 3 := by simp [onePointZMod_26]

theorem zModIdentity_52 {α : Type} [AddCommMonoid α] (a b c : α) :
    ∑ v ∈ onePointZMod_3 p, comapEqValuation a b c v = a + b + c := by
  simp [onePointZMod_3, comapEqValuation, Finset.sum_insert, add_assoc]

abbrev contDiffAtInProof (j : ℕ) (s : OnePoint (ZMod p)) : FpSpace p := OnePointIcoTheory.matrixIdentity_10 (1 : stableGLModPow p j) s

variable {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j} [W.IsDense]

def ComplIsComplStepRevData (O : LiftingModel D η l G) (g : stableGLModPow p j) (γ : ℝ → ℝ≥0) (w : FpSpace p × ℝ≥0 × ℝ≥0) (u : W.M.F) :
    Prop :=
  w.1 ≠ 0 ∧ AtTopMatrixCondition G g (Finsupp.single 0 (w.2.1 : ℝ) + Finsupp.single 1 (w.2.2 : ℝ)) u ∧
    O.embed u = O.Z.F γ w.1 ⊞₂ w.2.2 • O.G' (column g 1) ⊞₂ w.2.1 • O.G' (column g 0)

def ComputableIrreducibleCondition (g : stableGLModPow p j) : Prop := LevelLift.submoduleAddSubmonoid g {0, 1} = LevelLift.submoduleAddSubmonoid 1 {0, 1}

variable {O : LiftingModel D η l G} (h : ResidueGeometry.IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {c : ℝ≥0}
  {γ : ℝ → ℝ≥0} {q : PrimePowerFiltrationRule W (j + 1)} {g : stableGLModPow p j}
include h hG

theorem zModFinrankIdentity (hq : O.Lift c γ q) (g : stableGLModPow p j) :
    ComplIsComplStepRevData O g γ (reduceModP (column g 0), c, 0) (q (evenForm (column g 0))) := by
  refine ⟨LevelLift.zModNeZero g 0, by simpa using hq.finsuppSingle_2 h hG g 0, ?_⟩
  rw [hq.submoduleZModEqZMod h hG (LevelLift.zModNeZero g 0), RadialMetricAction.valueEqZero_3, boxEqTop, boxMidIdentityEq]

theorem zModFinrankIdentity_2 (hq : O.Lift c γ q) (g : stableGLModPow p j) :
    ComplIsComplStepRevData O g γ (reduceModP (column g 1), 0, c) (q (evenForm (column g 1))) := by
  refine ⟨LevelLift.zModNeZero g 1, by simpa using hq.finsuppSingle_2 h hG g 1, ?_⟩
  rw [hq.submoduleZModEqZMod h hG (LevelLift.zModNeZero g 1), RadialMetricAction.valueEqZero_3, boxEqTop, boxMidIdentityEq]

theorem zeroNeOneFinsuppSingleEq (hg : ComputableIrreducibleCondition g) : V' O g = V' O 1 := by
  rw [V', V', LevelLift.finrankIdentityIdentity_2 O h hG g zero_ne_one, LevelLift.finrankIdentityIdentity_2 O h hG 1 zero_ne_one,
    leSuccSubgroupZModEq h hG g 1 _ _ hg]

theorem finsuppSingleIff (hg : ComputableIrreducibleCondition g) {u : W.M.F} : AtTopMatrixCondition G g (finsuppSingle_14 c) u ↔ AtTopMatrixCondition G 1 (finsuppSingle_14 c) u := by
  rw [finsuppSingle_14, ← LevelLift.finsuppSingleEqFinsupp zero_ne_one]
  exact ⟨LevelLift.finsuppSingle_5 h hG hg, LevelLift.finsuppSingle_5 h hG hg.symm⟩

theorem addGt_18 (hq : O.Lift c γ q) (hg : ComputableIrreducibleCondition g) (s) :
    ComplIsComplStepRevData O g γ (contDiffAtInProof j s, c, c) (onePointZMod_11 q (fun E => c • G.up (j + 1) E) 1 s) := by
  obtain ⟨mem, grImpl⟩ := finsuppSingleEqMatrixIdentity_2 h hG hq 1 s
  refine ⟨matrixIdentityNeZero 1 s, (finsuppSingleIff h hG hg).2 mem, ?_⟩
  rw [grImpl, ← zeroNeOneFinsuppSingleEq h hG hg]
  exact (starIdentity O h hG g).shift (memInProof O h hG g hq.isBoundedWeight (matrixIdentityNeZero 1 s)).1 c

def zModOnePoint_2 (O : LiftingModel D η l G) (γ : ℝ → ℝ≥0) (s : OnePoint (PrimeFieldClosure p)) : O.T.N.F :=
  frobeniusLimit p (onePointZMod_3 p)
    (fun v => O.Z.F γ (comapEqValuation (contDiffAtInProof j (0 : ZMod p)) (contDiffAtInProof j (1 : ZMod p)) (contDiffAtInProof j OnePoint.infty) v)) s

omit h hG [W.IsDense] in
theorem aevalIdentityIdentity_23 (s : OnePoint (ZMod p)) : zModOnePoint_2 O γ (onePointEmbedding p s) = aevalIdentity_3 O γ 1 (onePointZMod_26 p) s := by
  rw [zModOnePoint_2, mapInsertMapSingletonEq, memMapLeftInverseInvFunGt]
  refine memMapInvFunEq _ s fun v hvImpl => ?_
  simp only [onePointZMod_26, Finset.mem_insert, Finset.mem_singleton] at hvImpl
  rcases hvImpl with rfl | rfl | rfl <;> simp [comapEqValuation, zModEqOnePoint, evalIdentity_34, onePointIdentity_4]

theorem aevalEqAlgebraMap (hγ : IsBoundedWeight p γ) (hg : ComputableIrreducibleCondition g) {a₀ a₁ a₂ b₀ b₁ b₂ e : ℝ≥0} {u₀ u₁ lamSubmodule : W.M.F}
    (h₀ : ComplIsComplStepRevData O g γ (contDiffAtInProof j (0 : ZMod p), a₀, b₀) u₀) (h₁ : ComplIsComplStepRevData O g γ (contDiffAtInProof j (1 : ZMod p), a₁, b₁) u₁)
    (h₂ : ComplIsComplStepRevData O g γ (contDiffAtInProof j OnePoint.infty, a₂, b₂) lamSubmodule) (ha : a₀ + a₁ + a₂ = e)
    (hb : b₀ + b₁ + b₂ = e)
    {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ onePointZMod_3 p ∨ ∃ t, onePointEmbedding p t = s) :
    frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 u₀ u₁ lamSubmodule) s ∈ subInProof_15 G 1 ∧
      O.embed (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 u₀ u₁ lamSubmodule) s) = zModOnePoint_2 O γ s ⊞₂ e • V' O 1 := by
  have T := starIdentity O h hG g
  have aevalEqCoeff_2 : ∀ v ∈ onePointZMod_3 p, ComplIsComplStepRevData O g γ (comapEqValuation (contDiffAtInProof j (0 : ZMod p)) (contDiffAtInProof j (1 : ZMod p))
      (contDiffAtInProof j OnePoint.infty) v, comapEqValuation a₀ a₁ a₂ v, comapEqValuation b₀ b₁ b₂ v) (onePointZMod_8 u₀ u₁ lamSubmodule v) := by
    simp only [onePointZMod_3, Finset.mem_insert, Finset.mem_singleton]
    rintro v (rfl | rfl | rfl) <;> simpa [comapEqValuation, onePointZMod_8]
  have instFintypeInProof := fun v hvImpl => memInProof O h hG g hγ (aevalEqCoeff_2 v hvImpl).1
  have hz : ∀ v ∈ onePointZMod_3 p, AtTopMatrixCondition G g (Finsupp.single 0 ((comapEqValuation a₀ a₁ a₂ v : ℝ≥0) : ℝ) +
      Finsupp.single 1 ((comapEqValuation b₀ b₁ b₂ v : ℝ≥0) : ℝ)) (onePointZMod_8 u₀ u₁ lamSubmodule v) :=
    fun v hvImpl => (aevalEqCoeff_2 v hvImpl).2.1
  have sum := sumMembership_9 h hG hz s
  rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum,
    ← NNReal.coe_sum, ← NNReal.coe_sum, zModIdentity_52, zModIdentity_52, ha, hb] at sum
  refine ⟨AtTopMatrixCondition.uMembership ((finsuppSingleIff h hG hg).1 sum), ?_⟩
  rw [mapInsertMapSingletonEq] at hz hs
  rw [mapInsertMapSingletonEq,
    hs.elim (cardMapLeOfEqGt h hG O cardIdentity_21.ge hz) fun ⟨t, e⟩ => e ▸ memMapOfMemGt h hG O hz t,
    ← mapInsertMapSingletonEq, rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => (aevalEqCoeff_2 v hvImpl).2.2,
    toNatIdentity T.hValueEqZero_7 (fun v hvImpl => .box T.hValueEqZero_7 (instFintypeInProof v hvImpl).1 (T.keep.smul _)),
    toNatIdentity T.hValueEqZero_2 (fun v hvImpl => (instFintypeInProof v hvImpl).2), zModIdentity_52, zModIdentity_52, ha, hb, ← zeroNeOneFinsuppSingleEq h hG hg]
  exact (T.shift (precInProof T.hValueEqZero_7 (fun v hvImpl => (instFintypeInProof v hvImpl).1) s) e).symm

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.InftyIsDenseTheory
