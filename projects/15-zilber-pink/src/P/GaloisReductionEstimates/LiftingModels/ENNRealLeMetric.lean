module

public import P.GaloisReductionEstimates.LiftingModels.FinrankIdentityEqZero

import P.GaloisReductionEstimates.LiftingModels.RangeRenamingOnePoint

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (move moveEqTop)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

namespace IsDenseAtTopTheory

theorem topInProof_9 {B : FamElimInrDepNilData} {x : W.M.F} (hx : B.subringInProof_3 x) : RadialMetricAction.IdealIndRenameBindData (B.existsCharZeroIsAlgClosed W) (B.top W) x := by
  exact ((FamElimInrDepNilData.topInProof B).iffStepAddComm.mp (FamElimInrDepNilData.topInProof_3 hx)).symm

omit [W.IsDense] in
theorem spanRangeEqZero (B : FamElimInrDepNilData) : B.existsCharZeroIsAlgClosed W ⊞₂ B.top W = 0 := by
  exact (FamElimInrDepNilData.topInProof (W := W) B).symm

theorem topElimEq {B : FamElimInrDepNilData} {x x' : W.M.F} (hx : B.subringInProof_3 x) (hx' : B.subringInProof_3 x')
    (e : x ⊞₂ x' = B.top W) : (x' ⊞₂ B.existsCharZeroIsAlgClosed W) ⊞₂ (x ⊞₂ B.existsCharZeroIsAlgClosed W) = B.existsCharZeroIsAlgClosed W := by
  have h0 := spanRangeEqZero (W := W) B
  have ha := IdealIndRenameBindData.box h0 (topInProof_9 hx') (topInProof_9 (FamElimInrDepNilData.subringTop B).2)
  rw [← IdealIndRenameBindData.elimInProof h0 ha (topInProof_9 hx), boxMidIdentityEq (x' ⊞₂ B.existsCharZeroIsAlgClosed W) x,
    ← IdealIndRenameBindData.elimInProof h0 (topInProof_9 hx) (topInProof_9 hx'), e, boxMidIdentityEq (B.top W), h0, xIdentity]

variable (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) (g : stableGLModPow p j) (i : ℕ)

include h hG

theorem atTopTop :
    ∀ᶠ n in atTop, L2Filtration.PairingsCancelOnSteps ((matrixZModSubgroupZMod evenEmbedding g i).top W) ((matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) (coordBoxSum G n) := by
  filter_upwards [rangeRenamingEqSubmoduleZMod h hG g i] with n hn
  have o := FamElimInrDepNilData.topInProof (W := W) (matrixZModSubgroupZMod evenEmbedding g i)
  rw [hn, o.iffStepAddComm]
  exact IdealIndRenameBindData.box o (o.iffStepAddComm.mp (FamElimInrDepNilData.topInProof_3 (subringInProof_62 (matrixConditionSubmoduleZMod h hG (zModNeZero g i)).2)))
    (o.iffStepAddComm.mp (FamElimInrDepNilData.lamInProof_4 (eraseInProof h hG g i _)))

theorem matrixIdentity_461 : ∀ᶠ n in atTop, conePairing (coordBoxSum G n) ((matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) = -(j * windowMass η) ∧
    ∀ x, (matrixZModSubgroupZMod evenEmbedding g i).subringInProof_3 x →
      conePairing (coordBoxSum G n) (x ⊞₂ (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) = conePairing (coordBoxSum G n) x - j * windowMass η := by
  filter_upwards [atTopTop h hG g i, matrixEqMul_20 h hG (zModNeZero g i)] with n hk hF
  have hp : RadialMetricAction.IdealIndRenameBindData ((matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) ((matrixZModSubgroupZMod evenEmbedding g i).top W) (coordBoxSum G n) :=
    ((FamElimInrDepNilData.topInProof _).iffStepAddComm.mp hk).symm
  have hn : conePairing (coordBoxSum G n) ((matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) = -(j * windowMass η) := by
    have := hp; rw [RadialMetricAction.IdealIndRenameBindData, (submoduleZModFinrankIdentity_2 g i).top] at this; linarith
  exact ⟨hn, fun x hx => by rw [IdealIndRenameBindData.matrixBound (spanRangeEqZero _) (topInProof_9 hx) hp, hn]; ring⟩

theorem matrixEqZero_39 : ∀ᶠ n in atTop, conePairing (coordBoxSum G n) (offWindowHighDigits D η l j (evenForm (column g i))) = 0 :=
  (submoduleZModEqMatrix h hG g i).2.mono fun n hn => by rw [← onePointEqRangeRenaming h hG]; exact (hn ⊥ bot_le).1

theorem submoduleZModEqTop : lowDigitExtension G (evenForm (column g i)) ⊞₂ offWindowHighDigits D η l j (evenForm (column g i)) = (matrixZModSubgroupZMod evenEmbedding g i).top W := by
  rw [(submoduleZModFinrankIdentity_2 g i).top]; exact IsGoodRule.indIndepEq h hG (submoduleZModFinrankIdentity_6 g i)

theorem matrixEqMul_27 :
    conePairing (G.up (j + 1) (evenForm (column g i))) (offWindowHighDigits D η l j (evenForm (column g i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) =
      -(j * windowMass η) := by
  have hu := submoduleZModFinrankIdentity_6 (p := p) g i
  have hp := topInProof_9 (subringInProof_62 (matrixConditionSubmoduleZMod h hG (zModNeZero g i)).2)
  rw [IdealIndRenameBindData.matrixBound (spanRangeEqZero _) (topInProof_9 (subringInProof_62 (matrixConditionSubmoduleZMod_3 h hG (zModNeZero g i)).2)) hp, matrixIdentity,
    (IsGoodRule.matrixIdentity_57 h hG hu).2.1]
  have hm := (IsGoodRule.matrixGtIndicatorBase h hG (Nat.le_succ j)).2.2.2.2.1 _ hu
  rw [RadialMetricAction.IdealIndRenameBindData, (submoduleZModFinrankIdentity_2 g i).top, matrixIdentity _ (entropyFiltration W _)] at hp
  linarith

end IsDenseAtTopTheory

namespace LiftingModel

variable (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : IsBoundedWeight p γ)

open IsDenseAtTopTheory

include h hG

theorem topEqFinrankIdentity (g : stableGLModPow p j) (i : ℕ) : O.embed ((matrixZModSubgroupZMod evenEmbedding g i).top W) =
    (O.G' (column g i) ⊞₂ O.Z.F 1 (reduceModP (column g i))) ⊞₂ O.embed (offWindowHighDigits D η l j (evenForm (column g i))) := by
  have hd := zModNeZero g i
  rw [← submoduleZModEqTop h hG g i, ← xLeExp O h hG hd]
  refine (O.T.distIdentity_27 ?_).2
  filter_upwards [matrixEqMul_20 h hG hd, matrixEqMul_7 h hG hd, matrixEqZero_39 h hG g i] with n a b c
  rw [submoduleZModEqTop h hG g i, (submoduleZModFinrankIdentity_2 g i).top, a, b, c]; ring

theorem submoduleZModIdentity_18 (g : stableGLModPow p j) (i : ℕ) : O.embed ((matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) =
    O.embed (offWindowHighDigits D η l j (evenForm (column g i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) ⊞₂
      O.embed (lowDigitExtension G (evenForm (column g i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) := by
  have hd := zModNeZero g i
  have hf := subringInProof_62 (matrixConditionSubmoduleZMod_2 h hG hd).2
  have hC := subringInProof_62 (matrixConditionSubmoduleZMod_3 h hG hd).2
  have e := topElimEq hf hC (submoduleZModEqTop h hG g i)
  conv_lhs => rw [← e]
  refine (O.T.distIdentity_27 ?_).2
  filter_upwards [matrixIdentity_461 h hG g i, matrixEqMul_7 h hG hd, matrixEqZero_39 h hG g i] with n a b c
  rw [e, a.1, a.2 _ hf, a.2 _ hC, b, c]; ring

theorem submoduleZModEqFinsupp_2 (i : ℕ) : O.embed (offWindowHighDigits D η l j (evenForm (column 1 i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.lowRange 1 i := by
  have hd := zModNeZero (1 : stableGLModPow p j) i
  have hC := subringInProof_62 (matrixConditionSubmoduleZMod_3 h hG hd).2
  have topInProof := O.finrankIdentityLowRange_2 h hG 1 i
  have hy := finsuppSingleEqSubmoduleZMod h hG (D := D) (η := η) (l := l) i
  have add : ∀ᶠ n in atTop, conePairing (coordBoxSum G n) (G.up (j + 1) (evenForm (column 1 i)) ⊞₂
      (offWindowHighDigits D η l j (evenForm (column 1 i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W)) =
      conePairing (coordBoxSum G n) (G.up (j + 1) (evenForm (column 1 i))) +
        conePairing (coordBoxSum G n) (offWindowHighDigits D η l j (evenForm (column 1 i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W) := by
    filter_upwards [matrixEqZero_35 h hG (finsuppLapply_2 i), matrixEqMul_8 h hG hd, matrixIdentity_461 h hG 1 i,
      matrixEqZero_39 h hG 1 i] with n a b c e
    rw [finrankLeTotalDegree, ← hy, a, ← finrankLeTotalDegree, b, c.2 _ hC, e]; ring
  have k : L2Filtration.PairingsCancelOnSteps (O.G' (column 1 i)) (O.lowRange 1 i)
      (O.embed (offWindowHighDigits D η l j (evenForm (column 1 i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W)) := by
    have off := eraseInProof h hG 1 i
    have h₁ := O.matrixBound_8 (offWindowHighDigits D η l j (evenForm (column 1 i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W)
      (G.up (j + 1) (evenForm (column 1 i)))
    rw [matrixIdentity, matrixEqMul_27 h hG] at h₁
    have h₂ := O.rLeMatrix_2 h hG 1 i (r := j * windowMass η)
        (u := offWindowHighDigits D η l j (evenForm (column 1 i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W) <| by
      filter_upwards [matrixIdentity_461 h hG 1 i, matrixEqZero_39 h hG 1 i] with n a c
      have idealSpan := (FamElimInrDepNilData.topInProof (W := W) (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i)).iffStepAddComm.mp
        (FamElimInrDepNilData.lamInProof_4 (off (Finset.range n)))
      rw [IdealIndRenameBindData.matrixBound (spanRangeEqZero _) (topInProof_9 hC) idealSpan.symm, a.2 _ hC, c,
        matrixIdentity, matrixEqZero_8 (matrixConditionSubmoduleZMod_3 h hG hd).1 hC (off _), matrixIdentity,
        matrixEqZero_8 (FamElimInrDepNilData.topInProof_2 (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i)).2 (FamElimInrDepNilData.subringTop _).2 (off _)]
      linarith
    rw [topInProof.sEqStep]
    linarith [topInProof.matrixNonpos (O.embed (offWindowHighDigits D η l j (evenForm (column 1 i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W))]
  rw [O.H_one_eq_embed _ (finsuppLapply_2 i), hy, ← finrankLeTotalDegree, (O.T.distIdentity_27 add).2, boxMidIdentityEq (O.embed _),
    topInProof.xIdentity_4 k]

include hγ

theorem matrixIdentity_7 (i i' : ℕ) :
    conePairing (O.embed ((matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    conePairing (O.embed ((matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have hd' : (Finsupp.single i' 1 : FpSpace p) ≠ 0 := by simp
  have e₁ : reduceModP (column (1 : stableGLModPow p j) i) = Finsupp.single i 1 := by rw [finrankLeTotalDegree, zModEqFinsupp]
  have hd := zModNeZero (1 : stableGLModPow p j) i
  have hC := subringInProof_62 (matrixConditionSubmoduleZMod_3 h hG hd).2
  have hfnImpl := (subringIsClosed (matrixZModSubgroupZMod evenEmbedding 1 i)).1.box _ (subringInProof_62 (matrixConditionSubmoduleZMod_2 h hG hd).2) _ (FamElimInrDepNilData.subringTop _).2
  have coverInProof_2 := O.finrankIdentityEqZero_2 h hG hγ 1 i hd'
  have EvalEvalCondition := ((O.finrankIdentityLowRange_2 h hG 1 i).sEqStep _).1 coverInProof_2.1
  have zeroLocusGt := (submoduleZModEqMatrix h hG 1 i).2
  have toKInProof := O.matrixNonneg_8 h hG hγ hC (zeroLocusGt.mono fun n hn BsImpl hB => (hn BsImpl hB).1) hd'
  have pf := O.matrixNonneg_8 h hG hγ hfnImpl (zeroLocusGt.mono fun n hn BsImpl hB => (hn BsImpl hB).2) hd'
  have hcoordEachInl : conePairing (O.Z.F 1 (Finsupp.single i 1)) (O.Z.F γ (Finsupp.single i' 1)) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with hi
    · subst hi; rw [O.Z.matrixEqIntegral (γ := 1) (γ' := γ) (IsBoundedWeight.const 1) hγ hd']; simp
    · exact O.Z.matrixEqZero_7 (γ := 1) (γ' := γ) (IsBoundedWeight.const 1) hγ (linearIndependentZMod_2 hi)
  have DifferentiableCondition : conePairing (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
    split_ifs with hi
    · subst hi
      rw [O.Z.matrixEqIntegral_2 (γ := γ) (γ' := 1) hγ (IsBoundedWeight.const 1) (finsuppLapply_2 i) (by simp)]; simp
    · rw [O.Z.matrixEqZero_13 (γ := γ) (γ' := 1) hγ (IsBoundedWeight.const 1) (finsuppLapply_2 i) hd'
        (by simp [hi]), neg_zero]
  have topInProof : O.embed ((matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).top W) ⊞₂ O.embed ((matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W) =
      0 := by
    rw [← (O.T.distIdentity_27 ?_).2, FamElimInrDepNilData.topInProof]
    · exact FiniteMassSubmoduleSystem.LaxHom.valueEqZero_66 _
    filter_upwards [matrixIdentity_461 h hG 1 i, matrixEqMul_20 h hG hd] with n a b
    rw [FamElimInrDepNilData.topInProof, matrixEqZero, (submoduleZModFinrankIdentity_2 1 i).top, b, a.1]; ring
  have s := matrixNonpos_2 topInProof (O.Z.F γ (Finsupp.single i' 1))
  have t₁ := matrixBound (O.Z.F γ (Finsupp.single i' 1))
    (O.G' (column 1 i) ⊞₂ O.Z.F 1 (reduceModP (column (1 : stableGLModPow p j) i))) (O.embed (offWindowHighDigits D η l j (evenForm (column 1 i))))
  have t₂ := matrixBound (O.Z.F γ (Finsupp.single i' 1)) (O.G' (column 1 i))
    (O.Z.F 1 (reduceModP (column (1 : stableGLModPow p j) i)))
  have n₁ := matrixBound (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.lowRange 1 i)
    (O.embed (lowDigitExtension G (evenForm (column (1 : stableGLModPow p j) i)) ⊞₂ (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W))
  have n₂ := matrixBound (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) (O.lowRange 1 i)
  rw [← topEqFinrankIdentity O h hG, e₁] at t₁
  rw [e₁, matrixIdentity (O.Z.F γ _) (O.Z.F 1 _), hcoordEachInl] at t₂
  rw [← submoduleZModEqFinsupp_2 O h hG, ← submoduleZModIdentity_18 O h hG] at n₁
  rw [DifferentiableCondition, ← submoduleZModEqFinsupp_2 O h hG] at n₂
  rw [matrixIdentity] at coverInProof_2
  rw [matrixIdentity (O.embed _), matrixIdentity (O.embed ((matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W))]
  constructor <;> linarith [coverInProof_2.2]

theorem eNNRealLeMetric (g : stableGLModPow p j) (i i' : ℕ) :
    conePairing (O.embed ((matrixZModSubgroupZMod evenEmbedding g i).top W)) (O.Z.F γ (reduceModP (column g i'))) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    conePairing (O.embed ((matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W)) (O.Z.F γ (reduceModP (column g i'))) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have algebraMapInProof_147 : matrixZModSubgroupZMod evenEmbedding g i = (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).move (stableGLToRenaming _ evenEmbedding g) := by
    simp only [matrixZModSubgroupZMod, FamElimInrDepNilData.move, map_one, mul_one]
  have hd' : reduceModP (basisVec i' : VectorModPow p j) ≠ 0 := by rw [zModEqFinsupp]; simp
  have iooCarrier : O.Z.F γ (reduceModP (column g i')) = O.T.b.smul g (O.Z.F γ (Finsupp.single i' 1)) := by
    rw [← zModEqFinsupp, O.actEqMove h hG hγ g hd']
  have etaleLam : O.embed ((matrixZModSubgroupZMod evenEmbedding g i).top W) = O.T.b.smul g (O.embed ((matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).top W)) := by
    rw [O.T.stepEq, subgroupZModEqMatrixZMod, algebraMapInProof_147, (FamElimInrDepNilData.moveEqTop _ _).1]
  have en : O.embed ((matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W) = O.T.b.smul g (O.embed ((matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) i).existsCharZeroIsAlgClosed W)) := by
    rw [O.T.stepEq, subgroupZModEqMatrixZMod, algebraMapInProof_147, (FamElimInrDepNilData.moveEqTop _ _).2]
  rw [iooCarrier, etaleLam, en, matrixIdentity_111, matrixIdentity_111]; exact O.matrixIdentity_7 h hG hγ i i'

end LiftingModel

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
