module

public import P.GaloisReductionEstimates.LiftingModels.LiftingModel
import P.GaloisReductionEstimates.LiftingModels.RangeRenamingOnePoint

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (matrixEqZero_8 ofForallAtTopGt)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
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

namespace LiftingModel
variable (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : IsBoundedWeight p γ)
open IsDenseAtTopTheory

private theorem matrixIdentity_15 (x y : W.M.F) : conePairing (x ⊞₂ y) x = radius x ^ 2 + conePairing x y := by
  rw [matrixIdentity, conePairing, powEqMatrix, distIdentity_4]; ring
omit [W.IsDense] in
theorem matrixIdentityEq_2 (u : W.M.F) : radius (O.embed u) = radius u :=
  O.T.embed.matrixIdentityEq_3 u
omit [W.IsDense] in
theorem matrixBound_8 (u u' : W.M.F) : conePairing u u' ≤ conePairing (O.embed u) (O.embed u') :=
  O.T.embed.matrixNonpos u u'
include h hG
theorem matrixNonneg_6 {d : FpSpace p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, conePairing (coordBoxSum G n) u ≤ conePairing (subspaceFiltration G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ conePairing (O.embed u) (O.Z.F 1 d) := by
  rw [matrixIdentity, O.F_one_eq_low d hd]
  exact O.T.rLeMatrix (rangeRenamingOnePoint_2 h hG d) u (hu.mono fun n hn => sub_nonneg.2 hn)
theorem powEqLog_2 {d : FpSpace p} (hd : d ≠ 0) : radius (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.F_one_eq_low d hd, O.T.powEqFinrank_2 (rangeRenamingOnePoint_2 h hG d) (r := √(Real.log p)),
    Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [submoduleBound_6 d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, integrableOnEqIoi, onePointEqLog h hG hd hn, ← matrixEqPow, matrixEqMul_4 h hG n, matrixIdentity,
    rangeRenamingEqMul h hG hn]
  ring_nf
theorem realEqLog : O.Z.m.real Set.univ = Real.log p := by
  have e := O.Z.matrixEqIntegral (IsBoundedWeight.const 1) (IsBoundedWeight.const 1) (zModNeZero (1 : stableGLModPow p j) 0)
  erw [matrixEqPow, O.powEqLog_2 h hG (zModNeZero _ 0)] at e
  simp [e, Measure.real]
theorem succCondition_2 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) : O.Z.SuccCondition (O.G' a) := by
  refine O.Z.succCondition_4 (fun d hd => O.matrixNonneg_6 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [matrixEqMul_8 h hG ha, submoduleBound_6 d, supportSubsetRange_2 a] with n e hn hs
    exact (e.trans (matrixEqMul_3 h hG hn ha hs).symm).le
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hφ.2.and (supportSubsetRange_2 a))
  have hs := (hn n le_rfl).2
  obtain ⟨topInProof, -, -, -, coverInProof_2⟩ := supportSubsetRange h hG (SupportSingleSubsetIsDenseTheory.submoduleEqElim n)
  have := (topInProof.sEqStep _).1 (coverInProof_2 a ha hs)
  rw [Vf, matrixIdentity _ (subspaceFiltration G _ n), matrixEqMul_3 h hG le_rfl ha hs] at this
  rw [O.H_one_eq_embed φ hφ, finsuppSingleIdentity h hG hφ fun i hi => (hn i hi).1, hyperplaneFiltrationAt]
  refine le_trans ?_ ((matrixBound _ _ _).trans (O.matrixBound_8 _ _))
  rw [matrixIdentity, matrixEqMul_3 h hG inf_le_right ha hs]
  linarith
theorem succCondition_5 {y : W.M.F} (hy : SubmoduleDependsOnCondition p j y) : O.Z.SuccCondition (O.embed y) := by
  obtain ⟨I, hI, hoff⟩ := hy
  have finSuccEquivGtScalarColumnImage : ∀ n, Disjoint (coordIndices (p ^ (j + 1)) evenEmbedding n) I := fun n =>
    Finset.disjoint_left.2 (by simp [coordIndices, hoff])
  refine O.Z.succCondition_4 (fun d hd => O.matrixNonneg_6 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [submoduleBound_6 d] with n hn
    rw [← onePointEqRangeRenaming h hG,
      matrixEqZero_6 (finSuccEquivGtScalarColumnImage n) (matrixNonneg_2 h hG bot_le).1 (SupportSingleSubsetIsDenseTheory.rangeImageOnePoint h hG bot_le) hI,
      matrixEqZero_6 (finSuccEquivGtScalarColumnImage n) (matrixNonneg_2 h hG hn).1 (SupportSingleSubsetIsDenseTheory.rangeImageOnePoint h hG hn) hI]
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  rw [O.H_one_eq_embed φ hφ, matrixIdentity]
  exact (matrixEqZero_6 (finSuccEquivGtScalarColumnImage d₀) (matrixConditionEqImage h hG hφ).1 ((matrixConditionEqImage h hG hφ).2 _ fun i hi =>
    hd₀ i (by simpa using hi)) hI).ge.trans (O.matrixBound_8 _ _)
theorem finrankIdentityLowRange_2 (g : stableGLModPow p j) (i : ℕ) : L2Filtration.IsOpposite (O.G' (column g i)) (O.lowRange g i) := by
  have hV := rangeRenamingEqSubmoduleZMod h hG g i
  have botGt : UnifSqIntegrableDiff (coordBoxSum G) fun n => columnBoxSum G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (evenForm (column g i)) :=
    (ofForallAtTopGt (coordBoxSum G) 0).congr (hV.mono fun n hn => by rw [xIdentity, hn, boxMidIdentityEq])
  rw [L2Filtration.IsOpposite, lowRange, boxMidIdentityEq, O.T.lowIdentity_5 (rangeRenamingGtRange h hG g i) botGt (hV.mono fun n hn => by
    rw [boxMidIdentityEq, hn, matrixEqPow, powEqMatrix, matrixIdentity_15, boxMidIdentityEq, matrixIdentity_15, matrixIdentity]; ring),
    ← O.T.lowEqZero]
  exact O.T.lowIdentity_2 botGt (hV.mono fun n hn => (boxMidIdentityEq _ _).trans hn.symm)
theorem rLeMatrix_2 (g : stableGLModPow p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ conePairing (columnBoxSum G g ((Finset.range n).erase i)) u - conePairing (coordBoxSum G n) u) :
    r ≤ conePairing (O.embed u) (O.lowRange g i) := by
  rw [matrixIdentity, lowRange]
  exact O.T.rLeMatrix (rangeRenamingGtRange h hG g i) u hu
theorem finrankIdentityEqZero (g : stableGLModPow p j) (i : ℕ) : L2Filtration.IsOpposite (O.G' (column g i)) (O.lowRange g i) ∧
    ∀ u, (matrixZModSubgroupZMod evenEmbedding g i).subalgebraMvPolynomial W u →
      L2Filtration.PairingsCancelOnSteps (O.G' (column g i)) (O.lowRange g i) (O.embed u) ∧ conePairing (O.G' (column g i)) (O.embed u) = 0 := by
  have topInProof := O.finrankIdentityLowRange_2 h hG g i
  refine ⟨topInProof, fun u hu => ?_⟩
  have hBaseMembership := matrixConditionSubmoduleZMod h hG (zModNeZero g i)
  have h₁ := (matrixEqZero_8 hBaseMembership.1 (subringInProof_62 hBaseMembership.2) hu).ge.trans (O.matrixBound_8 _ u)
  have h₂ := O.rLeMatrix_2 h hG g i ((matrixIdentity_132 h hG hu).mono fun n hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := topInProof.matrixNonpos (O.embed u)
  rw [matrixIdentity] at h₃
  exact ⟨(topInProof.sEqStep _).2 (by rw [matrixIdentity]; linarith), by linarith⟩
theorem xLeExp {a : VectorModPow p j} (ha : reduceModP a ≠ 0) : O.embed (lowDigitExtension G (evenForm a)) = O.G' a ⊞₂ O.Z.F 1 (reduceModP a) := by
  obtain ⟨g, rfl⟩ := finrankIdentityEqA ha
  have key : ∀ᶠ n in atTop, lowDigitExtension G (evenForm (column g 0)) ⊞₂ coordBoxSum G n =
      subspaceFiltration G (Submodule.span (ZMod p) {reduceModP (column g 0)}) n ⊞₂ G.up (j + 1) (evenForm (column g 0)) := by
    filter_upwards [subgroupZModEqRangeRenaming h hG g, stableGL.atTopSubgroup g, eventually_gt_atTop 0] with n hV hg h0
    have h0Impl := Finset.mem_range.2 h0
    erw [onePointIdentity_3 h hG (g := g) (s := {0}) ⟨hg, by simpa using h0, by simp⟩, SupportSingleSubsetIsDenseTheory.spanIdentity_24,
      hV.2, columnBoxSum,
      boxMidIdentityEq, (SupportSingleSubsetIsDenseTheory.matrixIdentity_102 (SupportSingleSubsetIsDenseTheory.linearIndependentZMod g _)
        (fun k _ => SupportSingleSubsetIsDenseTheory.elimMemRange h hG (c := False) (SupportSingleSubsetIsDenseTheory.submoduleZModFinrankIdentity_3 g k)) h0Impl
        (SupportSingleSubsetIsDenseTheory.matrixConditionIfCongr h hG (c' := True) (SupportSingleSubsetIsDenseTheory.submoduleZModFinrankIdentity_3 g 0))).2,
      (SupportSingleSubsetIsDenseTheory.matrixIdentity_102 (SupportSingleSubsetIsDenseTheory.linearIndependentZMod g _)
        (fun k _ => SupportSingleSubsetIsDenseTheory.elimMemRange h hG (c := k ∈ ({0} : Finset ℕ))
          (SupportSingleSubsetIsDenseTheory.submoduleZModFinrankIdentity_3 g k)) h0Impl
        (SupportSingleSubsetIsDenseTheory.matrixConditionIfCongr h hG (c' := False) (SupportSingleSubsetIsDenseTheory.submoduleZModFinrankIdentity_3 g 0))).2]
    exact spanIdentity fun k _ => by split_ifs <;> simp_all [SupportSingleSubsetIsDenseTheory.mvPolynomialEqAeval, boxMidIdentityEq]
  have e := O.T.lowIdentity_5 (rangeRenamingOnePoint_2 h hG (reduceModP (column g 0))) ((ofForallAtTopGt _ _).congr key) (by
    filter_upwards [key, submoduleBound_6 (reduceModP (column g 0)), matrixEqMul_7 h hG ha, matrixEqMul_8 h hG ha]
      with n hk hB e₁ e₂
    rw [← hk, boxMidIdentityEq _ (coordBoxSum G n), matrixIdentity, matrixIdentity_15, ← matrixEqPow, matrixEqMul_4 h hG n, e₁,
      rangeRenamingEqMul h hG hB, e₂])
  rw [O.F_one_eq_low _ ha, boxMidIdentityEq, e, ← O.T.lowIdentity_2 (ofForallAtTopGt _ _) key]
  exact O.T.embed_eq_low _
end LiftingModel

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
