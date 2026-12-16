module

public import P.Framework.PointHyperplaneModels.ModelConstruction.SigTail
public import P.Framework.PointHyperplaneModels.ModelConstruction.Approx
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.ExistsLift
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SupUnivEqISup

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {a₂ : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem existsNullCondition_5 (O : FamIsClosedIInterData K (eventuallyFixingGL p)) {ι : Type} (𝒢 : ι → PointHyperplaneModel O.a)
    (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) :
    ∃ (O₁ valuationSubringRatFunc_4 : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O₁.a) (j : SubAppZModLeComapData valuationSubringRatFunc_4.a O₁.a) (germInProof_17 : ι → PointHyperplaneModel valuationSubringRatFunc_4.a),
      SublatticeMemMemIsComplData valuationSubringRatFunc_4.a ∧ ∀ i, d.NullCondition (𝒢 i) ((germInProof_17 i).topNullCondition j) := by
  obtain ⟨O₁, d, hd, hminImpl⟩ := existsChainIsChain O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0)
    fun i => (𝒢 i).antipodal
  let comapBound_17 := fun i => (𝒢 i).map d (hd i)
  obtain ⟨valuationSubringRatFunc_4, j, germInProof_17, heqv, hclImpl, hgen⟩ := eqvEqUniv O₁ comapBound_17
  refine ⟨O₁, valuationSubringRatFunc_4, d, j, germInProof_17, fun u hu => ?_, heqv⟩
  have hc k i : Compatible (comapBound_17 k) (comapBound_17 i) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h k i
    exact ⟨(matrixIdentity_36 _ (hd i) h₁).1, (matrixIdentity_36 _ (hd i) h₂).1, (matrixIdentity_36 _ (hd i) h₃).1,
      (matrixIdentity_36 _ (hd i) h₄).1⟩
  have hV : ∀ g, O₁.a.smul g (j.linearMapIff u) = j.linearMapIff u := fun g => by rw [← j.zModEq, hu]
  obtain ⟨O', c, V', halImpl, -⟩ := existsZModFix O₁ (j.linearMapIff u) hV
  have hminImpl_2 := hminImpl O' c fun i => (topDistIdentity halImpl (hd i) fun t => fixFix
    (fun k => hc k i) (hclImpl (u.step t)) fun g => congrArg (L2Filtration.step · t) (hV g)).1
  obtain ⟨φ, hφ⟩ := subIdentity_55 (j.valueNonnegPolynomialLe.trans c).toLaxHom
    (𝒰 := {S | ∃ B, d.app Unit B = j.hom.app Unit S}) ⟨⊤, by rw [d.app_top, SubmoduleSystem.Hom.appEqTop]⟩
    (fun κ _ => Set.eq_univ_of_univ_subset ((hgen κ).ge.trans (FiniteMassSubmoduleSystem.impMonoSubset
      (by rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩ <;> exact ⟨_, e.symm⟩))))
    fun m n t A hA => by
      choose B hB using hA
      have e : FiniteMassSubmoduleSystem.rank (subInProof_89 t fun i => c.app Unit (d.app Unit (B i))) =
        FiniteMassSubmoduleSystem.rank (subInProof_89 t fun i => d.app Unit (B i)) := congrFun hminImpl_2 ⟨m, n, t, B⟩
      simp only [hB] at e
      refine e.trans ?_
      rw [← j.logLeNatAbs, subInProof_89, FiniteMassSubmoduleSystem.SubAppCondition.appIdentity_7 j.logLeNatAbs]
      simp only [SubmoduleSystem.Hom.appIdentity_6]
  have hl : FiniteMassSubmoduleSystem.SubAppCondition φ := fun ι _ A => by rw [hφ]; exact (j.valueNonnegPolynomialLe.trans c).rank_app ι A
  have e x : FiniteMassSubmoduleSystem.mapFiltration φ (hl Unit) x = c.linearMapIff (j.linearMapIff x) := L2Filtration.ext (funext fun _ => hφ Unit _)
  refine ⟨O'.M, φ, hl, V', ?_, fun x => ?_⟩ <;> simp only [e]
  exacts [halImpl.topInProof, halImpl.comapBound _]

set_option linter.unusedVariables false in
theorem ZModTailDistSigData.matrixLeMul_5 (hM : M.mass = 1) (hc : SublatticeMemMemIsComplData a) {X : PointHyperplaneModel a} {ε ε' : ℝ} (Φ : ZModTailDistSigData X ε)
    (hΦ : Φ.DerivationIntermediateFieldCondition ε) (Ψ : ZModTailDistSigData X.evalIdentity_3 ε') :
    conePairing Φ.fromBlocksIdentity (a.smul (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity) ≤ ε * radius Ψ.fromBlocksIdentity := by
  have hw := Ψ.rangeEqEq
  calc conePairing Φ.fromBlocksIdentity (a.smul (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity)
      ≤ conePairing Φ.fromBlocksIdentity (trdegEqCardinal fun n => a.smul (subgroupZMod_5 p 0 n) Ψ.fromBlocksIdentity) := matrixBound_99 hw Φ.isAlgClosedUnusedSectionVarsEq
    _ ≤ ε * radius (trdegEqCardinal fun n => a.smul (subgroupZMod_5 p 0 n) Ψ.fromBlocksIdentity) :=
        Φ.matrixLeMul_6 hc hΦ (filterUpwardsGt hw)
    _ ≤ ε * radius Ψ.fromBlocksIdentity :=
        mul_le_mul_of_nonneg_left ((subgroupZModGt hw).leOfSqLeSqSqNonnegLe.trans (coneIdentity_4 _ _ _).le)
          ((abs_nonneg _).trans Φ.norm)

end ArithmeticProofFramework.ResidueGeometry
