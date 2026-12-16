import P.AbcPolynomialMethod.AtomRules.Rules
import P.AbcPolynomialMethod.AtomRules.LeRflValuePos
import P.AbcPolynomialMethod.AtomRules.UnfoldAtom
import P.AbcPolynomialMethod.AtomRules.EqZeroOrPosAbsurd
import P.AbcPolynomialMethod.AtomRules.HxSubmodule
import P.AbcPolynomialMethod.AtomRules.HokRelativeInequalityAt
import P.AbcPolynomialMethod.AtomRules.RuleUnfold
import P.AbcPolynomialMethod.AtomRules.UnivDep
import P.AbcPolynomialMethod.AtomRules.AtomMemMap
import P.AbcPolynomialMethod.AtomRules.RuleForAllData
import P.AbcPolynomialMethod.AtomRules.SumCondition

namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits Arithmetic.E Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework.PrimePowerModules (UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

variable {T : FinDecDepRulesData} {s : UltrafilterTendstoAtTopRepData} {m : ℕ} {dp : T.V → T.ι → ℝ} {p : ℕ} [Fact p.Prime]
  {W : ResidueGeometry.ResidueGaussianGeometry p} {A : Type} [Fintype A]

theorem relGt_4 (L : RelativeInequalityAtArithmeticData T s m dp (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)))
    (hH : OrderReductionHypotheses T s m) (hdpImpl : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ ∧ dp r.z f.ϖ ≤ 1)
    (ξ : SubmoduleZModCarrier W T.n) (Z : A → MixedSampleSpace → ZMod (p ^ T.n)) (wr : G.matrixInProof_2 T.dep → A → WittVectorSubfieldCarrier p) (σ : ℝ)
    (Y : T.V → T.ι → WittVectorSubfieldCarrier p) (hY : Y T.o = 0)
    (evalInProof_33 : ∀ x ∈ uniformMordellCountSharpEqRoot T s, |RealValuedLattice.val (x.eval L.val) -
      RealValuedLattice.val ((x.map (G.DepTightData.map fun v : Pt T => Y v.1)).eval (subInProof_29 ξ Z wr σ))| ≤
        subalgebraMvPolynomial_2 x * (1 / (1200 * (m : ℝ) ^ 6))) :
    E.RulesSumCondition T (fun x x' => RealValuedLattice.rel (subInProof_57 ξ Z wr σ s Y x) (subInProof_57 ξ Z wr σ s Y x'))
      dp (1 / m) := by
  have hε : (0 : ℝ) ≤ (1 / (1200 * (m : ℝ) ^ 6)) := by positivity
  have hw : 14 * m ^ 3 ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  have hIntegrableOnEqBy := filterInProof.hxSubmodule filterInProof.atomSup
  have hOneIdentity_19 := eqZeroOrPosAbsurd_2 hIntegrableOnEqBy depInProof_43 hokRelativeInequalityAt relativeInequalityAtDistCondition cardDep ruleUnfold filterInProof.ruleForAllData
  have hPl := unfoldAtom hIntegrableOnEqBy hOneIdentity_19 relativeInequalityAtDistCondition hokRelativeInequalityAt cardDep ruleUnfold filterInProof.ruleForAllData filterInProof.atomMemMap
  have hR := leRflValuePos hPl filterInProof.atomSup relativeInequalityAtDistCondition hokRelativeInequalityAt cardDep filterInProof.submoduleEvalIdentity
    filterInProof.univDep ruleUnfold filterInProof.ruleForAllData filterInProof.atomMemMap
  have hrd := rulesInProof_8 L hH hε le_rfl ξ Z wr σ Y hY evalInProof_33
  obtain ⟨-, -, hk⟩ := hH.wf.card
  intro r hr
  have hrule := hR T s m dp _ _ L hH hε hw r hr
  obtain ⟨-, -, -, hValueNonneg_24, hKBound_4, hlen, hplImpl⟩ := filterInProof.ruleForAllData T hH.wf T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ * f.g ∧ dp r.z f.ϖ * f.g ≤ T.k := by
    intro f hf
    obtain ⟨hd0Impl, hd1Impl⟩ := hdpImpl r hr f hf
    obtain ⟨hg0, hgk, -⟩ := hplImpl f hf
    exact ⟨mul_nonneg hd0Impl hg0, (mul_le_mul hd1Impl hgk hg0 zero_le_one).trans_eq (one_mul _)⟩
  obtain ⟨hC0Impl, hC⟩ :=
    sumCondition r.pl (fun f => dp r.z f.ϖ * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, hr2Impl⟩ := hrd r hr
  have ht := sumCondition_3 r.pl (fun f => dp r.z f.ϖ * f.g)
    (fun f => RealValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => RealValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => RealValuedLattice.rel (subInProof_57 ξ Z wr σ s Y r.S) (subInProof_57 ξ Z wr σ s Y f.P))
    (fun f => RealValuedLattice.rel (subInProof_57 ξ Z wr σ s Y r.S)
      (subInProof_57 ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (RealValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (RealValuedLattice.rel (subInProof_57 ξ Z wr σ s Y r.S) (subInProof_57 ξ Z wr σ s Y (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity)
    (fun f hf => (hc f hf).1) hr1 hr2Impl hrule
  exact ht.trans (add_le_add le_rfl (leTransPushNeg T.k m _ r.γ s.N hk hH.k hH.subsetAdjoinInlMem hC0Impl hC hValueNonneg_24 hKBound_4))

end Arithmetic.AllDegreesForm
