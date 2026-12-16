import P.GaussianGeometryMethod.AllDegreesFormSteps.ArithmeticAllDegreesFormCondition
import P.GaussianGeometryMethod.LiftsAndGenerators.AffineHeight2
import P.GaussianGeometryEstimates.IndependenceAndRenaming.ResAct
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticDep
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2
import P.Framework.GaussianModelRealization.PartitionPaths.Renaming
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup
import P.GaussianGeometryEstimates.IndependenceAndRenaming.ElimBound
import P.GaussianGeometryEstimates.IndependenceAndRenaming.ArithmeticFilter

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

private theorem isometryDistEqEq_3 {K : Type} [Field K] (W : GaussianGeometry K) (g : subgroupEquiv) (z : W.M.F) :
    radius (W.actFiltration g z).shiftByNegFirstMoment = radius z.shiftByNegFirstMoment := by
  have e : (W.actFiltration g z).shiftByNegFirstMoment = W.actFiltration g z.shiftByNegFirstMoment := by rw [L2Filtration.shiftByNegFirstMoment, W.subgroupEquivMatrixEq]; rfl
  rw [e, RadialMetricAction.radius, RadialMetricAction.radius, ← (W.isometryInProof_2 g).dist_eq z.shiftByNegFirstMoment 0, W.existsFilter]

private theorem distLeMul_52 {K : Type} [Field K] (W : GaussianGeometry K) (g : subgroupEquiv) (z : W.M.F) :
    dist z (W.actFiltration g z) ≤ 2 * radius z.shiftByNegFirstMoment := by
  have e : dist z (W.actFiltration g z) = dist z.shiftByNegFirstMoment (W.actFiltration g z.shiftByNegFirstMoment) := by
    rw [← L2Filtration.distIdentity_17 z (W.actFiltration g z) (-z.firstMoment)]
    rfl
  have e0 : dist 0 (W.actFiltration g z.shiftByNegFirstMoment) = radius z.shiftByNegFirstMoment := by
    rw [← W.existsFilter g, (W.isometryInProof_2 g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.shiftByNegFirstMoment (W.actFiltration g z.shiftByNegFirstMoment) ≤ dist z.shiftByNegFirstMoment 0 + dist 0 (W.actFiltration g z.shiftByNegFirstMoment) := dist_triangle _ _ _
    _ = 2 * radius z.shiftByNegFirstMoment := by rw [e0, two_mul]; rfl

private theorem resIdentity_32 {A : SubmoduleMaskElimMaskData} (P : A.PrImpl) (y : A.M.F) :
    radius (A.resInProof P y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment := by
  change radius ((A.resInProof P y).shift (-(A.resInProof P y).firstMoment)) = radius (y.shift (-y.firstMoment))
  rw [SubmoduleMaskElimMaskData.resIdentity_2, ← SubmoduleMaskElimMaskData.resIdentity_9, SubmoduleMaskElimMaskData.resIdentity_3]

private def zMod_39 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ) (ψ : (𝒜 → ℤ) → 𝒜 → ℤ) :
    (𝒜 → ZMod q) →+ (𝒜 → ZMod q) where
  toFun u β := ∑ α, u α * (ψ (Pi.single α 1) β : ZMod q)
  map_zero' := by
    funext β
    simp
  map_add' u u' := by
    funext β
    simp [add_mul, Finset.sum_add_distrib]

private theorem zModIdentity_169 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ∀ v v', ψ (v + v') = ψ v + ψ v') (v : 𝒜 → ℤ) :
    zMod_39 q ψ (fun α => (v α : ZMod q)) = fun β => (ψ v β : ZMod q) := by
  let f : (𝒜 → ℤ) →+ (𝒜 → ℤ) := AddMonoidHom.mk' ψ hψ
  have hvImpl : ψ v = ∑ α, v α • ψ (Pi.single α 1) := by
    change f v = ∑ α, v α • f (Pi.single α 1)
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_zsmul]
    congr 1
    funext β
    by_cases hb : β = α <;> simp [hb]
  funext β
  rw [hvImpl]
  simp [zMod_39, Finset.sum_apply]

private theorem surjectiveZMod {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ValuationSubringFintyCondition ψ) : Function.Surjective (zMod_39 q ψ) := by
  intro u
  choose k hk using fun α => ZMod.intCast_surjective (n := q) (u α)
  obtain ⟨v, hvImpl⟩ := hψ.2 k
  refine ⟨fun α => (v α : ZMod q), ?_⟩
  rw [zModIdentity_169 q hψ.1, hvImpl]
  exact funext hk

theorem arithmeticRep : HeightTransferCondition_10 := by
  intro hM hT hEvalGtElim A n S 𝒜 _ _ F
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, resInProof_22, hVarArithmeticVar, hVarArithmeticVar_2, -⟩ :=
    Arithmetic.E.arithmeticElimInr
  refine ⟨?rep, ?mono, ?box, ?comp, ?move, ?sym⟩
  case rep =>
    intro σ _ _ w a y e p m h
    obtain ⟨B, hB, hw⟩ := h
    refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
    obtain ⟨hfr, hd⟩ := hw P hP logHeightInProof_8
    exact ⟨S.mvPolynomialEqAeval w a P E, fun g hg => (hEvalGtElim S P w E hP hfr hE.1).fix a g hg, hd E hE⟩
  case mono =>
    intro y e p m e' p' m' h he hp hm
    exact (hM S).mono h hm fun P _ hq E hE => by
      obtain ⟨x, hx, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
      exact ⟨x, hx, hd.trans he⟩
  case box =>
    intro y y' e e' p m m' h h' hy hy'
    obtain ⟨-, -, hC⟩ := hT S y y' hy hy'
    refine (hM S).mono ((hM S).and ((hM S).and h h') hC) le_rfl fun P _ hq E hE => ?_
    obtain ⟨⟨hq, hq'⟩, -, ht, -⟩ := hq
    obtain ⟨u, hu, d1⟩ := hq E hE
    obtain ⟨u', hu', d2⟩ := hq' E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · change (A.finrankBound P).actFiltration g (u ⊞₂ u') = u ⊞₂ u'
      rw [GaussianGeometry.subgroupEquivNatAbsEq_2]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have powBoundCastInjective := RadialMetricAction.distBound (A.resInProof P y) (A.resInProof P y') u u'
      have triImpl := dist_triangle (A.resInProof P (y ⊞₂ y')) (A.resInProof P y ⊞₂ A.resInProof P y') (u ⊞₂ u')
      linarith
  case comp =>
    intro y e p m φ hφ hL h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    obtain ⟨u, hu, d1⟩ := hq E hE
    refine ⟨L2Filtration.comp φ hφ u, fun g hg => ?_, ?_⟩
    · have e0 := Arithmetic.E.UnivFilterCondition.filterInProof.MatrixAlgCondition.pushNegEq
        (⟨((A.finrankBound P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
          (A.finrankBound P).M.Sub Unit →o (A.finrankBound P).M.Sub Unit) ((A.finrankBound P).rank_act g Unit)
        (((A.finrankBound P).act.hom g).app Unit).map_top' hφ hL.continuous u
      exact e0.trans (congrArg (L2Filtration.comp φ hφ) (hu g hg))
    · have e1 : A.resInProof P (L2Filtration.comp φ hφ y) = L2Filtration.comp φ hφ (A.resInProof P y) :=
        Arithmetic.E.UnivFilterCondition.filterInProof.MatrixAlgCondition.pushNegEq (A.polynomialIdentity P) (A.finrankBoundPolynomialIdentity P) (A.redEqTop_2 P) hφ
          hL.continuous y
      rw [e1]
      refine ((L2Filtration.lipschitzWithInProof_4 hφ hL).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact d1
  case move =>
    intro φ ψ g y e p p' m hloc hoff hψ hψφ h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    have hgEImpl := resInProof_22 _ (submoduleInProof_21 g F) (eNNRealIdentity φ F) _ p p' (hVarArithmeticVar _ F E p hE hloc g) hoff
    have hEImpl := hVarArithmeticVar_2 _ (eNNRealIdentity φ F) (fun α => moveVar g (E α)) (p + p') F (zMod_39 _ ψ) hgEImpl
      (surjectiveZMod _ hψ) fun ω => by
        rw [zModIdentity_169 _ hψ.1]
        exact funext fun β => by
          rw [show (fun α => eNNRealIdentity φ F α ω) = φ fun α => F α ω from rfl, hψφ]
    obtain ⟨x, hx, hd⟩ := hq _ hEImpl
    refine ⟨g⁻¹ • x, fun h hh => ?_, ?_⟩
    · have hk : (g * h * g⁻¹) • x = x := by
        refine hx _ fun β => ?_
        funext ω
        change zMod_39 _ ψ (fun α => moveVar g (E α) ((g * h * g⁻¹).1.symm ω)) β =
          zMod_39 _ ψ (fun α => moveVar g (E α) ω) β
        refine congrArg (fun v => zMod_39 _ ψ v β) (funext fun α => ?_)
        exact congrFun ((Arithmetic.E.RuleSystemTransfer.locIdentity_19 g h (E α)).trans (congrArg (moveVar g) (hh α))) ω
      rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
    · rw [show A.resInProof P (g⁻¹ • y) = g⁻¹ • A.resInProof P y from SubmoduleMaskElimMaskData.resIdentity_5 P g⁻¹ y, _root_.dist_smul]
      exact hd
  case sym =>
    intro I g y e p m m' h hf
    refine (hM S).mono ((hM S).and h hf) le_rfl fun P _ ⟨hq, E, hE, hI⟩ => ?_
    obtain ⟨u, hu, hd⟩ := hq E hE
    have hr : A.resInProof P (g • y) = g • A.resInProof P y := SubmoduleMaskElimMaskData.resIdentity_5 P g y
    have hd' : dist (g • A.resInProof P y) (g • u) ≤ e := by rwa [_root_.dist_smul]
    refine ⟨_, fun ω α => moveVar g (E α) ω, g • u, hI, fun h hh => ?_, fun g' _ => ?_, hr ▸ hd'⟩
    · have hk : ∀ α, moveVar (g⁻¹ * h * g) (E α) = E α := fun α => by
        funext ω
        have e1 := congrFun (congrFun hh (g.1 ω)) α
        have hω : (g⁻¹ * h * g).1.symm ω = g.1.symm (h.1.symm (g.1 ω)) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        change E α ((g⁻¹ * h * g).1.symm ω) = E α ω
        rw [hω]
        simpa [moveVar] using e1
      rw [← mul_smul, show h * g = g * (g⁻¹ * h * g) by group, mul_smul, hu _ hk]
    · have hz := distLeMul_52 (A.finrankBound P) g' (g • A.resInProof P y)
      rw [show (A.finrankBound P).actFiltration g' (g • A.resInProof P y) = g' • g • A.resInProof P y from rfl] at hz
      have hc : radius (g • A.resInProof P y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment :=
        (isometryDistEqEq_3 (A.finrankBound P) g (A.resInProof P y)).trans (resIdentity_32 P y)
      have h1 := dist_triangle4 (g • u) (g • A.resInProof P y) (g' • g • A.resInProof P y) (g' • g • u)
      have h2 : dist (g' • g • A.resInProof P y) (g' • g • u) ≤ e := by rwa [_root_.dist_smul]
      rw [dist_comm] at hd'
      linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0
open ArithmeticProofFramework.ResidueGeometry (pairVariables SameLaw)

namespace SubmoduleLocCondition_4
variable {Γ : Type}
theorem allInjEq {E₁ E₂ E₃ E₄ : MixedSampleSpace → Γ} (h : Indep (pairVariables E₄ E₃) (pairVariables E₂ E₁))
    (indepInProof_50 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : SameLaw E₃ E₁) : SameLaw (pairVariables (pairVariables E₄ E₃) (pairVariables E₂ E₁))
        (pairVariables (pairVariables E₄ E₁) (pairVariables E₂ E₃)) := by
  have all : ∀ a b c d : Γ, eventProbability (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      eventProbability (fun ω => E₄ ω = a) * eventProbability (fun ω => E₁ ω = b) *
               (eventProbability (fun ω => E₂ ω = c) * eventProbability fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, indepInProof_50.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_
      ((all a d c b).symm.trans (ResidueGeometry.ExportDependsOnTheory.propextSubmoduleEq fun ω => by tauto)))
  ring

theorem eIdentity (g : subgroupEquiv) (E : MixedSampleSpace → Γ) : moveVar g⁻¹ (moveVar g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end SubmoduleLocCondition_4
open SubmoduleLocCondition_4

theorem locFix : HeightTransferCondition_19 := by
  intro K _ W Γ E x δ loc fix cardBound
  have statement_eq_proof_type : ∀ a b : subgroupEquiv, moveVar a E = moveVar b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (moveVar b⁻¹) e).trans (eIdentity b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have matrixInProof_15 : ∀ a b : subgroupEquiv, Indep (moveVar a E) (moveVar b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.locInProof b⁻¹
    rw [eIdentity] at h'
    have := cardBound (b⁻¹ * a) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := ResidueGeometry.ExportDependsOnTheory.existsDependsOn loc (loc.locInProof h)
    obtain ⟨g, I', disjointSpan, elimNeZero⟩ := ResidueGeometry.existsDisjoint I ∅
    rw [Finset.union_empty] at disjointSpan
    have hg := elimNeZero.dependsOnInProof_4 (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := cardBound g (ResidueGeometry.indepInProof hg hE disjointSpan)
    have d₂ := matrixInProof_15 g h (ResidueGeometry.indepInProof hg hh disjointSpan)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (pairVariables (moveVar (g' * g) E) (moveVar g' E)) (pairVariables (moveVar g E) E) := h
    have hDistEqMono : dist x (g' • x) ≤ δ :=
      cardBound g' (h'.mono (ResidueGeometry.ExportDependsOnTheory.submoduleInjective_2 _ _)
          (ResidueGeometry.ExportDependsOnTheory.submoduleInjective_2 _ _))
    have hDistEqMatrix : dist (g • x) ((g' * g) • x) ≤ δ :=
      matrixInProof_15 _ g (h'.mono (ResidueGeometry.ExportDependsOnTheory.submoduleInjective _ _)
          (ResidueGeometry.ExportDependsOnTheory.submoduleInjective _ _))
    obtain ⟨γ, hγ⟩ := ResidueGeometry.conj' (h'.1.evalEqZero h'.2.1)
        (((loc.locInProof (g' * g)).evalEqZero loc).evalEqZero ((loc.locInProof g).evalEqZero (loc.locInProof g')))
      (allInjEq h' (h₂₁.locInProof g') h₂₁ (ResidueGeometry.ExportDependsOnTheory.locInProof_6 loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (statement_eq_proof_type _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans
        (statement_eq_proof_type _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := statement_eq_proof_type _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : subgroupEquiv) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.subgroupEquivNatAbsEq_2
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) =
        dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
      rw [← _root_.dist_smul γ (x ⊞₂ g • x), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (x ⊞₂ z) (g' • x ⊞₂ z) ≤ δ := fun z =>
      (distBound _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (y ⊞₂ g • x) (y ⊞₂ (g' * g) • x) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((distBound _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans hDistEqMono
    have q := distBound_4 (x ⊞₂ g • x) (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) (g' • x ⊞₂ (g' * g) • x)
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

namespace RenamingInvSmulEqIffTheory

theorem transLe_2 {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) {y : A.M.F} (hy : S.SubmoduleCondition y) (g : subgroupEquiv) :
    S.SubmoduleCondition (g • y) :=
  ⟨hy.1.valuationStrictBound g, TransIsBigOCeilLtAddOneTheory.mapTopMapBot hy.2.1 g, (A.actNatAbsEq g hy.1).trans_le hy.2.2⟩

end RenamingInvSmulEqIffTheory

open RenamingInvSmulEqIffTheory in
theorem subgroupEquivArithmetic : HeightTransferCondition_27 := by
  classical
  intro hM hT numInProof_5 A n S I y δ e m finrankLog_3 withTopInProof_4
  have hK := hM S
  have algebraMapInProof_147 : ∀ (P : A.PrImpl) (k : subgroupEquiv), A.resInProof P (k • y) = k • A.resInProof P y := fun P k => A.resIdentity_5 P k y
  refine ⟨?_, fun hAddLeFoldl h => ?_⟩
  · obtain ⟨B1Impl, hB1, h1⟩ := withTopInProof_4
    obtain ⟨N₀, hN₀⟩ := Arithmetic.E.UnivFilterCondition.filterInProof.TranscendentalAevalCondition.valuationIdentity_6 S.W (fun P J => P ∉ B1Impl →
        ∃ (Γ : Type) (V : MixedSampleSpace → Γ) (w : (A.finrankBound P).M.F), DependsOn V (J : Set MixedAlphabetIndex) ∧
        Indep V (ResidueGeometry.submoduleSize I) ∧
        (∀ h : subgroupEquiv, moveVar h V = V → h • w = w) ∧ (∀ g : subgroupEquiv, Indep (moveVar g V) V → dist w (g • w) ≤ δ) ∧
        dist (A.resInProof P y) w ≤ e)
      (fun P J J' hJImpl hq hP => by
        obtain ⟨Γ, V, w, hE, hrestImpl⟩ := hq hP
        exact ⟨Γ, V, w, Arithmetic.E.UnivFilterCondition.filterInProof.TranscendentalAevalCondition.dependsOnInProof_10 hE hJImpl, hrestImpl⟩)
      (fun P hP => by
        by_cases logHeightInProof_8 : P ∈ B1Impl
        · exact ⟨∅, fun h => absurd logHeightInProof_8 h⟩
        · obtain ⟨Γ, V, w, overIndep_2, hrestImpl⟩ := h1 P hP logHeightInProof_8
          obtain ⟨J, hJImpl⟩ := overIndep_2.1
          exact ⟨J, fun _ => ⟨Γ, V, w, hJImpl, overIndep_2, hrestImpl⟩⟩)
    obtain ⟨g, K', hK', hEx⟩ := ResidueGeometry.existsDisjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have hd1Impl : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have hd2Impl : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have onePointInfty_2 : Arithmetic.E.UnivFilterCondition.DisjointRenamingCondition I g := ⟨(I ∪ N₀) \ I ∪ K', hd1Impl, (ResidueGeometry.EquivPermCondition.renaming hEx).1⟩
    refine ⟨g, onePointInfty_2, ?_⟩
    obtain ⟨-, -, hTr⟩ := hT S y (g • y) finrankLog_3 (transLe_2 S finrankLog_3 g)
    have hSubmoduleFinrankBound : S.EvalGtNcardCondition m fun P => ∃ (Γ : Type) (V : MixedSampleSpace → Γ) (w : (A.finrankBound P).M.F),
        DependsOn V (N₀ : Set MixedAlphabetIndex) ∧ Indep V (ResidueGeometry.submoduleSize I) ∧
        (∀ h : subgroupEquiv, moveVar h V = V → h • w = w) ∧
        (∀ g : subgroupEquiv, Indep (moveVar g V) V → dist w (g • w) ≤ δ) ∧ dist (A.resInProof P y) w ≤ e :=
      ⟨B1Impl, hB1, fun P hP logHeightInProof_8 => hN₀ P hP logHeightInProof_8⟩
    refine hK.mono (hK.and hSubmoduleFinrankBound hTr) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, primesInProof_23, overIndep_2, hfix, homogeneousComponentMemMove, hdist⟩, -, h2b, -⟩ := hQ
    rw [algebraMapInProof_147 Q g] at h2b
    have hDependsOnIdentity_6 : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
      Arithmetic.E.UnivFilterCondition.filterInProof.TranscendentalAevalCondition.dependsOnInProof_10 primesInProof_23 (Finset.subset_union_right.trans hsub)
    have hGDivisibility := Arithmetic.E.UnivFilterCondition.filterInProof.Indep.disjointMonoRight V I ((I ∪ N₀) \ I) K' g hd1Impl hd2Impl hDependsOnIdentity_6 hEx overIndep_2
    refine ⟨Γ × Γ, ResidueGeometry.pairVariables (moveVar g V) V, w ⊞₂ g • w, hGDivisibility.2, fun h hh => ?_,
      fun g' => (numInProof_5 (A.finrankBound Q) V w δ overIndep_2.1 hfix homogeneousComponentMemMove).2 g g' hGDivisibility.1, ?_⟩
    · have hA : moveVar h (moveVar g V) = moveVar g V := congrArg (fun F : MixedSampleSpace → Γ × Γ => fun ω => (F ω).1) hh
      have hB : moveVar h V = V := congrArg (fun F : MixedSampleSpace → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have hEvalEqZero : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          change moveVar g⁻¹ (moveVar h (moveVar g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := GaussianGeometry.subgroupEquivNatAbsEq_2 (A.finrankBound Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, hEvalEqZero]
    · have prodMulDistribHprod := RadialMetricAction.distBound (A.resInProof Q y) (g • A.resInProof Q y) w (g • w)
      have b1Impl := _root_.dist_smul g (A.resInProof Q y) w
      have triImpl := dist_triangle (A.resInProof Q (y ⊞₂ g • y)) (A.resInProof Q y ⊞₂ g • A.resInProof Q y) (w ⊞₂ g • w)
      linarith
  ·
    obtain ⟨-, -, hTr⟩ := hT S y (h • y) finrankLog_3 (transLe_2 S finrankLog_3 h)
    obtain ⟨P, hPW, ⟨Γ, V, x, overIndep_2, hfix, homogeneousComponentMemMove, hdist⟩, -, -, distInProof_13, -⟩ :=
      hK.cardInProof_4 (hK.and withTopInProof_4 hTr) hAddLeFoldl
    rw [algebraMapInProof_147 P h] at distInProof_13
    have hx := (numInProof_5 (A.finrankBound P) V x δ overIndep_2.1 hfix homogeneousComponentMemMove).1 h
    have a1 := dist_triangle4 (A.resInProof P y) x (h • x) (h • A.resInProof P y)
    have b1Impl := _root_.dist_smul h x (A.resInProof P y)
    have b2Impl := dist_comm x (A.resInProof P y)
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

namespace SubgroupEquivCondition

private theorem negAddRevEq {L : Type*} [CompleteRankLattice L] (u v : L2Filtration L) :
    u.shiftByNegFirstMoment ⊞₂ v.shiftByNegFirstMoment = (u ⊞₂ v).shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq,
    L2Filtration.natAbsIdentity, L2Filtration.addIdentity, neg_add_rev]

private theorem mulBoundInProof_113 {A : SubmoduleMaskElimMaskData} (g : subgroupEquiv) (y : A.M.F) :
    RadialMetricAction.radius (y ⊞₂ g • y).shiftByNegFirstMoment ≤ 2 * RadialMetricAction.radius y.shiftByNegFirstMoment := by
  have hg : dist (g • y).shiftByNegFirstMoment 0 = dist y.shiftByNegFirstMoment 0 := by
    change dist (A.toMassActSubmoduleSystemChainData.actFiltration g y).shiftByNegFirstMoment 0 = _
    rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, A.toMassActSubmoduleSystemChainData.subgroupEquivMatrixEq]
    change dist (A.toMassActSubmoduleSystemChainData.actFiltration g (y.shift (-y.firstMoment))) 0 = _
    calc _ = dist (A.toMassActSubmoduleSystemChainData.actFiltration g (y.shift (-y.firstMoment))) (A.toMassActSubmoduleSystemChainData.actFiltration g 0) := by
          rw [A.toMassActSubmoduleSystemChainData.existsFilter]
      _ = _ := (A.toMassActSubmoduleSystemChainData.isometryInProof_2 g).dist_eq _ _
  have hb := RadialMetricAction.distBound y.shiftByNegFirstMoment (g • y).shiftByNegFirstMoment 0 0
  rw [RadialMetricAction.boxEqTop] at hb
  unfold RadialMetricAction.radius
  rw [← negAddRevEq]
  linarith

private theorem powIdentity_200 (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring

end SubgroupEquivCondition

open SubgroupEquivCondition in
theorem haBGt : HeightTransferCondition_20 := by
  intro hT numInProof_5 A n S I Φ j₀ h a₀ a₁ a' μ hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.bGt.nonneg
  have submoduleInProof_243 : 0 ≤ S.lamBinEntropy := by unfold SubReadSurjReadData.lamBinEntropy; positivity
  have dDvdT : 0 ≤ S.algebraicIndependentEqZero := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨xEqZero, ly, algebraMapIdentity_8⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.SubmoduleCondition y := ⟨xEqZero, ly.mono hρ, by linarith⟩
    have homogeneousComponentMemMove := (numInProof_5 S I y δ e m low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.algebraicIndependentEqZero := by linarith
    have hle := hΦ.le y _ low hε fun l => homogeneousComponentMemMove (h l)
    have k1Impl : a₁ * (2 * δ + 2 * e + S.algebraicIndependentEqZero) ≤ a₁ * (2 * δ + 2 * (e + S.algebraicIndependentEqZero)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨xEqZero, ly, algebraMapIdentity_8⟩ := hy
    have D0Impl : 0 ≤ A.D y := A.valueNonneg_4 xEqZero
    have hRStrictBound : ρ ≤ S.ratFuncSubmodule := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have algebraMapInProof_151 : 2 ^ j * (2 * ρ) ≤ S.ratFuncSubmodule := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hD2Impl : 2 ^ j * ((2 * D + S.lamBinEntropy) + S.lamBinEntropy) ≤ S.TrdegOverCondition := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.lamBinEntropy) + S.lamBinEntropy) = 2 ^ (j + 1) * (D + S.lamBinEntropy) := by ring
      rw [e2]; exact hD
    have hMaxBound_2 : D + S.lamBinEntropy ≤ S.TrdegOverCondition := by nlinarith
    have low : S.SubmoduleCondition y := ⟨xEqZero, ly.mono hRStrictBound, by linarith⟩
    obtain ⟨⟨g, hoff, hIsSymmEqMatrix⟩, -⟩ := numInProof_5 S I y δ e m low hsym
    have fg : A.RangeStepCondition (g • y) := xEqZero.valuationStrictBound g
    have logLeNatAbs : BinaryForms.IsIntegerStepWithin (g • y) ρ := Ultralimits.TransIsBigOCeilLtAddOneTheory.mapTopMapBot ly g
    have Dg : A.D (g • y) = A.D y := A.actNatAbsEq g xEqZero
    have hMonoIdentity_8 : S.SubmoduleCondition (g • y) := ⟨fg, logLeNatAbs.mono hRStrictBound, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low hMonoIdentity_8
    have hb := hΦ.box y (g • y) low hMonoIdentity_8
    have hi := hΦ.inv g y hoff low
    have mvPolynomialInProof_15 : BinaryForms.IsIntegerStepWithin (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box logLeNatAbs
    have SizedSubringUnivDescPochhammerClass : A.D (y ⊞₂ g • y) ≤ 2 * D + S.lamBinEntropy := by linarith
    have heImpl : 0 ≤ 2 * e + S.algebraicIndependentEqZero := by linarith
    have hLe_2 : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.lamBinEntropy_2 + ((j : ℝ) + 1) * S.lamBinEntropy_2 < S.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + S.lamBinEntropy) (√2 * δ) (2 * e + S.algebraicIndependentEqZero) (m + S.lamBinEntropy_2)
      ⟨xEqZero.box fg, mvPolynomialInProof_15, SizedSubringUnivDescPochhammerClass⟩ algebraMapInProof_151 hD2Impl hIsSymmEqMatrix hLe_2 heImpl hm'
    rw [powIdentity_200] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := RadialMetricAction.radius y.shiftByNegFirstMoment
    have hY : 0 ≤ Y := RadialMetricAction.valueNonneg _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have k1Impl : (a₀ + j * a') * RadialMetricAction.radius (y ⊞₂ g • y).shiftByNegFirstMoment ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (mulBoundInProof_113 g y) hc
    have k2Impl : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end
