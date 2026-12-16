import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticAllDegreesFormCondition
import P.GaussianGeometryMethod.LiftsAndGenerators.MulBound
import P.GaussianGeometryEstimates.IndependenceAndRenaming.ResAct
import P.GaussianGeometryMethod.DependencyMatrices.VarArithmeticDep
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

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
