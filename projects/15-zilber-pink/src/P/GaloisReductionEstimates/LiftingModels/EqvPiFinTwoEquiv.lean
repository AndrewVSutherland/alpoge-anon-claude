module

public import P.GaloisReductionEstimates.LiftingModels.OnePointZMod

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (addIdentity_28)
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

section IsUniformLocal

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : MixedSampleSpace → Γ} {E' schemeIdealSheafData_4 : MixedSampleSpace → Δ}

theorem IsUniformLocal.conj (h₀ : IsUniformLocal E₀) (h : IsUniformLocal E) : ∃ g : mixedRenamingGroup, ResidueGeometry.moveVar g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm

theorem IsUniformLocal.residualByPowEqDecayLog (h₀ : IsUniformLocal (pairVariables E₀ schemeIdealSheafData_4)) (h : IsUniformLocal (pairVariables E E')) :
    ∃ g : mixedRenamingGroup, ResidueGeometry.moveVar g E₀ = E ∧ ResidueGeometry.moveVar g schemeIdealSheafData_4 = E' :=
  ExportDependsOnTheory.residualByPowEqDecayLog h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm

theorem IsUniformLocal.computableGt (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal E := (indepIff.1 h).1

theorem IsUniformLocal.snd (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal E' := (indepIff.1 h).2.1

theorem IsUniformLocal.pEqZero (h : IsUniformLocal (pairVariables E E')) : Indep E E' := (indepIff.1 h).2.2

theorem IsUniformLocal.swap (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal (pairVariables E' E) :=
  h.comp (uniqueApplySymmApply (Equiv.prodComm Γ Δ))

theorem IsUniformLocal.mvPolynomialDvdAeval (h : IsUniformLocal (pairVariables E E')) (e : Δ → Γ ≃ Γ) :
    IsUniformLocal (pairVariables (fun ω => e (E' ω) (E ω)) E') :=
  let ⟨u, u', i⟩ := indepIff.1 h
  let ⟨v, w⟩ := i.mvPolynomialDvdAeval u e
  indepIff.2 ⟨v, u', w⟩

theorem IsUniformLocal.addGt [AddCommGroup Γ] (h : IsUniformLocal (pairVariables E E')) (κ : Δ → Γ) :
    IsUniformLocal (pairVariables (fun ω => E ω + κ (E' ω)) E') :=
  h.mvPolynomialDvdAeval fun d => Equiv.addRight (κ d)

theorem IsUniformLocal.finTwoArrowEquivFinCasesGt {E' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal fun ω α => ![E, E'] α ω := by
  convert h.comp (uniqueApplySymmApply (piFinTwoEquiv fun _ => Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

theorem IsUniformLocal.existsIndRangeIdentity (h : IsUniformLocal E) : ∃ B : FamElimInrDepNilData, B.Is E := by
  obtain ⟨I, hI⟩ := h.1
  exact (h.rangeIdentity (Z := fun _ => ()) (indepInProof hI (I' := ∅) (fun _ _ _ => rfl)
    (Finset.disjoint_empty_right _))).imp fun _ b => b.1

variable {K : Type} [Field K] {W : GaussianGeometry K} {x y : (MixedSampleSpace → Γ) → W.M.F}

theorem Eqv.lowIdentity (hx : Eqv x) (hy : Eqv y) (h₀ : IsUniformLocal E₀) (h : IsUniformLocal E) :
    conePairing (x E) (y E) = conePairing (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, matrixIdentity_11]

theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE => by
  simp only [← hx g E hE, smul_comm]

theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE => by
  rw [isometrySmulLipschitzWithEq, hx g E hE, hy g E hE]

theorem Le.smulLeS [AddCommGroup Γ] (hx : Le x x) {ϱ realInProof_38 : ℝ≥0} (hLamBound_3 : ϱ ≤ realInProof_38) :
    Le (fun E => ϱ • x E) fun E => realInProof_38 • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le hLamBound_3
  simp only
  rw [← addIdentity_28, ← addIdentity_28, ← boxIdentity, ← boxIdentity, hx E E' hE]

end IsUniformLocal

private theorem topEqSubmoduleZMod (g : stableGLModPow p j) (l : ℕ) : (matrixZModSubgroupZMod evenEmbedding g l).top W = entropyFiltration W (evenForm (column g l)) := by
  unfold FamElimInrDepNilData.top entropyFiltration
  rw [submoduleZModFinrankIdentity_2]

open IsDenseAtTopTheory

namespace ConjMetricSpaceTheory

theorem zModIdentity_8 (x : ZMod (p ^ (j + 1))) :
    digitAt p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  simp [digitAt]

theorem zModNeZero_2 (i : ℕ) : reduceModP (basisVec i : VectorModPow p j) ≠ 0 := by simp [zModEqFinsupp]

theorem submoduleZModFinrankIdentity_7 (g : stableGLModPow p j) (i : ℕ) : IsUniformLocal (evenForm (column g i)) := submoduleZMod_15 (zModNeZero g i)

theorem submoduleZModSubmoduleSubfield (i : ℕ) : IsUniformLocal (evenForm (basisVec i : VectorModPow p j)) := submoduleZMod_15 (zModNeZero_2 i)

theorem submoduleZModFinrankIdentity_4 (g : stableGLModPow p j) : IsUniformLocal (pairVariables (evenForm (column g 0)) (evenForm (column g 1))) := by
  obtain ⟨c, hc⟩ := filterIdentity_2 g
  have li := (linearIndependentZMod_2 (p := p) zero_ne_one).map' c.1.toLinearMap c.1.ker
  have := finsuppIdentityEquivFinGt evenEmbedding ![column g 0, column g 1]
    (by convert li using 1; funext i; fin_cases i <;> simp [← hc, zModEqFinsupp])
  exact this.comp (uniqueApplySymmApply (piFinTwoEquiv _))

theorem finrankIdentityIdentity_5 {a b : VectorModPow p j} (h : LinearIndependent (ZMod p) ![reduceModP a, reduceModP b]) :
    ∃ g : stableGLModPow p j, column g 0 = a ∧ column g 1 = b := by
  obtain ⟨g, hg⟩ := derivationIdentity ![a, b] (by convert h using 1; funext i; fin_cases i <;> rfl)
    Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩

end ConjMetricSpaceTheory

open ConjMetricSpaceTheory

theorem Eqv.matrixZModEqSubmoduleZMod {x : PrimePowerFiltrationRule W (j + 1)} (hx : Eqv x) (g : stableGLModPow p j) {a : VectorModPow p j} (ha : reduceModP a ≠ 0) :
    stableGLToRenaming _ evenEmbedding g • x (evenForm a) = x (evenForm (g.1 a)) := by
  rw [hx _ _ (submoduleZMod_15 ha), matrixZModIdentity_2 evenEmbedding (powBoundInProof_21 (p := p) (j := j))]

theorem Eqv.submoduleZModFinrankIdentity_8 [W.IsDense] {x : PrimePowerFiltrationRule W (j + 1)} (hx : Eqv x) (g : stableGLModPow p j) {i i' : ℕ}
    (h : i ≠ i') : (matrixZModSubgroupZMod evenEmbedding g i).subalgebraMvPolynomial W (x (evenForm (column g i'))) := by
  have u := submoduleZModFinrankIdentity_7 (1 : stableGLModPow p j) i'
  have e : x (evenForm (column g i')) = stableGLToRenaming _ evenEmbedding g • x (evenForm (column 1 i')) :=
    (hx.matrixZModEqSubmoduleZMod g (zModNeZero 1 i')).symm
  rw [e, FamElimInrDepNilData.subalgebraMvPolynomial, matrixZModSubgroupZMod, inv_smul_smul]
  refine ((hx.aevalEqU u).renamingZIdentity (I := {coordIndex (p ^ (j + 1)) (evenEmbedding i')}) fun ω ω' hω => ?_).existsMvPolynomialAeval
    (Finset.disjoint_singleton.2 fun e => h (evenEmbedding.injective (congrArg Prod.snd e)))
  rw [finrankLeTotalDegree, evenForm, basisVec, finsuppEqCoord]
  unfold coordVar
  rw [hω _ (by simp)]

namespace ConjMetricSpaceTheory

private theorem spanIdentity_14 {X σ : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [DecidableEq σ]
    {a b : σ} (hab : a ≠ b) (u : σ → X) : boxSum {a, b} u = u a ⊞₂ u b := by
  have hp : ({a, b} : Finset σ).toList.Perm [a, b] :=
    (Finset.toList_insert (by simpa using hab)).trans (by rw [Finset.toList_singleton])
  rcases List.pair_perm.mp hp.symm with h | h <;> simp [boxSum, h, RadialMetricAction.boxEqTop]
  exact RadialMetricAction.boxMidIdentityEq _ _

theorem spanIdentity_34 {X σ : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [DecidableEq σ]
    {a b : σ} (hab : a ≠ b) {s : Finset σ} (hs : s ⊆ {a, b}) {u : σ → X}
    (hu : ∀ i ∉ s, u i = 0) : boxSum s u = u a ⊞₂ u b := by
  have hs' := Finset.subset_singleton_iff.1 (Finset.subset_insert_iff.1 hs)
  by_cases ha : a ∈ s
  · rcases hs' with h | h <;> rw [← Finset.insert_erase ha, h]
    · rw [hu b fun hb => by simpa [h] using Finset.mem_erase.2 ⟨hab.symm, hb⟩]
      simp [boxSum, RadialMetricAction.boxEqTop]
    · exact spanIdentity_14 hab u
  · rw [Finset.erase_eq_of_notMem ha] at hs'
    rcases hs' with rfl | rfl <;> simp [boxSum, hu, hab, RadialMetricAction.boxEqTop, RadialMetricAction.xIdentity]

theorem subMembershipIdentity_7 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (n n' : X) (c : ℝ≥0) :
    subMembership n n' c = c • n := by
  simp [subMembership, Real.toNNReal_eq_zero.2 (by simp : -(c : ℝ) ≤ 0), RadialMetricAction.boxEqTop]

theorem finsuppEqSubmoduleZMod (g : stableGLModPow p j) (a b : ℝ≥0) :
    AddSubmonoidIsFormCondition W evenEmbedding g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
      a • entropyFiltration W (evenForm (column g 0)) ⊞₂ b • entropyFiltration W (evenForm (column g 1)) := by
  unfold AddSubmonoidIsFormCondition
  rw [spanIdentity_34 zero_ne_one (fun i hi => ?_)
    (fun i hi => by rw [Finsupp.notMem_support_iff.1 hi]; simp [subMembership])]
  · simp [subMembershipIdentity_7, topEqSubmoduleZMod]
  · contrapose! hi
    simp_all

theorem heightLeConstantSizeC (g : stableGLModPow p j) (a : ℝ≥0) :
    AddSubmonoidIsFormCondition W evenEmbedding g (Finsupp.single 0 (a : ℝ)) = a • entropyFiltration W (evenForm (column g 0)) := by
  simpa using finsuppEqSubmoduleZMod (W := W) g a 0

theorem finsuppIdentity_8 (g : stableGLModPow p j) (i : ℕ) :
    AddSubmonoidIsFormCondition W evenEmbedding g (Finsupp.single i (-1)) = (matrixZModSubgroupZMod evenEmbedding g i).existsCharZeroIsAlgClosed W := by
  simp [AddSubmonoidIsFormCondition, boxSum, subMembership, Real.toNNReal_eq_zero.2 (by norm_num : (-1 : ℝ) ≤ 0)]

end ConjMetricSpaceTheory

theorem AtTopMatrixCondition.zModIff {G : PrimePowerFiltrationRule W j} {g : stableGLModPow p j} {β} {u : W.M.F} (hu : AtTopMatrixCondition G g β u) : u ∈ subInProof_15 G g :=
  subset_closure ⟨β, hu⟩

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
