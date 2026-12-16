module

public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound4
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.GaloisReductionEstimates.LiftingModels.Surjective
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

section Vars
variable {Γ Δ Θ : Type}

theorem zInProof_2 {Λ : Type} {Z₁ : MixedSampleSpace → Γ} {Z₂ : MixedSampleSpace → Δ} {Z₃ : MixedSampleSpace → Λ} (h : IsDeterminedBy Z₁ Z₂) (h' : IsDeterminedBy Z₂ Z₃) :
    IsDeterminedBy Z₁ Z₃ := fun ω ω' e => h ω ω' (h' ω ω' e)

theorem indepInProof_16 {Z : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {D : MixedSampleSpace → Θ} (h : Indep Z B) (h' : Indep (pairVariables Z B) D) :
    Indep Z (pairVariables B D) :=
  (Indep.elimInProof (Z₁ := D) (Z₂ := Z) (Z₃ := B) h'.symm h).2.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule Z)
    fun ω ω' e => by
      simp only [pairVariables, Prod.mk.injEq] at e ⊢
      exact ⟨e.2, e.1⟩

theorem indepCoord {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] [Fintype Θ]
    {T : ∀ α, MixedSampleSpace → Γ α} {G : MixedSampleSpace → Θ} (h : IsUniformLocal (pairVariables (fun ω α => T α ω) G)) (α : σ) :
    Indep (T α) (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G) := by
  obtain ⟨hT, -, hIndepGt⟩ := indepIff.1 h
  have hs := ExportDependsOnTheory.submoduleIndep hT (Equiv.piSplitAt α Γ)
  have hs' : IsUniformLocal (pairVariables (T α) fun ω (β : {β // β ≠ α}) => T β ω) := hs
  refine indepInProof_16 (indepIff.1 hs').2.2 (hIndepGt.mono ?_ (ExportDependsOnTheory.submoduleInjectiveSubmodule G))
  intro ω ω' e
  simp only [pairVariables, Prod.mk.injEq]
  exact ⟨congrFun e α, funext fun β => congrFun e β⟩

end Vars

theorem zInProof {Γ Δ Θ : Type} {Z₁ : MixedSampleSpace → Γ} {Z₂ : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Θ} (h₁ : IsDeterminedBy Z₁ Z) (h₂ : IsDeterminedBy Z₂ Z) :
    IsDeterminedBy (pairVariables Z₁ Z₂) Z := fun ω ω' e => by
  simp only [pairVariables, Prod.mk.injEq]
  exact ⟨h₁ ω ω' e, h₂ ω ω' e⟩

section Cone
variable {A : ArithmeticGaussianGeometry}

theorem matrixConditionSubmoduleMatrix_3 {Γ : Type} (Z : MixedSampleSpace → Γ) : SmulBoxSpanDisjointUnionRightData {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer Z y} where
  zero := ⟨L2Filtration.valueEqZero_6, (submoduleMatrixIsClosed Z).1.zero⟩
  smul a x hx := ⟨by rw [L2Filtration.mulIdentity_2, hx.1, mul_zero], (submoduleMatrixIsClosed Z).1.smul a x hx.2⟩
  box x hx y hy := ⟨by rw [L2Filtration.addIdentity, hx.1, hy.1, add_zero], (submoduleMatrixIsClosed Z).1.box x hx.2 y hy.2⟩

theorem matrixConditionMembership_2 {Γ Δ : Type} {T : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hT : Loc T) (hZImpl : IsDeterminedBy Z T) (c : ℝ≥0) :
    c • entropyFiltration A.toGaussianGeometry Z ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer T y} :=
  (matrixConditionSubmoduleMatrix_3 T).smul c _ ⟨(matrixCondition (hT.rootSharpMordellConjecture hZImpl)).eNNRealLeBall, (submoduleMatrix_3 (hT.rootSharpMordellConjecture hZImpl)).mono hZImpl⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, MixedSampleSpace → Γ α} {Θ : Type} {G : MixedSampleSpace → Θ}

theorem spanIdentity_73 (hT : MutuallyIndependent T) (hIndepGt : Indep (fun ω α => T α ω) G) {x : σ → A.M.F}
    (hx : ∀ β, x β ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T β) y}) {r : A.M.F} (hr : ResidueGeometry.IsFixedByStabilizer G r)
    (α : σ) {v u : A.M.F} (hvImpl : v ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T α) y})
    (hu : u ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T α) y}) :
    (boxSum Finset.univ (Function.update x α v) ⊞₂ r) ⊞₂ u =
      boxSum Finset.univ (Function.update x α (v ⊞₂ u)) ⊞₂ r := by
  set x₁ := Function.update x α v
  have hK : ∀ β, SmulBoxSpanDisjointUnionRightData {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T β) y} := fun β => matrixConditionSubmoduleMatrix_3 (T β)
  have hN : ∀ β, ∀ z ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T β) y}, IsPolarToInvariants z ∧ ResidueGeometry.IsFixedByStabilizer (T β) z :=
    fun β z hz => ⟨matrixCondition_2 hz.1, hz.2⟩
  have hx₁ : ∀ β, x₁ β ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₁] using hvImpl
    · simpa [x₁, Function.update_of_ne hb] using hx β
  set x₂ : σ → A.M.F := fun β => if β = α then u else 0
  have hx₂ : ∀ β, x₂ β ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₂] using hu
    · simpa [x₂, hb] using (hK β).zero
  have e₄ := (matrixConditionEqDist hT hIndepGt hK hN hx₁ hx₂ hr hr).2.2.2
  have hs : boxSum Finset.univ x₂ = u := by
    rw [LevelLift.spanIdentity_9 (Finset.mem_univ α) fun i _ hi => by simp [x₂, hi]]
    simp [x₂]
  have monPowMulEq : ∀ β (z : A.M.F), ResidueGeometry.IsFixedByStabilizer (T β) z → ResidueGeometry.IsFixedByStabilizer (fun ω α => T α ω) z :=
    fun β z h => h.mono fun ω ω' e => congrFun e β
  have hb : boxSum Finset.univ x₁ ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (fun ω α => T α ω) y} :=
    (matrixConditionSubmoduleMatrix_3 _).spanInProof fun β _ => ⟨(hx₁ β).1, monPowMulEq β _ (hx₁ β).2⟩
  have e₃ := (distIdentity_2 hIndepGt (matrixCondition_2 hb.1) (matrixCondition_2 hu.1)
    (matrixCondition_2 (by rw [L2Filtration.addIdentity, hb.1, hu.1, add_zero])) hb.2 (monPowMulEq α u hu.2) hr (submoduleMatrixIsClosed G).1.zero).2.2
  rw [boxEqTop, boxEqTop] at e₃
  rw [e₃]
  congr 1
  conv_lhs => rw [← hs]
  rw [e₄]
  congr 1
  funext β
  by_cases hb : β = α
  · subst hb; simp [x₁, x₂]
  · simp [x₁, x₂, hb, boxEqTop]

end Cone

theorem sumBound_46 {σ : Type} [Fintype σ] [DecidableEq σ] {X : Type} (ψ : (σ → X) → ℝ) (x₀ x₁ : σ → X)
    (δ : σ → ℝ)
    (h : ∀ (S : Finset σ) (α : σ), α ∉ S → ψ (fun β => if β ∈ S then x₁ β else x₀ β) + δ α ≤
      ψ (Function.update (fun β => if β ∈ S then x₁ β else x₀ β) α (x₁ α))) :
    ψ x₀ + ∑ α, δ α ≤ ψ x₁ := by
  have key : ∀ S : Finset σ, ψ x₀ + ∑ α ∈ S, δ α ≤ ψ (fun β => if β ∈ S then x₁ β else x₀ β) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert α S ha ih =>
      rw [Finset.sum_insert ha]
      have step := h S α ha
      have e : Function.update (fun β => if β ∈ S then x₁ β else x₀ β) α (x₁ α) =
          fun β => if β ∈ insert α S then x₁ β else x₀ β := by
        funext β
        by_cases hb : β = α
        · subst hb; simp
        · simp [hb]
      rw [e] at step
      linarith
  simpa using key Finset.univ

section padicAlgCl_25
variable {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, MixedSampleSpace → Γ α} {Θ : Type}
  {G : MixedSampleSpace → Θ}

theorem spanMemMatrixCondition {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T β) y}) {r : A.M.F}
    (hr : ResidueGeometry.IsFixedByStabilizer G r) (hr0 : r.firstMoment = 0) (α : σ) {carrierInProof_23 : Type} {V : MixedSampleSpace → carrierInProof_23} {v : A.M.F} (hv0Impl : v.firstMoment = 0)
    (submoduleMatrix_217 : ResidueGeometry.IsFixedByStabilizer V v) :
    boxSum Finset.univ (Function.update x α v) ⊞₂ r ∈
      {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (pairVariables V (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)) y} := by
  refine (matrixConditionSubmoduleMatrix_3 _).box _ ((matrixConditionSubmoduleMatrix_3 _).spanInProof fun β _ => ?_) _ ⟨hr0, hr.mono ?_⟩
  · by_cases hb : β = α
    · subst hb
      simpa using ⟨hv0Impl, submoduleMatrix_217.mono (ExportDependsOnTheory.submoduleInjective _ _)⟩
    · simp only [Function.update_of_ne hb]
      refine ⟨(hx β).1, (hx β).2.mono fun ω ω' e => ?_⟩
      simp only [pairVariables, Prod.mk.injEq] at e
      exact congrFun e.2.1 ⟨β, hb⟩
  · intro ω ω' e
    simp only [pairVariables, Prod.mk.injEq] at e
    exact e.2.2

theorem spanBound_10 (hI : ValuationSubringDistCondition A) (ℓ : Nat.Primes) (hT : MutuallyIndependent T) (hIndepGt : Indep (fun ω α => T α ω) G)
    {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T β) y}) {r : A.M.F}
    (hr : ResidueGeometry.IsFixedByStabilizer G r) (hr0 : r.firstMoment = 0) {y : A.M.F} (hy : y.firstMoment = 0) (α : σ) {carrierInProof_23 submoduleMatrixMatrixCondition_2 : Type}
    {V : MixedSampleSpace → carrierInProof_23} {Z : MixedSampleSpace → submoduleMatrixMatrixCondition_2} {v : A.M.F} (hvImpl : v ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T α) y})
    (submoduleMatrix_217 : ResidueGeometry.IsFixedByStabilizer V v) (hZImpl : Indep Z (pairVariables V (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : IsDeterminedBy Z (T α)) (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval (boxSum Finset.univ (Function.update x α v) ⊞₂ r)) +
        c * conePairing y (entropyFiltration A.toGaussianGeometry Z) ≤
      (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval
        (boxSum Finset.univ (Function.update x α (v ⊞₂ c • entropyFiltration A.toGaussianGeometry Z)) ⊞₂ r)) := by
  rw [← spanIdentity_73 hT hIndepGt hx hr α hvImpl (matrixConditionMembership_2 (hT.1 α) hZT c)]
  have hP := spanMemMatrixCondition hx hr hr0 α hvImpl.1 submoduleMatrix_217
  by_cases hc : c = 0
  · subst hc
    simp [boxEqTop]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((PartitionPath.F (Setoid.ker Z)).dilate (c : ℝ)).IsFinitelySupportedFiltration := (setoidKer hZImpl.1).imp fun _ h => h.evalIff hc'
    have hF : A.F ((PartitionPath.F (Setoid.ker Z)).dilate (c : ℝ)) = c • entropyFiltration A.toGaussianGeometry Z :=
      A.toGaussianGeometry.scale c _ hc (setoidKer hZImpl.1)
    have hu : ResidueGeometry.IsFixedByStabilizer Z (A.F ((PartitionPath.F (Setoid.ker Z)).dilate (c : ℝ))) := by
      rw [hF]; exact (submoduleMatrixIsClosed Z).1.smul c _ (submoduleMatrix_3 hZImpl.1)
    have h := matrixBound_13 hI ℓ hZImpl hp hu hP.2 hP.1 hy
    rwa [hF, matrixIdentity_2] at h

theorem distIdentity_81 (hI : ValuationSubringDistCondition A) (ℓ : Nat.Primes) {carrierInProof_28 : Type} {B : FamElimInrDepNilData} {Y : MixedSampleSpace → carrierInProof_28} (hB : B.Is Y) (c t : ℝ≥0) :
    dist ((A.pl ℓ).isUnitIffEval (t • c • B.existsCharZeroIsAlgClosed A.toGaussianGeometry)) ((A.pl ℓ).isUnitIffEval (t • c • B.top A.toGaussianGeometry)) =
      t * dist (c • B.existsCharZeroIsAlgClosed A.toGaussianGeometry) (c • B.top A.toGaussianGeometry) := by
  have hL : Loc Y := hB.detLog
  have hn : (PartitionPath.move (↑B.g) (PartitionPath.negativeStep ⊤ B.I)).IsFinitelySupportedFiltration :=
    PartitionPath.IsFinitelySupportedFiltration.move (⟨B.I, PartitionPath.submoduleCondition_2 le_top⟩ : (PartitionPath.negativeStep ⊤ B.I).IsFinitelySupportedFiltration) B.g.2
  have hMoveIdentity_2 : B.existsCharZeroIsAlgClosed A.toGaussianGeometry = A.F (PartitionPath.move (↑B.g) (PartitionPath.negativeStep ⊤ B.I)) :=
    moveIdentity_2 B.g ⟨B.I, PartitionPath.submoduleCondition_2 le_top⟩
  have etop : B.top A.toGaussianGeometry = A.F (PartitionPath.F (Setoid.ker Y)) := hB.top
  rw [smul_smul, smul_smul, RadialMetricAction.distIdentity]
  by_cases hk : t * c = 0
  · rcases mul_eq_zero.1 hk with h | h
    · subst h; simp
    · subst h; simp
  · have hk' : (0 : ℝ) < (t * c : ℝ≥0) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    have hn' := hn.imp fun _ h => h.evalIff hk'
    have ht' := (setoidKer hL).imp fun _ h => h.evalIff hk'
    rw [hMoveIdentity_2, etop, ← A.toGaussianGeometry.scale _ _ hk hn, ← A.toGaussianGeometry.scale _ _ hk (setoidKer hL), hI ℓ _ _ hn' ht',
      xIdentity_3 (A.toGaussianGeometry.normIdentity hn').1, xIdentity_3 (A.toGaussianGeometry.normIdentity ht').1,
      A.toGaussianGeometry.scale _ _ hk hn, A.toGaussianGeometry.scale _ _ hk (setoidKer hL), RadialMetricAction.distIdentity]
    push_cast
    ring

theorem spanBound_11 (hI : ValuationSubringDistCondition A) (ℓ : Nat.Primes) (hT : MutuallyIndependent T) (hIndepGt : Indep (fun ω α => T α ω) G)
    {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T β) y}) {r : A.M.F}
    (hr : ResidueGeometry.IsFixedByStabilizer G r) (hr0 : r.firstMoment = 0) {y : A.M.F} (hy : y.firstMoment = 0) (α : σ) {carrierInProof_23 carrierInProof_28 : Type} [Fintype carrierInProof_28]
    {V : MixedSampleSpace → carrierInProof_23} {Y : MixedSampleSpace → carrierInProof_28} {v : A.M.F} (hvImpl : v ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T α) y})
    (submoduleMatrix_217 : ResidueGeometry.IsFixedByStabilizer V v) (hYLePow : IsUniformLocal Y) (hY : Indep Y (pairVariables V (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (logInProof_158 : IsDeterminedBy Y (T α)) (hyV : ResidueGeometry.IsFixedByStabilizer (pairVariables V (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)) y)
    (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval
        (boxSum Finset.univ (Function.update x α (v ⊞₂ c • entropyFiltration A.toGaussianGeometry Y)) ⊞₂ r)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval (boxSum Finset.univ (Function.update x α v) ⊞₂ r)) := by
  rw [← spanIdentity_73 hT hIndepGt hx hr α hvImpl (matrixConditionMembership_2 (hT.1 α) logInProof_158 c)]
  have hP := spanMemMatrixCondition hx hr hr0 α hvImpl.1 submoduleMatrix_217
  set P := boxSum Finset.univ (Function.update x α v) ⊞₂ r
  obtain ⟨B, hB, hByIdentity_3⟩ := hYLePow.rangeIdentity hY
  have etop : B.top A.toGaussianGeometry = entropyFiltration A.toGaussianGeometry Y := hB.top
  have hsum : c • B.existsCharZeroIsAlgClosed A.toGaussianGeometry ⊞₂ c • B.top A.toGaussianGeometry = 0 := valueEqZero_12 (LevelLift.topEqZero B) c
  have hSubmoduleMatrixGt : ∀ z : A.M.F, ResidueGeometry.IsFixedByStabilizer (pairVariables V (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)) z →
      RadialMetricAction.IdealIndRenameBindData (c • B.existsCharZeroIsAlgClosed A.toGaussianGeometry) (c • B.top A.toGaussianGeometry) z := fun z hz => by
    have h := LevelLift.evalIffSmul_2 B.topInProof (FamElimInrDepNilData.lamInProof_4 (hz.existsMvPolynomialAeval hByIdentity_3))
    unfold RadialMetricAction.IdealIndRenameBindData at h ⊢
    rw [matrixIdentity_2, matrixIdentity_2]
    linear_combination (c : ℝ) * h
  have hScale := hSubmoduleMatrixGt P hP.2
  have hon : B.subringInProof_3 (B.top A.toGaussianGeometry) := by
    rw [etop]; exact (submoduleMatrix_3 hYLePow.1).on hB.ge
  have hTopEqBy_4 : RadialMetricAction.IdealIndRenameBindData (c • B.existsCharZeroIsAlgClosed A.toGaussianGeometry) (c • B.top A.toGaussianGeometry) (c • B.top A.toGaussianGeometry) := by
    have h := LevelLift.topInProof_4 hon
    unfold RadialMetricAction.IdealIndRenameBindData at h ⊢
    rw [matrixIdentity_9, matrixIdentity_9]
    linear_combination (c : ℝ) * c * h
  have hTendstoIdentity_6 : (B.top A.toGaussianGeometry).firstMoment = 0 := by rw [etop]; exact (matrixCondition hYLePow.1).eNNRealLeBall
  have hMeasurableIdentity_3 : (B.existsCharZeroIsAlgClosed A.toGaussianGeometry).firstMoment = 0 := by
    have h := congrArg L2Filtration.firstMoment (LevelLift.topEqZero (W := A.toGaussianGeometry) B)
    rw [L2Filtration.addIdentity, hTendstoIdentity_6, L2Filtration.valueEqZero_6, add_zero] at h
    exact h
  have hTopIdentity_7 : (P ⊞₂ c • B.top A.toGaussianGeometry).firstMoment = 0 := by
    rw [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, hP.1, hTendstoIdentity_6, mul_zero, add_zero]
  have kroneckerMapEqTrace := matrixBound_7 (A.pl ℓ) hTopIdentity_7 (by rw [L2Filtration.mulIdentity_2, hMeasurableIdentity_3, mul_zero]) (by rw [L2Filtration.mulIdentity_2, hTendstoIdentity_6, mul_zero])
    hy hsum (distIdentity_81 hI ℓ hB c) (IdealIndRenameBindData.box hsum hScale hTopEqBy_4)
  have e : P ⊞₂ c • B.top A.toGaussianGeometry ⊞₂ c • B.existsCharZeroIsAlgClosed A.toGaussianGeometry = P := by
    rw [IdealIndRenameBindData.elimInProof hsum hScale hTopEqBy_4, boxMidIdentityEq (c • B.top A.toGaussianGeometry), hsum, boxEqTop]
  have hynImpl : conePairing y (c • B.existsCharZeroIsAlgClosed A.toGaussianGeometry) = 0 := by
    have h := LevelLift.evalIffSmul_2 B.topInProof (FamElimInrDepNilData.lamInProof_4 (hyV.existsMvPolynomialAeval hByIdentity_3))
    have h0 : conePairing y (entropyFiltration A.toGaussianGeometry Y) = 0 := (matrixIdentity_19 hY.symm hyV).2
    unfold RadialMetricAction.IdealIndRenameBindData at h
    rw [etop, h0, zero_add] at h
    rw [matrixIdentity_2, h, mul_zero]
  rw [e, hynImpl, add_zero, etop] at kroneckerMapEqTrace
  exact kroneckerMapEqTrace

theorem spanBound_7 (hI : ValuationSubringDistCondition A) (ℓ : Nat.Primes) (hT : MutuallyIndependent T) (hIndepGt : Indep (fun ω α => T α ω) G)
    {r : A.M.F} (hr : ResidueGeometry.IsFixedByStabilizer G r) (hr0 : r.firstMoment = 0) {y : A.M.F} (hy : y.firstMoment = 0) {carrierInProof_23 submoduleMatrixMatrixCondition_2 : σ → Type}
    {V : ∀ α, MixedSampleSpace → carrierInProof_23 α} {Z : ∀ α, MixedSampleSpace → submoduleMatrixMatrixCondition_2 α} {x₀ : σ → A.M.F}
    (hx₀ : ∀ α, x₀ α ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T α) y}) (hV : ∀ α, ResidueGeometry.IsFixedByStabilizer (V α) (x₀ α))
    (hZImpl : ∀ α, Indep (Z α) (pairVariables (V α) (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : ∀ α, IsDeterminedBy (Z α) (T α)) (c : σ → ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval (boxSum Finset.univ x₀ ⊞₂ r)) + ∑ α, (c α : ℝ) * conePairing y (entropyFiltration A.toGaussianGeometry (Z α)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval
        (boxSum Finset.univ (fun α => x₀ α ⊞₂ c α • entropyFiltration A.toGaussianGeometry (Z α)) ⊞₂ r)) := by
  refine sumBound_46 (fun x => (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval (boxSum Finset.univ x ⊞₂ r))) x₀ _ _ ?_
  intro S α hMemLpIdentity
  set RowSubmoduleCondition : σ → A.M.F := fun β => if β ∈ S then x₀ β ⊞₂ c β • entropyFiltration A.toGaussianGeometry (Z β) else x₀ β
  have hmem : ∀ β, RowSubmoduleCondition β ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [RowSubmoduleCondition, hb, ↓reduceIte]
      exact (matrixConditionSubmoduleMatrix_3 _).box _ (hx₀ β) _ (matrixConditionMembership_2 (hT.1 β) (hZT β) (c β))
    · simp only [RowSubmoduleCondition, hb, ↓reduceIte]
      exact hx₀ β
  have h := spanBound_10 hI ℓ hT hIndepGt hmem hr hr0 hy α (hx₀ α) (hV α) (hZImpl α) (hZT α) (c α)
  have e : Function.update RowSubmoduleCondition α (x₀ α) = RowSubmoduleCondition := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [RowSubmoduleCondition, hMemLpIdentity]
    · simp [Function.update_of_ne hb]
  rw [e] at h
  exact h

theorem spanBound_8 (hI : ValuationSubringDistCondition A) (ℓ : Nat.Primes) (hT : MutuallyIndependent T) (hIndepGt : Indep (fun ω α => T α ω) G)
    {r : A.M.F} (hr : ResidueGeometry.IsFixedByStabilizer G r) (hr0 : r.firstMoment = 0) {y : A.M.F} (hy : y.firstMoment = 0) {carrierInProof_23 carrierInProof_28 : σ → Type}
    [∀ α, Fintype (carrierInProof_28 α)] {V : ∀ α, MixedSampleSpace → carrierInProof_23 α} {Y : ∀ α, MixedSampleSpace → carrierInProof_28 α} {v : σ → A.M.F}
    (hvImpl : ∀ α, v α ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T α) y}) (hV : ∀ α, ResidueGeometry.IsFixedByStabilizer (V α) (v α))
    (hYLePow : ∀ α, IsUniformLocal (Y α)) (hY : ∀ α, Indep (Y α) (pairVariables (V α) (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (logInProof_158 : ∀ α, IsDeterminedBy (Y α) (T α))
    (hyV : ∀ α, ResidueGeometry.IsFixedByStabilizer (pairVariables (V α) (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)) y) (c : σ → ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval
        (boxSum Finset.univ (fun α => v α ⊞₂ c α • entropyFiltration A.toGaussianGeometry (Y α)) ⊞₂ r)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval (boxSum Finset.univ v ⊞₂ r)) := by
  have h := sumBound_46 (fun x => (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval (boxSum Finset.univ x ⊞₂ r)))
    (fun α => v α ⊞₂ c α • entropyFiltration A.toGaussianGeometry (Y α)) v (fun _ => 0) ?_
  · simpa using h
  intro S α hMemLpIdentity
  set RowSubmoduleCondition : σ → A.M.F := fun β => if β ∈ S then v β else v β ⊞₂ c β • entropyFiltration A.toGaussianGeometry (Y β)
  have hmem : ∀ β, RowSubmoduleCondition β ∈ {y : A.M.F | y.firstMoment = 0 ∧ ResidueGeometry.IsFixedByStabilizer (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [RowSubmoduleCondition, hb, ↓reduceIte]
      exact hvImpl β
    · simp only [RowSubmoduleCondition, hb, ↓reduceIte]
      exact (matrixConditionSubmoduleMatrix_3 _).box _ (hvImpl β) _ (matrixConditionMembership_2 (hT.1 β) (logInProof_158 β) (c β))
  have h := spanBound_11 hI ℓ hT hIndepGt hmem hr hr0 hy α (hvImpl α) (hV α) (hYLePow α) (hY α) (logInProof_158 α) (hyV α) (c α)
  have e : Function.update RowSubmoduleCondition α (v α ⊞₂ c α • entropyFiltration A.toGaussianGeometry (Y α)) = RowSubmoduleCondition := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [RowSubmoduleCondition, hMemLpIdentity]
    · simp [Function.update_of_ne hb]
  rw [e] at h
  simpa using h

omit [Fintype σ] [DecidableEq σ] in
theorem submoduleMatrixGt_2 {carrierInProof_27 : σ → Type} {X : ∀ α, MixedSampleSpace → carrierInProof_27 α} {y : A.M.F} (hy : ResidueGeometry.IsFixedByStabilizer (fun ω α => X α ω) y)
    (hNormLeT : ∀ β, IsDeterminedBy (X β) (T β)) (α : σ) {carrierInProof_23 : Type} {V : MixedSampleSpace → carrierInProof_23} (indepInProof_41 : IsDeterminedBy (X α) V) :
    ResidueGeometry.IsFixedByStabilizer (pairVariables V (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)) y := by
  refine hy.mono fun ω ω' e => funext fun β => ?_
  simp only [pairVariables, Prod.mk.injEq] at e
  by_cases hb : β = α
  · subst hb; exact indepInProof_41 ω ω' e.1
  · exact hNormLeT β ω ω' (congrFun e.2.1 ⟨β, hb⟩)

end padicAlgCl_25

end ZeroFreeHalfPlane
