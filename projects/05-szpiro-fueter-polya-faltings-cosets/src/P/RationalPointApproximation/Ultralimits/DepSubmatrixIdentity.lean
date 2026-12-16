import P.RationalPointApproximation.Ultralimits.DepFrames
import P.AbcPolynomialMethod.PrimitiveElementConstants.SubmatrixIdentity

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open ArithmeticProofFramework.PrimePowerModules.FramesWeightsTheory (tendstoGtLog_4 tendstoGtLog_5 expBound_21 logEqZero mulEqT
  prodGt_11 filterUpwardsExpBound)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def matrixDep_10 (R : UltrafilterFilterAtTopUniformOnData) (τ : ι → ℝ≥0) : matrixInProof_2 dep → ℕ → ℝ
  | (β, false) => fun i => τ (FamElimInrDepNilData.submatrixIdentity β) * R.J i
  | (_, true) => R.logInProof_17

variable {dep} {R : UltrafilterFilterAtTopUniformOnData} {τ : ι → ℝ≥0} {Z : matrixInProof_2 dep → submoduleProjectiveVarieties} {y : ι → uniformOnInProof}

theorem depIdentity_51 (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : matrixInProof_2 dep) :
    R.FilterLogCondition (matrixDep_10 dep R τ α) ∧ R.logHeightLeFinrank_2 (matrixDep_10 dep R τ α) = arithmeticInProof_216 (fun β => τ (FamElimInrDepNilData.submatrixIdentity β)) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [mulEqT (hτ (FamElimInrDepNilData.submatrixIdentity β)).1 (hτ (FamElimInrDepNilData.submatrixIdentity β)).2, logEqZero]

variable (dep) in
theorem existsMatrixDep (R : UltrafilterFilterAtTopUniformOnData) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z : matrixInProof_2 dep → submoduleProjectiveVarieties, R.LocMeasureCondition_2 Z (matrixDep_10 dep R τ) := by
  obtain ⟨Z, hZImpl, -⟩ := UltrafilterFilterAtTopUniformOnData.elimGt_3 (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (depIdentity_51 (dep := dep) (R := R) hτ α).1
  exact ⟨Z, hZImpl⟩

theorem transLtGt (hτ : ∀ l, 0 < τ l) (y : ι → ℤ) : NatAbsMinCondition R τ fun l => (y l : uniformOnInProof) := by
  refine fun l => ⟨UltrafilterFilterAtTopUniformOnData.cGt _, ?_⟩
  exact (UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity (tendstoGtLog_5 (y l))).trans_lt (NNReal.coe_pos.2 (hτ l))

theorem depthInProof_9 (hτ : ∀ l, 0 < τ l) : NatAbsMinCondition R τ (0 : ι → uniformOnInProof) := transLtGt hτ 0

theorem transLt_3 (hτ : ∀ l, 0 < τ l) {x : ι → uniformOnInProof} (h : LogMaxCondition R x) : NatAbsMinCondition R τ x :=
  fun l => ⟨(h l).1, (h l).2.trans_lt (NNReal.coe_pos.2 (hτ l))⟩

theorem mvPolynomialInProof_249 (y : ι → ℤ) : LogMaxCondition R fun l => (y l : uniformOnInProof) :=
  fun l => ⟨UltrafilterFilterAtTopUniformOnData.cGt _, UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity (tendstoGtLog_5 (y l))⟩

theorem depInProof_69 (hy : NatAbsMinCondition R τ y) {V : matrixInProof_2 dep → submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 V (matrixDep_10 dep R τ)) (β : FamElimInrDepNilData dep) :
    R.LocMeasureCondition_2 (MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval (β, false) (β, true) (y (FamElimInrDepNilData.submatrixIdentity β)) V) (matrixDep_10 dep R τ) :=
  MeasureRealNonnegMeasureRealMonoTheory.updateInProof h (by simp) (expBound_21 (tendstoGtLog_4 (hy (FamElimInrDepNilData.submatrixIdentity β)).1) (hy (FamElimInrDepNilData.submatrixIdentity β)).2)

theorem finrankIdentityDep_2 (h : R.LocMeasureCondition_2 Z (matrixDep_10 dep R τ)) (hy : NatAbsMinCondition R τ y) : R.LocMeasureCondition_2 (finrankIdentity dep y Z) (matrixDep_10 dep R τ) :=
  finrankIdentityDep_3 (P := fun V => R.LocMeasureCondition_2 V (matrixDep_10 dep R τ)) h fun _ β hV => depInProof_69 hy hV β

theorem finrankIdentityGt_2 {E} (h : R.FilterPrimesPrimesCondition Z E) :
    R.FilterPrimesPrimesCondition (finrankIdentity dep y Z) fun p => finrankIdentity dep (residueFieldValuationSubring p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := IndexOfDiscreteTheory.fIdentityValueNonnegGt h (Z' := finrankIdentity dep y Z) (fun p => matrixDep_7 (residueFieldValuationSubring p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => surjectiveDep _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [matrixDep_7, finrankIdentity, residueFieldValuationSubring]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)

variable (dep) in
def finrankIdentityDep (Z : matrixInProof_2 dep → submoduleProjectiveVarieties) (y : ι → uniformOnInProof) (s t : FamElimInrDepNilData dep → ℝ≥0) : W.X := W.K (finrankIdentity dep y Z) (wt dep s t)

variable (dep) in
def depSubmatrixIdentity (τ : ι → ℝ≥0) (Z : matrixInProof_2 dep → submoduleProjectiveVarieties) (y : ι → uniformOnInProof) : W.X := finrankIdentityDep dep W Z y (fun β => τ (FamElimInrDepNilData.submatrixIdentity β)) 0

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.LocMeasureCondition_2 Z (matrixDep_10 dep R τ))
  (hy : NatAbsMinCondition R τ y)
include hn hd hτ h

section
include hy

theorem depIdentity_26 (s s' t t' : FamElimInrDepNilData dep → ℝ≥0) :
    finrankIdentityDep dep W Z y (s + s') (t + t') = finrankIdentityDep dep W Z y s t ⊞ finrankIdentityDep dep W Z y s' t' := by
  rw [finrankIdentityDep, depInProof_22, W.toConeActMulActionDepthData.addIdentity_24 (.famInProof_2 (finrankIdentityDep_2 h hy)), finrankIdentityDep, finrankIdentityDep]

theorem depIdentity_24 (ξ : ℝ≥0) (s t : FamElimInrDepNilData dep → ℝ≥0) : finrankIdentityDep dep W Z y (ξ • s) (ξ • t) = ξ • finrankIdentityDep dep W Z y s t := by
  rw [finrankIdentityDep, depInProof_36, W.toConeActMulActionDepthData.combIdentityFamEq (.famInProof_2 (finrankIdentityDep_2 h hy)), finrankIdentityDep]

theorem depIff_2 {s t : FamElimInrDepNilData dep → ℝ≥0} : finrankIdentityDep dep W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← depInProof_38 hd]
  refine ⟨PrimePowerModules.FramesWeightsTheory.aEqZero_7 W.toConeActMulActionDepthData (.famInProof_2 (finrankIdentityDep_2 h hy)), fun e => ?_⟩
  rw [finrankIdentityDep, e, W.toConeActMulActionDepthData.valueEqZero_197 (.famInProof_2 (finrankIdentityDep_2 h hy))]

theorem depIdentity_20 {s t : FamElimInrDepNilData dep → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y (FamElimInrDepNilData.submatrixIdentity β) = 0) :
    finrankIdentityDep dep W Z y s t = finrankIdentityDep dep W Z 0 s t := by
  rw [finrankIdentityDep, finrankIdentityDep, zIdentity_14]
  refine (finrankIdentityDep_3 (P := fun V => R.LocMeasureCondition_2 V (matrixDep_10 dep R τ) ∧ W.K V (wt dep s t) = W.K Z (wt dep s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨depInProof_69 hy hV β, ?_⟩).2
  rw [← e, MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval]
  rcases hst β with le | zero
  · have size := (depInProof_69 hy hV β).addGtLog (β, false)
    rw [MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval, Function.update_self] at size
    have := W.updateIdentity_2 V (β, false) (β, true) 1 (y (FamElimInrDepNilData.submatrixIdentity β)) (wt dep s t) (by simp) (ConeActMulActionDepthData.FamImpl.famInProof_2 hV).1
      hV.cardCompTendsto (UltrafilterFilterAtTopUniformOnData.cGt 1) (hy (FamElimInrDepNilData.submatrixIdentity β)).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [depEqElim hd, depEqElim_2 hd] using exactsLeRflLe_2 _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem depIdentity_21 (s t : FamElimInrDepNilData dep → ℝ≥0) : W.D (finrankIdentityDep dep W Z y s t) = matrixInProof (finrankIdentityDep dep W Z y s t) (depSubmatrixIdentity dep W τ Z y) := by
  rw [depSubmatrixIdentity, finrankIdentityDep, finrankIdentityDep, depInProof_40 hd (fun β => τ (FamElimInrDepNilData.submatrixIdentity β)) 0]
  refine W.matrixIdentity_245 hn (finrankIdentityDep_2 h hy) _ (fun α => (depIdentity_51 hτ α).2.symm) fun α j hj => .inl ?_
  rw [depInProof_40 hd]
  exact ite_eq_right hj.ne'

theorem depEqZero_5 (s t : FamElimInrDepNilData dep → ℝ≥0) : matrixInProof (finrankIdentityDep dep W Z y s 0) (finrankIdentityDep dep W Z y 0 t) = 0 := by
  rw [finrankIdentityDep, finrankIdentityDep, W.toConeActMulActionDepthData.matrixEqMin (.famInProof_2 (finrankIdentityDep_2 h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem topDep {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hdpImpl : 𝔭.depth R = 1) : W.toConeActMulActionDepthData.Top 𝔭 (depSubmatrixIdentity dep W τ Z y) := by
  let e : FamElimInrDepNilData dep ↪ matrixInProof_2 dep := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have evalEqZero_3 := ConeActMulActionDepthData.FamImpl.famInProof_2 (finrankIdentityDep_2 h hy)
  have off : ∀ p : matrixInProof_2 dep × Fin R.n, p.1 ∉ Set.range e → wt dep (fun β => τ (FamElimInrDepNilData.submatrixIdentity β)) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [depSubmatrixIdentity, finrankIdentityDep, W.locLamGt _ e _ evalEqZero_3.1 evalEqZero_3.2 off, depInProof_40 hd]
  exact W.topInProof_21 hn hWeightedHomogeneousComponent hdpImpl ((finrankIdentityDep_2 h hy).comp e) (arithmeticInProof_12 hd) (t := fun β => τ (FamElimInrDepNilData.submatrixIdentity β))
    fun β => ⟨(hτ (FamElimInrDepNilData.submatrixIdentity β)).1, (depIdentity_51 hτ (β, false)).2.symm⟩

omit hτ in
theorem depInProof_44 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hdpImpl : 0 < 𝔭.depth R) (s s' t t' : FamElimInrDepNilData dep → ℝ≥0) :
    W.toConeActMulActionDepthData.SubmoduleMatrixCondition_3 𝔭 (finrankIdentityDep dep W Z y s t) (finrankIdentityDep dep W Z y s' t') :=
  W.toConeActMulActionDepthData.matrixPos_3 hWeightedHomogeneousComponent (.famInProof_2 (finrankIdentityDep_2 h hy))
    (W.univInProof_4 hn hWeightedHomogeneousComponent hdpImpl _ _ (finrankIdentityDep_2 h hy) fun _ => trivial) _ _

theorem finIdentity_2 {ϖ : ι} (h1 : dep ϖ = 1) {u : ℕ → ℕ} (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hdu : 0 < (valuationSubringInProof.fin u).depth R)
    (h2 : 2 * (valuationSubringInProof.fin u).depth R < τ ϖ) (e : y ϖ = coeffEqSupport u) {s : FamElimInrDepNilData dep → ℝ≥0}
    (hs : ∀ β, s β = if FamElimInrDepNilData.submatrixIdentity β = ϖ then 1 else 0) :
    W.ν (.fin u) (finrankIdentityDep dep W Z y s 0) = W.ν (.fin u) (finrankIdentityDep dep W Z 0 s 0) := by
  have small : R.MatrixDerivationCondition (Z (depInProof_95 ϖ h1, true)) := by simpa using filterUpwardsExpBound (h.addGtLog (depInProof_95 ϖ h1, true)) 1
  have indep := prodGt_11 h (α := (depInProof_95 ϖ h1, false)) (γ := (depInProof_95 ϖ h1, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.finIdentity_3 hu hdu (o := arithmeticInProof_12 hd (depInProof_95 ϖ h1)) rfl (h.addGtLog (depInProof_95 ϖ h1, false))
    (h2.trans_eq (depIdentity_51 hτ (depInProof_95 ϖ h1, false)).2.symm) (h.1 (depInProof_95 ϖ h1, true)) indep small
  rw [finrankIdentityDep, finrankIdentityDep, zIdentity_14, singleEqInr hd h1 hs, W.toConeActMulActionDepthData.iteEqRightIteEqLeftGt (.famInProof_2 (finrankIdentityDep_2 h hy)),
    W.toConeActMulActionDepthData.iteEqRightIteEqLeftGt (.famInProof_2 h)]
  rw [← e] at this
  exact this

end

theorem infIdentity_2 (hs : W.toConeActMulActionDepthData.UltrafilterTendstoAtTopRepData) {u : ℕ → ℕ} (hu : (valuationSubringInProof.inf u).SubringLamCondition R) (hdu : (valuationSubringInProof.inf u).depth R = 1)
    (hy : LogMaxCondition R y) : W.ν (.inf u) (depSubmatrixIdentity dep W τ Z y) = W.ν (.inf u) (depSubmatrixIdentity dep W τ Z 0) := by
  have hy' : NatAbsMinCondition R τ y := transLt_3 (fun l => (hτ l).1) hy
  rw [depSubmatrixIdentity, depSubmatrixIdentity, finrankIdentityDep, finrankIdentityDep, zIdentity_14]
  set w := wt dep (n := R.n) (fun β : FamElimInrDepNilData dep => τ (FamElimInrDepNilData.submatrixIdentity β)) 0 with hw
  refine (finrankIdentityDep_3 (P := fun V => R.LocMeasureCondition_2 V (matrixDep_10 dep R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨depInProof_69 hy' hV β, ?_⟩).2
  have one := W.infIdentity_2 hn hs hu hdu (arithmeticInProof_12 hd β) (hV.addGtLog (β, false)) (hτ (FamElimInrDepNilData.submatrixIdentity β)).1
    (depIdentity_51 hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y (FamElimInrDepNilData.submatrixIdentity β) i * ·))
    (prodGt_11 hV (γ := (β, true)) (by simp) (y (FamElimInrDepNilData.submatrixIdentity β)))
    (valuationLtR (hV.addGtLog (β, true)) (hy (FamElimInrDepNilData.submatrixIdentity β)).1 (hy (FamElimInrDepNilData.submatrixIdentity β)).2)
  have all := W.toConeActMulActionDepthData.distLePow_8 hu (W.univInProof_4 hn hu (hdu ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (depInProof_69 hy' hV β) w (depEqElim hd _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval]
  simpa using all

end Arithmetic.G
