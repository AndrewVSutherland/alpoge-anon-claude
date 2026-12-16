module

public import P.GaussianGeometryEstimates.Ultralimits.FinIdentity
public import P.AbcPolynomialMethod.GeneralPosition.TightAtom
import P.GaussianGeometryMethod.UltralimitSequences.ComapEqValuation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

noncomputable section

namespace ArithmeticProofFramework.PrimePowerModules
open Ultralimits FramesWeightsTheory

def zMembership_2 (R : UltrafilterFilterAtTopUniformOnData) (τ : Fin 7 → ℝ≥0) : matrixInProof_2 R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.submatrixIdentity * R.J i
  | (_, true) => R.logInProof_17

variable {R : UltrafilterFilterAtTopUniformOnData} {τ : Fin 7 → ℝ≥0} {Z : matrixInProof_2 R.n → submoduleProjectiveVarieties} {y : Pt uniformOnInProof}

private theorem depIdentity_51 (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : matrixInProof_2 R.n) :
    R.FilterLogCondition (zMembership_2 R τ α) ∧ R.logHeightLeFinrank_2 (zMembership_2 R τ α) = comapEqValuation (fun β => τ β.submatrixIdentity) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [mulEqT (hτ β.submatrixIdentity).1 (hτ β.submatrixIdentity).2, logEqZero]

theorem existsMatrixDep (R : UltrafilterFilterAtTopUniformOnData) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z, R.LocMeasureCondition_2 Z (zMembership_2 R τ) := by
  obtain ⟨Z, hZImpl, -⟩ := UltrafilterFilterAtTopUniformOnData.elimGt_3 (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (depIdentity_51 hτ α).1
  exact ⟨Z, hZImpl⟩

theorem transLtGt (hτ : ∀ l, 0 < τ l) (y : Pt ℤ) : IntegralIdentityLogCondition R τ fun l => (y l : uniformOnInProof) := by
  refine fun l => ⟨UltrafilterFilterAtTopUniformOnData.cGt _, ?_⟩
  exact (UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity (tendstoGtLog_5 (y l))).trans_lt (hτ l)

theorem depthInProof_9 (hτ : ∀ l, 0 < τ l) : IntegralIdentityLogCondition R τ 0 := transLtGt hτ 0

private theorem depInProof_69 (hy : IntegralIdentityLogCondition R τ y) {V : matrixInProof_2 R.n → submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 V (zMembership_2 R τ)) (β : FamElimInrDepNilData R.n) :
    R.LocMeasureCondition_2 (MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval (β, false) (β, true) (y β.submatrixIdentity) V) (zMembership_2 R τ) :=
  MeasureRealNonnegMeasureRealMonoTheory.updateInProof h (by simp) (expBound_21 (tendstoGtLog_4 (hy β.submatrixIdentity).1) (hy β.submatrixIdentity).2)

theorem finrankIdentityDep_2 (h : R.LocMeasureCondition_2 Z (zMembership_2 R τ)) (hy : IntegralIdentityLogCondition R τ y) : R.LocMeasureCondition_2 (finrankIdentity y Z) (zMembership_2 R τ) :=
  finrankIdentityDep_3 (P := fun V => R.LocMeasureCondition_2 V (zMembership_2 R τ)) h fun _ β hV => depInProof_69 hy hV β

theorem finrankIdentityGt_2 {E} (h : R.FilterPrimesPrimesCondition Z E) : R.FilterPrimesPrimesCondition (finrankIdentity y Z) fun p => finrankIdentity (finrankBound p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := IndexOfDiscreteTheory.fIdentityValueNonnegGt h (Z' := finrankIdentity y Z) (fun p => matrixInProof_388 (finrankBound p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => surjectiveDep _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [matrixInProof_388, finrankIdentity, finrankBound]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)

def existsFiniteDimensionalFinrank (Z : matrixInProof_2 R.n → submoduleProjectiveVarieties) (y : Pt uniformOnInProof) (s t : FamElimInrDepNilData R.n → ℝ≥0) : W.X := W.K (finrankIdentity y Z) (wt s t)

def submatrixIdentity_2 (τ : Fin 7 → ℝ≥0) (Z : matrixInProof_2 R.n → submoduleProjectiveVarieties) (y : Pt uniformOnInProof) : W.X := existsFiniteDimensionalFinrank W Z y (fun β => τ β.submatrixIdentity) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.LocMeasureCondition_2 Z (zMembership_2 R τ)) (hy : IntegralIdentityLogCondition R τ y)
include hn hτ h

section
include hy

theorem depIdentity_26 (s s' t t' : FamElimInrDepNilData R.n → ℝ≥0) : existsFiniteDimensionalFinrank W Z y (s + s') (t + t') = existsFiniteDimensionalFinrank W Z y s t ⊞ existsFiniteDimensionalFinrank W Z y s' t' := by
  rw [existsFiniteDimensionalFinrank, depInProof_22, W.toConeActMulActionDepthData.addIdentity_24 (.famInProof_2 (finrankIdentityDep_2 h hy)), existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank]

theorem depIdentity_24 (ξ : ℝ≥0) (s t : FamElimInrDepNilData R.n → ℝ≥0) : existsFiniteDimensionalFinrank W Z y (ξ • s) (ξ • t) = ξ • existsFiniteDimensionalFinrank W Z y s t := by
  rw [existsFiniteDimensionalFinrank, depInProof_36, W.toConeActMulActionDepthData.combIdentityFamEq (.famInProof_2 (finrankIdentityDep_2 h hy)), existsFiniteDimensionalFinrank]

theorem depIff_2 {s t : FamElimInrDepNilData R.n → ℝ≥0} : existsFiniteDimensionalFinrank W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← depInProof_38 hn]
  refine ⟨aEqZero_7 W.toConeActMulActionDepthData (.famInProof_2 (finrankIdentityDep_2 h hy)), fun e => ?_⟩
  rw [existsFiniteDimensionalFinrank, e, W.toConeActMulActionDepthData.valueEqZero_197 (.famInProof_2 (finrankIdentityDep_2 h hy))]

theorem depIdentity_20 {s t : FamElimInrDepNilData R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.submatrixIdentity = 0) : existsFiniteDimensionalFinrank W Z y s t = existsFiniteDimensionalFinrank W Z 0 s t := by
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zIdentity_14]
  refine (finrankIdentityDep_3 (P := fun V => R.LocMeasureCondition_2 V (zMembership_2 R τ) ∧ W.K V (wt s t) = W.K Z (wt s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨depInProof_69 hy hV β, ?_⟩).2
  rw [← e, MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval]
  rcases hst β with le | zero
  · have size := (depInProof_69 hy hV β).addGtLog (β, false)
    rw [MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval, Function.update_self] at size
    have := W.updateIdentity_2 V (β, false) (β, true) 1 (y β.submatrixIdentity) (wt s t) (by simp) (ConeActMulActionDepthData.FamImpl.famInProof_2 hV).1 hV.cardCompTendsto
      (UltrafilterFilterAtTopUniformOnData.cGt 1) (hy β.submatrixIdentity).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [depEqElim hn, depEqElim_2 hn] using exactsLeRflLe_2 _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem depIdentity_21 (s t : FamElimInrDepNilData R.n → ℝ≥0) : W.D (existsFiniteDimensionalFinrank W Z y s t) = matrixInProof (existsFiniteDimensionalFinrank W Z y s t) (submatrixIdentity_2 W τ Z y) := by
  rw [submatrixIdentity_2, existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, depInProof_40 hn (fun β => τ β.submatrixIdentity) 0]
  refine W.matrixIdentity_245 hn (finrankIdentityDep_2 h hy) _ (fun α => (depIdentity_51 hτ α).2.symm) fun α j hj => .inl ?_
  rw [depInProof_40 hn]
  exact ite_eq_right hj.ne'

theorem depEqZero_5 (s t : FamElimInrDepNilData R.n → ℝ≥0) : matrixInProof (existsFiniteDimensionalFinrank W Z y s 0) (existsFiniteDimensionalFinrank W Z y 0 t) = 0 := by
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, W.toConeActMulActionDepthData.matrixEqMin (.famInProof_2 (finrankIdentityDep_2 h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem topDep {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hd : 𝔭.depth R = 1) : W.toConeActMulActionDepthData.Top 𝔭 (submatrixIdentity_2 W τ Z y) := by
  let e : FamElimInrDepNilData R.n ↪ matrixInProof_2 R.n := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have evalEqZero_3 := ConeActMulActionDepthData.FamImpl.famInProof_2 (finrankIdentityDep_2 h hy)
  have off : ∀ p, p.1 ∉ Set.range e → wt (fun β => τ β.submatrixIdentity) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [submatrixIdentity_2, existsFiniteDimensionalFinrank, W.locLamGt _ e _ evalEqZero_3.1 evalEqZero_3.2 off, depInProof_40 hn]
  exact W.topInProof_21 hn hWeightedHomogeneousComponent hd ((finrankIdentityDep_2 h hy).comp e) (valuationIdentity hn) (t := fun β => τ β.submatrixIdentity)
    fun β => ⟨(hτ β.submatrixIdentity).1, (depIdentity_51 hτ (β, false)).2.symm⟩

omit hτ in
theorem depInProof_44 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) (s s' t t' : FamElimInrDepNilData R.n → ℝ≥0) :
    W.toConeActMulActionDepthData.SubmoduleMatrixCondition_3 𝔭 (existsFiniteDimensionalFinrank W Z y s t) (existsFiniteDimensionalFinrank W Z y s' t') :=
  W.toConeActMulActionDepthData.matrixPos_3 hWeightedHomogeneousComponent (.famInProof_2 (finrankIdentityDep_2 h hy))
    (W.univInProof_4 hn hWeightedHomogeneousComponent hd _ _ (finrankIdentityDep_2 h hy) fun _ => trivial) _ _

theorem finIdentity_2 {u : ℕ → ℕ} (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hd : 0 < (valuationSubringInProof.fin u).depth R)
    (h2 : 2 * (valuationSubringInProof.fin u).depth R < τ 6) (e : y 6 = coeffEqSupport u) {s : FamElimInrDepNilData R.n → ℝ≥0}
    (hs : ∀ β, s β = if FamElimInrDepNilData.submatrixIdentity β = 6 then 1 else 0) :
    W.ν (.fin u) (existsFiniteDimensionalFinrank W Z y s 0) = W.ν (.fin u) (existsFiniteDimensionalFinrank W Z 0 s 0) := by
  have small : R.MatrixDerivationCondition (Z (none, true)) := by simpa using filterUpwardsExpBound (h.addGtLog (none, true)) 1
  have indep := prodGt_11 h (α := (none, false)) (γ := (none, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.finIdentity_3 hu hd (o := valuationIdentity hn none) rfl (h.addGtLog (none, false))
    (h2.trans_eq (depIdentity_51 hτ (none, false)).2.symm) (h.1 (none, true)) indep small
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zIdentity_14, elimIdentity_20 hn hs, W.toConeActMulActionDepthData.iteEqRightIteEqLeftGt (.famInProof_2 (finrankIdentityDep_2 h hy)),
    W.toConeActMulActionDepthData.iteEqRightIteEqLeftGt (.famInProof_2 h)]
  rw [← e] at this
  exact this

end

theorem infIdentity_5 (hs : W.toConeActMulActionDepthData.UltrafilterTendstoAtTopRepData) {u : ℕ → ℕ} (hu : (valuationSubringInProof.inf u).SubringLamCondition R) (hd : (valuationSubringInProof.inf u).depth R = 1)
    (y : Pt ℤ) : W.ν (.inf u) (submatrixIdentity_2 W τ Z fun l => (y l : uniformOnInProof)) = W.ν (.inf u) (submatrixIdentity_2 W τ Z 0) := by
  have hy := transLtGt (R := R) (fun l => (hτ l).1) y
  rw [submatrixIdentity_2, submatrixIdentity_2, existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zIdentity_14]
  set w := wt (fun β : FamElimInrDepNilData R.n => τ β.submatrixIdentity) 0 with hw
  refine (finrankIdentityDep_3 (P := fun V => R.LocMeasureCondition_2 V (zMembership_2 R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨depInProof_69 hy hV β, ?_⟩).2
  have one := W.infIdentity_2 hn hs hu hd (valuationIdentity hn β) (hV.addGtLog (β, false)) (hτ β.submatrixIdentity).1
    (depIdentity_51 hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y β.submatrixIdentity * ·))
    (prodGt_11 hV (γ := (β, true)) (by simp) (y β.submatrixIdentity)) (filterUpwardsExpBound (hV.addGtLog (β, true)) _)
  have all := W.toConeActMulActionDepthData.distLePow_8 hu (W.univInProof_4 hn hu (hd ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (depInProof_69 hy hV β) w (depEqElim hn _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval]
  simpa using all

end ArithmeticProofFramework.PrimePowerModules
