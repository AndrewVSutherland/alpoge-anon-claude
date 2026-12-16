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
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨h1, h2⟩ :=
      mulEqT (R := R) (t := τ β.submatrixIdentity) (mod_cast (hτ β.submatrixIdentity).1) (mod_cast (hτ β.submatrixIdentity).2)
    exact ⟨h1, by simpa [zMembership_2, comapEqValuation] using h2⟩
  · exact ⟨logEqZero.1, by simpa [zMembership_2, comapEqValuation] using (logEqZero (R := R)).2⟩

private theorem subsingletonElimInProof_10 {σ : Type} [Fintype σ] {V : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ} (h : R.LocMeasureCondition_2 V z)
    (α : σ) : R.MeasureUniformOnCondition (V α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => Subsingleton.elim _ _⟩

theorem existsMatrixDep (R : UltrafilterFilterAtTopUniformOnData) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) :
    ∃ Z, R.LocMeasureCondition_2 Z (zMembership_2 R τ) :=
  let ⟨V, hV, _⟩ :=
    UltrafilterFilterAtTopUniformOnData.elimGt_3 (Z := fun e : Empty => e.elim) (·.elim) (depIdentity_51 hτ · |>.1)
  ⟨V, hV⟩

theorem transLtGt (hτ : ∀ l, 0 < τ l) (y : Pt ℤ) : IntegralIdentityLogCondition R τ fun l => (y l : uniformOnInProof) := fun l =>
  ⟨UltrafilterFilterAtTopUniformOnData.cGt (y l), by
    simpa [UltrafilterFilterAtTopUniformOnData.logHeightLeFinrank_2, UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity (tendstoGtLog_5 (y l))] using hτ l⟩

theorem depthInProof_9 (hτ : ∀ l, 0 < τ l) : IntegralIdentityLogCondition R τ 0 := by
  convert transLtGt (R := R) hτ 0 using 1

private theorem depInProof_69 (hy : IntegralIdentityLogCondition R τ y) {V : matrixInProof_2 R.n → submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 V (zMembership_2 R τ))
    (β : FamElimInrDepNilData R.n) : R.LocMeasureCondition_2 (MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval (β, false) (β, true) (y β.submatrixIdentity) V) (zMembership_2 R τ) :=
  MeasureRealNonnegMeasureRealMonoTheory.updateInProof h (by simp) <| by
    simpa [zMembership_2] using expBound_21 (tendstoGtLog_4 (hy β.submatrixIdentity).1) (hy β.submatrixIdentity).2

theorem finrankIdentityDep_2 (h : R.LocMeasureCondition_2 Z (zMembership_2 R τ)) (hy : IntegralIdentityLogCondition R τ y) : R.LocMeasureCondition_2 (finrankIdentity y Z) (zMembership_2 R τ) :=
  finrankIdentityDep_3 (P := fun V => R.LocMeasureCondition_2 V (zMembership_2 R τ)) h fun _ β hV => depInProof_69 hy hV β

private theorem famFinrankIdentity (h : R.LocMeasureCondition_2 Z (zMembership_2 R τ)) (hy : IntegralIdentityLogCondition R τ y) : ConeActMulActionDepthData.FamImpl R (finrankIdentity y Z) :=
  .famInProof_2 (finrankIdentityDep_2 h hy)

theorem finrankIdentityGt_2 {E} (h : R.FilterPrimesPrimesCondition Z E) :
    R.FilterPrimesPrimesCondition (finrankIdentity y Z) fun p => finrankIdentity (finrankBound p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  convert IndexOfDiscreteTheory.fIdentityValueNonnegGt h (fun p => matrixInProof_388 (finrankBound p.1 ((p.2 : ℕ) ^ R.n) y))
    (.of_forall fun p => surjectiveDep _) (fun p ω => ?_) using 1 <;>
    [funext p ⟨β, b⟩ ω; funext ⟨β, b⟩] <;> cases b <;> simp [finrankIdentity, matrixInProof_388, finrankBound]

variable {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)

def existsFiniteDimensionalFinrank (Z : matrixInProof_2 R.n → submoduleProjectiveVarieties) (y : Pt uniformOnInProof) (s t : FamElimInrDepNilData R.n → ℝ≥0) : W.X := W.K (finrankIdentity y Z) (wt s t)

def submatrixIdentity_2 (τ : Fin 7 → ℝ≥0) (Z : matrixInProof_2 R.n → submoduleProjectiveVarieties) (y : Pt uniformOnInProof) : W.X := existsFiniteDimensionalFinrank W Z y (fun β => τ β.submatrixIdentity) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.LocMeasureCondition_2 Z (zMembership_2 R τ))
  (hy : IntegralIdentityLogCondition R τ y)
include hn hτ h

section
include hy

theorem depIdentity_26 (s s' t t' : FamElimInrDepNilData R.n → ℝ≥0) :
    existsFiniteDimensionalFinrank W Z y (s + s') (t + t') = existsFiniteDimensionalFinrank W Z y s t ⊞ existsFiniteDimensionalFinrank W Z y s' t' := by
  simp only [existsFiniteDimensionalFinrank, depInProof_22, W.toConeActMulActionDepthData.addIdentity_24 (famFinrankIdentity h hy)]

theorem depIdentity_24 (ξ : ℝ≥0) (s t : FamElimInrDepNilData R.n → ℝ≥0) :
    existsFiniteDimensionalFinrank W Z y (ξ • s) (ξ • t) = ξ • existsFiniteDimensionalFinrank W Z y s t := by
  simp only [existsFiniteDimensionalFinrank, depInProof_36, W.toConeActMulActionDepthData.combIdentityFamEq (famFinrankIdentity h hy)]

theorem depIff_2 {s t : FamElimInrDepNilData R.n → ℝ≥0} : existsFiniteDimensionalFinrank W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun e => (depInProof_38 hn).1 (aEqZero_7 _ (famFinrankIdentity h hy) e), ?_⟩
  rintro ⟨rfl, rfl⟩
  rw [existsFiniteDimensionalFinrank, (depInProof_38 hn).2 ⟨rfl, rfl⟩, W.toConeActMulActionDepthData.valueEqZero_197 (famFinrankIdentity h hy)]

theorem depIdentity_20 {s t : FamElimInrDepNilData R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.submatrixIdentity = 0) :
    existsFiniteDimensionalFinrank W Z y s t = existsFiniteDimensionalFinrank W Z 0 s t := by
  simp only [existsFiniteDimensionalFinrank, zIdentity_14]
  refine (finrankIdentityDep_3 (P := fun V => R.LocMeasureCondition_2 V (zMembership_2 R τ) ∧ W.K V (wt s t) = W.K Z (wt s t))
    ⟨h, rfl⟩ ?_).2
  rintro V β ⟨hV, hK⟩
  refine ⟨depInProof_69 hy hV β, hK ▸ ?_⟩
  rcases hst β with hle | h0
  · have hF := ConeActMulActionDepthData.FamImpl.famInProof_2 hV
    have heightLeFinrank := subsingletonElimInProof_10 (depInProof_69 hy hV β) (β, false)
    simp only [MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval, Function.update_self] at heightLeFinrank
    simpa [MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval] using W.toConeActMulActionDepthData.updateIdentity_2 V (β, false) (β, true) 1 (y β.submatrixIdentity) (wt s t)
      (by simp) hF.1 hF.2 (UltrafilterFilterAtTopUniformOnData.cGt 1) (hy β.submatrixIdentity).1 (.of_forall fun _ => one_ne_zero)
      ⟨_, by simpa using heightLeFinrank⟩ fun l => Finset.sum_le_sum fun j _ => by
        simp only [wt]
        split_ifs <;> simp_all
  · simp [MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval, h0]

theorem depIdentity_21 (s t : FamElimInrDepNilData R.n → ℝ≥0) : W.D (existsFiniteDimensionalFinrank W Z y s t) = matrixInProof (existsFiniteDimensionalFinrank W Z y s t) (submatrixIdentity_2 W τ Z y) := by
  simp only [submatrixIdentity_2, existsFiniteDimensionalFinrank, depInProof_40 hn]
  exact W.matrixIdentity_245 hn (finrankIdentityDep_2 h hy) _ (fun α => (depIdentity_51 hτ α).2.symm) fun α j hj => by
    simp [elimInProof_19, elimInProof_7, hj.ne']

theorem depEqZero_5 (s t : FamElimInrDepNilData R.n → ℝ≥0) : matrixInProof (existsFiniteDimensionalFinrank W Z y s 0) (existsFiniteDimensionalFinrank W Z y 0 t) = 0 := by
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, W.toConeActMulActionDepthData.matrixEqMin (famFinrankIdentity h hy)]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero ?_
  cases b <;> simp [wt]

theorem topDep {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hd : 𝔭.depth R = 1) : W.toConeActMulActionDepthData.Top 𝔭 (submatrixIdentity_2 W τ Z y) := by
  have hF := famFinrankIdentity h hy
  let e : FamElimInrDepNilData R.n ↪ matrixInProof_2 R.n := ⟨fun β => (β, false), fun _ _ h => (Prod.mk.inj h).1⟩
  have he : ∀ β, e β = (β, false) := fun _ => rfl
  rw [submatrixIdentity_2, existsFiniteDimensionalFinrank, W.toConeActMulActionDepthData.locLamGt (finrankIdentity y Z) e _ hF.1 hF.2]
  · convert W.topInProof_21 hn hWeightedHomogeneousComponent hd ((finrankIdentityDep_2 h hy).comp e) (fun β => valuationIdentity hn β) fun β =>
      ⟨(hτ β.submatrixIdentity).1, by simpa [he, comapEqValuation] using ((depIdentity_51 hτ (β, false)).2).symm⟩ using 2
    funext ⟨β, j⟩
    simp only [he, wt, elimInProof_19, elimInProof_7, valuationIdentity, Fin.ext_iff]
    split_ifs <;> simp_all
  · rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]

omit hτ in
theorem depInProof_44 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) (s s' t t' : FamElimInrDepNilData R.n → ℝ≥0) :
    W.toConeActMulActionDepthData.SubmoduleMatrixCondition_3 𝔭 (existsFiniteDimensionalFinrank W Z y s t) (existsFiniteDimensionalFinrank W Z y s' t') :=
  W.toConeActMulActionDepthData.matrixPos_3 hWeightedHomogeneousComponent (famFinrankIdentity h hy)
    (W.univInProof_4 hn hWeightedHomogeneousComponent hd _ _ (finrankIdentityDep_2 h hy) fun _ => trivial) _ _

theorem finIdentity_2 {u : ℕ → ℕ} (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hd : 0 < (valuationSubringInProof.fin u).depth R)
    (h2 : 2 * (valuationSubringInProof.fin u).depth R < τ 6) (e : y 6 = coeffEqSupport u) {s : FamElimInrDepNilData R.n → ℝ≥0}
    (hs : ∀ β, s β = if FamElimInrDepNilData.submatrixIdentity β = 6 then 1 else 0) :
    W.ν (.fin u) (existsFiniteDimensionalFinrank W Z y s 0) = W.ν (.fin u) (existsFiniteDimensionalFinrank W Z 0 s 0) := by
  have e1 : finrankIdentity y Z (none, false) = Z (none, false) + coeffEqSupport u • Z (none, true) := by
    rw [← e]
    rfl
  simp only [existsFiniteDimensionalFinrank, zIdentity_14, elimIdentity_20 hn hs]
  rw [W.toConeActMulActionDepthData.iteEqRightIteEqLeftGt (famFinrankIdentity h hy), W.toConeActMulActionDepthData.iteEqRightIteEqLeftGt (.famInProof_2 h), e1]
  exact W.finIdentity_3 hu hd (o := valuationIdentity hn none) rfl (subsingletonElimInProof_10 h _)
    (by rw [(depIdentity_51 hτ _).2]; exact h2) (h.1 (none, true))
    (by simpa using prodGt_11 h (α := (none, false)) (γ := (none, true)) (by simp) 1)
    (by simpa using filterUpwardsExpBound (subsingletonElimInProof_10 h (none, true)) 1)

end

theorem infIdentity_5 (hs : W.toConeActMulActionDepthData.UltrafilterTendstoAtTopRepData) {u : ℕ → ℕ} (hu : (valuationSubringInProof.inf u).SubringLamCondition R)
    (hd : (valuationSubringInProof.inf u).depth R = 1) (y : Pt ℤ) :
    W.ν (.inf u) (submatrixIdentity_2 W τ Z fun l => (y l : uniformOnInProof)) = W.ν (.inf u) (submatrixIdentity_2 W τ Z 0) := by
  have hA := transLtGt (R := R) (fun l => (hτ l).1) y
  simp only [submatrixIdentity_2, existsFiniteDimensionalFinrank, zIdentity_14]
  set w := wt (fun β : FamElimInrDepNilData R.n => τ β.submatrixIdentity) 0
  refine (finrankIdentityDep_3 (P := fun V => R.LocMeasureCondition_2 V (zMembership_2 R τ) ∧
    W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w)) ⟨h, rfl⟩ ?_).2
  rintro V β ⟨hV, hν⟩
  refine ⟨depInProof_69 hA hV β, hν ▸ ?_⟩
  have hloc : ∀ i, Loc ((((y β.submatrixIdentity : ℤ) : uniformOnInProof) • V (β, true)) i) := fun i => by
    obtain ⟨I, hI⟩ := hV.1 (β, true) i
    exact ⟨I, fun ω ω' hω => by simp only [mulIdentity_127, hI hω]⟩
  have hsmImpl := W.infIdentity_2 hn hs hu hd (valuationIdentity hn β) (subsingletonElimInProof_10 hV _) (t := τ β.submatrixIdentity) (hτ β.submatrixIdentity).1
    (by rw [(depIdentity_51 hτ _).2]; exact le_rfl) hloc
    (prodGt_11 hV (α := (β, false)) (γ := (β, true)) (by simp) _)
    (filterUpwardsExpBound (subsingletonElimInProof_10 hV (β, true)) (y β.submatrixIdentity))
  have hd2Impl := W.toConeActMulActionDepthData.distLePow_8 hu (W.univInProof_4 hn hu (by rw [hd]; exact one_pos))
    (fun _ => trivial) (β, false) hV (depInProof_69 hA hV β) w
    (fun j => depEqElim hn _ _ β j) (le_of_eq (by rw [hsmImpl, dist_self]))
  simp at hd2Impl
  exact hd2Impl.symm

end ArithmeticProofFramework.PrimePowerModules
