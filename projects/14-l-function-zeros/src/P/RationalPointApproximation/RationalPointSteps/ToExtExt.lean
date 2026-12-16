module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.GaloisPrimeEstimates.ProfileRealization.OneDivLeOneDivOfLeSqrtLog
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.Derivation
public import P.RationalPointApproximation.RationalPointSteps.IsRatGtArtinLSeries

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem PrimeAlgebraicNumbersPadicAlgClMul.smul {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : PrimeAlgebraicNumbersPadicAlgClMul w ω y x e δ) {c : ℝ≥0} (hc : 1 ≤ c) :
    PrimeAlgebraicNumbersPadicAlgClMul w ω (c • y) (fun P => c • x P) (c * e) (c * δ) := by
  obtain ⟨g, hg0, hgeImpl, hm⟩ := h
  have hm' := hm
  unfold TotalDegreeRegularCondition.EvalGtNcardCondition at hm'
  have hδ : 0 ≤ δ := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hm'
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨fun P => c * g P, fun P => mul_nonneg hc0 (hg0 P), ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (c * g P) = c * ∑ P ∈ ω.S, ω.w P * g P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left hgeImpl hc0
  · refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hm (by nlinarith) fun P _ hP => ?_
    show dist (w.polynomialIdentity P (c • y)) (c • x P) ≤ c * g P + c * δ
    rw [w.polynomialIdentityEqResidue P c y, RadialMetricAction.distIdentity]
    have := mul_le_mul_of_nonneg_left hP hc0
    linarith

theorem PrimeAlgebraicNumbersPadicAlgClMul.mulGt_105 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : PrimeAlgebraicNumbersPadicAlgClMul w ω y x e δ) (hδ : 0 ≤ δ) {c : ℝ≥0} (hc : c ≤ 1) :
    PrimeAlgebraicNumbersPadicAlgClMul w ω (c • y) (fun P => c • x P) (c * e) δ := by
  obtain ⟨g, hg0, hgeImpl, hm⟩ := h
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨fun P => c * g P, fun P => mul_nonneg hc0 (hg0 P), ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (c * g P) = c * ∑ P ∈ ω.S, ω.w P * g P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left hgeImpl hc0
  · refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hm le_rfl fun P _ hP => ?_
    show dist (w.polynomialIdentity P (c • y)) (c • x P) ≤ c * g P + δ
    rw [w.polynomialIdentityEqResidue P c y, RadialMetricAction.distIdentity]
    have h1 := mul_le_mul_of_nonneg_left hP hc0
    have h2 : (c : ℝ) * δ ≤ δ := mul_le_of_le_one_left hδ hc1
    linarith

theorem PrimeAlgebraicNumbersPadicAlgClMul.move {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {y : w.W.M.F} {x x' : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ η : ℝ} (h : PrimeAlgebraicNumbersPadicAlgClMul w ω y x e δ) (hη : 0 ≤ η) (hx : ∀ P ∈ ω.S, dist (x P) (x' P) ≤ η) :
    PrimeAlgebraicNumbersPadicAlgClMul w ω y x' (e + η) δ := by
  obtain ⟨g, hg0, hgeImpl, hm⟩ := h
  refine ⟨fun P => g P + η, fun P => add_nonneg (hg0 P) hη, ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (g P + η) = ∑ P ∈ ω.S, ω.w P * g P + η := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.expLeAdd, one_mul]
    rw [e1]
    linarith
  · refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hm le_rfl fun P hP hd => ?_
    show dist (w.polynomialIdentity P y) (x' P) ≤ g P + η + δ
    have h1 := dist_triangle (w.polynomialIdentity P y) (x P) (x' P)
    have h2 := hx P hP
    have h3 : dist (w.polynomialIdentity P y) (x P) ≤ g P + δ := hd
    linarith

theorem PrimeAlgebraicNumbersPadicAlgClMul.toExtLeMatrix {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : PrimeAlgebraicNumbersPadicAlgClMul w ω y x e δ) (evalFinrankIdentity : FamElimInrDepNilData) (topInProof_63 : radius (evalFinrankIdentity.top w.W) ^ 2 ≤ S ^ 2) {ϱ : ℝ≥0}
    (hLamBound_3 : (ϱ : ℝ) ≤ S) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + S ^ 4) (B + S ^ 30) ∧
      PrimeAlgebraicNumbersPadicAlgClMul w ω y' (fun P => ArtinLSeries.GaloisConjugateShifts.toExtLeMatrix (w.A.res P) evalFinrankIdentity ϱ (x P)) e (δ + S⁻¹ ^ 12) := by
  exact isRatGtArtinLSeries hreg hy hR hB h evalFinrankIdentity topInProof_63 hLamBound_3

theorem PrimeAlgebraicNumbersPadicAlgClMul.isRatGtFoldr {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 6) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : PrimeAlgebraicNumbersPadicAlgClMul w ω y x e δ) (l : List (FamElimInrDepNilData × ℝ≥0)) (hl : (l.length : ℝ) ≤ S)
    (topInProof_63 : ∀ b ∈ l, radius (b.1.top w.W) ^ 2 ≤ S ^ 2 ∧ (b.2 : ℝ) ≤ S)
    (hbasisInl : B + l.length * S ^ 30 ≤ G) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + l.length * S ^ 4) (B + l.length * S ^ 30) ∧
      PrimeAlgebraicNumbersPadicAlgClMul w ω y' (fun P => l.foldr (fun b z => ArtinLSeries.GaloisConjugateShifts.toExtLeMatrix (w.A.res P) b.1 b.2 z) (x P)) e
        (δ + l.length * S⁻¹ ^ 12) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  induction l with
  | nil =>
    refine ⟨y, ?_, ?_⟩
    · simpa using hy
    · simpa using h
  | cons b l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl hbasisInl ⊢
    have hAlgebraMapNeZero : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have hPowLeA : (0 : ℝ) ≤ S ^ 30 := by positivity
    have e0 : ((l.length : ℝ) + 1) * S ^ 30 = l.length * S ^ 30 + S ^ 30 := by ring
    obtain ⟨y1Impl, hy1, hc1⟩ := ih (by linarith) (fun c hc => topInProof_63 c (List.mem_cons_of_mem b hc)) (by linarith)
    have hR1 : R + l.length * S ^ 4 ≤ S ^ 7 := by
      have h5 := mul_le_mul_of_nonneg_right (by linarith : (l.length : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 4)
      have e5 : S * S ^ 4 = S ^ 5 := by ring
      have hPowEqLeTrans_6 : S ^ 5 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
      have hLe_77 := mul_le_mul_of_nonneg_right (by linarith [hreg.1.1] : (2 : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 6)
      have e7Impl : S * S ^ 6 = S ^ 7 := by ring
      linarith
    obtain ⟨y2, hy2, hc2Impl⟩ := isRatGtArtinLSeries hreg hy1 hR1 (by linarith) hc1 b.1 (topInProof_63 b List.mem_cons_self).1
      (topInProof_63 b List.mem_cons_self).2
    refine ⟨y2, hy2.mono (le_of_eq (by ring)) (le_of_eq (by ring)), ?_⟩
    have e3Impl : δ + ((l.length : ℝ) + 1) * S⁻¹ ^ 12 = δ + l.length * S⁻¹ ^ 12 + S⁻¹ ^ 12 := by ring
    rw [e3Impl]
    exact hc2Impl

theorem zModGtDerivation_2 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → 𝓞 L} {B e : ℝ} (h : w.FamilyCondition ω S n a V B e) :
    ∃ y : w.W.M.F, w.IsRat y (S ^ 3) B ∧
      ∀ E : (P : Nat.Primes) → σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), (∀ P ∈ ω.S, w.SubmoduleCondition_2 P n (rankLeMinpoly S) (E P) V) →
        PrimeAlgebraicNumbersPadicAlgClMul w ω y (fun P => w.derivationInProof.lNeCard P n (a P) (E P)) e 0 := by
  obtain ⟨y, f, hy, rEqZero, hfe, hd⟩ := h
  refine ⟨y, hy, fun E hE => ⟨f, rEqZero, hfe, TotalDegreeRegularCondition.arithmeticInProof_4 ω fun P hP => ?_⟩⟩
  show dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (a P) (E P)) ≤ f P + 0
  rw [add_zero]
  exact hd P hP (E P) (hE P hP)

private theorem polynomialIdentityEqRes_8 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (y : w.A.M.F) :
    w.polynomialIdentity P (Ext.EInjMapInfTheory.derivationInProof_8 w.toExt y) = w.A.reduceFiltration P y := by
  rw [w.polynomialIdentityIffValuation hP]
  apply L2Filtration.ext
  funext a
  simp only [SubmoduleMaskElimMaskData.resInProof, DepSubalgebraEndDegreeDepData.resInProof, L2Filtration.stepIdentity_2, Ext.EInjMapInfTheory.derivationInProof_8, ArithmeticGaussianGeometry.resEqRed]
  rw [w.finrankBoundEqPolynomialIdentity, w.hRedIdentity (w.pairNode P hP).1.P (w.pairNode P hP).2 (w.pairNode P hP).1.ι]
  rfl

theorem zModGtDerivation {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} (hω : w.subalgebraInProof ω) {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → ℤ} {B e : ℝ}
    (h : w.derivationInProof.FamilyCondition ω S n a V B e) :
    ∃ y : w.W.M.F, w.IsRat y (S ^ 3) B ∧
      ∀ E : (P : Nat.Primes) → σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), (∀ P ∈ ω.S, ZeroFreeHalfPlane.SubmoduleCondition_2 (rankLeMinpoly S) (E P) V) →
        PrimeAlgebraicNumbersPadicAlgClMul w ω y (fun P => w.derivationInProof.lNeCard P n (a P) (E P)) e 0 := by
  obtain ⟨y, f, hy, rEqZero, hfe, hd⟩ := h
  refine ⟨Ext.EInjMapInfTheory.derivationInProof_8 w.toExt y, ⟨Ext.EInjMapInfTheory.derivationInProof_23 w.toExt hy.fin, ?_, ?_, ?_⟩,
    fun E hE => ⟨f, rEqZero, hfe, TotalDegreeRegularCondition.arithmeticInProof_4 ω fun P hP => ?_⟩⟩
  · rw [← hy.mean]
    exact L2Filtration.measurableSndEq (w.ext Unit) (fun U => Ext.EInjMapInfTheory.keySumConstEq w.toExt U)
      (Ext.EInjMapInfTheory.topIdentity_30 w.toExt) y
  · exact (ResidueGeometry.stepCondition_6 (w.ext Unit) (fun U => Ext.EInjMapInfTheory.keySumConstEq w.toExt U)
      (Ext.EInjMapInfTheory.topIdentity_30 w.toExt) (δ := 0)).1 hy.range
  · rw [Ext.EInjMapInfTheory.heightEqDeg w.toExt hy.fin]
    exact hy.ht
  · show dist (w.polynomialIdentity P (Ext.EInjMapInfTheory.derivationInProof_8 w.toExt y)) (w.derivationInProof.lNeCard P n (a P) (E P)) ≤ f P + 0
    rw [add_zero]
    convert hd P hP (E P) (hE P hP) using 2
    congr 1
    exact polynomialIdentityEqRes_8 w (hω hP) y

end ArtinLSeries.GaloisConjugateShifts
