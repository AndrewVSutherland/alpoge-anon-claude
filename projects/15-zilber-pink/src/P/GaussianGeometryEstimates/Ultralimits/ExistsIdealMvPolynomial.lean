module

public import P.GaussianGeometryEstimates.Ultralimits.DistLePow
public import P.RationalPointApproximation.FamilyResidueBounds.FoundationsLemmas

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.PrimesMassTheory

theorem powLeMatrix_10 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : RadialMetricAction.radius h ≤ k * r) (hz : RadialMetricAction.radius z = r) (matrixInProof : k * r ^ 2 - e ≤ RadialMetricAction.conePairing h z) (isOpenMemTarget : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ RadialMetricAction.conePairing u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have hr : 0 ≤ r := hz ▸ RadialMetricAction.valueNonneg z
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have cc : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 / k := by simp
  have evalBoundInProof := RadialMetricAction.matrixLeDist_2 z h u
  rw [hz, RadialMetricAction.matrixIdentity z h, RadialMetricAction.matrixIdentity z u] at evalBoundInProof
  have hd : dist h u ≤ δ := by rwa [dist_comm]
  refine ⟨by nlinarith [(abs_le.1 evalBoundInProof).2, mul_le_mul_of_nonneg_left hd hr], ?_⟩
  have d1 : dist ((k : ℝ≥0)⁻¹ • u) ((k : ℝ≥0)⁻¹ • h) ≤ δ / k := by
    rw [RadialMetricAction.distIdentity, cc]
    calc 1 / (k : ℝ) * dist u h = dist u h / k := by ring
      _ ≤ δ / k := by gcongr
  have d2 : dist ((k : ℝ≥0)⁻¹ • h) z ^ 2 ≤ 2 * e / k := by
    have oneBound_201 := RadialMetricAction.matrixIdentity_9 (k : ℝ≥0)⁻¹ 1 h z
    rw [one_smul, NNReal.coe_one, mul_one] at oneBound_201
    rw [RadialMetricAction.integrableOnEqIoi, RadialMetricAction.valuationIdentity_3, oneBound_201, hz, cc]
    have a0 : 0 ≤ 1 / (k : ℝ) * RadialMetricAction.radius h := mul_nonneg (by positivity) (RadialMetricAction.valueNonneg h)
    have a1 : 1 / (k : ℝ) * RadialMetricAction.radius h ≤ r := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk']
      linarith [mul_comm (k : ℝ) r]
    have a2 := pow_le_pow_left₀ a0 a1 2
    have a3 := mul_le_mul_of_nonneg_left matrixInProof (show (0 : ℝ) ≤ 1 / k by positivity)
    have a4Impl : 1 / (k : ℝ) * (k * r ^ 2 - e) = r ^ 2 - e / k := by field_simp
    linarith [show 2 * e / k = 2 * (e / k) by ring]
  have d3 : dist ((k : ℝ≥0)⁻¹ • h) z ≤ √(2 * e / k) :=
    (le_abs_self _).trans (Real.abs_le_sqrt d2)
  exact (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans (add_le_add d1 d3)

abbrev existsIdealMvPolynomial (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]

theorem mulIdentity_160 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : BinaryForms.Data M k) {v : Fin k} {N : ℤ}
    (hg : D.g v = intMatrixCast K (existsIdealMvPolynomial N)) (s₁ s₂ : ℤ) : D.natDegreeNeEval v (s₁, s₂) = (s₁ - N * s₂ : ℤ) := by
  rw [BinaryForms.Data.natDegreeNeEval, hg]
  simp [intMatrixCast, existsIdealMvPolynomial]
  ring

section Field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n k : ℕ}

theorem zModIdentity_37 (hn : 0 < n) (x : ℤ) : zMod_32 (x : ZMod (p ^ n)) = (x : ZMod p) := by
  rw [zMod_32, ← ZMod.cast_eq_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]

omit [NeZero p] in
theorem injectiveGtZMod : Function.Injective (onePointAlgebraicClosure (p := p)) := by
  intro a b h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

theorem sqEqSqValueNonnegEq_2 {ζ : BotStepLinesCases W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E E' : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) (hEImpl : IsUniformLocal fun ω α => E' α ω) (a) :
    RadialMetricAction.radius (ζ E a) = RadialMetricAction.radius (ζ E' a) := by
  have h1 := h.gram E a a hE
  have h2 := h.gram E' a a hEImpl
  rw [← h2] at h1
  simp only [RadialMetricAction.conePairing, dist_self] at h1
  have n1 : 0 ≤ RadialMetricAction.radius (ζ E a) := dist_nonneg
  have n2Impl : 0 ≤ RadialMetricAction.radius (ζ E' a) := dist_nonneg
  nlinarith [sq_nonneg (RadialMetricAction.radius (ζ E a) - RadialMetricAction.radius (ζ E' a)),
    sq_nonneg (RadialMetricAction.radius (ζ E a) + RadialMetricAction.radius (ζ E' a))]

omit [NeZero p] in
theorem evalIdentityIdentity_33 (D : BinaryForms.Data W.M k) {N : Fin k → ℤ} (hg : ∀ v, D.g v = intMatrixCast _ (existsIdealMvPolynomial (N v)))
    (hN : Function.Injective fun v => (N v : ZMod p)) {s₁ s₂ : ℤ} (h₂ : (s₂ : ZMod p) ≠ 0) (off : D.subalgebraMvPolynomial (s₁, s₂)) :
    D.ringHomBound (s₁, s₂) = evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) D.z (onePointAlgebraicClosure ((s₁ : ZMod p) / s₂)) := by
  have hnd : Function.Injective fun v => onePointAlgebraicClosure (p := p) (N v : ZMod p) := injectiveGtZMod.comp hN
  rw [← BinaryForms.Data.stepIdentityUnusedVariablesEq D off, evalIdentity_7, ResidueGeometry.singleLeSumZeroLeEq p _ _ _ D (fun v => onePointAlgebraicClosure (N v : ZMod p))
    (fun w => by simp) (fun v => ?lin) (fun v => (hnd.extend_apply _ _ v).symm)]
  case lin =>
    rw [BinaryForms.Data.natDegreeNeEval, hg]
    simp [intMatrixCast, existsIdealMvPolynomial, onePointAlgebraicClosure, BinaryForms.homogeneousCoords]
  have hc : (s₂ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))]
    exact (map_ne_zero _).2 h₂
  have key := BinaryForms.natAbsIdentity_4 D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp [L2Filtration.natAbsEqX]) (by simp) (BinaryForms.homogeneousCoords (onePointAlgebraicClosure ((s₁ : ZMod p) / s₂))) _ hc
  simp only [Pi.zero_apply, Int.cast_zero, Finset.sum_const_zero, L2Filtration.natAbsEqX] at key
  rw [← key]
  congr 1
  simp only [onePointAlgebraicClosure, map_div₀, map_intCast]
  simp [BinaryForms.homogeneousCoords, Prod.smul_mk, mul_div_cancel₀ _ hc]

end Field

theorem distRes {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) {N : Fin k → ℤ} (hg : ∀ v, E.existsIsUnitFactorial v = existsIdealMvPolynomial (N v))
    (P : Nat.Primes) {s₁ s₂ : ℤ} {b : ℝ}
    (submoduleInProof_71 : ∀ E', E.ResCondition P E' → E'.subalgebraMvPolynomial (s₁, s₂) → dist (A.reduceFiltration P (E.ringHomBound (atTopElim (s₁, s₂)))) (E'.ringHomBound (s₁, s₂)) ^ 2 ≤ b)
    (hN : Function.Injective fun v => (N v : ZMod P)) (h₂ : (s₂ : ZMod P) ≠ 0)
    (h₁ : ∀ v, ((s₁ - N v * s₂ : ℤ) : ZMod P) ≠ 0) :
    dist (A.reduceFiltration P (E.ringHomBound (atTopElim (s₁, s₂)))) (evalIdentity_7 (K := AlgebraicClosure (ZMod P)) P (fun v => onePointAlgebraicClosure (N v : ZMod P))
      (fun v => A.reduceFiltration P (E.z v)) (onePointAlgebraicClosure ((s₁ : ZMod P) / s₂))) ^ 2 ≤ b := by
  have finrankEqSubmodule : Pairwise fun v w =>
      ¬((P : ℕ) : ℤ) ∣ E.existsIsUnitFactorial v 0 0 * E.existsIsUnitFactorial w 0 1 - E.existsIsUnitFactorial v 0 1 * E.existsIsUnitFactorial w 0 0 := by
    intro v w hvw hd
    apply hvw (hN _)
    rw [hg, hg] at hd
    simp [existsIdealMvPolynomial] at hd
    show ((N v : ℤ) : ZMod P) = N w
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ?_
    rw [show N w - N v = -(-N w + N v) by ring]
    exact dvd_neg.2 hd
  obtain ⟨E', hEImpl⟩ := E.existsResInt P finrankEqSubmodule
  have hMatrixIdentity_50 : ∀ v, E'.g v = intMatrixCast _ (existsIdealMvPolynomial (N v)) := fun v => by rw [hEImpl.1 v, hg]
  have off : E'.subalgebraMvPolynomial ((s₁ : AlgebraicClosureZMod P), (s₂ : AlgebraicClosureZMod P)) := by
    refine ⟨fun h0 => h₂ ?_, fun v => ?_⟩
    · have h' : algebraMap (ZMod P) (AlgebraicClosureZMod P) (s₂ : ZMod P) = 0 := by
        rw [map_intCast]
        simpa using congrArg Prod.snd h0
      exact (map_eq_zero _).1 h'
    · rw [mulIdentity_160 E' (hMatrixIdentity_50 v)]
      rw [← map_intCast (algebraMap (ZMod P) (AlgebraicClosureZMod P))]
      exact (map_ne_zero _).2 (h₁ v)
  have key := submoduleInProof_71 E' hEImpl off
  rwa [evalIdentityIdentity_33 (W := A.res P) E' hMatrixIdentity_50 hN h₂ off, show E'.z = _ from funext hEImpl.2.1] at key

end ArithmeticProofFramework.Ultralimits.PrimesMassTheory
