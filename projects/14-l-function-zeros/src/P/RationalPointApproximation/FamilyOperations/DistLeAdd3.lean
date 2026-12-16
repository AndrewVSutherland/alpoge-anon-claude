module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.RationalPointApproximation.FamilyOperations.PointsHy
import P.RationalPointApproximation.FamilyOperations.SupportMonomial
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.DetNeZeroOnePoint
import P.GaussianGeometryEstimates.Ultralimits.DistLePow
import P.GaussianGeometryEstimates.Ultralimits.Matrix
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.AddMonoidAlgebraCondition
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleZModSubmodule

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}
variable {imageUniv_3 Γ BtImpl : Type} [Fintype imageUniv_3] [Fintype Γ] [Fintype BtImpl] {k : ℕ} {ν : Fin k → ℤ}

private theorem distBound_305 (u x F : w.A.M.F) :
    dist u (x ⊞₂ F) ^ 2 ≤ dist u x ^ 2 + radius F ^ 2 + 2 * conePairing x F - 2 * conePairing u F := by
  have h1 := integrableOnEqIoi u (x ⊞₂ F)
  have h2 := integrableOnEqIoi u x
  have h3 := powEqMatrix x F
  have h4 := matrixBound u x F
  nlinarith

private theorem submoduleMatrixSupportMonomial {Δ : Type} {Z : MixedSampleSpace → Δ} {y : w.A.M.F} (h : IsFixedByStabilizer Z y) (R : ℕ) (t : ℝ≥0) :
    IsFixedByStabilizer Z (BinaryForms.roundedTruncation R (t • y)) := by
  intro g hg
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.actFiltration, PerfectRingInfiniteTheory_2.appCone, ← GaussianGeometry.actFiltration,
    ← GaussianGeometry.arithmeticActionLeftMulMatrix, smul_comm g t y, h g hg]

private theorem matrixIdentity_798 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (L : w.A.M.F) (R : ℕ)
    (hL : BinaryForms.IsIntegerStepWithin L R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
      (fun _ => L) R (fun _ => hL)).saturatedFiltration.fiber p = (k : ℝ≥0) • L := by
  set D := supportMonomialData (A := w.A) (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν)
    (fun _ => L) R (fun _ => hL) with hD
  have hM : w.A.M.mass = 1 := subEqOne w.A
  set N : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ) with hXIdentity_2
  have hN : Function.Injective N := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  have hg : ∀ v, D.g v = BinaryForms.toZeroMatrix (N v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, supportMonomialData, matrixInProof_13, BinaryForms.toZeroMatrix, N, ]
  have sqrtLog_7 : radius (D.saturatedFiltration.fiber p) ≤ k * radius L := by
    have h1 := (Ultralimits.distBound_75 hM hN (z := D.z) (z' := D.z) (fun _ => ⟨R, hL⟩) (fun _ => ⟨R, hL⟩) hp).2
    rw [Ultralimits.oneSmulEq_2 hM D hg hp] at h1
    have hz : ∀ v, D.z v = L := fun _ => rfl
    simpa [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hpos : ∑ v, conePairing (D.z v) L ≤ conePairing (D.saturatedFiltration.fiber p) L := BinaryForms.aIdentity D p hp L
  have hsum : ∑ v, conePairing (D.z v) L = k * radius L ^ 2 := by
    have hz : ∀ v, conePairing (D.z v) L = radius L ^ 2 := fun _ => matrixEqPow L
    simp [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := integrableOnEqIoi (D.saturatedFiltration.fiber p) ((k : ℝ≥0) • L)
  rw [valuationIdentity_3, matrixIdentity_2] at hd
  have hF0 := valueNonneg (D.saturatedFiltration.fiber p)
  have hL0Impl := valueNonneg L
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : radius (D.saturatedFiltration.fiber p) ^ 2 ≤ (k * radius L) ^ 2 := pow_le_pow_left₀ hF0 sqrtLog_7 2
  have hle : dist (D.saturatedFiltration.fiber p) ((k : ℝ≥0) • L) ^ 2 ≤ 0 := by
    rw [hd]
    push_cast
    nlinarith [hpos, hsum, hsq]
  have h0 : dist (D.saturatedFiltration.fiber p) ((k : ℝ≥0) • L) = 0 := by
    have := dist_nonneg (x := D.saturatedFiltration.fiber p) (y := (k : ℝ≥0) • L)
    nlinarith
  exact dist_eq_zero.1 h0

private theorem stepIdentityStepBoundGe {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : StepCondition u (R / t)) : (t • u).truncate (R : ℝ≥0) = t • u := by
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply L2Filtration.ext
  funext a
  rw [L2Filtration.stepIdentity, L2Filtration.stepBoundInProof (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ ht0Impl, neg_mul, div_mul_cancel₀ _ ht0Impl.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) ht0Impl

private theorem distBound_97 {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : StepCondition u (R / t)) (hud : dist u x ≤ o) :
    dist (BinaryForms.roundedTruncation R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [ArithmeticProofFramework.RadialMetricAction.distIdentity, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have eRImpl : dist ((t • x).truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R (t • x)) ≤ 1 := by
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos ((t • x).truncate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).truncate (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (L2Filtration.lipschitzWithGtLam (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [stepIdentityStepBoundGe ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (BinaryForms.roundedTruncation R (t • x)) ((t • x).truncate (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (BinaryForms.roundedTruncation R (t • x)) ((t • x).truncate (R : ℝ≥0)), dist_comm (t • u) (t • x)]


private theorem distBound_294 (x : w.A.M.F) (t : ℝ≥0) :
    ∃ R' : ℕ, dist (BinaryForms.roundedTruncation R' (t • x)) (t • x) ≤ 2 := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  obtain ⟨n, hn⟩ := ((L2Filtration.tendstoGtDist_2 (t • x)).eventually (gt_mem_nhds one_pos)).exists
  refine ⟨n, ?_⟩
  have eRImpl : dist ((t • x).truncate (n : ℝ≥0)) (BinaryForms.roundedTruncation n (t • x)) ≤ 1 := by
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos ((t • x).truncate (n : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have h3 := dist_triangle (BinaryForms.roundedTruncation n (t • x)) ((t • x).truncate (n : ℝ≥0)) (t • x)
  linarith [dist_comm (BinaryForms.roundedTruncation n (t • x)) ((t • x).truncate (n : ℝ≥0)),
    dist_comm ((t • x).truncate (n : ℝ≥0)) (t • x)]

private theorem sqrtBound_3 {D d hLamEqLamSubmodule e₀ e₁ o t : ℝ} (hD : 0 ≤ D) (hAddBound_16 : 0 ≤ hLamEqLamSubmodule) (he₀ : 0 ≤ e₀) (ho : 0 ≤ o)
    (ht : 0 < t) (hd0Impl : 0 ≤ d) (hd : d ≤ hLamEqLamSubmodule + (e₀ + 4 * o + 16 / t))
    (hsq : D ^ 2 ≤ d ^ 2 + hLamEqLamSubmodule ^ 2 + 2 * e₁ - 2 * hLamEqLamSubmodule ^ 2) :
    D ≤ 100 * (e₀ + √e₁ + √((e₀ + o + 1 / t) * (hLamEqLamSubmodule + 1)) + o + 1 / t) := by
  set b := e₀ + o + 1 / t with hb
  set a := e₀ + 4 * o + 16 / t with ha
  have ht1Impl : 0 < 1 / t := by positivity
  have hb0Impl : 0 < b := by rw [hb]; linarith
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hab : a ≤ 16 * b := by
    rw [ha, hb]
    have : 16 / t = 16 * (1 / t) := by ring
    linarith
  set S1 := √e₁ with hS1
  set S2Impl := √(b * (hLamEqLamSubmodule + 1)) with hS2
  have hPowEqLeTrans_10 : 0 ≤ S1 := Real.sqrt_nonneg _
  have hValueNonneg_28 : 0 ≤ S2Impl := Real.sqrt_nonneg _
  have he1 : e₁ ≤ S1 ^ 2 := by
    rcases le_or_gt 0 e₁ with h | h
    · rw [hS1, Real.sq_sqrt h]
    · nlinarith [sq_nonneg S1]
  have hPowEqBy_242 : S2Impl ^ 2 = b * (hLamEqLamSubmodule + 1) := by
    rw [hS2, Real.sq_sqrt]
    positivity
  have hDistLeLam : d ^ 2 ≤ (hLamEqLamSubmodule + a) ^ 2 := pow_le_pow_left₀ hd0Impl hd 2
  have hD2Impl : D ^ 2 ≤ (100 * (b + S1 + S2Impl)) ^ 2 := by
    have h1 : D ^ 2 ≤ 2 * a * hLamEqLamSubmodule + a ^ 2 + 2 * S1 ^ 2 := by nlinarith
    have h2 : 2 * a * hLamEqLamSubmodule ≤ 32 * (b * hLamEqLamSubmodule) := by nlinarith
    have h3 : a ^ 2 ≤ 256 * b ^ 2 := by nlinarith
    have h4 : b * hLamEqLamSubmodule ≤ S2Impl ^ 2 := by rw [hPowEqBy_242]; nlinarith
    nlinarith [mul_nonneg hb0Impl.le hPowEqLeTrans_10, mul_nonneg hb0Impl.le hValueNonneg_28, mul_nonneg hPowEqLeTrans_10 hValueNonneg_28]
  have hR0Impl : 0 ≤ 100 * (b + S1 + S2Impl) := by positivity
  have hDle : D ≤ 100 * (b + S1 + S2Impl) := by
    by_contra h
    have h' : 100 * (b + S1 + S2Impl) < D := lt_of_not_ge h
    nlinarith
  have hEqImpl : 100 * (e₀ + S1 + S2Impl + o + 1 / t) = 100 * (b + S1 + S2Impl) := by rw [hb]; ring
  rw [hEqImpl]
  exact hDle

theorem distLeAdd_23 (hk : 0 < k) (hν : Function.Injective ν) {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt)
    {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (ξ : Fin k → FamImpl w imageUniv_3) (hOneIdentity_16 : Fin k → FamImpl w Γ) (j : BtImpl × Γ → imageUniv_3)
    (hj : SubmoduleCondition_3 j) {e₀ e₁ o : ℝ} (he₀ : 0 ≤ e₀) (ho : 0 ≤ o) (hξ : ∀ v, CoeffCondition_3 (ξ v) (R / t) o)
    (hValueNeZero_17 : ∀ v, CoeffCondition_3 (hOneIdentity_16 v) (R / t) o) {B : MixedSampleSpace → BtImpl} {X : MixedSampleSpace → Γ} (hBX : IsUniformLocal fun o => (B o, X o))
    (h₀ : ∀ v, dist ((ξ v).Y (fun o => j (B o, X o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B)
      ((hOneIdentity_16 v).Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ≤ e₀)
    (h₁ : conePairing ((aevalEqAlgebraMap hν pt t R ξ).Y fun o => j (B o, X o)) (entropyFiltration w.A.toGaussianGeometry B) ≤ e₁) :
    dist ((aevalEqAlgebraMap hν pt t R ξ).Y (fun o => j (B o, X o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B)
      ((aevalEqAlgebraMap hν pt t R hOneIdentity_16).Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ≤
      100 * (e₀ + √e₁ + √((e₀ + o + 1 / t) * (radius (entropyFiltration w.A.toGaussianGeometry B) + 1)) + o + 1 / t) := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hB, hX, overIndep_2⟩ := indepIff.1 hBX
  have hZImpl : IsUniformLocal fun o => j (B o, X o) := comapGt hj _ hBX
  have hq0Impl : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := hptImpl.1
    rw [e1, e2] at hg
    norm_num at hg
  set F := entropyFiltration w.A.toGaussianGeometry B with hArgIdentity
  set Z : MixedSampleSpace → imageUniv_3 := fun o => j (B o, X o) with spaceInProof_38
  obtain ⟨R', hR'⟩ := distBound_294 F t
  set SubSubalgebraCondition := BinaryForms.roundedTruncation R' (t • F) with supportMonomialZIdentity_2
  set hLNonneg : Fin k → w.A.M.F := fun v => BinaryForms.roundedTruncation R (t • (hOneIdentity_16 v).Y X) with maxInProof_120
  have hL : ∀ v, dist (BinaryForms.roundedTruncation R (t • (ξ v).Y Z)) (t • (ξ v).Y Z) ≤ 2 * (t * o) + 1 := fun v => by
    obtain ⟨u, hu, hud⟩ := hξ v Z hZImpl
    exact distBound_97 ht hu hud
  have hL0Impl : ∀ v, dist (hLNonneg v) (t • (hOneIdentity_16 v).Y X) ≤ 2 * (t * o) + 1 := fun v => by
    obtain ⟨u, hu, hud⟩ := hValueNeZero_17 v X hX
    exact distBound_97 ht hu hud
  have hlab : ∀ v, dist (BinaryForms.roundedTruncation R (t • (ξ v).Y Z)) (SubSubalgebraCondition ⊞₂ hLNonneg v) ≤
      t * (radius F + e₀) + 4 * (t * o) + 4 := by
    intro v
    have a1 : dist ((ξ v).Y Z) (F ⊞₂ (hOneIdentity_16 v).Y X) ≤ radius F + e₀ := by
      have h := dist_triangle ((ξ v).Y Z) ((ξ v).Y Z ⊞₂ F) (F ⊞₂ (hOneIdentity_16 v).Y X)
      rw [distIdentity_4, boxMidIdentityEq F] at h
      rw [boxMidIdentityEq F]
      linarith [h₀ v]
    have a2 : dist (t • (ξ v).Y Z) (t • F ⊞₂ t • (hOneIdentity_16 v).Y X) ≤ t * (radius F + e₀) := by
      rw [← boxIdentity, RadialMetricAction.distIdentity]
      exact mul_le_mul_of_nonneg_left a1 t.2
    have a3 : dist (t • F ⊞₂ t • (hOneIdentity_16 v).Y X) (SubSubalgebraCondition ⊞₂ hLNonneg v) ≤ 2 + (2 * (t * o) + 1) := by
      refine (distBound _ _ _ _).trans ?_
      rw [dist_comm (t • F), dist_comm (t • (hOneIdentity_16 v).Y X)]
      exact add_le_add hR' (hL0Impl v)
    have h4 := dist_triangle4 (BinaryForms.roundedTruncation R (t • (ξ v).Y Z)) (t • (ξ v).Y Z)
      (t • F ⊞₂ t • (hOneIdentity_16 v).Y X) (SubSubalgebraCondition ⊞₂ hLNonneg v)
    linarith [hL v]

  have hsL : ∀ v, BinaryForms.IsIntegerStepWithin (SubSubalgebraCondition ⊞₂ hLNonneg v) (R' + R) := fun v =>
    CeilSubIntCastAntiTheory.supportMonomial_23 (BinaryForms.rangeStepIdentity R' _) (BinaryForms.rangeStepIdentity R _)
  set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with rangePolynomial_2
  set f := (supportMonomialData_2 hν t R ξ Z).saturatedFiltration.fiber q with hfdefImpl
  set pairIdentity := (supportMonomialData_2 hν t R hOneIdentity_16 X).saturatedFiltration.fiber q with pairIdentitySubalgebraMetric_2
  have hSupportMonomialIdentity_15 := BinaryForms.distBound_11 (supportMonomialData_2 hν t R ξ Z)
    (dataInProof hν (fun v => SubSubalgebraCondition ⊞₂ hLNonneg v) (R' + R) hsL) rfl q hq0Impl
  have haddImpl := distLeMul_21 hν hptImpl (A := B) (X := X) hBX (y := fun _ => SubSubalgebraCondition) (y' := hLNonneg)
    (R := R') (R' := R) (fun _ => BinaryForms.rangeStepIdentity R' _) (fun v => BinaryForms.rangeStepIdentity R _) hsL
    (fun _ => submoduleMatrixSupportMonomial (submoduleMatrix_3 hB.1) R' t) (fun v => submoduleMatrixSupportMonomial ((hOneIdentity_16 v).fix X hX) R t)
  have hconst : (dataInProof hν (fun _ => SubSubalgebraCondition) R' (fun _ => BinaryForms.rangeStepIdentity R' _)).saturatedFiltration.fiber q =
      (k : ℝ≥0) • SubSubalgebraCondition := matrixIdentity_798 hν SubSubalgebraCondition R' (BinaryForms.rangeStepIdentity R' _) hq0Impl
  rw [hconst] at haddImpl
  have hsum : ∑ v, dist (BinaryForms.roundedTruncation R (t • (ξ v).Y Z)) (SubSubalgebraCondition ⊞₂ hLNonneg v) ≤
      k * (t * (radius F + e₀) + 4 * (t * o) + 4) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hlab v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have hDistBound_23 : dist f ((dataInProof hν (fun v => SubSubalgebraCondition ⊞₂ hLNonneg v) (R' + R) hsL).saturatedFiltration.fiber q) ≤
      k * (t * (radius F + e₀) + 4 * (t * o) + 4) := le_trans hSupportMonomialIdentity_15 hsum
  have hSLeUniv : dist f ((k : ℝ≥0) • SubSubalgebraCondition ⊞₂ pairIdentity) ≤ k * (t * (radius F + e₀) + 4 * (t * o) + 4) + 10 * k := by
    have h := dist_triangle f ((dataInProof hν (fun v => SubSubalgebraCondition ⊞₂ hLNonneg v) (R' + R) hsL).saturatedFiltration.fiber q)
      ((k : ℝ≥0) • SubSubalgebraCondition ⊞₂ pairIdentity)
    have h' : dist ((dataInProof hν (fun v => SubSubalgebraCondition ⊞₂ hLNonneg v) (R' + R) hsL).saturatedFiltration.fiber q) ((k : ℝ≥0) • SubSubalgebraCondition ⊞₂ pairIdentity) ≤ 10 * k :=
      haddImpl
    linarith

  set s : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hsdef
  set c := (aevalEqAlgebraMap hν pt t R ξ).Y Z with hCEqAdd
  set c0 := (aevalEqAlgebraMap hν pt t R hOneIdentity_16).Y X with matroidInProof_15
  have hc : c = s • f.shiftByNegFirstMoment := rfl
  have hc0 : c0 = s • pairIdentity.shiftByNegFirstMoment := rfl
  have hk' : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
  have hsk : s * (k : ℝ≥0) = t⁻¹ := by
    rw [hsdef, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hk', one_mul]
  have hM : s • ((k : ℝ≥0) • SubSubalgebraCondition ⊞₂ pairIdentity) = t⁻¹ • SubSubalgebraCondition ⊞₂ s • pairIdentity := by
    rw [boxIdentity, smul_smul, hsk]
  have h5 : dist c (t⁻¹ • SubSubalgebraCondition ⊞₂ s • pairIdentity).shiftByNegFirstMoment ≤ s * dist f ((k : ℝ≥0) • SubSubalgebraCondition ⊞₂ pairIdentity) := by
    rw [hc, ← L2Filtration.eqOrNeFieldSimpEq, ← hM]
    refine (L2Filtration.distBound_2 hm _ _).trans ?_
    rw [RadialMetricAction.distIdentity]
  have hCoeffEqPosOfNeZero : c0 = (s • pairIdentity).shift (-(s • pairIdentity).firstMoment) := by
    rw [hc0, ← L2Filtration.eqOrNeFieldSimpEq]
    rfl
  have hctr : (t⁻¹ • SubSubalgebraCondition ⊞₂ s • pairIdentity).shiftByNegFirstMoment = (t⁻¹ • SubSubalgebraCondition ⊞₂ c0).shiftByNegFirstMoment := by
    rw [hCoeffEqPosOfNeZero, boxMidIdentityEq (t⁻¹ • SubSubalgebraCondition) ((s • pairIdentity).shift _), L2Filtration.natAbsIdentity_2, L2Filtration.natAbsIdentity_6 hm,
      boxMidIdentityEq (t⁻¹ • SubSubalgebraCondition) (s • pairIdentity)]
  have hZMod_7 : (c0 ⊞₂ F).firstMoment = 0 := by
    rw [L2Filtration.addIdentity, (aevalEqAlgebraMap hν pt t R hOneIdentity_16).mean X hX, hArgIdentity, PiCommSMulCommClassTheory.valueEqZero_365 _ hB.1]
    ring
  have hT : (c0 ⊞₂ F).shiftByNegFirstMoment = c0 ⊞₂ F := by
    have h := ResidueGeometry.TranscendentalAevalCondition.distIdentity_7 hm (c0 ⊞₂ F)
    rw [hZMod_7, abs_zero] at h
    exact dist_eq_zero.1 h
  have logHeightInProof_9 : dist (t⁻¹ • SubSubalgebraCondition) F ≤ 2 / t := by
    have hF' : F = t⁻¹ • (t • F) := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [hF', RadialMetricAction.distIdentity]
    calc ((t⁻¹ : ℝ≥0) : ℝ) * dist SubSubalgebraCondition (t • F) ≤ ((t⁻¹ : ℝ≥0) : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left hR' (by positivity)
      _ = 2 / t := by push_cast; ring
  have h6Impl : dist (t⁻¹ • SubSubalgebraCondition ⊞₂ s • pairIdentity).shiftByNegFirstMoment (c0 ⊞₂ F) ≤ 2 / t := by
    rw [hctr, ← hT, boxMidIdentityEq c0 F]
    refine (L2Filtration.distBound_2 hm _ _).trans ?_
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact logHeightInProof_9
  have hcTImpl : dist c (c0 ⊞₂ F) ≤ radius F + (e₀ + 4 * o + 16 / t) := by
    have h7 : (s : ℝ) * dist f ((k : ℝ≥0) • SubSubalgebraCondition ⊞₂ pairIdentity) ≤ radius F + e₀ + 4 * o + 14 / t := by
      calc (s : ℝ) * dist f ((k : ℝ≥0) • SubSubalgebraCondition ⊞₂ pairIdentity)
          ≤ (s : ℝ) * (k * (t * (radius F + e₀) + 4 * (t * o) + 4) + 10 * k) :=
            mul_le_mul_of_nonneg_left hSLeUniv s.2
        _ = radius F + e₀ + 4 * o + 14 / t := by
            rw [hsdef]
            push_cast
            field_simp
            ring
    have expInProof_148 : (16 : ℝ) / t = 14 / t + 2 / t := by ring
    linarith [dist_triangle c (t⁻¹ • SubSubalgebraCondition ⊞₂ s • pairIdentity).shiftByNegFirstMoment (c0 ⊞₂ F)]
  have hMatrixIdentity_6 : conePairing c0 F = 0 := (matrixIdentity_19 overIndep_2.symm ((aevalEqAlgebraMap hν pt t R hOneIdentity_16).fix X hX)).2
  have hMatrixEqBy_44 : radius F ^ 2 ≤ conePairing (c0 ⊞₂ F) F := by
    have h := matrixBound F c0 F
    rw [matrixIdentity F c0, hMatrixIdentity_6, matrixEqPow, matrixIdentity F (c0 ⊞₂ F)] at h
    linarith
  have hcone := distBound_305 (c0 ⊞₂ F) c F
  rw [dist_comm]
  exact sqrtBound_3 (D := dist (c0 ⊞₂ F) (c ⊞₂ F)) (d := dist (c0 ⊞₂ F) c) dist_nonneg (valueNonneg F)
    he₀ ho ht0Impl dist_nonneg (by rw [dist_comm]; exact hcTImpl) (by linarith)

end ArtinLSeries.ResidueFamilyEstimates
