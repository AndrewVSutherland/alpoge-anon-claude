module

public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox
public import P.BoxTileEstimates.ShearedBoxEstimates.ZModLeErr
public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.AddMonoidAlgebraCondition
import P.RationalPointApproximation.FamilyOperations.CastFin
import P.GaloisPrimeEstimates.ScaleParameters.DistHS
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.PrimeNeZeroLamSideData

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ]

theorem uIdentity_33 {u : w.A.M.F} {R : ℕ} (hu : StepCondition u (R : ℝ)) :
    u.truncate (R : ℝ≥0) = u := by
  obtain ⟨h1, h2⟩ := hu
  apply L2Filtration.ext
  funext a
  rw [L2Filtration.stepIdentity]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    exact c1
  · rfl
  · symm
    apply h2
    push_cast at c2
    linarith

theorem stepCondition_26 {u : w.A.M.F} {R : ℝ} (hu : StepCondition u R) {t : ℝ≥0} (ht : t ≠ 0) :
    StepCondition (t • u) (t * R) := by
  have ht0Impl : (0 : ℝ) < t := lt_of_le_of_ne t.2 (by exact_mod_cast ht.symm)
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, fun a ha => ?_⟩
  · rw [L2Filtration.stepBoundInProof ht, neg_div, mul_div_cancel_left₀ _ ht0Impl.ne']
    exact h1
  · rw [L2Filtration.stepBoundInProof ht]
    apply h2
    rw [gt_iff_lt, lt_div_iff₀ ht0Impl, mul_comm]
    exact ha

theorem distBound_204 {u x : w.A.M.F} {R : ℕ} (hu : StepCondition u (R : ℝ)) :
    dist x (x.truncate (R : ℝ≥0)) ≤ 2 * dist x u := by
  have h := (L2Filtration.lipschitzWithGtLam (R : ℝ≥0)).dist_le_mul u x
  rw [uIdentity_33 hu] at h
  simp only [NNReal.coe_one, one_mul] at h
  linarith [dist_triangle x u (x.truncate (R : ℝ≥0)), dist_comm x u]

theorem distBound_235 (R : ℕ) (x : w.A.M.F) :
    dist x (BinaryForms.roundedTruncation R x) ≤ dist x (x.truncate (R : ℝ≥0)) + 1 := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have eRImpl : dist (x.truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R x) ≤ 1 := by
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos (x.truncate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  linarith [dist_triangle x (x.truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R x)]

theorem distLeOne (y : FamImpl w Γ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ}
    (hy : CoeffCondition_3 y ((R : ℝ) / t) (t : ℝ)⁻¹) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    dist (t • y.Y X) (BinaryForms.roundedTruncation R (t • y.Y X)) ≤ 3 := by
  obtain ⟨u, hu, hd⟩ := hy X hX
  have ht0Impl : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have htrImpl : (0 : ℝ) < t := lt_of_lt_of_le one_pos (by exact_mod_cast ht)
  have hu' : StepCondition (t • u) (R : ℝ) := by
    have := stepCondition_26 hu ht0Impl
    rwa [mul_div_cancel₀ _ htrImpl.ne'] at this
  have hd' : dist (t • y.Y X) (t • u) ≤ 1 := by
    rw [RadialMetricAction.distIdentity, dist_comm]
    calc (t : ℝ) * dist u (y.Y X) ≤ t * (t : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ htrImpl.ne'
  have h1 := distBound_204 (x := t • y.Y X) hu'
  have h2 := distBound_235 R (t • y.Y X)
  linarith


open ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem dataIdentity_4 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (y : Fin k → w.A.M.F)
    (R : ℕ) (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) (D : BinaryForms.Data w.A.M k) (hD : ∀ u, D.g u = zMod_9 (ν u)) :
    (FamilyOperations.dataInProof hν y R hy).g = D.g := by
  funext u
  rw [hD u]
  simp only [FamilyOperations.dataInProof]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [FamilyOperations.matrixInProof_13, zMod_9, supportMonomialData]

theorem gcdCondition_8 {k : ℕ} {ν : Fin k → ℤ} {s : ℤ} (hs : ∀ u, s ≠ ν u) : FamilyOperations.GcdCondition ν (s, 1) := by
  refine ⟨by simp, fun v => ?_⟩
  simpa [sub_eq_zero] using hs v

theorem distBound_272 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ} (modInProof : IsUniformLocal (pairVariables A X))
    (D₁ : BinaryForms.Data w.A.M k) (hg : ∀ u, D₁.g u = zMod_9 (ν u)) {y y' : Fin k → w.A.M.F} {R R' : ℕ}
    (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) (hy' : ∀ v, BinaryForms.IsIntegerStepWithin (y' v) R') (hA : ∀ v, IsFixedByStabilizer A (y v))
    (hX : ∀ v, IsFixedByStabilizer X (y' v)) :
    dist (D₁.saturatedFiltration.fiber ((s : ℚ), 1)) ((FamilyOperations.dataInProof hν y R hy).saturatedFiltration.fiber ((s : ℚ), 1) ⊞₂
        (FamilyOperations.dataInProof hν y' R' hy').saturatedFiltration.fiber ((s : ℚ), 1)) ≤ 10 * k + ∑ u, dist (D₁.z u) (y u ⊞₂ y' u) := by
  have hs' : ∀ v, BinaryForms.IsIntegerStepWithin (y v ⊞₂ y' v) (R + R') := fun v => (hy v).box (hy' v)
  have h1 := FamilyOperations.distLeMul_21 hν (gcdCondition_8 hs) modInProof hy hy' hs' hA hX
  have h2 := BinaryForms.distBound_11 D₁ (FamilyOperations.dataInProof hν (fun v => y v ⊞₂ y' v) (R + R') hs')
    (dataIdentity_4 hν _ _ hs' D₁ hg).symm ((s : ℚ), 1) (by simp)
  have h3 : ∑ v, dist (D₁.z v) ((FamilyOperations.dataInProof hν (fun v => y v ⊞₂ y' v) (R + R') hs').z v) =
      ∑ u, dist (D₁.z u) (y u ⊞₂ y' u) := rfl
  push_cast at h1
  linarith [dist_triangle (D₁.saturatedFiltration.fiber ((s : ℚ), 1))
    ((FamilyOperations.dataInProof hν (fun v => y v ⊞₂ y' v) (R + R') hs').saturatedFiltration.fiber ((s : ℚ), 1))
    ((FamilyOperations.dataInProof hν y R hy).saturatedFiltration.fiber ((s : ℚ), 1) ⊞₂ (FamilyOperations.dataInProof hν y' R' hy').saturatedFiltration.fiber ((s : ℚ), 1))]

theorem distBound_276 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (s : ℤ)
    (D : BinaryForms.Data w.A.M k) (hg : ∀ u, D.g u = zMod_9 (ν u)) {y : Fin k → w.A.M.F} {R : ℕ}
    (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) :
    dist (D.saturatedFiltration.fiber ((s : ℚ), 1)) ((FamilyOperations.dataInProof hν y R hy).saturatedFiltration.fiber ((s : ℚ), 1)) ≤ ∑ u, dist (D.z u) (y u) :=
  BinaryForms.distBound_11 D (FamilyOperations.dataInProof hν y R hy) (dataIdentity_4 hν _ _ hy D hg).symm ((s : ℚ), 1) (by simp)

theorem famBoxEqZMod {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, FamImpl w (ZMod (Q α)))
    (u : ℤ) (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N) :
    (BoxNeZeroTheory.famBox_4 e J u N).Y (pairVariables B' Z) =
      (famBox e J u).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B' := by
  simp [BoxNeZeroTheory.famBox_4, FamilyOperations.distDistBound, FamilyOperations.comapSubmodule]
  rfl


theorem distLeAdd_61 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, FamImpl w (ZMod (Q α)))
    (u : ℤ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ}
    (hR : FamilyOperations.CoeffCondition_3 (BoxNeZeroTheory.famBox_4 e J u N) ((R : ℝ) / t) (t : ℝ)⁻¹)
    (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N) (hBZ : IsUniformLocal (pairVariables B' Z)) (c y y' : w.A.M.F) {ε δ δ' : ℝ}
    (hε : dist ((famBox e J u).Y (fun o => zMod_2 (B' o) (Z o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B')
      (c ⊞₂ entropyFiltration w.A.toGaussianGeometry B') ≤ ε) (hy : dist (t • c) y ≤ δ)
    (hy' : dist (t • entropyFiltration w.A.toGaussianGeometry B') y' ≤ δ') :
    dist (BinaryForms.roundedTruncation R (t • (BoxNeZeroTheory.famBox_4 e J u N).Y (pairVariables B' Z))) (y ⊞₂ y') ≤ 3 + t * ε + δ + δ' := by
  have h1 := distLeOne (BoxNeZeroTheory.famBox_4 e J u N) ht hR (pairVariables B' Z) hBZ
  rw [dist_comm] at h1
  have h2 : dist (t • (BoxNeZeroTheory.famBox_4 e J u N).Y (pairVariables B' Z)) (t • (c ⊞₂ entropyFiltration w.A.toGaussianGeometry B')) ≤ t * ε := by
    rw [famBoxEqZMod, RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left hε (by positivity)
  have h3 : dist (t • (c ⊞₂ entropyFiltration w.A.toGaussianGeometry B')) (y ⊞₂ y') ≤ δ + δ' := by
    rw [boxIdentity]
    exact (distBound _ _ _ _).trans (add_le_add hy hy')
  linarith [dist_triangle (BinaryForms.roundedTruncation R (t • (BoxNeZeroTheory.famBox_4 e J u N).Y (pairVariables B' Z)))
    (t • (BoxNeZeroTheory.famBox_4 e J u N).Y (pairVariables B' Z)) (t • (c ⊞₂ entropyFiltration w.A.toGaussianGeometry B')),
    dist_triangle (BinaryForms.roundedTruncation R (t • (BoxNeZeroTheory.famBox_4 e J u N).Y (pairVariables B' Z)))
    (t • (c ⊞₂ entropyFiltration w.A.toGaussianGeometry B')) (y ⊞₂ y')]

section NegLeTEqTheory


open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction


theorem matrixBound_253 {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} (hI : Indep Z B) {a b c h F : w.A.M.F}
    (ha0 : a.firstMoment = 0) (hc0 : c.firstMoment = 0) (ha : IsFixedByStabilizer Z a) (hc : IsFixedByStabilizer Z c) (hb : IsFixedByStabilizer B b) (hF : IsFixedByStabilizer B F) {ε : ℝ}
    (hε : dist (h ⊞₂ F) (c ⊞₂ F) ≤ ε) : conePairing (a ⊞₂ b) h ≤ conePairing a c + radius (a ⊞₂ b) * ε := by
  have hN : IsPolarToInvariants a := matrixCondition_4 w.A.prod ha0
  have hNBound_5 : IsPolarToInvariants c := matrixCondition_4 w.A.prod hc0
  have hLogNonnegIdentity_3 : IsPolarToInvariants (a ⊞₂ c) := matrixCondition_4 w.A.prod (by rw [L2Filtration.addIdentity, ha0, hc0, add_zero])
  have h1 := matrixBound (a ⊞₂ b) h F
  have h2 := matrixLeDist_2 (a ⊞₂ b) (h ⊞₂ F) (c ⊞₂ F)
  have h3 := (distIdentity_2 (W := w.A.toGaussianGeometry) hI hN hNBound_5 hLogNonnegIdentity_3 ha hc hb hF).2.1
  have h4 := matrixBound F a b
  have h7 := matrixEqZero_3 (W := w.A.toGaussianGeometry) hI hN ha hF
  rw [matrixIdentity F a, matrixIdentity F b, matrixIdentity F (a ⊞₂ b), h7] at h4
  have h5 := mul_le_mul_of_nonneg_left hε (valueNonneg (a ⊞₂ b))
  have h6Impl := (abs_le.mp h2).2
  linarith

theorem matrixBound_272 {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} (hI : Indep Z B) {a b c h F : w.A.M.F}
    (hc0 : c.firstMoment = 0) (ha : IsFixedByStabilizer Z a.shiftByNegFirstMoment) (hc : IsFixedByStabilizer Z c) (hb : IsFixedByStabilizer B b) (hF : IsFixedByStabilizer B F) {ε : ℝ}
    (hε : dist (h ⊞₂ F) (c ⊞₂ F) ≤ ε) :
    conePairing (a ⊞₂ b) h ≤ conePairing a c + radius (a.shiftByNegFirstMoment ⊞₂ b) * ε + (radius h + radius c) * |a.firstMoment| := by
  have h0 := matrixBound_253 hI (L2Filtration.valueEqZero_13 (subEqOne w.A) a) hc0 ha hc hb hF hε
  have hd : dist a.shiftByNegFirstMoment a = |a.firstMoment| := ResidueGeometry.TranscendentalAevalCondition.distIdentity_7 (subEqOne w.A) a
  have prodMulDistribHprod : dist (a ⊞₂ b) (a.shiftByNegFirstMoment ⊞₂ b) ≤ |a.firstMoment| := by
    have := distBound a b a.shiftByNegFirstMoment b
    rw [dist_self, add_zero, dist_comm a a.shiftByNegFirstMoment, hd] at this
    exact this
  have h1 := matrixLeDist_2 h (a ⊞₂ b) (a.shiftByNegFirstMoment ⊞₂ b)
  have h2 := matrixLeDist_2 c a.shiftByNegFirstMoment a
  rw [matrixIdentity h (a ⊞₂ b), matrixIdentity h (a.shiftByNegFirstMoment ⊞₂ b)] at h1
  rw [matrixIdentity c a.shiftByNegFirstMoment, matrixIdentity c a, hd] at h2
  have h3 := mul_le_mul_of_nonneg_left prodMulDistribHprod (valueNonneg h)
  have h4 := (abs_le.mp h1).2
  have h5 := (abs_le.mp h2).2
  linarith

theorem indepInProof_37 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables B Z)) :
    Indep Z B :=
  (IsUniformLocal.pEqZero h).symm


end NegLeTEqTheory

end ArtinLSeries.PrimeNeZeroLamSideData
