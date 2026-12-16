module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueGeometry.FiltrationSystems.WittVectorLow
public import P.WittLinearExtension.ProjectiveLineCones.ConeRevCone2
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.ProjectiveLineCones.ConeRevCone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def coneRevCone_2 (U : Set ℝ) (a : FinSignTypeAttributeData r) (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then coneRev S n (coneInProof_6 r n (gam U)) Z (ℓ v) else coneRev S n a Z (ℓ v)

open Classical in
theorem insertEqCard (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hZImpl : IsUniformLocal Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ windowRange p) {lam : ℝ≥0} (gam_15 : SubringLamCondition p (gam U) lam) {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a)
    (haI : CastSuccSuccCondition p a) (hagImpl : CastSuccSuccCondition_2 p (fun μ => μ.toNNReal) a) (haU : ∀ i j, ∀ μ ∉ U, a i j μ = 0)
    {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∉ K)
    (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (hℓ : ∀ v, (ℓ v).idealInclusion p = v) (s : OnePoint (ZMod p)) :
    fibZMod p (insert v₁ (insert v₂ K)) (coneRevCone_2 S U a Z v₁ v₂ ℓ) s =
      (K.card : ℝ≥0) • coneRev S n a Z (ℓ s) ⊞₂ coneAevalIdentity S n (submoduleInProof_86 r n (gam U)) Z 0 := by
  set A := coneRev S n a Z (ℓ s) with hA
  set V := coneAevalIdentity S n (submoduleInProof_86 r n (gam U)) Z 0 with hV
  set κ : ℝ≥0 := (K.card : ℝ≥0) with hκ
  have hNNRealIdentity_3 : (κ : ℝ) = K.card := by simp [hκ]
  have sqrtLog_7 : ∀ u : SpecAlgebraicClosureCarrier, radius (coneRev S n a Z u) = radius A := by
    intro u
    have h1 := matrixIdentity_32 S ha ha hZImpl u
    have h2 := matrixIdentity_32 S ha ha hZImpl (ℓ s)
    rw [matrixEqPow] at h1 h2
    exact (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).mp (h1.trans h2.symm)
  have hm₁ : v₁ ∉ insert v₂ K := by simp [h₁₂, h₁]
  have hd : dist (fibZMod p (insert v₁ (insert v₂ K)) (coneRevCone_2 S U a Z v₁ v₂ ℓ) s) V ≤ (κ : ℝ) * radius A := by
    have hP := NsmulLeNsmulLeftMeasurableSetTheory.insertEqSubmodule S hW hn hZImpl hUo hUI gam_15 h₁₂ h₁ h₂ ℓ hℓ s
    rw [← hV] at hP
    rw [← hP]
    refine (ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory.distBound_33 _ _).trans ?_
    rw [Finset.sum_insert hm₁, Finset.sum_insert h₂]
    have e1 : dist (coneRevCone_2 S U a Z v₁ v₂ ℓ v₁) (NsmulLeNsmulLeftMeasurableSetTheory.coneRevCone S U Z v₁ v₂ ℓ v₁) = 0 := by
      simp [coneRevCone_2, NsmulLeNsmulLeftMeasurableSetTheory.coneRevCone]
    have e2 : dist (coneRevCone_2 S U a Z v₁ v₂ ℓ v₂) (NsmulLeNsmulLeftMeasurableSetTheory.coneRevCone S U Z v₁ v₂ ℓ v₂) = 0 := by
      simp [coneRevCone_2, NsmulLeNsmulLeftMeasurableSetTheory.coneRevCone]
    have e3Impl : ∑ v ∈ K, dist (coneRevCone_2 S U a Z v₁ v₂ ℓ v) (NsmulLeNsmulLeftMeasurableSetTheory.coneRevCone S U Z v₁ v₂ ℓ v) =
        ∑ _v ∈ K, radius A := by
      refine Finset.sum_congr rfl fun v hvImpl => ?_
      have hv1 : v ≠ v₁ := fun e => h₁ (e ▸ hvImpl)
      have hv2Impl : v ≠ v₂ := fun e => h₂ (e ▸ hvImpl)
      simp only [coneRevCone_2, NsmulLeNsmulLeftMeasurableSetTheory.coneRevCone, hv1, hv2Impl, or_self, if_false]
      exact sqrtLog_7 (ℓ v)
    rw [e1, e2, e3Impl, Finset.sum_const, nsmul_eq_mul, hNNRealIdentity_3]
    simp
  have hlowImpl : (K.card : ℝ) * radius A ^ 2 + conePairing V A ≤
      conePairing (fibZMod p (insert v₁ (insert v₂ K)) (coneRevCone_2 S U a Z v₁ v₂ ℓ) s) A :=
    NsmulLeNsmulLeftMeasurableSetTheory.cardLeMatrix_14 S hW hn hZImpl hUo hUI gam_15 ha haI hagImpl haU h₁₂ h₁ h₂ ℓ hℓ s
  set h := fibZMod p (insert v₁ (insert v₂ K)) (coneRevCone_2 S U a Z v₁ v₂ ℓ) s with hh
  have hMatrixEqBy : (κ : ℝ) * conePairing h A + conePairing h V ≤ conePairing h (κ • A ⊞₂ V) := by
    have h1 := RadialMetricAction.matrixBound h (κ • A) V
    have e : conePairing h (κ • A) = κ * conePairing h A := by
      have h2 := RadialMetricAction.matrixIdentity_9 1 κ h A
      rwa [one_smul, NNReal.coe_one, one_mul] at h2
    linarith
  have hstrictImpl : conePairing (κ • A) V = κ * conePairing A V := by
    have h2 := RadialMetricAction.matrixIdentity_9 κ 1 A V
    rwa [one_smul, NNReal.coe_one, mul_one] at h2
  have hDistEqPowLePowLeft_2 : dist h V ^ 2 ≤ ((κ : ℝ) * radius A) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  rw [RadialMetricAction.integrableOnEqIoi] at hDistEqPowLePowLeft_2
  have hc := RadialMetricAction.matrixIdentity V A
  have hValueNonneg_22 : (0 : ℝ) ≤ κ := κ.2
  have hmul := mul_le_mul_of_nonneg_left hlowImpl hValueNonneg_22
  have hsq : dist h (κ • A ⊞₂ V) ^ 2 ≤ 0 := by
    rw [RadialMetricAction.integrableOnEqIoi, RadialMetricAction.powEqMatrix, RadialMetricAction.valuationIdentity_3, hstrictImpl]
    rw [hNNRealIdentity_3] at hMatrixEqBy hDistEqPowLePowLeft_2 hmul ⊢
    nlinarith
  have hle : dist h (κ • A ⊞₂ V) ≤ 0 := by nlinarith [dist_nonneg (x := h) (y := κ • A ⊞₂ V)]
  exact dist_le_zero.mp hle

end ArtinLSeries.ProjectiveLineCones
