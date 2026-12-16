module
public import P.LogMeasureWeights.WeightFamilyBounds.GamLeCard
public import P.PrimeDigitModels.StableGLModPrimePower.LabDist
public import P.PrimeDigitModels.GoodRuleTowers.GoodRuleTower
public import P.PrimeDigitModels.GoodRuleTowers.EqvZMod
public import P.PrimeDigitModels.StableGLModPrimePower.MaMc

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime]

theorem polynomialIdentityIdentity_19 {n j : ℕ} (hj : j ≤ n) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    lowDigits p j ∘ onePointZMod E₁ E₂ v = onePointZMod (lowDigits p j ∘ E₁) (lowDigits p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    funext ω
    simp only [Function.comp, onePointZMod]
    rw [polynomialIdentityIdentity_2 hj, polynomialIdentityIdentity hj]
    congr 2
    unfold lowDigits
    rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]

theorem polynomialIdentityIdentity_17 {n j : ℕ} (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    lowDigits p j ∘ onePointZMod_2 E₁ E₂ v = onePointZMod_2 (p := p) (lowDigits p j ∘ E₁) (lowDigits p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => rfl

theorem measurableEqZero {η l : ℝ} (hIcoInclusion : window η l ⊆ windowRange p) :
    Measurable ((lo η l).toNNReal • windowIndicator η l) ∧ (∀ μ, ((lo η l).toNNReal • windowIndicator η l) μ ≤ (lo η l).toNNReal) ∧
      ∀ μ ∉ windowRange p, ((lo η l).toNNReal • windowIndicator η l) μ = 0 := by
  refine ⟨(measurable_const.indicator measurableSet_Ioo).const_smul _, fun μ => ?_, fun μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, windowIndicator]
    by_cases h : μ ∈ window η l
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · have : μ ∉ window η l := fun h => hμ (hIcoInclusion h)
    simp [windowIndicator, Set.indicator_of_notMem this]

variable {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

theorem toNNRealIdentity_12 {η l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l) (hIcoInclusion : window η l ⊆ windowRange p) (L : GoodRuleTower D η l) {m : ℕ}
    (hm : m < n) (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    labSpanRange S n (coneInProof_2 (m + 1) ((lo η l).toNNReal • windowIndicator η l)) (coneInProof_2 m ((lo η l).toNNReal • windowIndicator η l)) E₁ E₂ v =
      (lo η l).toNNReal • lab (L.G (m + 1)) ((L.G m).up (m + 1)) (lowDigits p (m + 1) ∘ E₁) (lowDigits p (m + 1) ∘ E₂) v := by
  obtain ⟨hmeas, hbdImpl, hvan⟩ := measurableEqZero hIcoInclusion
  have hU := (zModInfty (p := p) hE v).1
  have h1 : IsUniformLocal (onePointZMod E₁ E₂ v) := IsUniformLocal.computableGt hU
  have h2 : IsUniformLocal (onePointZMod_2 E₁ E₂ v) := IsUniformLocal.snd hU
  unfold labSpanRange lab
  rw [spanRangeIdentity_9 S hmeas ⟨_, hbdImpl⟩ hm h1, spanRangeIdentity_9 S hmeas ⟨_, hbdImpl⟩ hm.le h2, unfoldIndicatorOfMemEq hvan,
    S.powIdentity_10 (filterIndicatorBase hIcoInclusion) _ hm h1, S.powIdentity_10 (filterIndicatorBase hIcoInclusion) _ hm.le h2, boxIdentity]
  congr 2
  · show S.Z (windowIndicator η l) (m + 1) (lowDigits p (m + 1) ∘ onePointZMod E₁ E₂ v) = _
    rw [polynomialIdentityIdentity_19 hm, S.link η l h hIcoInclusion L (m + 1) _ (by rw [← polynomialIdentityIdentity_19 hm]; exact PrimeCharPCondition_3.polynomialIdentity_4 hm h1)]
  · show S.Z (windowIndicator η l) m (lowDigits p m ∘ onePointZMod_2 E₁ E₂ v) = L.G m (lowDigits p m ∘ onePointZMod_2 (lowDigits p (m + 1) ∘ E₁) (lowDigits p (m + 1) ∘ E₂) v)
    rw [S.link η l h hIcoInclusion L m _ (PrimeCharPCondition_3.polynomialIdentity_4 hm.le h2)]
    congr 1
    induction v using OnePoint.rec with
    | infty => funext ω; exact (polynomialIdentityIdentity_5 (Nat.le_succ m) hm _).symm
    | coe s => funext ω; exact (polynomialIdentityIdentity_5 (Nat.le_succ m) hm _).symm

end ZeroFreeHalfPlane.Cone
