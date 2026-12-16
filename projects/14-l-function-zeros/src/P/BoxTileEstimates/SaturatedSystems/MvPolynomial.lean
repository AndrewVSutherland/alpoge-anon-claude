module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.BoxTileEstimates.SaturatedSystems.ZModGtCone
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
import P.ResidueGeometry.ResidueApproximation.ZModInr
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.ChooseMulFactorialMulFactorialTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl

theorem coprimeInProof_7 {P a k : ℕ} (hP : P.Prime) (hk : k ≤ a) (ha : a < P) (n : ℕ) :
    Nat.Coprime (a.choose k) (P ^ n) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hP.coprime_iff_not_dvd]
  intro h
  have hfac : a.choose k ∣ a.factorial :=
    Dvd.intro (k.factorial * (a - k).factorial) (by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk])
  have := (hP.dvd_factorial).1 (h.trans hfac)
  omega

def mvPolynomialInProof_275 (m k : ℕ) : Fin (m + 1) ≃ {a : Fin (m + k + 1) // k ≤ (a : ℕ)} where
  toFun l := ⟨⟨(l : ℕ) + k, by have := l.isLt; omega⟩, by simp⟩
  invFun a := ⟨(a.1 : ℕ) - k, by have := a.1.isLt; omega⟩
  left_inv l := by ext; simp
  right_inv a := by
    apply Subtype.ext
    apply Fin.ext
    have := a.2
    simp only
    omega

theorem submoduleZMod_118 {P : Nat.Primes} {n m k : ℕ} (hP : m + k < (P : ℕ))
    {E : MixedSampleSpace → Unit × Fin (m + k + 1) → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) : IsUniformLocal (submoduleZMod_63 k m E) := by
  have h1 := SysMeasurableSumTheory.addGt_34 hE
  have h2 := zModGt_3 (e := fun (a : Fin (m + k + 1)) ω => E ω ((), a)) h1 fun a => k ≤ (a : ℕ)
  have h3 := ExportDependsOnTheory.submoduleSubmoduleHA h2
  let u : Fin (m + 1) → (ZMod ((P : ℕ) ^ n))ˣ := fun l =>
    ZMod.unitOfCoprime (((l : ℕ) + k).choose k)
      (coprimeInProof_7 P.2 (by omega) (by have := l.isLt; omega) n)
  let e : ({a : Fin (m + k + 1) // k ≤ (a : ℕ)} → ZMod ((P : ℕ) ^ n)) ≃
      (Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) :=
    ((mvPolynomialInProof_275 m k).symm.arrowCongr (Equiv.refl _)).trans
      ((Equiv.piCongrRight fun l : Fin (m + 1) => Units.mulLeft (u l)).trans
        ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl _)))
  have h4 := ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.submoduleIndep h3 e
  convert h4 using 1
  funext o α
  obtain ⟨⟨⟩, l⟩ := α
  have hl : (l : ℕ) + k ≤ m + k := by have := l.isLt; omega
  simp [submoduleZMod_63, IsSaturatedImpl.intermediateFieldGt, hl, e, u, mvPolynomialInProof_275, Equiv.uniqueProd]

theorem zModGtCore {w : ZeroFreeHalfPlane.PairMemDomUpperData} (n : ℕ) (ϖ : ℝ≥0) {r m k : ℕ} (hmkImpl : m + k = r) (g : TendstoFinsetSumCondition) {f : ℕ → ℕ}
    (hfnImpl : ∀ i, f i ≤ n) (P : Nat.Primes) (hP : r < (P : ℕ)) :
    Eqv (fun E : MixedSampleSpace → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n) => coreInProof (w := w) n ϖ m k g f P (submoduleZMod_63 k m E)) := by
  subst hmkImpl
  intro γ E hE
  exact SysMeasurableSumTheory.eqvCore (w := w) n ϖ m k g hfnImpl P γ (submoduleZMod_63 k m E) (submoduleZMod_118 hP hE)

end ArtinLSeries.FullImpl.ChooseMulFactorialMulFactorialTheory
