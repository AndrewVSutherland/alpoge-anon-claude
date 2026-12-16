module
public import P.LogMeasureWeights.ConePointAverages.DistLeCard
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.TowerConstants
import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZMod
import P.GaloisPrimeEstimates.ProjectiveLineWindows.Trans
import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
import P.PrimeDigitModels.GoodRuleTowers.FinsuppEqAdd
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.ResidueConePoints.DigitShiftInvariance.UpdateEqCard

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : MixedSampleSpace → σ → ZMod (p ^ n)}

theorem spanRangeIdentity_30 (hW : IooCondition) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hac : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {k : ℕ} (hk : 3 ≤ k) {u : Fin k → ℤ}
    (hu : Function.Injective fun i => (u i : ZMod p))
    (hd : ∀ m, ∀ μ ∈ windowRange p, a m μ = c m μ ∨ (2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : IsUniformLocal (pairVariables E₁ E₂)) {Δ : Type} {Z : MixedSampleSpace → Δ} (hAlgebraicIndependentGt : Indep (pairVariables E₁ E₂) Z) {y : Fin k → W.M.F}
    (hy : ∀ i, IsFixedByStabilizer Z (y i)) (s : ℤ) :
    hZImpl p u (fun i => (spanRange S n a (fun ω => E₁ ω + (u i : ZMod (p ^ n)) * E₂ ω) ⊞₂ spanRange S n c E₂) ⊞₂ y i) s =
      (k : ℝ≥0) • (spanRange S n (a - toNNRealInProof_6 k a c) (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) ⊞₂
        spanRange S n (c + toNNRealInProof_6 k a c) E₂) ⊞₂ hZImpl p u y s := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hinj := SrcSubMembershipConstSrcData.injectiveGtOnePoint (p := p) hu
  have hcard : (SrcSubMembershipConstSrcData.rangeBound p u).card = k := SrcSubMembershipConstSrcData.onePointIdentity hu
  have hw : ∀ i, y (Function.invFun (fun i => SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (u i)) (SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (u i))) = y i :=
    fun i => by simp only [Function.leftInverse_invFun hinj i]
  have hint : ∀ m, ∀ μ ∈ windowRange p, a (m + 1) μ ≤ c m μ := fun m μ hμ => (hac m μ hμ).2
  rw [SrcSubMembershipConstSrcData.univIdentity_3 (w := fun v => labSpanRange S n a c E₁ E₂ v ⊞₂
    y (Function.invFun (fun i => SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (u i)) v)) (fun i => by rw [hw i, spanRangeIdentity_19 S ha hc hint hE]) s]
  have hk' : 3 ≤ (SrcSubMembershipConstSrcData.rangeBound p u).card := by rw [hcard]; exact hk
  have hd' : ∀ m, ∀ μ ∈ windowRange p, a m μ = c m μ ∨
      (2 * μ / (SrcSubMembershipConstSrcData.rangeBound p u).card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) := by
    rw [hcard]; exact hd
  have hyw : ∀ v ∈ SrcSubMembershipConstSrcData.rangeBound p u, IsFixedByStabilizer Z (y (Function.invFun (fun i => SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (u i)) v)) := by
    intro v hvImpl
    simp only [SrcSubMembershipConstSrcData.rangeBound, Finset.mem_image, Finset.mem_univ, true_and] at hvImpl
    obtain ⟨i, rfl⟩ := hvImpl
    rw [hw i]
    exact hy i
  have hcs := cardIdentity_9 S hW ha hc hac hk' hd' hE hAlgebraicIndependentGt hyw (SrcSubMembershipConstSrcData.existsIdealMvPolynomial p s)
  obtain ⟨ha', hc', hi'⟩ := measurableConditionLeToNNReal (N := SrcSubMembershipConstSrcData.rangeBound p u) hW ha hc hac hk' hd'
  rw [hcard] at hcs ha' hc' hi'
  rw [hcs, ← SrcSubMembershipConstSrcData.univIdentity_3 (w := fun v => y (Function.invFun (fun i => SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (u i)) v)) hw s]
  congr 2
  unfold labSpanRange lab
  rw [spanRangeIdentity_15 S (a - _), spanRangeIdentity_15 S (c + _)]
  change labSpanRange S n (fun m => ZeroFreeHalfPlane.aevalEqRange p (a m - toNNRealInProof_6 k a c m)) (fun m => ZeroFreeHalfPlane.aevalEqRange p (c m + toNNRealInProof_6 k a c m))
    E₁ E₂ (SrcSubMembershipConstSrcData.existsIdealMvPolynomial p s) = _
  rw [spanRangeIdentity_19 S ha' hc' (fun m μ hμ => (hi' m μ hμ).2) hE s, spanRangeIdentity_15 S (a - _), spanRangeIdentity_15 S (c + _)]
  rfl

theorem updateIdentity_21 (hW : IooCondition) (hA : ∀ β, MeasurableCondition n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ windowRange p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) {k : ℕ} (hk : 3 ≤ k) {u : Fin k → ℤ}
    (hu : Function.Injective fun i => (u i : ZMod p))
    (hd : ∀ m, ∀ μ ∈ windowRange p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hF : IsUniformLocal F) {Δ : Type} {Z : MixedSampleSpace → Δ} (hAlgebraicIndependentGt : Indep F Z) {y : Fin k → W.M.F} (hy : ∀ i, IsFixedByStabilizer Z (y i)) (s : ℤ) :
    hZImpl p u (fun i => lNeCard S n A (fun ω => Function.update (F ω) α (F ω α + (u i : ZMod (p ^ n)) * F ω γ)) ⊞₂ y i) s =
      (k : ℝ≥0) • lNeCard S n (Function.update (Function.update A α (A α - toNNRealInProof_6 k (A α) (A γ))) γ
          (A γ + toNNRealInProof_6 k (A α) (A γ))) (fun ω => Function.update (F ω) α (F ω α + (s : ZMod (p ^ n)) * F ω γ)) ⊞₂
        hZImpl p u y s := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hinj := SrcSubMembershipConstSrcData.injectiveGtOnePoint (p := p) hu
  have hcard : (SrcSubMembershipConstSrcData.rangeBound p u).card = k := SrcSubMembershipConstSrcData.onePointIdentity hu
  have hw : ∀ i, y (Function.invFun (fun i => SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (u i)) (SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (u i))) = y i :=
    fun i => by simp only [Function.leftInverse_invFun hinj i]
  have hint : ∀ m, ∀ μ ∈ windowRange p, A α (m + 1) μ ≤ A γ m μ := fun m μ hμ => (hac m μ hμ).2
  rw [SrcSubMembershipConstSrcData.univIdentity_3 (w := fun v => lNeCard S n A (fun ω => Function.update (F ω) α
      (onePointZMod (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y (Function.invFun (fun i => SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (u i)) v))
    (fun i => by rw [hw i, updateIdentity_7 S hA hF hαγ hint]) s]
  have hk' : 3 ≤ (SrcSubMembershipConstSrcData.rangeBound p u).card := by rw [hcard]; exact hk
  have hd' : ∀ m, ∀ μ ∈ windowRange p, A α m μ = A γ m μ ∨
      (2 * μ / (SrcSubMembershipConstSrcData.rangeBound p u).card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ) := by
    rw [hcard]; exact hd
  have hyw : ∀ v ∈ SrcSubMembershipConstSrcData.rangeBound p u, IsFixedByStabilizer Z (y (Function.invFun (fun i => SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (u i)) v)) := by
    intro v hvImpl
    simp only [SrcSubMembershipConstSrcData.rangeBound, Finset.mem_image, Finset.mem_univ, true_and] at hvImpl
    obtain ⟨i, rfl⟩ := hvImpl
    rw [hw i]
    exact hy i
  have hN : ∀ v ∈ SrcSubMembershipConstSrcData.rangeBound p u, v ≠ OnePoint.infty := by
    intro v hvImpl
    simp only [SrcSubMembershipConstSrcData.rangeBound, Finset.mem_image, Finset.mem_univ, true_and] at hvImpl
    obtain ⟨i, rfl⟩ := hvImpl
    exact OnePoint.coe_ne_infty _
  obtain ⟨ha', hc', hi'⟩ := measurableConditionLeToNNReal (N := SrcSubMembershipConstSrcData.rangeBound p u) hW (hA α) (hA γ) hac hk' hd'
  rw [updateEqCard S hW hA hαγ hac hk' hd' hN hF hAlgebraicIndependentGt hyw (s : ZMod p),
    ← SrcSubMembershipConstSrcData.univIdentity_3 (w := fun v => y (Function.invFun (fun i => SrcSubMembershipConstSrcData.existsIdealMvPolynomial p (u i)) v)) hw s]
  rw [hcard] at ha' hc' hi'
  rw [hcard]
  have hB := measurableConditionGt_6 (a' := A α - toNNRealInProof_6 k (A α) (A γ))
    (c' := A γ + toNNRealInProof_6 k (A α) (A γ)) hA hαγ ha' hc'
  congr 2
  rw [updateIdentity_10 S hαγ _ _ (fun ω => Function.update (F ω) α
      (onePointZMod (fun ω' => F ω' α) (fun ω' => F ω' γ) ((s : ZMod p) : OnePoint (ZMod p)) ω)),
    updateIdentity_10 S hαγ _ _ (fun ω => Function.update (F ω) α (F ω α + (s : ZMod (p ^ n)) * F ω γ)),
    updateIdentity_7 S hB hF hαγ (fun m μ hμ => by simpa [Function.update_of_ne hαγ] using (hi' m μ hμ).2) s]

end ZeroFreeHalfPlane.Cone
