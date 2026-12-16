module
public import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.ZModAdjoinMembership
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData)

theorem distLeSqrt_2 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {powIdentityMembership : ℕ} [NeZero powIdentityMembership] (adjoinMembership : σ → ℕ)
    [∀ α, NeZero (adjoinMembership α)] (hdivImpl : ∀ α, adjoinMembership α ∣ powIdentityMembership) (Ω : σ → ℕ)
    (submoduleZMod_130 : ∀ α, (MixedSampleSpace → ZMod (adjoinMembership α)) → w.A.M.F) (submoduleZMod_148 S : σ → (MixedSampleSpace → ZMod powIdentityMembership) → w.A.M.F)
    (hMulEqTrace : ∀ α X, IsUniformLocal X → IsFixedByStabilizer X (submoduleZMod_130 α X) ∧ (submoduleZMod_130 α X).firstMoment = 0)
    (hSubmoduleDepMembership : ∀ α X, IsUniformLocal X → IsFixedByStabilizer X (submoduleZMod_148 α X) ∧ (submoduleZMod_148 α X).firstMoment = 0)
    (hS : ∀ α X, IsUniformLocal X → IsFixedByStabilizer X (S α X) ∧ (S α X).firstMoment = 0) (r : ℝ≥0) {ρ : ℝ}
    (submoduleZMod_127 : ∀ α (X : MixedSampleSpace → ZMod powIdentityMembership), IsUniformLocal X →
      dist ((submoduleZMod_130 α (submoduleZMod_67 (adjoinMembership α) X) ⊞₂ r • entropyFiltration w.A.toGaussianGeometry (fun ω => (X ω).val / Ω α)) ⊞₂
          (submoduleZMod_148 α X ⊞₂ r • entropyFiltration w.A.toGaussianGeometry (fun ω => (X ω).val / Ω α)))
        (S α X ⊞₂ (2 * r) • entropyFiltration w.A.toGaussianGeometry (fun ω => (X ω).val / Ω α)) ≤ ρ)
    (L : σ × Fin N → MixedSampleSpace → ZMod powIdentityMembership) (hL : IsUniformLocal fun ω k => L k ω) :
    dist ((boxSum Finset.univ (fun k : σ × Fin N => submoduleZMod_130 k.1 (submoduleZMod_67 (adjoinMembership k.1) (L k))) ⊞₂
          r • entropyFiltration w.A.toGaussianGeometry (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)) ⊞₂
        (boxSum Finset.univ (fun k : σ × Fin N => submoduleZMod_148 k.1 (L k)) ⊞₂
          r • entropyFiltration w.A.toGaussianGeometry (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)))
      (boxSum Finset.univ (fun k : σ × Fin N => S k.1 (L k)) ⊞₂
          (2 * r) • entropyFiltration w.A.toGaussianGeometry (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)) ≤
      ρ * Real.sqrt (Fintype.card σ * N) := by
  classical
  obtain ⟨hValueNonneg_33, isIntegralInProof_182⟩ := iffCardSubmoduleIndep.1 hL
  haveI hvImpl : ∀ k : σ × Fin N, NeZero (powIdentityMembership / adjoinMembership k.1) := fun k =>
    ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne powIdentityMembership)) (hdivImpl k.1))
      (Nat.pos_of_ne_zero (NeZero.ne (adjoinMembership k.1)))).ne'⟩
  have hPowIdentity_9 := (iffCardSubmoduleIndep.1 (submoduleZModGt_7 (fun k : σ × Fin N => adjoinMembership k.1) (fun k => powIdentityMembership / adjoinMembership k.1)
    (fun k => Nat.mul_div_cancel' (hdivImpl k.1)) L hL)).1
  have absoluteValueInProof_14 : ∀ k : σ × Fin N, IsUniformLocal (submoduleZMod_67 (adjoinMembership k.1) (L k)) := fun k =>
    ExportDependsOnTheory.submoduleSubmoduleHA (hPowIdentity_9 k)
  have locInProof_65 : ∀ k : σ × Fin N, Loc (fun ω => (L k ω).val / Ω k.1) := fun k => (isIntegralInProof_182.1 k).comp (fun x : ZMod powIdentityMembership => x.val / Ω k.1)
  have hHcone_2 : ∀ k : σ × Fin N, IsDeterminedBy (fun ω => (L k ω).val / Ω k.1) (L k) := fun k ω ω' h => by
    simp only [h]
  have hLinearIndependentEqBy_5 : MutuallyIndependent fun k : σ × Fin N => fun ω => (L k ω).val / Ω k.1 := LocSubmoduleCondition.locLoc isIntegralInProof_182 hHcone_2
  have hFV : entropyFiltration w.A.toGaussianGeometry (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1) =
      boxSum Finset.univ (fun k : σ × Fin N => entropyFiltration w.A.toGaussianGeometry (fun ω => (L k ω).val / Ω k.1)) :=
    (spanIdentity_11 w.A hLinearIndependentEqBy_5 locInProof_65).symm
  have hcf : ∀ k : σ × Fin N, IsDeterminedBy (submoduleZMod_67 (adjoinMembership k.1) (L k)) (L k) := fun k ω ω' h => by
    simp only [submoduleZMod_67, h]
  have ha : ∀ k : σ × Fin N, IsFixedByStabilizer (L k) (submoduleZMod_130 k.1 (submoduleZMod_67 (adjoinMembership k.1) (L k))) ∧
      (submoduleZMod_130 k.1 (submoduleZMod_67 (adjoinMembership k.1) (L k))).firstMoment = 0 := fun k =>
    ⟨((hMulEqTrace k.1 _ (absoluteValueInProof_14 k)).1).mono (hcf k), (hMulEqTrace k.1 _ (absoluteValueInProof_14 k)).2⟩
  have hb : ∀ k : σ × Fin N, IsFixedByStabilizer (L k) (submoduleZMod_148 k.1 (L k)) ∧ (submoduleZMod_148 k.1 (L k)).firstMoment = 0 := fun k => hSubmoduleDepMembership k.1 _ (hValueNonneg_33 k)
  have hs : ∀ k : σ × Fin N, IsFixedByStabilizer (L k) (S k.1 (L k)) ∧ (S k.1 (L k)).firstMoment = 0 := fun k => hS k.1 _ (hValueNonneg_33 k)
  have hf : ∀ k : σ × Fin N, IsFixedByStabilizer (L k) (entropyFiltration w.A.toGaussianGeometry (fun ω => (L k ω).val / Ω k.1)) ∧
      (entropyFiltration w.A.toGaussianGeometry (fun ω => (L k ω).val / Ω k.1)).firstMoment = 0 := fun k =>
    ⟨(submoduleMatrix_3 (W := w.A.toGaussianGeometry) (locInProof_65 k)).mono (hHcone_2 k), valueEqZero_44 _ (locInProof_65 k)⟩
  rw [hFV, spanIdentity_83 w.A isIntegralInProof_182 _ _ _ ha hb hf r, spanIdentity_49 w.A isIntegralInProof_182 _ _ hs hf r]
  have hcone : ∀ k : σ × Fin N, SmulBoxSpanDisjointUnionRightData (submoduleMatrix_14 w.A (L k)) := fun k => submoduleMatrix_19 w.A (L k)
  have hx : ∀ k : σ × Fin N, ((submoduleZMod_130 k.1 (submoduleZMod_67 (adjoinMembership k.1) (L k)) ⊞₂
      r • entropyFiltration w.A.toGaussianGeometry (fun ω => (L k ω).val / Ω k.1)) ⊞₂
      (submoduleZMod_148 k.1 (L k) ⊞₂ r • entropyFiltration w.A.toGaussianGeometry (fun ω => (L k ω).val / Ω k.1))) ∈ submoduleMatrix_14 w.A (L k) := fun k =>
    (hcone k).box _ ((hcone k).box _ (ha k) _ ((hcone k).smul r _ (hf k)))
      _ ((hcone k).box _ (hb k) _ ((hcone k).smul r _ (hf k)))
  have hx' : ∀ k : σ × Fin N, (S k.1 (L k) ⊞₂ (2 * r) • entropyFiltration w.A.toGaussianGeometry (fun ω => (L k ω).val / Ω k.1)) ∈
      submoduleMatrix_14 w.A (L k) := fun k => (hcone k).box _ (hs k) _ ((hcone k).smul _ _ (hf k))
  have hsq := distIdentity_25 w.A isIntegralInProof_182 _ _ hx hx'
  have hk : ∀ k : σ × Fin N, dist ((submoduleZMod_130 k.1 (submoduleZMod_67 (adjoinMembership k.1) (L k)) ⊞₂
      r • entropyFiltration w.A.toGaussianGeometry (fun ω => (L k ω).val / Ω k.1)) ⊞₂
      (submoduleZMod_148 k.1 (L k) ⊞₂ r • entropyFiltration w.A.toGaussianGeometry (fun ω => (L k ω).val / Ω k.1)))
      (S k.1 (L k) ⊞₂ (2 * r) • entropyFiltration w.A.toGaussianGeometry (fun ω => (L k ω).val / Ω k.1)) ≤ ρ := fun k =>
    submoduleZMod_127 k.1 (L k) (hValueNonneg_33 k)
  have hcard : (Fintype.card (σ × Fin N) : ℝ) = Fintype.card σ * N := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [← hcard]
  rcases isEmpty_or_nonempty (σ × Fin N) with he | hNeInProof
  · have : dist (boxSum Finset.univ fun k : σ × Fin N => ((submoduleZMod_130 k.1 (submoduleZMod_67 (adjoinMembership k.1) (L k)) ⊞₂
        r • entropyFiltration w.A.toGaussianGeometry (fun ω => (L k ω).val / Ω k.1)) ⊞₂
        (submoduleZMod_148 k.1 (L k) ⊞₂ r • entropyFiltration w.A.toGaussianGeometry (fun ω => (L k ω).val / Ω k.1))))
        (boxSum Finset.univ fun k : σ × Fin N =>
          S k.1 (L k) ⊞₂ (2 * r) • entropyFiltration w.A.toGaussianGeometry (fun ω => (L k ω).val / Ω k.1)) ^ 2 = 0 := by
      rw [hsq]; simp
    have h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    rw [h0]; simp
  · obtain ⟨k₀⟩ := hNeInProof
    have hρ : 0 ≤ ρ := le_trans dist_nonneg (hk k₀)
    have hle : ∑ k : σ × Fin N, dist ((submoduleZMod_130 k.1 (submoduleZMod_67 (adjoinMembership k.1) (L k)) ⊞₂
        r • entropyFiltration w.A.toGaussianGeometry (fun ω => (L k ω).val / Ω k.1)) ⊞₂
        (submoduleZMod_148 k.1 (L k) ⊞₂ r • entropyFiltration w.A.toGaussianGeometry (fun ω => (L k ω).val / Ω k.1)))
        (S k.1 (L k) ⊞₂ (2 * r) • entropyFiltration w.A.toGaussianGeometry (fun ω => (L k ω).val / Ω k.1)) ^ 2 ≤
        Fintype.card (σ × Fin N) * ρ ^ 2 := by
      calc _ ≤ ∑ _k : σ × Fin N, ρ ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2
        _ = _ := by simp
    rw [← hsq] at hle
    rw [mul_comm ρ]
    calc _ = Real.sqrt (dist _ _ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (Fintype.card (σ × Fin N) * ρ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (Fintype.card (σ × Fin N)) * ρ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ]

end ZeroFreeHalfPlane
