module
public import P.GaloisPrimeEstimates.DepthProfiles.IocLeMvPolynomial

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework MeasureTheory

theorem infinitePlaceLeLog {σ : Type} [Fintype σ] {g : TendstoFinsetSumCondition} {L : ℕ} (finiteTypeEqSpec : σ → TowerConstantsImpl g L) (iA tA : σ → ℕ)
    (hK : g.K ≤ 2 * L) (hL : ∀ α, L ≤ iA α ∧ iA α ≤ tA α ∧ tA α ≤ g.K)
    (h1 : ∀ α i, iA α ≤ i → i < tA α → (finiteTypeEqSpec α).finiteTypeEqSpec i = 1) (h0 : ∀ α i, tA α ≤ i → (finiteTypeEqSpec α).finiteTypeEqSpec i = 0)
    {r : σ → ℝ} {F : σ → ℝ → ℝ} {m c M j₀ vr w a infinitePlaceInProof B top ϑ : ℝ}
    (hD : ∀ α, TopRLeMonotoneOnDepthData (r α) (finiteTypeEqSpec α).n (F α) (finiteTypeEqSpec α).rangeIndicator m c M j₀ vr a top)
    (hVrEqExp : vr = Real.exp (L * g.η)) (hMulLeAdd : j₀ = g.β * vr) (hH : ∀ α, r α * a = g.β * Real.exp (tA α * g.η))
    (hw : 0 < w) (hm : 0 < m) (ha : a = m ^ 2 * w) (hInfinitePlaceNonneg : 0 ≤ infinitePlaceInProof) (hInfinitePlaceLeOne : infinitePlaceInProof * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * infinitePlaceInProof * regularizedInv (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * (finiteTypeEqSpec α).rangeIndicator (r α * μ) ≤
      (∑ α, r α) * infinitePlaceInProof * regularizedInv (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * ((finiteTypeEqSpec α).n : ℝ) ≤ 4 * (∑ α, r α) * infinitePlaceInProof + Fintype.card σ * B)
    (Ps : Finset Nat.Primes) (hP : ∀ P ∈ Ps, ∀ α, 4 * (r α * a) / (P : ℕ) ≤ g.β * Real.exp (iA α * g.η))
    (hValuePos_4 : 0 ≤ ϑ) (s : σ → Nat.Primes → ℝ)
    (hs : ∀ α, ∀ P ∈ Ps, s α P = depth (F α) (finiteTypeEqSpec α).rangeIndicator j₀ vr (r α * a / (P : ℕ)) ∨
      (s α P = 0 ∧ depth (F α) (finiteTypeEqSpec α).rangeIndicator j₀ vr (r α * a / (P : ℕ)) ≤ ϑ)) :
    (∑ α, r α) * infinitePlaceInProof * a * ∑ P ∈ Ps, Real.log (P : ℕ) *
        (regularizedLog (m ^ 2 / (P : ℕ)) / m ^ 2 -
          regularizedLog (vr * m ^ 2 / (P : ℕ)) / (vr * m ^ 2)) -
      ∑ P ∈ Ps, Real.log (P : ℕ) * (∑ α, (4 * (finiteTypeEqSpec α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η)) +
        Fintype.card σ * (2 * B + 100) * a / (P : ℕ)) ≤
    ∑ P ∈ Ps, Real.log (P : ℕ) * ∑ α, ((g.leRfl (iA α) (tA α)).mvPolynomialInProof_4 (r α * a) (s α P) (P : ℕ) +
      ((finiteTypeEqSpec α).cardBoundLeRfl (iA α)).mvPolynomialInProof_4 (g.β * Real.exp (iA α * g.η)) (s α P) (P : ℕ) -
      s α P * Real.log (P : ℕ)) := by
  have hper : ∀ P ∈ Ps, (∑ α, r α) * infinitePlaceInProof * a *
        (regularizedLog (m ^ 2 / (P : ℕ)) / m ^ 2 -
          regularizedLog (vr * m ^ 2 / (P : ℕ)) / (vr * m ^ 2)) -
      ((∑ α, (4 * (finiteTypeEqSpec α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η))) +
        Fintype.card σ * (2 * B + 100) * a / (P : ℕ)) ≤
      ∑ α, ((g.leRfl (iA α) (tA α)).mvPolynomialInProof_4 (r α * a) (s α P) (P : ℕ) +
        ((finiteTypeEqSpec α).cardBoundLeRfl (iA α)).mvPolynomialInProof_4 (g.β * Real.exp (iA α * g.η)) (s α P) (P : ℕ) -
        s α P * Real.log (P : ℕ)) := by
    intro P hPs
    have hP2 : 2 ≤ (P : ℕ) := P.2.two_le
    have hPosOfMulPosRightIdentity : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (show 0 < (P : ℕ) by omega)
    have hI := infinitePlaceLeIoc (n := fun α => ((finiteTypeEqSpec α).n : ℝ)) (t := fun α => (finiteTypeEqSpec α).rangeIndicator)
      hD hw hm ha hInfinitePlaceNonneg hInfinitePlaceLeOne hB hF ht hn hPosOfMulPosRightIdentity
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun α _ => iocLeMvPolynomial (finiteTypeEqSpec α) hK (hL α).1 (hL α).2.1
      (hL α).2.2 (h1 α) (h0 α) (hD α) hVrEqExp hMulLeAdd (hH α) hP2 (hP P hPs α) hValuePos_4 (hs α P hPs))
    have hsplit : ∀ (f x : σ → ℝ), ∑ α, (f α - x α) = ∑ α, f α - ∑ α, x α :=
      fun f x => Finset.sum_sub_distrib _ _
    have key : ∑ α, ((∫ μ in Set.Ioc 0 (r α * a / (P : ℕ)), depth (F α) (finiteTypeEqSpec α).rangeIndicator j₀ vr μ / μ) -
          4 * (finiteTypeEqSpec α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) - ϑ * Real.log (r α * a / g.β) -
          4 * g.η * s α P * (g.K * g.η)) =
        ∑ α, (∫ μ in Set.Ioc 0 (r α * a / (P : ℕ)), depth (F α) (finiteTypeEqSpec α).rangeIndicator j₀ vr μ / μ) -
          ∑ α, (4 * (finiteTypeEqSpec α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η)) := by
      rw [← hsplit]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring
    linarith
  have hmainImpl := Finset.sum_le_sum (fun P hPs => mul_le_mul_of_nonneg_left (hper P hPs)
    (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le : (1 : ℝ) ≤ ((P : ℕ) : ℝ))))
  refine le_trans (le_of_eq ?_) hmainImpl
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  ring

end ZeroFreeHalfPlane
