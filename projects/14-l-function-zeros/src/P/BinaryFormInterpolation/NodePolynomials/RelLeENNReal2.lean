module

public import P.BinaryFormInterpolation.NodePolynomials.Delta
public import P.BinaryFormInterpolation.NodePolynomials.RelIdentity
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ResRed
public import P.BinaryFormInterpolation.NodePolynomials.Matrix2
public import P.BinaryFormInterpolation.NodePolynomials.MatrixLeSubmoduleSystem
public import P.BinaryFormInterpolation.NodePolynomials.RelLeENNReal
public import P.BinaryFormInterpolation.NodePolynomials.PadicValIntDistinct

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.OfRealSumOfNonnegNodeTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial NodePrimesTheory
open scoped ENNReal

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem relLeENNReal_9 (ℓ : Nat.Primes) {𝔟 : SaturatedFamily A.M} (hConstBound : 𝔟.HasFiniteDegree) {b i : ℕ}
    (hb : 1 ≤ b) (hbiImpl : b ≤ i) (hi : i ≤ 2 * F.intermediateFieldFrame) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℕ,
      (A.pl ℓ).T.rel (SubmoduleSystem.Sub.pi fun v => A.realize ℓ (𝔟.supportMemIdeal (F.E.g v) b))
          ((A.realize ℓ (𝔟.b e)).map (F.matrixInProof_231 b e) ⊔
            SubmoduleSystem.Sub.pi fun v => (A.realize ℓ (𝔟.supportMemIdeal (F.E.g v) b)).map
              (polyMulMatrix (((F.univErase v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) ≤
        ENNReal.ofReal (𝔟.rank * ((b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ)) +
          ENNReal.ofReal (∑ v, F.padicValIntInProof_3 ℓ v * ZeroFreeHalfPlane.valuationIdentity ℓ 𝔟 (F.node v : ZMod ℓ) b) + ENNReal.ofReal ε := by
  classical
  have hρ : 0 ≤ 𝔟.rank := valueNonneg_36 hConstBound
  have germInProof_15 : ∀ m, 0 ≤ F.padicValIntInProof_3 ℓ m := fun m => by unfold NodeInjInjectiveNodeData.padicValIntInProof_3; positivity
  have hordImpl : ∀ m : Fin k, 0 ≤ ZeroFreeHalfPlane.valuationIdentity ℓ 𝔟 (F.node m : ZMod ℓ) b := fun m => ZeroFreeHalfPlane.vAddIffValuation ℓ hConstBound _ _
  choose f' c hc0 hcvImpl hqf using fun m => padicValIntDistinct F ℓ hbiImpl hi m
  have hk : 0 < k := by have := F.two_le; omega
  have hS0 : 0 < ∑ m, (F.padicValIntInProof_3 ℓ m + 1) :=
    Finset.sum_pos (fun m _ => by linarith [germInProof_15 m]) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨δ, hδ, hSBound_5⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ∑ m, (F.padicValIntInProof_3 ℓ m + 1) = ε :=
    ⟨ε / ∑ m, (F.padicValIntInProof_3 ℓ m + 1), div_pos hε hS0, div_mul_cancel₀ ε hS0.ne'⟩
  have logHeightLeFinrank : ∀ᶠ e' in Filter.atTop, ∀ m : Fin k,
      b * 𝔟.rank - ZeroFreeHalfPlane.valuationIdentity ℓ 𝔟 (F.node m : ZMod ℓ) b - δ < (A.pl ℓ).T.localRank (subInProof_127 F ℓ 𝔟 b e' m) :=
    Filter.eventually_all.2 fun m =>
      (filterGt_6 F ℓ hConstBound b m).eventually (lt_mem_nhds (by linarith))
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.1 logHeightLeFinrank
  have hEE := hE E le_rfl
  refine ⟨E + k * b, ?_⟩
  have hJC : ∀ v, subInProof_130 F ℓ 𝔟 b v ∈ (A.pl ℓ).T.C (Fin b) := fun v => (A.isPure_and_localRank_eq_rank ℓ _).1.1
  have hB : subInProof_133 F ℓ 𝔟 b (E + k * b) ⊔ subInProof_15 F ℓ 𝔟 b i ∈ (A.pl ℓ).T.C (Fin b × Fin k) :=
    ((A.pl ℓ).T.C _).supClosed ((A.pl ℓ).T.map_mem_C _ _ (A.isPure_and_localRank_eq_rank ℓ _).1.1)
      (submoduleSystemMembership_5 _ _ fun v => (A.pl ℓ).T.map_mem_C _ _ (hJC v))
  have hBLeSubmoduleSystem := sup_le (submoduleSystemBound_11 F ℓ 𝔟 b (E + k * b)) (submoduleSystemBound_14 F ℓ 𝔟 b i)
  have hsplit := relBound_67 (A.pl ℓ).T (subInProof_130 F ℓ 𝔟 b) hJC hB hBLeSubmoduleSystem _
    (fun m => matrixLeSubmoduleSystem_2 F ℓ 𝔟 hbiImpl (e' := E) (e := E + k * b) le_rfl m)
  have elimNode : ∀ m : Fin k, (A.pl ℓ).T.rel (subInProof_130 F ℓ 𝔟 b m)
      ((subInProof_127 F ℓ 𝔟 b E m ⊔ (subInProof_130 F ℓ 𝔟 b m).map (polyMulMatrix (univErase_5 F b i m) b b)).map
        (polyMulMatrix (univFilter_17 F b m) b b)) ≤
      ENNReal.ofReal (padicValInt ℓ ((univFilter_17 F b m).coeff 0) * (b * 𝔟.rank)) +
        ENNReal.ofReal (F.padicValIntInProof_3 ℓ m * (ZeroFreeHalfPlane.valuationIdentity ℓ 𝔟 (F.node m : ZMod ℓ) b + δ)) := by
    intro m
    refine (relLeENNReal_10 F ℓ hConstBound m ((A.pl ℓ).T.map_mem_C _ _ (A.isPure_and_localRank_eq_rank ℓ _).1.1)
      (grpOverMonotoneLe F ℓ 𝔟 b E m) (univFilter_17 F b m) (univErase_5 F b i m) (f' m) (coeffNeZero_18 F b m)
      (hc0 m) (hqf m)).trans (add_le_add le_rfl ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hEE m
    have h3 : 0 ≤ ZeroFreeHalfPlane.valuationIdentity ℓ 𝔟 (F.node m : ZMod ℓ) b + δ := by linarith [hordImpl m]
    calc ((padicValInt ℓ (c m) : ℕ) : ℝ) * (b * 𝔟.rank - (A.pl ℓ).T.localRank (subInProof_127 F ℓ 𝔟 b E m))
        ≤ ((padicValInt ℓ (c m) : ℕ) : ℝ) * (ZeroFreeHalfPlane.valuationIdentity ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ F.padicValIntInProof_3 ℓ m * (ZeroFreeHalfPlane.valuationIdentity ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) :=
          mul_le_mul_of_nonneg_right (hcvImpl m) h3
  have hInrMembership : ∑ m, (padicValInt ℓ ((univFilter_17 F b m).coeff 0) : ℝ) * (b * 𝔟.rank) =
      𝔟.rank * ((b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ) := by
    rw [← Finset.sum_mul, padicValIntIdentity_3 F ℓ b]
    ring
  have hsum2 : ∑ m, F.padicValIntInProof_3 ℓ m * (ZeroFreeHalfPlane.valuationIdentity ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) ≤
      (∑ v, F.padicValIntInProof_3 ℓ v * ZeroFreeHalfPlane.valuationIdentity ℓ 𝔟 (F.node v : ZMod ℓ) b) + ε := by
    have hle : δ * ∑ m, F.padicValIntInProof_3 ℓ m ≤ ε := by
      rw [← hSBound_5]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => by linarith) hδ.le
    have heq : ∑ m, F.padicValIntInProof_3 ℓ m * (ZeroFreeHalfPlane.valuationIdentity ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) =
        (∑ v, F.padicValIntInProof_3 ℓ v * ZeroFreeHalfPlane.valuationIdentity ℓ 𝔟 (F.node v : ZMod ℓ) b) + δ * ∑ m, F.padicValIntInProof_3 ℓ m := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    linarith
  show (A.pl ℓ).T.rel (SubmoduleSystem.Sub.pi (subInProof_130 F ℓ 𝔟 b)) (subInProof_133 F ℓ 𝔟 b (E + k * b) ⊔ subInProof_15 F ℓ 𝔟 b i) ≤ _
  refine (hsplit.trans (Finset.sum_le_sum fun m _ => elimNode m)).trans ?_
  rw [Finset.sum_add_distrib,
    ← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) hρ)),
    ← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (germInProof_15 m) (by linarith [hordImpl m])),
    hInrMembership, add_assoc]
  exact add_le_add le_rfl ((ENNReal.ofReal_le_ofReal hsum2).trans ENNReal.ofReal_add_le)

end ArtinLSeries.NodeInterpolation.OfRealSumOfNonnegNodeTheory
