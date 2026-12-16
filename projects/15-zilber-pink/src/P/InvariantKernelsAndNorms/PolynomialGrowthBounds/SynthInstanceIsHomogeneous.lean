import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.PderivAddOneLeExp
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.SubringMvPolynomialCarrier.H
open MvPolynomial Matrix W W.LtPowSelfAddOneLeExpTheory AlgebraicCoordinates.A Filter Topology
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
theorem cardInProof_79 : PureShimura.AevalIdentityDenseConditionCondition.MatrixSubringCondition_39 := by
  classical
  refine fun e => ⟨((e + 1) ^ (e + 1) + 1) * (e + 2) * 9, fun A κ _ Y z Δ B hB h hs => ?_⟩
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  obtain ⟨d, hδ⟩ : ∃ d, (e + 1) * (Δ * (e + 1) ^ e) = d := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (IntermediateFieldBaseSubmoduleSum (Option (Fin (e + 1))) d) = N := ⟨_, rfl⟩
  have d1 : d + 1 ≤ (Δ + 2) ^ (E + 1) := by
    have : E < (Δ + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : ∀ j ≤ e + 2, (d + 1) ^ j ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left d1 _)
  have d3 := (hN ▸ cardBound_40 _ d).trans (d2 _ (by simp))
  have mulLePow := d2 1 (by omega)
  have valuationIdentity_8 := (Nat.pow_le_pow_left (by omega : d - 1 + 1 ≤ d + 1) e).trans (d2 e (by omega))
  have valueEqZero_18 : Δ + 2 ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := Nat.le_self_pow (by positivity) _
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have D0Impl : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have w1Impl : (Δ + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) :=
    le_self_pow₀ (by linarith) (by positivity)
  have w2Impl : (((Δ + 2) ^ ((E + 1) * (e + 2)) : ℕ) : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [pow_mul] at h
  rw [pow_mul, pow_mul (_ : ℝ)]
  generalize (Δ + 2) ^ ((E + 1) * (e + 2)) = U at *
  generalize (Δ + Fintype.card κ + B + 2 : ℝ) ^ ((E + 1) * (e + 2)) = W at *
  have wittVector : U + U * U ≤ U ^ 9 := le_trans (by nlinarith [Nat.mul_le_mul_right (U * U) (show 2 ≤ U by omega)])
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 9))
  rw [pow_one] at mulLePow
  have hW := ackBound N d _ B W (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 hB (le_trans (Nat.cast_le.2 d3) w2Impl)
    (le_trans (Nat.cast_le.2 (by omega : d ≤ U)) w2Impl) (by linarith) (by linarith) (by linarith)
  choose 𝒟 e1 e2 using fun y : Y => show ∃ 𝒟 : MvPolynomial κ ℂ, eval (z y) 𝒟 ≠ 0 ∧ 𝒟.IsHomogeneous (d - 1) ∧
      (∀ μ, PowLePowRightOneLeTwoCondition (W ^ 9) (𝒟.coeff μ)) ∧ ∀ k f i (P Q : MvPolynomial κ ℂ), Int Y Set.univ k f z → P.IsHomogeneous (i + k) →
      Q.IsHomogeneous i → (∃ y ∈ Y, eval (z y) Q ≠ 0) → (∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) 𝒟 = eval (z y) R by
    obtain ⟨Φ, p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := hs y y.2
    have : IsDomain (subringPadicAlgCl Y 1 z) := isDomainInProof h.vanishingIdealEqIdeal ⟨y, y.2⟩
    rw [← evalIdentity_67, ← p2] at primrecGt
    obtain ⟨M, m1, prodEqMul, maxLeMaxRightMap, modelInProof, v, sizeInProof, modelInProof_3⟩ := sMemEval h.deg p1 primrecGtPair primrecGt (p2 ▸ p3Impl) (fun P hP => hP _ ⟨y, y.2, 1, by simp [p2]⟩) hδ hN
    obtain ⟨w, t1, t2, t3Impl⟩ := cardDistinct h hB (by omega) M _ m1 hN v sizeInProof _ modelInProof_3
    exact ⟨_, by rw [evalIdentity_66, ← p2, ← mvPolynomialEqEval_5]; exact t2, aevalIsHomogeneous _ (isHomogeneousInProof_20 w).pderiv, fun μ => AevalIdentityDenseConditionCondition.P.mono (t3Impl μ) (by push_cast; exact hW),
      evalIdentity_173 prodEqMul maxLeMaxRightMap modelInProof (isHomogeneousInProof_20 w) t1⟩
  obtain ⟨m, m1, I, ⟨J, j1Impl⟩, j2Impl⟩ := sumIdentity_56 (fun y q : Y => eval (z y) (𝒟 q)) (Δ * (d - 1 + 1) ^ e) fun r J hJImpl =>
    h.deg (d - 1) r (fun i => 𝒟 (J i)) (fun i => (e2 (J i)).1) hJImpl
  refine ⟨d - 1, m, 𝒟 ∘ J, le_trans (add_le_add (by omega) (m1.trans (Nat.mul_le_mul (by omega) valuationIdentity_8))) wittVector, fun y hy => ?_,
    fun j => e2 (J j)⟩
  obtain ⟨c, hc⟩ := j2Impl J j1Impl ⟨y, hy⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc ⟨y, hy⟩).symm.trans_ne (e1 ⟨y, hy⟩))
  exact ⟨j, right_ne_zero_of_mul hj⟩
end PureShimura.InvariantKernel.SubringMvPolynomialCarrier.H
