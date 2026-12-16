import P.TranscendenceValuations.ProjectiveEndomorphisms.PairIffCol

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.T
open ProjectiveDynamics.K
open FunctionFieldHeights (AlgebraicClosureCarrier)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (MvPolynomialCarrier K N)}

theorem mvPolynomialIdentity_241 {σ : K →+* AlgebraicClosureCarrier} (C : IdealIndRenameBindData σ m) {G : Fin 3 → ModelEmbZetaZetaData AlgebraicClosureCarrier 1} (h : ∀ i, (G i).IsHomogeneous m)
    (c : ∀ i j, map σ (C.ι i) * G j = map σ (C.ι j) * G i) : ∃ t : AlgebraicClosureCarrier, ∀ i, G i = MvPolynomial.C t * map σ (C.ι i) := by
  obtain ⟨n, q, q1Impl, q2Impl⟩ := FunctionFieldHeights.natDegreeEqZMod _ m (fun i => (C.hom.1 i).map σ) fun y a => C.wEqZero y fun i =>
    (eval_map _ _ _).symm.trans (a i)
  have a : ∀ i j, MvPolynomial.X i ^ (n + m) * G j = (∑ l, q i l * G l) * map σ (C.ι j) := fun i j => by
    rw [← q2Impl, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ := yNotMemAlgebraMap C 0 0
  obtain ⟨t, ht⟩ := (EncPrimrecCondition.finrankEqSubmodule AlgebraicClosureCarrier 1 (n + m)).diagonalEqZero (G := fun i => ∑ l, q i l * G l)
    (fun i => IsHomogeneous.sum _ _ _ fun l _ => (q1Impl i l).mul (h l)) fun i l => mul_right_cancel₀
      (show map σ (C.ι j) ≠ 0 by simpa using hj) (by rw [mul_assoc, mul_assoc, ← a, ← a]; exact mul_left_comm _ _ _)
  exact ⟨t, fun i => mul_left_cancel₀ (pow_ne_zero (n + m) (X_ne_zero 0)) (by
    rw [a, ht, ← mul_assoc, mul_comm _ (MvPolynomial.C t)]; rfl)⟩
theorem unfoldIsHomogeneousEq (s : K →+* L) (μ) : map s (aevalEqZero K N m μ) = aevalEqZero L N m μ := by unfold aevalEqZero; split_ifs <;> simp
abbrev toLexInProof (m : ℕ) : Type := Fin 3 × (Fin 2 → Fin (m + 1))
def powIffCast (c : toLexInProof m → L) (i : Fin 3) : ModelEmbZetaZetaData L 1 := ∑ μ, c (i, μ) • aevalEqZero L 1 m μ
theorem isHomogeneousInProof_28 (c : toLexInProof m → L) (i) : (powIffCast c i).IsHomogeneous m :=
  IsHomogeneous.sum _ _ _ fun μ _ => (homogeneousSubmodule _ L m).smul_mem _ (isHomogeneousInProof_5 μ)
theorem smulEqCMulEq (s : K →+* L) (c : toLexInProof m → K) (i) : map s (powIffCast c i) = powIffCast (s ∘ c) i := by
  simp [powIffCast, smul_eq_C_mul, unfoldIsHomogeneousEq]

end ProjectiveDynamics.T
