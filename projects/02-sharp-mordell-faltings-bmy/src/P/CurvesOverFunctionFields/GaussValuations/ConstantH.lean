import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

noncomputable section

namespace Arithmetic.Parshin.Val.MulISupOfNonnegMapSmulOfTowerTheory

open Module FunctionFieldCurves IntermediateField Polynomial
open scoped NNReal Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem powIdentity_462 (v : k → ℝ) (hm : ∀ a a', v (a * a') = v a * v a') (a : k) (n : ℕ) :
    v (a ^ (n + 1)) = v a ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, hm, ih]; ring

theorem symEq_3 (X : Frame k K) (hx : Transcendental k X.x) (ψ : K) (c : k)
    (h1 : AevalAdjoinSimpleCondition X ψ) (h2 : AevalAdjoinSimpleCondition X (c • ψ)) : algebraicIndependentEqZero X (c • ψ) = C c * algebraicIndependentEqZero X ψ := by
  have hinj : Function.Injective (aeval (AdjoinSimple.gen k X.x) : k[X] → k⟮X.x⟯) := by
    intro p q hpq
    have h := congrArg (algebraMap k⟮X.x⟯ K) hpq
    rw [← aeval_algebraMap_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at h
    exact (transcendental_iff_injective.mp hx) h
  apply hinj
  rw [h2, map_mul, aeval_C, h1, LinearMap.map_smul_of_tower, Algebra.smul_def]

theorem mulIdentity_954 (v : k → ℝ) (hvImpl : ∀ a, 0 ≤ v a) (hm : ∀ a a', v (a * a') = v a * v a')
    (a : k) (p : k[X]) (c : k) (ρ : ℝ) : algebraicIndependentIdentity v (C a * p) c ρ = v a * algebraicIndependentIdentity v p c ρ := by
  unfold algebraicIndependentIdentity
  rw [Real.mul_iSup_of_nonneg (hvImpl a)]
  congr 1
  ext j
  rw [← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, hm, mul_assoc]

theorem valueNonneg_104 (v : k → ℝ) (hvImpl : ∀ a, 0 ≤ v a) (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ algebraicIndependentIdentity v p c ρ :=
  Real.iSup_nonneg fun j => mul_nonneg (hvImpl _) (pow_nonneg hρ j)

end Arithmetic.Parshin.Val.MulISupOfNonnegMapSmulOfTowerTheory

namespace Arithmetic.Parshin.Val

open Module FunctionFieldCurves IntermediateField Polynomial MulISupOfNonnegMapSmulOfTowerTheory
open scoped NNReal Classical

theorem constantHInProof : CardConditionCondition_2 := by
  intro hO hF k K _ _ _ _ X s b hb v hvImpl _ hm w φ hφ a
  have hx : Transcendental k X.x := (hO k K X s b hb).1
  have hfac : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ →
      (0 ≤ ⨆ i : Fin (asIdealEqP X), algebraicIndependentIdentity v (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) ∧
      (⨆ i : Fin (asIdealEqP X), algebraicIndependentIdentity v (algebraicIndependentEqZero X ((a • φ * endInProof_2 X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) =
        v a * ⨆ i : Fin (asIdealEqP X), algebraicIndependentIdentity v (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ)) := by
    intro c ρ hρ
    refine ⟨Real.iSup_nonneg fun i => Real.rpow_nonneg (valueNonneg_104 v hvImpl _ c hρ) _, ?_⟩
    rw [Real.mul_iSup_of_nonneg (hvImpl a)]
    congr 1
    ext i
    have hsmImpl : (a • φ * endInProof_2 X b ^ w) ^ (i.1 + 1) = a ^ (i.1 + 1) • (φ * endInProof_2 X b ^ w) ^ (i.1 + 1) := by
      rw [smul_mul_assoc, _root_.smul_pow]
    have h1 := (hF k K X s b hb w φ hφ (i.1 + 1)).1
    have h2 := (hF k K X s b hb w (a • φ) ((X.R w 0).smul_mem a hφ) (i.1 + 1)).1
    rw [hsmImpl] at h2 ⊢
    rw [symEq_3 X hx _ _ h1 h2, mulIdentity_954 v hvImpl hm, powIdentity_462 v hm,
      Real.mul_rpow (pow_nonneg (hvImpl a) _) (valueNonneg_104 v hvImpl _ c hρ)]
    congr 1
    have he : (1 / (i.1 + 1 : ℝ)) = ((i.1 + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
    rw [he, Real.pow_rpow_inv_natCast (hvImpl a) (Nat.succ_ne_zero _)]
  have hq : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ → 0 ≤ (ρ / ∏ j, max ρ (v (c - b j))) ^ w := fun c ρ hρ =>
    pow_nonneg (div_nonneg hρ (Finset.prod_nonneg fun j _ => le_max_of_le_left hρ)) w
  have hgs : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ → 0 ≤ valuationLtIsAlgebraic v X b w φ c ρ ∧ valuationLtIsAlgebraic v X b w (a • φ) c ρ = v a * valuationLtIsAlgebraic v X b w φ c ρ := by
    intro c ρ hρ
    unfold valuationLtIsAlgebraic
    refine ⟨mul_nonneg (hfac c ρ hρ).1 (hq c ρ hρ), ?_⟩
    rw [(hfac c ρ hρ).2, mul_assoc]
  refine ⟨hgs, Real.iSup_nonneg fun π => (hgs _ _ (hvImpl _)).1, ?_⟩
  unfold matrixInProof_26
  rw [Real.mul_iSup_of_nonneg (hvImpl a)]
  congr 1
  ext π
  exact (hgs _ _ (hvImpl _)).2

end Arithmetic.Parshin.Val
