import P.SpecialClosureComplexity.HilbertFunctionBounds.TopCondition
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ExistsDifferentiableOnMetric
import P.PureShimuraVarieties.HermitianSymmetricDomains.ContinuousLinearMapProj
import P.PureShimuraVarieties.SiegelSets.BijLie

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition

theorem linearIndependentMemSubmodule {n : ℕ} {V : CoeffConstantZeroCondition n} (p : MatrixMvPolynomialCondition n ℤ → Prop) (h : V ≤ Submodule.span ℚ (zeroLocusGt '' {a | p a})) : ∃ (m : ℕ) (g : Fin m → MatrixMvPolynomialCondition n ℤ),
    m ≤ n ∧ (∀ l, p (g l)) ∧ LinearIndependent ℚ (fun l => zeroLocusGt (g l)) ∧ V ≤ Submodule.span ℚ (Set.range fun l => zeroLocusGt (g l)) := by
  obtain ⟨f, f1, f2, f3Impl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (zeroLocusGt '' {a | p a})
  choose g g1 g2 using f1
  obtain rfl : (fun l => zeroLocusGt (g l)) = f := funext g2
  exact ⟨_, g, (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℚ), g1, f3Impl, h.trans f2.ge⟩

open Polynomial in
theorem subgroupZModEqSingle : ContainsSpecialLinearSubmodule_2 := fun D => by
  obtain ⟨t₀, h0⟩ := hMulEqZero_9.isUnitEqResidue D
  obtain ⟨c₁, pj⟩ := continuousLinearMapProj t₀
  obtain ⟨A, -, hA⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.singleIdentity_8 (toBilin' (isKillingDistinct D.L ℝ))
  obtain ⟨K, hK⟩ := exists_nat_ge A
  obtain ⟨c, H⟩ := isPullbackSpec ((C K * (C D.n * (X * X)) + 1) * (X + 2) ^ c₁ + C D.n * (X * X))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at H
  refine ⟨c, fun V y B κ P h sp derivationSubmodule ⟨a, a1, a2⟩ => ?_⟩
  replace sp := mono sp (Nat.le_add_right B κ)
  replace derivationSubmodule := derivationSubmodule.trans (Nat.le_add_left κ B)
  rw [← Nat.cast_add]
  generalize B + κ = Y at sp derivationSubmodule ⊢
  obtain ⟨l, w, analyticAtInProof, w1Impl, w2Impl, submoduleExpSym⟩ := pj V y Y h sp
  obtain ⟨m, g, aevalEqZero, g1, -, g2⟩ := linearIndependentMemSubmodule (fun a => zeroLocusGt a ∈ V ∧ ∀ i, |a i| ≤ Y) (adjoinEqTop sp fun a u v => Submodule.subset_span ⟨a, ⟨u, v⟩, rfl⟩)
  obtain ⟨Z, hZImpl⟩ : ∃ Z, Z = D.n * (Y * Y) := ⟨_, rfl⟩
  replace H := H Y
  rw [← hZImpl] at H
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2 (sub_mem a1 (V.smul_mem ((K * Z + 1 : ℕ) : ℚ) w1Impl)))
  obtain ⟨ν, n1, n2Impl⟩ : ∃ ν : Fin m → ℕ, (∀ l, ν l ≤ Y) ∧
      MvPolynomial.eval (((K * Z + 1 : ℕ) : ℚ) • zeroLocusGt w + ∑ l, (ν l : ℚ) • zeroLocusGt (g l)) P ≠ 0 := by
    by_contra! z
    have := normLePow_3 _ _ derivationSubmodule z r
    rw [hr, add_sub_cancel] at this
    exact a2 this
  obtain ⟨s, s1, s2⟩ : ∃ s : MatrixMvPolynomialCondition D.n ℤ, ∑ l, (ν l : ℚ) • zeroLocusGt (g l) = zeroLocusGt s ∧ ∀ i, |s i| ≤ Z :=
    ⟨fun i => ∑ l, (ν l : ℤ) * g l i, funext fun i => by simp [zeroLocusGt, Finset.sum_apply], fun i =>
      (valuationLePow (fun l => (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (n1 l))) fun l => (g1 l).2 i).trans
        (Int.ofNat_le.2 (hZImpl ▸ Nat.mul_le_mul_right _ aevalEqZero))⟩
  have s3Impl : zeroLocusGt s ∈ V := s1 ▸ sum_mem fun l _ => V.smul_mem _ (g1 l).1
  rw [s1] at n2Impl
  have e : ∀ (k : ℤ) (u : MatrixMvPolynomialCondition D.n ℤ), zeroLocusGt (k • u + s) = (k : ℚ) • zeroLocusGt u + zeroLocusGt s := fun k u => funext fun i => by simp [zeroLocusGt]
  have pr : ∀ x ∈ D.X, ‖x‖ ≤ -lamNeZero_2 D (isAdicCompleteIdeal (zeroLocusGt (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s))) x := fun x hx => by
    have e' : isAdicCompleteIdeal (zeroLocusGt (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s)) = ((K * Z + 1) * l : ℝ) • isAdicCompleteIdeal (zeroLocusGt t₀) + isAdicCompleteIdeal (zeroLocusGt s) :=
      funext fun i => by simp [isAdicCompleteIdeal, zeroLocusGt]
    have b1Impl := hA (isAdicCompleteIdeal (zeroLocusGt s)) x
    have b2Impl : ‖isAdicCompleteIdeal (zeroLocusGt s)‖ ≤ Z := (pi_norm_le_iff_of_nonneg Z.cast_nonneg).2 fun i => by
      rw [Real.norm_eq_abs, isAdicCompleteIdeal, zeroLocusGt, Rat.cast_intCast]; exact_mod_cast s2 i
    have b3Impl := mul_le_mul_of_nonneg_right (mul_le_mul hK b2Impl (norm_nonneg _) K.cast_nonneg) (norm_nonneg x)
    have b4Impl := h0 x hx
    have pointSubmoduleLePow := mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast analyticAtInProof : (1 : ℝ) ≤ l) b4Impl (norm_nonneg x) (by positivity))
      (by positivity : (0 : ℝ) ≤ K * Z + 1)
    rw [toBilin'_apply', Real.norm_eq_abs] at b1Impl
    rw [lamNeZero_2] at pointSubmoduleLePow
    rw [e', lamNeZero_2, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith [le_abs_self (isAdicCompleteIdeal (zeroLocusGt s) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x)]
  obtain ⟨x, x1, x2Impl⟩ := subIffLeY (t := ((K * Z + 1 : ℕ) : ℤ) • w + s) pr h
    (by rw [e]; exact add_mem (V.smul_mem _ w1Impl) s3Impl) fun x hx => by
      rw [e, e, add_sub_add_right_eq_sub, Int.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, w2Impl x hx, smul_zero]
  · refine ⟨_, x, x1, x2Impl, by rwa [e, Int.cast_natCast], fun i => (abs_add_le _ _).trans (le_trans (add_le_add ?_ (s2 i))
      (by exact_mod_cast H : (((K * Z + 1) * (Y + 2) ^ c₁ : ℕ) : ℤ) + Z ≤ _))⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul (K * Z + 1)]
    exact mul_le_mul_of_nonneg_left (submoduleExpSym i) (Int.natCast_nonneg _)

end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
