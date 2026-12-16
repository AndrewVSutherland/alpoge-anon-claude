import P.SiegelThetaBounds.WronskianDivisibility.IsHomogeneousIsDomain
import P.SiegelThetaBounds.WronskianDivisibility.CommuteGtMul
import P.PureShimuraVarieties.RootsAndWeights.OutParamNoIndex
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.submoduleInProof_11.matrixInProof_59
open PureShimuraBounds.K PureShimura.N.LeOrderSmulMonomialOneEqTheory IntermediateField
variable {s : Sc} {i j k : ℕ} {f g : ℕ → ℕ}
def MvPolynomialMulIdentityCondition (s : Sc) (j : ℕ) (f : ℕ → ℕ) : Prop := ∀ W, 2 ≤ W → f W ≤ W ^ s.mvPolynomialInProof_3 j
def MulIdentityMvPolynomialCondition (s : Sc) (j : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, mulIdentity s c j ∧ ∀ W, 2 ≤ W → f W ≤ W ^ c
theorem MvPolynomialMulIdentityCondition.ex (h : MvPolynomialMulIdentityCondition s j f) : MulIdentityMvPolynomialCondition s j f := ⟨_, mulIdentity.mvPolynomialInProof_3, h⟩
theorem MvPolynomialMulIdentityCondition.le (h : ∀ W, 2 ≤ W → f W ≤ W ^ k) (l : k ≤ s.mvPolynomialInProof_3 j) : MvPolynomialMulIdentityCondition s j f :=
  fun W w => (h W w).trans (Nat.pow_le_pow_right (by omega) l)
theorem MvPolynomialMulIdentityCondition.up (h : MvPolynomialMulIdentityCondition s i f) (l : i ≤ j) : MvPolynomialMulIdentityCondition s j f := .le h (s.up l)
theorem MvPolynomialMulIdentityCondition.const (h : k ≤ s.mvPolynomialInProof_3 j) : MvPolynomialMulIdentityCondition s j fun _ => k := .le (fun _ w => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left w k)) h
theorem MvPolynomialMulIdentityCondition.idImpl : MvPolynomialMulIdentityCondition s j fun W => W := .le (fun _ _ => (pow_one _).ge) (subgroupEquivEval s 1 _)
theorem MvPolynomialMulIdentityCondition.mul (a : MvPolynomialMulIdentityCondition s j f) (b : MvPolynomialMulIdentityCondition s j g) : MvPolynomialMulIdentityCondition s (j + 1) fun W => f W * g W :=
  .le (fun W w => (Nat.mul_le_mul (a W w) (b W w)).trans_eq (pow_add _ _ _).symm) (subgroupEquivEval s _ _)
theorem MvPolynomialMulIdentityCondition.add (a : MvPolynomialMulIdentityCondition s j f) (b : MvPolynomialMulIdentityCondition s j g) : MvPolynomialMulIdentityCondition s (j + 1) fun W => f W + g W :=
  .le (k := s.mvPolynomialInProof_3 j + 1) (fun W w => ((Nat.add_le_add (a W w) (b W w)).trans_eq (mul_two _).symm).trans (Nat.mul_le_mul_left _ w)) (subgroupEquivEval s _ _)
theorem MvPolynomialMulIdentityCondition.pow (a : MvPolynomialMulIdentityCondition s j f) (h : k ≤ s.mvPolynomialInProof_3 j) : MvPolynomialMulIdentityCondition s (j + 1) fun W => f W ^ k :=
  .le (fun W w => (Nat.pow_le_pow_left (a W w) k).trans_eq (pow_mul _ _ _).symm) ((Nat.mul_le_mul_left _ h).trans (subgroupEquivEval s _ _))

theorem lamNeZero_2 : ContainsSpecialLinearIsGalois := fun R b => by
  obtain ⟨-, -, θ, t1, t2, e, -, fr⟩ := ForAllDataInProof.detIdentity_2 R {z | IsAlgebraicSubringCondition R z} b fun _ h => h
  have tiImpl : IsIntegral ℚ θ := t2.tower_top
  have fd : FiniteDimensional ℚ (adjoin ℚ {z : ℂ | IsAlgebraicSubringCondition R z}) := e ▸ adjoin.finiteDimensional tiImpl
  have : NumberField (adjoin ℚ {z : ℂ | IsAlgebraicSubringCondition R z}) := ⟨⟩
  have sd : ∀ {R D : ℕ} {z : ℂ}, IsAlgebraicSubringCondition R z → R + 1 ≤ D → ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ ≤ D := fun h l τ =>
    (ForAllDataInProof.denIsIntegral _ _ ((ForAllDataInProof.denIsIntegral _ _ h).2.2.2.1 τ)).1.trans (by exact_mod_cast l)
  have t3Impl : PureShimura.N.LeOrderSmulMonomialOneEqTheory.mvPowerSeries_3 (FractionRingMvPolynomialCarrier R) (A 1 R + 1) θ := ⟨e.le (mem_adjoin_simple_self ℚ θ), (isIntegralInProof_16 _).mul t2, sd t1 le_rfl⟩
  refine ⟨⟨fd, fr.1.trans (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)), (A 1 R + 1) ^ A 1 R, subgroupEquivEval (sAImpl b) (((sAImpl b).mvPolynomialInProof_3 1 + 1) ^ (sAImpl b).mvPolynomialInProof_3 1) 9, by positivity,
    fun z m => aevalEqSpan tiImpl (fun i l => (t3Impl.pow i).le (Nat.succ_pos _) (l.trans (e ▸ fr.1))) z (e.ge m)⟩, overSpec fun z ⟨P, p0, p1, p2, p3Impl⟩ => ?_,
    fun z h => ⟨subset_adjoin ℚ _ h, ?_, sd h (Nat.self_le_factorial _)⟩, θ, t1, t2, e⟩
  · refine ⟨((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨P, p0, p3Impl⟩).isIntegral, fun w o => ⟨P, p0, p1, p2, ?_⟩⟩
    rw [← Polynomial.aeval_map_algebraMap ℚ] at p3Impl ⊢
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z p3Impl) o
  · rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    exact (isIntegralInProof_16 _).mul (ForAllDataInProof.denIsIntegral _ _ h).2.2.2.2.1
end PureShimuraBounds.submoduleInProof_11.matrixInProof_59
