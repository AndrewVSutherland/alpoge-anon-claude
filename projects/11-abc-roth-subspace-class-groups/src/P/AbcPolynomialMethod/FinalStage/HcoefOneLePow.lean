import P.AbcPolynomialMethod.FinalStage.ArithmeticSubmoduleMatrixCondition

section

noncomputable section
namespace ExplicitBounds.SharpInequalityReduction
open MvPolynomial

private theorem injectiveAlgebraMap_6 (s : ℕ) : Function.Injective (derivationInProof_4 (s := s)) := fun x y h ↦ by
  have h' : algebraMap (mvPolynomialFractionRing_2 s) (algebraicClosureIntegralClosure s) x = algebraMap (mvPolynomialFractionRing_2 s) (algebraicClosureIntegralClosure s) y :=
    congrArg Subtype.val h
  rw [IsScalarTower.algebraMap_apply (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s),
    IsScalarTower.algebraMap_apply (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s) y] at h'
  exact IsFractionRing.injective (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) ((algebraMap (fractionRingAlgebraicClosure s) _).injective h')

end ExplicitBounds.SharpInequalityReduction
open ExplicitBounds.SharpInequalityReduction MvPolynomial in
theorem ExplicitBounds.SharpInequalityReduction.arithmeticSubmoduleMatrix_10 : ExplicitBounds.SharpInequalityReduction.DerivationMvPolynomialCondition_3 := by
  intro s t
  let f : mvPolynomialFractionRing_2 s →+* ℂ := eval₂Hom (Int.castRingHom ℂ) t
  have := RingHom.ker_isPrime f
  obtain ⟨Q, hQ, hQf⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := integralClosureIntermediateField s)
    (RingHom.ker f) (by simp [(RingHom.injective_iff_ker_eq_bot _).1 (injectiveAlgebraMap_6 s)])
  let p := Q.comap (algebraMap (mvPolynomialFractionRing_2 s) (integralClosureIntermediateField s))
  have hp : ∀ a ∈ p, f a = 0 := fun a ha ↦ by
    rw [← RingHom.mem_ker, ← hQf]
    exact ha
  let : Algebra (mvPolynomialFractionRing_2 s ⧸ p) ℂ := (Ideal.Quotient.lift p f hp).toAlgebra
  have : Module.IsTorsionFree (mvPolynomialFractionRing_2 s ⧸ p) (integralClosureIntermediateField s ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.algebraMap_quotient_injective
  have : Algebra.IsIntegral (mvPolynomialFractionRing_2 s ⧸ p) (integralClosureIntermediateField s ⧸ Q) := Algebra.IsIntegral.quotient
  have : Algebra.IsAlgebraic (mvPolynomialFractionRing_2 s ⧸ p) (integralClosureIntermediateField s ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  have : Module.IsTorsionFree (mvPolynomialFractionRing_2 s ⧸ p) ℂ := Module.isTorsionFree_iff_algebraMap_injective.2
    (RingHom.lift_injective_of_ker_le_ideal p hp hQf.ge)
  let φ : (integralClosureIntermediateField s ⧸ Q) →ₐ[mvPolynomialFractionRing_2 s ⧸ p] ℂ := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), fun i ↦ ?_⟩
  change φ (algebraMap (mvPolynomialFractionRing_2 s ⧸ p) (integralClosureIntermediateField s ⧸ Q) (Ideal.Quotient.mk p (X i))) = t i
  rw [φ.commutes]
  simp [RingHom.algebraMap_toAlgebra, f]

noncomputable section
namespace ExplicitBounds.SharpInequalityReduction
open Polynomial

private theorem existsIsRoot {R L : Type*} [CommRing R] [Field L] [IsAlgClosed L]
    [Algebra R L] (hinj : Function.Injective (algebraMap R L))
    (hint : ∀ z : L, IsIntegral R z → ∃ y : R, algebraMap R L y = z) {q : R[X]} (hq : q.Monic)
    (hdegImpl : q.natDegree ≠ 0) : ∃ y, q.IsRoot y := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map (algebraMap R L)) <| by
    rw [degree_eq_natDegree (hq.map _).ne_zero, hq.natDegree_map]
    exact_mod_cast hdegImpl
  obtain ⟨y, rfl⟩ := hint z ⟨q, hq, by rwa [IsRoot, eval_map] at hz⟩
  exact ⟨y, (map_eq_zero_iff _ hinj).1 (by rwa [IsRoot, eval_map, eval₂_at_apply] at hz)⟩

private theorem algebraMapEqZ_6 (s : ℕ) (z : algebraicClosureIntegralClosure s)
    (hz : IsIntegral (integralClosureIntermediateField s) z) : ∃ y : integralClosureIntermediateField s, algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s) y = z :=
  ⟨⟨z, isIntegral_trans z hz⟩, rfl⟩

theorem isRootEqC (s : ℕ) (χ : integralClosureIntermediateField s →+* ℂ) (c : ℂ) :
    ∀ (n : ℕ) (q : Polynomial (integralClosureIntermediateField s)), q.natDegree = n → q.Monic → (q.map χ).IsRoot c →
      ∃ y, q.IsRoot y ∧ χ y = c := by
  intro n
  induction n with
  | zero =>
    intro q hdegImpl hq hc
    simp [eq_one_of_monic_natDegree_zero hq hdegImpl] at hc
  | succ n ih =>
    intro q hdegImpl hq hc
    obtain ⟨y₀, hy₀⟩ := existsIsRoot Subtype.val_injective
      (algebraMapEqZ_6 s) hq (by omega)
    have hfac : (X - C y₀) * (q /ₘ (X - C y₀)) = q := mul_divByMonic_eq_iff_isRoot.2 hy₀
    have hq₁ : (q /ₘ (X - C y₀)).Monic :=
      (monic_X_sub_C y₀).of_mul_monic_left (by rw [hfac]; exact hq)
    rw [← hfac, Polynomial.map_mul, IsRoot, eval_mul] at hc
    rcases mul_eq_zero.1 hc with h | h
    · rw [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at h
      exact ⟨y₀, hy₀, (sub_eq_zero.1 h).symm⟩
    · obtain ⟨y, hy, rfl⟩ := ih _ (by rw [natDegree_divByMonic _ (monic_X_sub_C y₀), hdegImpl,
        natDegree_X_sub_C, Nat.add_sub_cancel]) hq₁ h
      exact ⟨y, by rw [IsRoot, ← hfac, eval_mul, hy.eq_zero, mul_zero], rfl⟩

theorem natDegreeInProof : PolynomialMonicCondition_2 := fun s q χ c hq hc ↦
  isRootEqC s χ c q.natDegree q rfl hq hc

private theorem prodIdentity_68 {R L F : Type*} [CommRing R] [Field L] [IsAlgClosed L]
    [Algebra R L] [Field F] (hinj : Function.Injective (algebraMap R L))
    (hint : ∀ z : L, IsIntegral R z → ∃ y : R, algebraMap R L y = z) (χ : R →+* F) :
    ∀ (n : ℕ) (q : R[X]) (c : Fin n → F), q.Monic → q.map χ = ∏ i, (X - C (c i)) →
      ∃ y : Fin n → R, q = ∏ i, (X - C (y i)) ∧ ∀ i, χ (y i) = c i := by
  intro n
  induction n with
  | zero =>
    intro q c hq h
    refine ⟨Fin.elim0, ?_, fun i ↦ i.elim0⟩
    rw [Fin.prod_univ_zero] at h ⊢
    exact eq_one_of_monic_natDegree_zero hq (by rw [← hq.natDegree_map χ, h, natDegree_one])
  | succ n ih =>
    intro q c hq h
    obtain ⟨y₀, hy₀⟩ := existsIsRoot hinj hint hq <| by
      rw [← hq.natDegree_map χ, h, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (c i)]
      simp
    have hfac : (X - C y₀) * (q /ₘ (X - C y₀)) = q := mul_divByMonic_eq_iff_isRoot.2 hy₀
    have hq₁ : (q /ₘ (X - C y₀)).Monic :=
      (monic_X_sub_C y₀).of_mul_monic_left (by rw [hfac]; exact hq)
    have logHeightLeFinrank : (q.map χ).eval (χ y₀) = 0 := by rw [eval_map, eval₂_at_apply, hy₀.eq_zero, map_zero]
    rw [h, eval_prod] at logHeightLeFinrank
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 logHeightLeFinrank
    have hcj : χ y₀ = c j := by simpa [sub_eq_zero] using hj
    have h₁ : (q /ₘ (X - C y₀)).map χ = ∏ i : Fin n, (X - C (c (j.succAbove i))) := by
      refine mul_left_cancel₀ (X_sub_C_ne_zero (c j)) ?_
      rw [← Fin.prod_univ_succAbove (fun i ↦ X - C (c i)) j, ← h, ← hcj]
      conv_rhs => rw [← hfac]
      rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
    obtain ⟨y, hy, hχ⟩ := ih _ _ hq₁ h₁
    refine ⟨Fin.insertNth j y₀ y, ?_, fun i ↦ ?_⟩
    · rw [Fin.prod_univ_succAbove _ j, Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove]
      rw [← hy, hfac]
    · rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
      · rw [Fin.insertNth_apply_same, hcj]
      · rw [Fin.insertNth_apply_succAbove, hχ]

end ExplicitBounds.SharpInequalityReduction

theorem ExplicitBounds.SharpInequalityReduction.arithmeticSubmoduleMatrix_45 : ExplicitBounds.SharpInequalityReduction.PolynomialMonicCondition_4 := fun s n q χ c hq h ↦
  prodIdentity_68 Subtype.val_injective (algebraMapEqZ_6 s) χ n q c
    hq h

noncomputable section
namespace ExplicitBounds.SharpInequalityReduction
open Polynomial
theorem hcoefOneLePow : PolynomialMonicCondition_3 := by
  intro X b s q y hX hq hcoefImpl hy χ r hr hT
  have hAlgebraMapIdentity_10 : (2 : ℝ) ≤ X * r := by
    have h2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hM : (1 : ℝ) ≤ (X * r) ^ b := one_le_pow₀ (by linarith)
  have hq' : (q.map χ).Monic := hq.map χ
  have hcb : cauchyBound (q.map χ) ≤ ⟨(X * r) ^ b, by positivity⟩ + 1 := by
    rw [cauchyBound, hq'.leadingCoeff, nnnorm_one, div_one]
    refine add_le_add (Finset.sup_le fun k _ ↦ ?_) le_rfl
    simp only [coeff_map]
    exact hcoefImpl k χ r hr hT
  have h1 : ‖χ y‖ < (X * r) ^ b + 1 := by
    exact_mod_cast (IsRoot.norm_lt_cauchyBound hq'.ne_zero (hy.map (f := χ))).trans_le hcb
  calc ‖χ y‖ ≤ (X * r) ^ b * (X * r) := by nlinarith
    _ = (X * r) ^ (b + 1) := (pow_succ _ _).symm

end ExplicitBounds.SharpInequalityReduction
