module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.WittTaylorExpansion.ElimInr
public import P.EffectiveVojtaInequality.WittTaylorExpansion.Submodule
public import P.EffectiveVojtaInequality.WittTaylorExpansion.MinpolyDistinct
public import P.EffectiveVojtaInequality.WittTaylorExpansion.WittVectorConstantCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Polynomial Arithmetic.V.UniformlyEncardCondition

private theorem addGt_124 (G : ℕ → ℕ) (trace : PrimeCharPCondition_122 G)
    (specIdentity : PrimeWittVectorCondition) : IdealMvPolynomialCondition_40 fun b => G (b + 1) + b + 1 := by
  have bGt := Arithmetic.V.UniformlyEncardCondition.monotoneWittVector
  have expansion := Arithmetic.V.UniformlyEncardCondition.minpolyDistinct
  have wittVectorConstantCoeff := Arithmetic.V.UniformlyEncardCondition.wittVectorConstantCoeff
  intro N M n k hn
  obtain ⟨E, k₁, naturalInProof_42, hE, tr⟩ := trace N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), ?_, hE, le_max_left _ _, ?_⟩
  · have e : N + M + n + (k + 1) = N + M + n + k + 1 := by omega
    rw [e] at naturalInProof_42
    have hmax : max k (k₁ + 1) ≤ k + k₁ + 1 := max_le (by omega) (by omega)
    show E + max k (k₁ + 1) ≤ G (N + M + n + k + 1) + (N + M + n + k) + 1
    omega
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM etaleLam hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine specIdentity γ σ (Option ν) (Base 𝒜.W.natDegree M ζ) φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn
    hℬ.trivial ?_
  intro Ω _ _ _ x β subringInProof_16 c' hinj hD insertOnePoint hβ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω).injective p
  have hunit : IsUnit (derivationInProof_2 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, hValuationEqOne, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  obtain ⟨hLatticeEqBy, hWittVector_20, hWittVector_19⟩ := hf f
  obtain ⟨hSubring_5, hSubring_3, hSubring_4, hArithmeticActionIdentity⟩ := hWittVector_19 subringInProof_16 insertOnePoint
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : Pt p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := derivationInProof_2 c' x' with hχ
  set ϑ := x (.inr none) with hValuePos_4
  have hlev : cc.comp χ = derivationInProof_2 (cc ∘ c') (cc ∘ x') := derivationIdentity_2 cc c' x'
  have hc0 : AevalCondition_2 I (cc ∘ c') :=
    mvPolynomialAeval_2 (cc.comp (WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (hValuationEqOne.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, hlev, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map]
    by_contra! h
    have hRatFuncIdentity_2 : derivationInProof_2 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← hlev]; exact hD0
    exact etaleLam Ω (cc ∘ c') (cc ∘ x') a hc0 hRatFuncIdentity_2 h.1 h.2
  obtain ⟨carrierInProof_13, hMonic, hInjectiveEqCoeff⟩ := wittVectorConstantCoeff p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have hdegImpl : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => carrierInProof_13 (finCongr hdegImpl.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    hMonic.trans (Fintype.prod_equiv (finCongr hdegImpl) _ _ fun i => rfl)
  have hInjectiveEqFinCongr : Function.Injective fun i => cc (Θ i) := hInjectiveEqCoeff.comp (finCongr hdegImpl.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hEvalDerivationEqZero : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hlev]
    have e1 : cc ∘ c' = algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact evalNeZero_11 p (ResidueGeometry.PrimeFieldClosure p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hValueNonneg_21 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero hEvalDerivationEqZero hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, hcoefImpl, hexpImpl⟩ := expansion (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => hValueNonneg_21 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with univErase_21
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => hValueNonneg_21 (by rw [← hε i, map_mul, h0, zero_mul])
  have hInjectiveEqBy_3 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact hInjectiveEqFinCongr (sub_right_inj.1 this)
  have hwt : ∀ i, (expBound ε i).coeff 0 ≠ 0 := expBoundNeZero p ε hε0 hInjectiveEqBy_3
  rw [hW] at hSubring_5 hSubring_3 hSubring_4
  have hCoeffEqSubring : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = subringInProof_16 (.inl j) := fun j =>
    (hcoefImpl j j.2).trans (hSubring_5 j).symm
  have hDx : (derivationInProof_2 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  obtain ⟨R, aevalCoeff_5, hR⟩ := fibre Ω x' hDx
  set Dv := hValuationEqOne.unit with hDv
  set wittVector_121 := hLatticeEqBy.unit with hWittVectorEqEval
  have hWittVectorEqUnitSpec : (Dv : WittVector p Ω) = χ 𝒜.D := hValuationEqOne.unit_spec
  have hWittVectorEqEval_2 : (wittVector_121 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := hLatticeEqBy.unit_spec
  set EvalElimCondition : Fin 𝒜.W.natDegree → Pt p ζ Ω := fun i w => ↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ i) with natDegreeEval_2
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑wittVector_121⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (EvalElimCondition i) with evalInProof_36
  have oneLeExpExp : ∀ i, evalDerivation c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [evalDerivation, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hAlgebraicIndependentGt : ∀ i w, χ 𝒜.D * EvalElimCondition i w = evalDerivation c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← hWittVectorEqUnitSpec, natDegreeEval_2]
    simp only [Units.mul_inv_cancel_left]
    rw [Polynomial.eval_map]
    rfl
  have hTrueIdentity : ∀ i, χ 𝒜.D * (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = evalDerivation c' x' (Θ i) (𝒜.β f) :=
    fun i => by
      rw [← hWittVectorEqUnitSpec, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑Dv⁻¹ * ↑wittVector_121 := by
    have := hWittVector_20 β hβ
    rw [← hWittVectorEqUnitSpec, ← hWittVectorEqEval_2] at this
    rw [← this, Units.inv_mul_cancel_left]
  have filterInProof_54 : cc β ≠ 0 := by rw [hβ']; exact ((Dv⁻¹ * wittVector_121).isUnit.map cc).ne_zero
  have hEvalIdentity_9 : ∀ i, cc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    have e : (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) = Z' i none * β := by
      simp only [hβ', evalInProof_36, Option.elim]
      calc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω)
          = ↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i) * (↑wittVector_121⁻¹ * ↑wittVector_121) := by rw [Units.inv_mul, mul_one]
        _ = _ := by ring
    rw [e, map_mul]
  set R' : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (elimInr_17 n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1) with hR'
  have hSubmoduleDepEqBy_2 : R' ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact mulMemDep (mvPolynomialMembership_13 p _ aevalCoeff_5) (mvPolynomialMembership_6 p _ hn none)
  have logHeightLeFinrank : ∀ i, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (ResidueGeometry.PrimeFieldClosure p) _ (EvalElimCondition i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [hR', map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have hCastSuccIdentity_2 : ∀ i, ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ =
      cc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (ResidueGeometry.PrimeFieldClosure p) _ (EvalElimCondition i) R := fun i => by
    have h3 := hTrueIdentity i
    have h2 := hAlgebraicIndependentGt i
    have h1 := oneLeExpExp i
    exact hR (Θ i) _ (EvalElimCondition i) h1 h2 h3
  have hy : ∀ i, ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    rw [logHeightLeFinrank, hCastSuccIdentity_2 i, hEvalIdentity_9 i, mul_pow]
    calc cc (Z' i none) ^ p ^ (n - 1) * cc β ^ p ^ (n - 1) * ev (ResidueGeometry.PrimeFieldClosure p) _ (EvalElimCondition i) R *
          (cc β ^ p ^ (n - 1))⁻¹
        = ev (ResidueGeometry.PrimeFieldClosure p) _ (EvalElimCondition i) R * cc (Z' i none) ^ p ^ (n - 1) *
          (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ filterInProof_54), mul_one]
  have hPowEqSubring : ∀ i w, ε i ^ M * Z' i w = ∑ j, subringInProof_16 (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    intro i w
    cases w with
    | none =>
      exact powEqSum_2 wittVector_121 (ε i) _ _ _
        (hexpImpl M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) hSubring_4
    | some w =>
      exact powEqSum_2 Dv (ε i) _ _ _
        (hexpImpl M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (hSubring_3 w)
  have key := tr p (ResidueGeometry.PrimeFieldClosure p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω subringInProof_16 ε Z' (fun w j => .inr (.inl (w, j)))
    R' _ hwt (fun j hj => ⟨.inl ⟨j, hj⟩, hCoeffEqSubring ⟨j, hj⟩⟩) hPowEqSubring hSubmoduleDepEqBy_2 hy
  have hTU : cc (∑ i, expBound ε i ^ E) * cc (subringInProof_16 (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε]
    have hfunImpl : (fun j : Fin 𝒜.W.natDegree => (∏ i, (X - C (ε i))).coeff j) = fun j => subringInProof_16 (.inl j) :=
      funext hCoeffEqSubring
    rw [hfunImpl, hArithmeticActionIdentity, map_one]
  obtain ⟨mono, -, hmul, hgen, -⟩ := bGt p (ResidueGeometry.PrimeFieldClosure p) n (Base 𝒜.W.natDegree M ζ) Ω subringInProof_16
  have hU : cc (subringInProof_16 (.inr (.inr ()))) ^ p ^ (n - 1) ∈ submoduleInProof_17 p (ResidueGeometry.PrimeFieldClosure p) n subringInProof_16 1 := by
    have h0 := hgen (.inr (.inr ())) 0 hn
    have := powMemMul_9 bGt p (ResidueGeometry.PrimeFieldClosure p) n subringInProof_16 h0 (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, powEqOne_6 p hn] at this
  refine ⟨cc (subringInProof_16 (.inr (.inr ()))) ^ p ^ (n - 1) * ((∑ i, expBound ε i ^ E).coeff 0 ^ p ^ (n - 1) *
    (ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)), ?_, ?_⟩
  · refine mono ?_ (hmul _ _ _ _ hU key)
    rw [Nat.cast_max]
    push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (subringInProof_16 (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, expBound ε i ^ E) ^ p ^ (n - 1) * _))
    symm
    calc cc β ^ p ^ (n - 1) * (cc (subringInProof_16 (.inr (.inr ()))) ^ p ^ (n - 1) *
          (cc (∑ i, expBound ε i ^ E) ^ p ^ (n - 1) *
            (ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)))
        = (cc (∑ i, expBound ε i ^ E) * cc (subringInProof_16 (.inr (.inr ())))) ^ p ^ (n - 1) *
          ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by
          ring
      _ = _ := by rw [hTU, one_pow, one_mul, mul_inv_cancel₀ (pow_ne_zero _ filterInProof_54), mul_one]

theorem liftCondition_28 : LiftCondition_60 := by
  intro specIdentity G G' hG trace N M n k hn
  obtain ⟨E, k', hb, sumMemSubmodule_2⟩ := addGt_124 G trace specIdentity N M n k hn
  refine ⟨E, k', hb.trans (hG.le (i := 3) ?_ (by norm_num)), sumMemSubmodule_2⟩
  set b := N + M + n + k
  have h1 : b + 1 ≤ G^[2] b := hG.1.up (i := 1) (by simpa using hG.1.valuationStrictBound_2 b) (by norm_num)
  have h2 : G (b + 1) ≤ G^[2] b := by simpa using hG.1.powBoundInProof_4 (i := 1) (by simpa using hG.1.valuationStrictBound_2 b)
  have := hG.1.add_memInProof h2 h1
  simpa [Nat.add_assoc] using this

end Arithmetic.V.EffectiveForm.ModelProximityRelations
