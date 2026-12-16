import P.ExplicitAbelianVarieties.TorsionGaloisAction.AddSubgroup
import P.ExplicitAbelianVarieties.ThetaFunctions.ConsValEven
import P.ExplicitAbelianVarieties.TorsionGaloisAction.AddSubgroup2
import P.ExplicitAbelianVarieties.SearchProcedure.Below
import P.ExplicitAbelianVarieties.ThetaHeightBounds.PeriodEven

section

open ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

def castLEInProof_3 (s g L i : ℕ) : ℕ := L / s ^ g / s ^ i % s

def castLEInProof_2 (s g L i : ℕ) : ℕ := L % s ^ g / s ^ i % s

def rangeSum_2 (s g : ℕ) (f f' : ℕ → ℕ) : ℕ :=
  ((List.range g).map fun i => f' i * s ^ i).sum + s ^ g * ((List.range g).map fun i =>
    f i * s ^ i).sum

def RangeSumCondition (g N M : ℕ) {R : Type} [CommRing R] (ζ : R) (W : ℕ → ℕ → R) (L B : ℕ) : Prop :=
  let u := fun i => M / N * castLEInProof_3 N g B i
  let u' := fun i => M / N * castLEInProof_2 N g B i
  let l := castLEInProof_3 (N * M) g L
  let l' := castLEInProof_2 (N * M) g L
  W L B * ζ ^ ((List.range g).map fun i =>
    u' i * l i + M * ((l i + u i) / M * ((l' i + u' i) % M))).sum =
    ζ ^ ((List.range g).map fun i => u i * l' i + M ^ 2 * ((l i + u i) / M * ((l' i + u' i) / M)) +
      M * ((l' i + u' i) / M * ((l i + u i) % M))).sum *
        W (rangeSum_2 (N * M) g (fun i => (l i + u i) % M) fun i => (l' i + u' i) % M) 0

variable {g N M s : ℕ}

private theorem rangeIdentity_66 (f : ℕ → ℕ) : ((List.range g).map f).sum = ∑ i : Fin g, f i :=
  Finset.sum_range f

theorem symmApplyApplyEq (b : FactorialCarrier (Fin g) s) (i : Fin g) :
    castLEInProof_3 s g (finProdFinEquivFinFunctionFinEquiv b) i = b.1 i ∧
      castLEInProof_2 s g (finProdFinEquivFinFunctionFinEquiv b) i = b.2 i :=
  ⟨congrArg (fun c : FactorialCarrier (Fin g) s =>
    (c.1 i : ℕ)) ((CompletionCondition.freeChooseBasisIndex g s).symm_apply_apply b),
    congrArg (fun c : FactorialCarrier (Fin g) s =>
      (c.2 i : ℕ)) ((CompletionCondition.freeChooseBasisIndex g s).symm_apply_apply b)⟩

theorem rangeSumIdentity {f f' : ℕ → ℕ} (b : FactorialCarrier (Fin g) s) (h : ∀ i : Fin g, f i = b.1 i ∧
    f' i = b.2 i) :
    rangeSum_2 s g f f' = finProdFinEquivFinFunctionFinEquiv b := by
  simp [rangeSum_2, rangeIdentity_66, finProdFinEquivFinFunctionFinEquiv, h]

theorem powIffValuationIdentity [NeZero M] (hM : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsSymmPosDefCondition Ω)
    {W : ℕ → ℕ → ℂ}
    (polyInProof : ∀ r : FactorialCarrier (Fin g) M,
      intermediateFieldInProof_3 M Ω r = W (rangeSum_2 (N * M) g (castLEInProof_3 M g (finProdFinEquivFinFunctionFinEquiv r))
      (castLEInProof_2 M g (finProdFinEquivFinFunctionFinEquiv r))) 0) (l : FactorialCarrier (Fin g) (N * M))
        (b : FactorialCarrier (Fin g) N) :
    RangeSumCondition g N M (expInProof_3 (1 / M ^ 2)) W (finProdFinEquivFinFunctionFinEquiv l) (finProdFinEquivFinFunctionFinEquiv b) ↔
      valuationIdentity_4 N Ω (nNeValuation M (valuationInteger l)) b = W (finProdFinEquivFinFunctionFinEquiv l)
        (finProdFinEquivFinFunctionFinEquiv b) := by
  obtain ⟨j, hj⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (hj ▸ NeZero.ne M)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have M₁ : (M : ℝ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have d : M / N = j := by rw [hj, Nat.mul_div_cancel_left _ N₀.bot_lt]
  let r : FactorialCarrier (Fin g) M :=
    (fun i => Fin.ofNat M (l.1 i + j * b.1 i), fun i => Fin.ofNat M (l.2 i + j * b.2 i))
  let q : (Fin g → ℤ) × (Fin g → ℤ) :=
    (fun i => ((l.1 i + j * b.1 i) / M : ℕ), fun i => ((l.2 i + j * b.2 i) / M : ℕ))
  have mvPolynomialEqEval (c : ℕ) : (c : ℝ) / N = j * c / M := by
    rw [div_eq_div_iff N₁ M₁, hj]
    push_cast
    ring
  have one (a c : ℕ) :
    (M : ℝ)⁻¹ * ((a : ℤ) : ℝ) + c / N = ((a + j * c) % M : ℕ) / M +
    (((a + j * c) / M : ℕ) : ℤ) := by
    have : (((a + j * c) % M : ℕ) : ℝ) + M * ((a + j * c) / M : ℕ) = a + j * c := by
      exact_mod_cast Nat.mod_add_div _ M
    rw [mvPolynomialEqEval, Int.cast_natCast, Int.cast_natCast]
    field_simp
    linarith
  have e : nNeValuation M (valuationInteger l) + explicitBounds_4 b = explicitBounds_4 r + explicitBounds_2
    q := Prod.ext (funext fun i => one _ _) (funext fun i => one _ _)
  have power (n : ℕ) (t : ℂ) : expInProof_3 t ^ n = expInProof_3 (n * t) := by
    rw [expInProof_3, expInProof_3, ← Complex.exp_nat_mul, mul_left_comm]
  have col := polyInProof r
  simp only [rangeSum_2, rangeIdentity_66, symmApplyApplyEq] at col
  simp only [RangeSumCondition, rangeSum_2, rangeIdentity_66, symmApplyApplyEq, d]
  erw [← col]
  rw [eq_comm, ← div_eq_iff (pow_ne_zero _ (expNeZero _))]
  refine iff_of_eq (congrArg (· = _) ?_)
  rw [div_eq_iff (pow_ne_zero _ (expNeZero _)), valuationIdentityIdentity_8 h, expDifferentiable, e,
    addEqPow_2 h, ← expEqPow, ← expIdentity_4, ← mul_assoc,
    ← expIdentity_4, mul_right_comm, power, power, ← expIdentity_4, intermediateFieldInProof_3]
  congr 2
  simp only [explicitBounds, dotProduct, explicitBounds_4, mvPolynomialEqEval, nNeValuation, explicitBounds_2,
    valuationInteger, q, r, Fin.val_ofNat, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Int.cast_natCast, Nat.cast_sum, Int.cast_sum, Int.cast_mul,
      Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_one, one_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (l.1 i + j * b.1 i) / M = a, (l.2 i + j * b.2 i) / M = a', (l.1 i + j * b.1 i) % M = c,
    (l.2 i + j * b.2 i) % M = c'
  push_cast
  field_simp
  ring

theorem isPrimitiveRootIffAlgebraicNumbers [NeZero M] {ζ : AlgebraicClosureCarrier} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : AlgebraicClosureCarrier →+* ℂ, e ζ = expInProof_3 (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (expInProof_3 (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [expInProof_3]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ :=
    (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Polynomial

theorem surjectiveEqCone {L : intermediateFieldAlgebraicClosure_2} [NumberField L] {e E g} (X : AddMonoidEndSubmoduleAltData L e E (Fin g))
    {p : ℕ} [Fact p.Prime] {ε : algebraicClosureInProof →+* PadicAlgCl p} (t : p ≠ 2)
    {r : ℕ} (r₀ : r ≠ 0) (hRDivisibility : 8 ∣ r) (u : CompletionCondition.SubmoduleConditionCondition_29 ε fun b : FactorialCarrier (Fin g) r =>
      X.θ (explicitBounds_9 b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : ExplicitBoundsCarrier (Fin g) → F),
      CompletionCondition.MatrixCardRoundData E' θ' ∧
      SubmoduleCondition_25 2 θ' ∧ IsPrimitiveRootCondition_2 E' ∧ ∀ τ q, q ≠ 0 → ExplicitBoundsCondition_4 ε q τ.1 →
        ExplicitBoundsCondition_5 X.Φ τ 32 → ∀ a a' : ExplicitBoundsCarrier (Fin g), X.Φ τ a = a' →
        ∃ c, ∀ b, explicitBounds_24 4 E' θ' a b ^ q = c * explicitBounds_24 4 E' θ' a' b := by
  have h := CompletionCondition.injectiveRingHom_3 X.minpolyIdentity
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := surjectiveIff_2 ε
  obtain ⟨m, ϑ, m0, hθ, mulIdentity_5⟩ := CompletionCondition.mulDistinct_13 hR hρ t h hRDivisibility r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (CompletionCondition.normEqOne_7 h s).le⟩
  have k := CompletionCondition.subtypeSubtypeInjectiveGt_2 ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := CompletionCondition.valueNeZero_321 (F := F) t
  have s := k.submoduleAddZero t' hRDivisibility r₀ mulIdentity_5
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : CompletionCondition.MatrixCardRoundData (fun s => ε (E s)) fun a => ε (ϑ a) :=
    CompletionCondition.subtypeSubtypeInjectiveGt_2 (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : FactorialCarrier (Fin g) 4, ε (ϑ (a + explicitBounds_9 b)) ≠ 0 := by
    obtain ⟨b, o⟩ :=
      Function.ne_iff.1 (X.minpolyIdentity.sg.subalgebraOpensNeZero (m := 4) (by
        decide) four_ne_zero (explicitBounds_6 ((4 : ℚ)⁻¹ • a)))
    rw [IsAlgClosedValuationPrimesCondition.subalgebraOpensEqMul X.minpolyIdentity, explicitBounds_24, show 4 • (4 : ℚ)⁻¹ • a = a by
      module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := CompletionCondition.fourNeZeroFinCases k t' s fun a => by
    obtain ⟨b, o⟩ :=
      CompletionCondition.normEqOne_17 k' two (CompletionCondition.normEqOne_7 h) (fun a =>
      (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun m hm => ?_, fun τ q q₀ f fx a a' u => ?_⟩
  · have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have p1 : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_
        (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.minpolyIdentity.ex, expInProof_3]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic m ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : ExplicitBoundsCarrier (Fin g) → FactorialCarrier (Fin g) 4 → R,
      (∀ a b, explicitBounds_24 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b,
        explicitBounds_24 4 E X.θ a b = m * x a b :=
    ⟨fun a b => w (explicitBounds_7 (explicitBounds_9 b) (4 • a)) * ϑ (4 • a + explicitBounds_9 b),
      fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [explicitBounds_24, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := CompletionCondition.mulIdentity_388 X fx u
  simp only [v]
  refine (CompletionCondition.cNePow_3 hR hρ q₀ f (κ := y * m / τ.1 m) (fun b => ?_) (by
    simpa only [v] using CompletionCondition.valueNeZero_246 k s' a)
    (by simpa only [v] using CompletionCondition.valueNeZero_246 k s' a')).imp fun _ => And.right
  have := hy b
  rw [v', v', map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero τ.1).2 m0), mul_comm, this, mul_assoc]

variable {L : intermediateFieldAlgebraicClosure_2} [NumberField L] {e : algebraicClosureInProof →+* ℂ} {E : ℚ →
    algebraicClosureInProof} {g p : ℕ} (X : AddMonoidEndSubmoduleAltData L e E (Fin g)) [Fact p.Prime]
  {ε : algebraicClosureInProof →+* PadicAlgCl p} (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (hRDivisibility : 8 ∣ r)
include t r₀ hRDivisibility

theorem primQuotientAddGroup (u : CompletionCondition.SubmoduleConditionCondition_29 ε fun b : FactorialCarrier (Fin g) r =>
    X.θ (explicitBounds_9 b)) {τ} (f : ExplicitBoundsCondition_4 ε 1 τ.1)
    (fx : ExplicitBoundsCondition_5 X.Φ τ 32) {N} (n : ¬ p ∣ N) : ExplicitBoundsCondition_5 X.Φ τ N := fun y o => by
  obtain ⟨F, _, _, E, θ, h, s, prim, k⟩ := surjectiveEqCone X t r₀ hRDivisibility u
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, w⟩ := k τ 1 one_ne_zero f fx a a' e.symm
  exact e.symm.trans (CompletionCondition.submoduleIdentity_107 h (CompletionCondition.valueNeZero_321 t) s
    prim (mt (CharP.cast_eq_zero_iff F p N).1 n) (by
    rw [e, smul_sub, ← map_nsmul, o, map_zero, sub_zero]) (funext fun b =>
      (pow_one _).symm.trans (w b))).symm

theorem minpolyIdentityPrimeDvdPrimeIffEqGt (u : ∀ τ : algebraicClosureInProof_2 L, ExplicitBoundsCondition_4 ε 1 τ.1 → ∀ j,
    ExplicitBoundsCondition_5 X.Φ τ (2 ^ j)) :
    CompletionCondition.SubmoduleConditionCondition_29 ε fun b : FactorialCarrier (Fin g) r => X.θ (explicitBounds_9 b) := fun c => by
  obtain ⟨a, -, z, m⟩ :=
    submoduleDistinct_4 X.avImpl X.minpolyIdentity (fun d =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d)) ε u
  obtain ⟨b, hb, q⟩ := (m (explicitBounds_9 c)).2
  obtain ⟨d, hd⟩ := subMemSubmodule_3 r₀ (c := explicitBounds_9 c + b) (by
    rw [smul_add]
    exact add_mem (submoduleMembership_13 r₀ c) (submoduleMembership_33
      (.trans (by decide) hRDivisibility) hb))
  have := (CompletionCondition.injectiveRingHom_3 X.minpolyIdentity).matrixInProof_21.mapsToIdentity (explicitBounds_9 d) _ hd
  rw [add_sub_cancel] at this
  rw [this, map_mul, norm_mul,
    CompletionCondition.normEqOne_7 (CompletionCondition.injectiveRingHom_3 X.minpolyIdentity), one_mul] at q
  refine ⟨d, ?_, fun o => z (by simpa [o] using q.symm), fun d' => q ▸ (m _).1⟩
  convert sub_mem (submoduleMembership_33 (by
    decide : 2 ∣ 4) hb) (nsmul_mem hd 4) using 1
  module

end ExplicitAbelianVarieties

end
