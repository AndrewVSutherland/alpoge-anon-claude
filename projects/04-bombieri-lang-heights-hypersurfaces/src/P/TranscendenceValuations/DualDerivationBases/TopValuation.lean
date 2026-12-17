import P.TranscendenceValuations.ResidueMaps.TransitionMap
import P.TranscendenceValuations.SeparableDerivations.PsiIsTranscendenceBasis
import P.TranscendenceValuations.DualDerivationBases.TransitionMap
import P.TranscendenceValuations.TrdegIntermediateFields.VanishingIdealIff
set_option autoImplicit false
noncomputable section
namespace UniformPoints.IntermediateFieldCardCoeTheory.C
open Set UniformBounds Filter
open ValuationHeightToolkit (Over)
open UniformBoundedness.ReductionModP.J (evalInProof)
open UniformBoundedness.Val (Top valuationPos)
open UniformPoints.ValueGroupValuationLeOneIffTheory.W (natDegreeBound valuationBound_28)
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ]

theorem valuationLePow (z : σ → K) {a : K} (m : a ∈ Algebra.adjoin k (range z)) : ∀ᶠ c : ℕ in atTop, ∀ O, Over k O → O.valuation a ≤ ht z O ^ c := by
  induction m using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    exact (eventually_ne_atTop 0).mono fun c n O _ => (heightBound z O i).trans (le_self_pow₀ (oneBound_2 z O) n)
  | algebraMap r => exact .of_forall fun c O o => ((O.valuation_le_one_iff _).2 (o r)).trans (one_le_pow₀ (oneBound_2 z O))
  | add x y _ _ p q => exact (p.and q).mono fun c h O o => O.valuation.map_add_le (h.1 O o) (h.2 O o)
  | mul x y _ _ p q =>
    obtain ⟨c, h⟩ := (p.and q).exists
    exact (eventually_ge_atTop (c + c)).mono fun c' l O o => by
      rw [map_mul]
      exact (mul_le_mul' (h.1 O o) (h.2 O o)).trans ((pow_add _ _ _).ge.trans (pow_le_pow_right₀ (oneBound_2 z O) l))

theorem zilberPinkConjectureEqToL {z : σ → K} (b : IsTranscendenceBasis k z) (τ : K) : ∀ᶠ c : ℕ in atTop, ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht ![τ] O ≤ ht z O ^ c := by
  obtain ⟨p, p0, e⟩ := b.isAlgebraic.isAlgebraic τ
  filter_upwards [(eventually_all_finset (Finset.range (p.natDegree + 1))).2 fun i _ => valuationLePow z (p.coeff i).2] with c h
  refine ⟨p.leadingCoeff, fun q => Polynomial.leadingCoeff_ne_zero.2 p0 (Subtype.ext q), fun O o => ?_⟩
  rcases le_total (O.valuation τ) 1 with l | l
  · exact (mul_le_of_le_one_right' (heightLogHeight le_rfl (by simpa using l))).trans (h _ (Finset.self_mem_range_succ _) O o)
  refine (mul_le_mul' le_rfl (heightLogHeight l (by simp))).trans (le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans_le l) p.natDegree))
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at e
  rw [mul_right_comm, ← map_pow, ← map_mul, ← O.valuation.map_neg, ← map_mul]
  refine (congrArg (fun x => O.valuation (x * τ)) e).ge.trans ?_
  rw [Finset.sum_mul]
  refine O.valuation.map_sum_le fun i n => ?_
  rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, ← pow_succ, map_mul, map_pow, map_pow]
  exact mul_le_mul' (h i (Finset.mem_range.2 ((Finset.mem_range.1 n).trans (Nat.lt_succ_self _))) O o) (pow_le_pow_right₀ l (Finset.mem_range.1 n))

theorem powMembership_44 {O : ValuationSubring K} {l : K} (t : Top O l) {h : σ → K} (n : ∀ i, h i ≠ 0) : ∃ B : ℕ, ∀ i, l ^ B * h i ∈ O ∧ l ^ B / h i ∈ O := by
  have : ∀ y ≠ (0 : K), ∀ᶠ B : ℕ in atTop, l ^ B / y ∈ O := fun y y0Impl => (t.2.2 y y0Impl).elim fun m q => (eventually_ge_atTop m).mono fun B a =>
    (natDegreeBound y0Impl).2 ((map_pow _ _ _).trans_le ((pow_le_pow_of_le_one zero_le t.2.1.le a).trans q))
  exact (eventually_all.2 fun i => ((this _ (inv_ne_zero (n i))).mono fun B a => by rwa [div_inv_eq_mul] at a).and (this _ (n i))).exists

theorem adjoinLeSubmodule (δ : Derivation k K K) {O : ValuationSubring K} (o : Over k O) {S : Set K} (h : ∀ a ∈ S, a ∈ O ∧ δ a ∈ Algebra.adjoin k S) :
    ∀ a ∈ Algebra.adjoin k S, a ∈ O ∧ δ a ∈ Algebra.adjoin k S := fun a m => by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact ⟨o r, (δ.map_algebraMap r).symm ▸ zero_mem _⟩
  | add x y _ _ p q => exact ⟨add_mem p.1 q.1, map_add δ x y ▸ add_mem p.2 q.2⟩
  | mul x y a b p q => exact ⟨mul_mem p.1 q.1, δ.leibniz x y ▸ add_mem (mul_mem a q.2) (mul_mem b p.2)⟩

theorem fderivIdentity_6 (δ : Derivation k K K) (h x : K) : h * δ x⁻¹ = -(h * δ x) * x⁻¹ ^ 2 ∧ h * δ x⁻¹ = -(h * δ x / x) * x⁻¹ ^ 1 := by
  rw [δ.leibniz_inv, smul_eq_mul]
  exact ⟨by ring, by ring⟩

theorem aevalEqRange {O : ValuationSubring K} {g π X : K} {m : ℕ} (p : π ≠ 0) (h : O.valuation (g * π ^ (m - m ⌈/⌉ 0) / X) ≤ O.valuation π ^ m) : g / X ∈ O := by
  rw [ceilDiv_zero, Nat.sub_zero, mul_div_right_comm, map_mul, map_pow, mul_le_iff_le_one_left (pow_pos (valuationPos p) m)] at h
  exact (O.valuation_le_one_iff _).1 h

theorem flat {O : ValuationSubring K} {g J P : K} {m : ℕ} (j : J ≠ 0) (q : P ∈ O) (h : O.valuation g ≤ 1 * O.valuation J ^ m) : g / (J / P) ^ m ∈ O := by
  rw [div_pow, div_div_eq_mul_div, mul_div_right_comm]
  exact mul_mem ((natDegreeBound (pow_ne_zero m j)).2 (by rwa [map_pow, ← one_mul (_ ^ m)])) (pow_mem q m)

theorem algebraMapGt {O : ValuationSubring K} {a f Θ X : K} {m : ℕ} (pairIdentity : f ≠ 0) (l : O.valuation a ≤ O.valuation f) (h : f * Θ ^ m / X ^ m ∈ O) : a / (X / Θ) ^ m ∈ O := by
  have := mul_mem ((natDegreeBound pairIdentity).2 l) h
  rwa [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ pairIdentity, ← div_div_eq_mul_div, ← div_pow] at this

theorem factorialBound {O : ValuationSubring K} {f : K} (pairIdentity : f ≠ 0) : f⁻¹ ∈ O ↔ 1 ≤ O.valuation f := by rw [← one_div, natDegreeBound pairIdentity, map_one]

variable [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}
theorem elimBound_2 {u : σ → K} (h : evalInProof D u ≠ 0) (j : σ) : u j ≠ 0 := fun e => h (Matrix.det_eq_zero_of_column_eq_zero j fun a => by simp [e])

variable [CharZero k] (fg : IntermediateFieldCharZeroCondition k K) (isHomogeneousIdentity : subringInProof_4 z D)
include isHomogeneousIdentity
theorem monicEqAlgebraMap : ∃ (y : Fin (Fintype.card σ) → K) (θ : K), IsTranscendenceBasis k y ∧ IntermediateField.adjoin k (insert θ (range y)) = ⊤ := by
  have := isHomogeneousIdentity.fin
  have := isHomogeneousIdentity.totalDegreeEqAeval_2
  obtain ⟨θ, h⟩ := Field.exists_primitive_element (IntermediateField.adjoin k (range z)) K
  refine ⟨z ∘ (Fintype.equivFin σ).symm, θ, (isTranscendenceBasis_equiv _).2 isHomogeneousIdentity.tb, ?_⟩
  rw [(Equiv.surjective _).range_comp, ← union_singleton, ← IntermediateField.adjoin_adjoin_left, h, IntermediateField.restrictScalars_top]
include fg
theorem isPrimeIffEval (uniformBounds_2 : RelativeInequalityAtCardCondition) (vEqZero : MatrixIsHomogeneousCondition) (d2 : UpdateSubringCondition) {h w : σ → K} {D' : σ → Derivation k K K} (f' : subringInProof_4 h D') {O : ValuationSubring K} {i : σ} (d : IsTranscendenceBasisValuation k O w i)
    (logLeNatAbs : ∀ a c, O.valuation (h a * D' a c) ≤ O.valuation c) : ∃ π, IooCarrierCondition O π ∧ ∀ m g, BoundedByJacobianPower D O m g 1 → O.valuation (g / (evalInProof D h / ∏ a, h a) ^ m) ≤ O.valuation π ^ m := by
  obtain ⟨comapInProof, -, ⟨π, un⟩, up, -⟩ := d2 k K fg σ O w i d
  refine ⟨π, un, fun m g a => ?_⟩
  obtain ⟨j0Impl, ch⟩ := (vEqZero k K fg σ h f'.tb).2 z D isHomogeneousIdentity
  rw [(uniformBounds_2 k K fg σ z D isHomogeneousIdentity O comapInProof).2.1 _ i m g 1 (up π un) (by rwa [Function.update_self]), one_mul, ch D' f'] at a
  have r := valuationBound_28 O (Matrix.of fun a b => D' a (Function.update w i π b)) h _ i (d2 k K fg σ O _ i (up π un)).2.1 fun a b => logLeNatAbs a _
  rw [Function.update_self] at r
  rw [div_eq_mul_inv, ← inv_pow, map_mul, map_pow]
  refine (mul_le_mul' a le_rfl).trans ?_
  rw [← mul_pow, ← map_mul, inv_div, mul_right_comm, mul_div_cancel₀ _ j0Impl]
  exact pow_le_pow_left' r m

theorem evalNeTop (chartImpl : ValuationSubringOverCondition_4) {O O₁ : ValuationSubring K} (o : Over k O) (le : O ≤ O₁) (evalEqSuccAbove : ∀ b ≠ 0, O₁.valuation b < 1 → Top O b) {m : ℕ} (m0 : 0 < m) {g : K} (g0Impl : g ≠ 0)
    (reg : KillKillData k O₁ → BoundedByJacobianPower D O₁ m g 1) {h : σ → K} (j0Impl : evalInProof D h ≠ 0) (l : O₁.valuation (g / (evalInProof D h / ∏ a, h a) ^ m) < 1) :
    ∃ (ε : K) (h : σ → K), evalInProof D h ≠ 0 ∧ Top O ε ∧ g / (ε * (evalInProof D h / ∏ a, h a)) ^ m ∈ O := by
  have nz : ∀ {h : σ → K}, evalInProof D h ≠ 0 → evalInProof D h / ∏ a, h a ≠ 0 := fun j => div_ne_zero j (Finset.prod_ne_zero_iff.2 fun a _ => elimBound_2 j a)
  by_cases q : ∃ π, IooCarrierCondition O₁ π
  swap
  · obtain ⟨a, a0, a1, a2⟩ := ValuationSurjectivePosIffTheory.IsAlgClosedLamCondition_2.aevalIdentity_16 O₁ (fun π p0 p1 => by_contra fun n => q ⟨π, p0, p1, fun a b => not_lt.1 fun c => n ⟨a, b, c⟩⟩) (m + 1)
      (div_ne_zero g0Impl (pow_ne_zero _ (nz j0Impl))) l
    refine ⟨a, h, j0Impl, evalEqSuccAbove a a0 a1, (O.valuation_le_one_iff _).1 (evalEqSuccAbove _ (div_ne_zero g0Impl (pow_ne_zero _ (mul_ne_zero a0 (nz j0Impl)))) (lt_of_le_of_lt ?_ a1)).2.1.le⟩
    rwa [mul_pow, mul_comm, ← div_div, map_div₀, map_pow, div_le_iff₀ (pow_pos (valuationPos a0) m), ← pow_succ']
  obtain ⟨π, p0, p1, p2⟩ := q
  have o₁ : Over k O₁ := fun c => le (o c)
  obtain ⟨u, hu, b⟩ := reg ⟨ValuationSurjectivePosIffTheory.IsAlgClosedLamCondition_2.isDiscreteValuationRingNeTop O₁ (π := ⟨π, (O₁.valuation_le_one_iff _).1 p1.le⟩) (fun e => p0 (congrArg Subtype.val e)) ((O₁.valuation_lt_one_iff _).2 p1) fun x x0 => by
    have x0 : (x : K) ≠ 0 := fun e => x0 (Subtype.ext e)
    obtain ⟨M, c⟩ := (evalEqSuccAbove π p0 p1).2.2 x x0
    exact ValuationSurjectivePosIffTheory.IsAlgClosedLamCondition_2.finrankEqSubmodule O₁ p0 p2 M x x.2 ((map_pow _ _ _).ge.trans ((natDegreeBound x0).1 (le ((natDegreeBound x0).2 ((map_pow _ _ _).trans_le c))))), o₁⟩
  obtain ⟨n, e, h, δ, c, he, j0Impl, s⟩ := chartImpl k K fg σ z D isHomogeneousIdentity O₁ o₁ π p0 u hu
  have e1 : ∀ j, O₁.valuation (e j) ≤ 1 := fun j => (O₁.valuation_le_one_iff _).2 (he j)
  have subalgebraInProof_4 : ∏ j, e j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => c.ne.2 j
  have E1Impl : O₁.valuation (∏ j, e j) < 1 := by
    rw [map_prod]
    refine (Finset.prod_le_one fun j _ => e1 j).lt_of_ne fun q => p1.ne ?_
    rw [c.mon.1, map_prod]
    exact Finset.prod_eq_one fun j a => by rw [map_zpow₀, (Finset.prod_eq_one_iff_of_le_one fun j _ => e1 j).1 q j a, one_zpow]
  rw [logLeNatAbs, mul_div_assoc, natDegreeBound (mul_ne_zero subalgebraInProof_4 (nz j0Impl))] at s
  have x0 := pow_ne_zero m (mul_ne_zero subalgebraInProof_4 (nz j0Impl))
  have x1 := (O₁.valuation_le_one_iff _).2 ((natDegreeBound x0).2 (b.trans (by rw [one_mul, map_pow]; exact pow_le_pow_left' s m)))
  rcases O.mem_or_inv_mem (g / ((∏ j, e j) * (evalInProof D h / ∏ a, h a)) ^ m) with t | t
  · exact ⟨_, h, j0Impl, evalEqSuccAbove _ subalgebraInProof_4 E1Impl, t⟩
  refine ⟨_, h, j0Impl, evalEqSuccAbove _ (mul_ne_zero subalgebraInProof_4 (div_ne_zero g0Impl x0)) (by rw [map_mul]; exact (mul_le_of_le_one_right' x1).trans_lt E1Impl), ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  rw [mul_right_comm, mul_pow, ← div_div, pow_succ (_ / _), div_mul_cancel_right₀ (div_ne_zero g0Impl x0), ← inv_pow]
  exact pow_mem t m
end UniformPoints.IntermediateFieldCardCoeTheory.C
