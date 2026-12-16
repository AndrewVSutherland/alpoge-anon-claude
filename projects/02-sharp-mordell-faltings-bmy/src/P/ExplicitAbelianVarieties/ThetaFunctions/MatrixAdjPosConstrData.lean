import Mathlib.Algebra.Module.StablyFree.Basic
import P.ExplicitAbelianVarieties.ThetaFunctions.ExplicitBoundsCondition
import P.ExplicitAbelianVarieties.ThetaFunctions.DotProductAddDifferentiableOn

section

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def ExpDifferentiableExplicitBounds (Ω : Matrix n n ℂ) (L : AddSubgroup (ExplicitBoundsCarrier n)) (F : FinInProof n → ℂ) :
    Prop :=
  DifferentiableExpCondition Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧
    expDifferentiable 1 (explicitBounds_6 b) F = ε • F

structure AlgebraicClosureAddMonoidEndConstr {M : intermediateFieldAlgebraicClosure_2} (E : ℚ → algebraicClosureInProof) (θ : ExplicitBoundsCarrier n →
    algebraicClosureInProof) (Φ : algebraicClosureInProof_2 M →* AddMonoid.End (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n)) :
    Prop where
  matrixInProof_21 : ∀ r, 2 ≤ r → EvenSubmoduleCardAddSubgroupData r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, SubmoduleCondition_35 E θ g.1 N U ∧ ∀ a : ExplicitBoundsCarrier n,
    N • a ∈ submoduleInProof_55 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset algebraicClosureInProof, ∀ g : algebraicClosureInProof_2 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  existsMvPolynomialTotalDegree : ∃ m, ∀ g : algebraicClosureInProof_2 M, PrimeAlgebraicClosureCondition m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  ofRealIdentity : ∀ e : algebraicClosureInProof →+* ℂ, ∃ Ω F, IsSymmPosDefCondition Ω ∧ ExpDifferentiableExplicitBounds Ω (submoduleInProof_55 n) F ∧
    ∀ N : ℕ, N ≠ 0 → ∃ U : ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n,
    (∀ l ∈ submoduleInProof_55 n, U l ∈ submoduleInProof_55 n) ∧ ∀ a, N • a ∈ submoduleInProof_55 n →
      e (θ a) = F (explicitBounds_6 (U a)) ∧
      ∀ b, N • b ∈ submoduleInProof_55 n →
        e (E (explicitBounds_7 a b)) = expInProof_3 (explicitBounds_7 (U a) (U b))

structure AlgebraicClosureMatrixExpConstrData (e : algebraicClosureInProof →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ →
    algebraicClosureInProof) (θ : ExplicitBoundsCarrier n → algebraicClosureInProof) : Prop where
  sg : IsSymmPosDefCondition Ω
  ex : ∀ t, e (E t) = expInProof_3 t
  polynomialMvPolynomial : ∀ a, expInProof_6 Ω (explicitBounds_6 a) = c * e (θ a)

end ExplicitBounds.ThetaFunctions

end

namespace ExplicitBounds.ThetaFunctions

open Matrix
open NumberField
section
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def MatrixCondition_23 (Ω : Matrix n n ℂ) (Ω' : Matrix n' n' ℂ) (φ : ExplicitBoundsCarrier n → ExplicitBoundsCarrier n') :
    Prop :=
  ∃ N : Matrix n' n ℂ, ∀ a, explicitBounds_3 Ω' (explicitBounds_6 (φ a)) = N *ᵥ explicitBounds_3 Ω
    (explicitBounds_6 a)

end

end ExplicitBounds.ThetaFunctions

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions

open Matrix
open NumberField

structure AlgebraicClosureAddMonoidEndConstr_2 {n : Type} [Fintype n] [DecidableEq n] {M : intermediateFieldAlgebraicClosure_2} (E : ℚ →
    algebraicClosureInProof) (θ : ExplicitBoundsCarrier n → algebraicClosureInProof)
    (Φ : algebraicClosureInProof_2 M →* AddMonoid.End (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, SubmoduleCondition_35 E θ g.1 N U ∧ ∀ a : ExplicitBoundsCarrier n,
    N • a ∈ submoduleInProof_55 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset algebraicClosureInProof, ∀ g : algebraicClosureInProof_2 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

structure MatrixLinMatrixConditionConstrData {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n') (N : ℕ) : Prop where
  lin : ∀ i, MatrixCondition_23 Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, explicitBounds_7 (φ i a) (φ i b) = explicitBounds_7 a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ submoduleInProof_55 n, N • φ i a ∈ submoduleInProof_55 n'

end ExplicitBounds.ThetaFunctions

end

end

section

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : intermediateFieldAlgebraicClosure_2} [NumberField M] {E : ℚ →
    algebraicClosureInProof} {θ : ExplicitBoundsCarrier n → algebraicClosureInProof}
  {Φ : algebraicClosureInProof_2 M →* AddMonoid.End (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n)} {e : algebraicClosureInProof →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (ExplicitBoundsCarrier n)} {R : Finset (ExplicitBoundsCarrier n)} {F : FinInProof n → ℂ}
section
open Complex

theorem existsSurjective (h : IsSymmPosDefCondition Ω) :
    ∃ J : FinInProof n → FinInProof n, (∀ a, explicitBounds_3 Ω (J a) = Complex.I • explicitBounds_3 Ω a) ∧
    (∀ a b, explicitBounds (J a) (J b) = explicitBounds a b ∧
      explicitBounds (J a) b = explicitBounds (J b) a) ∧
      ∀ a ≠ 0, 0 < explicitBounds (J a) a := by
  obtain ⟨E, hE⟩ := h.existsToFunMapAdd
  choose J hJImpl using fun a => E.surjective (Complex.I • explicitBounds_3 Ω a)
  rw [hE] at hJImpl
  have d := addIdentity_156 h.1
  have im : ∀ a b : FinInProof n,
    (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω b).im = a.1 ⬝ᵥ Ω.map im *ᵥ b.1 := fun a b => by
    rw [dotProductGt, ← mulVecDotProductGt]
    simp [explicitBounds_3, explicitBounds_5]
  refine ⟨J, hJImpl, fun a b => ?_, fun a ha => ?_⟩
  · have e₁ := d (J a) (J b)
    have e₂ := d (J a) b
    have e₃ := d (J b) a
    simp only [hJImpl, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
    have : (explicitBounds (J a) (J b) : ℂ) = explicitBounds a b + Complex.I *
      (explicitBounds (J a) b - explicitBounds (J b) a) := by
      linear_combination -e₁ + Complex.I * e₂ - Complex.I * e₃ + d a b +
        (explicitBounds_5 b.1 ⬝ᵥ explicitBounds_3 Ω a - explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω b) * I_mul_I
    exact ⟨by simpa using congrArg Complex.re this, by simpa [sub_eq_zero] using (congrArg
      Complex.im this).symm⟩
  · have e₁ := congrArg Complex.re (d (J a) a)
    have e₂ := im (J a) (J a)
    simp only [hJImpl, dotProduct_smul, smul_eq_mul, add_re, I_mul_re, I_mul_im, ofReal_re, im] at e₁ e₂
    have p := fun x => h.2.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at p
    refine (add_nonneg (p a.1) (p (J a).1)).lt_of_ne' (fun q => ha ?_) |>.trans_eq (by linarith)
    have z : ∀ x : n → ℝ, x ⬝ᵥ Ω.map Complex.im *ᵥ x = 0 → x = 0 := fun x e => by_contra fun n =>
      (h.2.dotProduct_mulVec_pos n).ne' e
    have a1 := z a.1 (by linarith [p a.1, p (J a).1])
    have a2 := z (J a).1 (by linarith [p a.1, p (J a).1])
    refine Prod.ext a1 (funext fun i => ?_)
    have := (congrArg (fun v => (v i).im) (hJImpl a)).symm
    simpa [explicitBounds_3, a1, a2, explicitBounds_5, mulVec, dotProduct] using this

variable (Ω) in
noncomputable def matrixInProof_719 (T : FinInProof n → FinInProof n) : Matrix n n ℂ :=
  (Matrix.of fun j => explicitBounds_3 Ω (T (Pi.single j 1, 0)))ᵀ

variable (Ω) in
noncomputable def matrixInProof_884 (T : FinInProof n → FinInProof n) : Matrix n n ℂ :=
  (Matrix.of fun j => explicitBounds_3 Ω (T (0, Pi.single j 1)))ᵀ

omit [DecidableEq n] in
theorem bijectiveInProof_21 {T : FinInProof n →ₗ[ℝ] FinInProof n} (hs : ∀ a b,
    explicitBounds (T a) (T b) = explicitBounds a b) :
    Function.Bijective T := by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [explicitBounds, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg,
      sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by
      linarith))
  exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩

theorem matrixDistinct_4 (h : IsSymmPosDefCondition Ω)
    {T₀ : FinInProof n →ₗ[ℝ] FinInProof n} (k : ∀ a b,
    explicitBounds (T₀ a) (T₀ b) = explicitBounds a b) :
    (matrixInProof_884 Ω T₀).det ≠ 0 ∧
      IsSymmPosDefCondition ((matrixInProof_884 Ω T₀)⁻¹ * matrixInProof_719 Ω T₀) ∧
      ∀ a, explicitBounds_3 Ω (T₀ a) = matrixInProof_884 Ω T₀ *ᵥ explicitBounds_3
        ((matrixInProof_884 Ω T₀)⁻¹ * matrixInProof_719 Ω T₀) a := by
  obtain ⟨T, rfl⟩ : ∃ T : FinInProof n ≃ₗ[ℝ] FinInProof n, T₀ = T :=
    ⟨.ofBijective T₀ (bijectiveInProof_21 k), rfl⟩
  replace k : ∀ a b, explicitBounds (T a) (T b) = explicitBounds a b := k
  obtain ⟨J, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := existsSurjective h
  obtain ⟨E, hE⟩ := h.existsToFunMapAdd
  let φ := T.trans E.toLinearEquiv
  have equivOfBijective_10 : ∀ a, φ a = explicitBounds_3 Ω (T a) := fun a => congrFun hE _
  let K := fun a => T.symm (J (T a))
  have φK : ∀ a, φ (K a) = Complex.I • φ a := fun a => by rw [equivOfBijective_10, equivOfBijective_10, T.apply_symm_apply, j1Impl]
  have k' : ∀ a b, explicitBounds (T.symm a) b = explicitBounds a (T b) := fun a b => by
    rw [← k, T.apply_symm_apply]
  have k2Impl : ∀ a b, explicitBounds (K a) (K b) = explicitBounds a b ∧
    explicitBounds (K a) b = explicitBounds (K b) a := fun a b =>
    ⟨by rw [k', T.apply_symm_apply, (j2Impl _ _).1, k], by rw [k', k', (j2Impl _ _).2]⟩
  have k3 : ∀ a ≠ 0, 0 < explicitBounds (K a) a := fun a ha => k' _ _ ▸ hValuationSubringGtPowerSeries _ (by simpa using ha)
  have e : ∀ a : FinInProof n,
    φ a = matrixInProof_719 Ω T.toLinearMap *ᵥ explicitBounds_5 a.1 + matrixInProof_884 Ω
    T.toLinearMap *ᵥ explicitBounds_5 a.2 :=
    fun a => by
      conv_lhs => rw [show a = ∑ i, a.1 i • (Pi.single i 1, 0) + ∑ i, a.2 i • (0, Pi.single i 1) by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
      simp only [map_add, map_sum, map_smul]
      simp only [equivOfBijective_10]
      ext i
      simp [matrixInProof_719, matrixInProof_884, mulVec, dotProduct, explicitBounds_5, mul_comm]
  generalize matrixInProof_719 Ω T.toLinearMap = A, matrixInProof_884 Ω T.toLinearMap = N at e ⊢
  have c0 : explicitBounds_5 (0 : n → ℝ) = 0 := valueEqZero_164
  have u : IsUnit N := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero N.mulVecLin).2
    fun v q => by
      have s : v = explicitBounds_5 (fun i => (v i).re) + Complex.I • explicitBounds_5 fun i =>
        (v i).im := by
        ext i
        simp [explicitBounds_5, mul_comm Complex.I]
      generalize (fun i => (v i).re) = x, (fun i => (v i).im) = y at s
      subst s
      have z : (0, x) + K (0, y) = 0 := φ.map_eq_zero_iff.1 (by
        rw [map_add, φK, e, e]
        simpa [c0, mulVec_add, mulVec_smul] using q)
      have y0Impl : ((0, y) : FinInProof n) = 0 := by_contra fun m => (k3 _ m).ne' (by
        rw [eq_neg_of_add_eq_zero_right z]
        simp [explicitBounds])
      obtain rfl : y = 0 := congrArg Prod.snd y0Impl
      simp only [mulVecLin_apply, c0, smul_zero, add_zero] at q ⊢
      have : φ (0, x) = 0 := by rw [e, c0, mulVec_zero, zero_add, q]
      rw [show x = 0 from congrArg Prod.snd (φ.map_eq_zero_iff.1 this), c0])
  have u' := (isUnit_iff_isUnit_det _).1 u
  have p : ∀ a, N *ᵥ explicitBounds_3 (N⁻¹ * A) a = φ a := fun a => by
    rw [explicitBounds_3, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u', e]
  generalize N⁻¹ * A = W at p
  have w : ∀ x, K (0, W.map im *ᵥ x) = (x, -(W.map Complex.re *ᵥ x)) := fun x =>
    φ.injective (by
      rw [φK, ← p, ← p, ← mulVec_smul]
      congr 1
      ext i
      apply Complex.ext <;> simp [explicitBounds_3, explicitBounds_5, mulVec, dotProduct])
  have s1 : ∀ i j, (W i j).re = (W j i).re ∧ (W i j).im = (W j i).im := fun i j => by
    have := k2Impl (0, W.map im *ᵥ Pi.single i 1) (0, W.map im *ᵥ Pi.single j 1)
    simp only [w] at this
    simpa [explicitBounds, sub_eq_zero, neg_add_eq_zero] using this
  refine ⟨u'.ne_zero, ⟨Matrix.ext fun i j => Complex.ext (s1 j i).1 (s1 j i).2,
    .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simpa using (s1 j i).2) fun x hx => ?_⟩,
    fun a => (equivOfBijective_10 a).symm.trans (p a).symm⟩
  have := k3 (0, W.map im *ᵥ x) fun q => hx (by
    have := w x
    rw [q] at this
    have z : φ (K 0) = 0 := by rw [φK, map_zero, smul_zero]
    rw [φ.map_eq_zero_iff.1 z] at this
    exact (congrArg Prod.fst this).symm)
  rw [w] at this
  simpa [explicitBounds] using this

end

omit [Fintype n] [DecidableEq n] in
theorem explicitBoundsIdentity_7 (a b : ExplicitBoundsCarrier n) :
    explicitBounds_6 (a + b) = explicitBounds_6 a + explicitBounds_6 b := by ext <;> simp [explicitBounds_6]

omit [DecidableEq n] in
theorem dotProductEq_3 (a b : ExplicitBoundsCarrier n) :
    explicitBounds (explicitBounds_6 a) (explicitBounds_6 b) = explicitBounds_7 a b := by
      simp [explicitBounds, explicitBounds_7, explicitBounds_6, dotProduct]

theorem denseRangeInProof_4 : DenseRange (explicitBounds_6 : ExplicitBoundsCarrier n → FinInProof n) :=
  denseInProof_9.mono fun _ => xIdentity_11

theorem existsAddMonoidHomMk_2 {T : ExplicitBoundsCarrier n ≃ₗ[ℚ] ExplicitBoundsCarrier n} (h : ∀ a b,
    explicitBounds_7 (T a) (T b) = explicitBounds_7 a b) :
    ∃ T' : FinInProof n →L[ℝ] FinInProof n, (∀ a, T' (explicitBounds_6 a) = explicitBounds_6 (T a)) ∧ ∀ a b,
      explicitBounds (T' a) (T' b) = explicitBounds a b := by
  let r : ExplicitBoundsCarrier n →ₗ[ℚ] FinInProof n :=
    (AddMonoidHom.mk' explicitBounds_6 explicitBoundsIdentity_7).toRatLinearMap
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T' := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => explicitBounds_6 (T (b' i)))
  have e : ∀ a, T' (explicitBounds_6 a) = explicitBounds_6 (T a) := LinearMap.congr_fun (b'.ext
    (f₁ := (T'.toLinearMap.restrictScalars ℚ).comp r) (f₂ := r.comp T.toLinearMap) fun i => by
      have : explicitBounds_6 (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [explicitBounds_6, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (explicitBounds_6 (b' i)) = _
      rw [this, b.constr_basis]
      rfl)
  refine ⟨T', e, fun x y => denseRangeInProof_4.induction_on₂ (p := fun x y =>
    explicitBounds (T' x) (T' y) = explicitBounds x y)
    (isClosed_eq (by unfold explicitBounds; fun_prop) (by
      unfold explicitBounds; fun_prop)) (fun a b => ?_) x y⟩
  rw [e, e, dotProductEq_3, dotProductEq_3, h]

end ExplicitBounds.ThetaFunctions

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : intermediateFieldAlgebraicClosure_2} [NumberField M]
  {E : ℚ → algebraicClosureInProof} {θ : ExplicitBoundsCarrier n → algebraicClosureInProof} {Φ : algebraicClosureInProof_2 M →* AddMonoid.End
    (ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n)} {θ' : ExplicitBoundsCarrier n' → algebraicClosureInProof}
  {Φ' : algebraicClosureInProof_2 M →* AddMonoid.End (ExplicitBoundsCarrier n' ⧸ submoduleInProof_55 n')} {e : algebraicClosureInProof →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def compLeftProdMap_2 (l : ℝ →ₗ[ℚ] ℚ) : FinInProof n →ₗ[ℚ] ExplicitBoundsCarrier n :=
  (l.compLeft n).prodMap (l.compLeft n)

noncomputable def addMonoidHomMk_5 : ExplicitBoundsCarrier n →ₗ[ℚ] FinInProof n :=
  (AddMonoidHom.mk' explicitBounds_6 explicitBoundsIdentity_7).toRatLinearMap

omit [Fintype n] in
theorem mulCommSmulDefEq_2 (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : ExplicitBoundsCarrier n) :
    compLeftProdMap_2 l (t • explicitBounds_6 a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [compLeftProdMap_2, explicitBounds_6, this]

omit [Fintype n] in
theorem xEqY_97 {x y : FinInProof n} (h : ∀ l,
    compLeftProdMap_2 l x = compLeftProdMap_2 l y) : x = y := by
  have : ∀ s t : ℝ, (∀ l : ℝ →ₗ[ℚ] ℚ, l s = l t) → s = t := fun s t e => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, e, sub_self])
  exact Prod.ext (funext fun i => this _ _ fun l => congrFun (congrArg Prod.fst (h l)) i)
    (funext fun i => this _ _ fun l => congrFun (congrArg Prod.snd (h l)) i)

theorem submoduleEqZ_7 :
    ∃ (b : Module.Basis (n ⊕ n) ℝ (FinInProof n)) (b' : Module.Basis (n ⊕ n) ℚ (ExplicitBoundsCarrier n)),
    (∀ i, explicitBounds_6 (b' i) = b i) ∧ ∀ a ∈ submoduleInProof_55 n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [explicitBounds_6, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := iffSubmodule_3.1 ha
    rcases i with i | i <;> simp

theorem sumReprSumInduction_2 {p : FinInProof n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y →
    p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • explicitBounds_6 a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := submoduleEqZ_7 (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem existsConstrLinearMap_2 (φ : ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n') :
    ∃ φ' : FinInProof n →ₗ[ℝ] FinInProof n', (∀ a, φ' (explicitBounds_6 a) = explicitBounds_6 (φ a)) ∧
    ∀ l x, compLeftProdMap_2 l (φ' x) = φ (compLeftProdMap_2 l x) := by
  obtain ⟨b, b', e, -⟩ := submoduleEqZ_7 (n := n)
  have k : ∀ a, b.constr ℝ (fun i => explicitBounds_6 (φ (b' i))) (explicitBounds_6 a) = explicitBounds_6
    (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => explicitBounds_6 (φ (b' i))).restrictScalars ℚ).comp addMonoidHomMk_5)
    (f₂ := addMonoidHomMk_5.comp φ) fun i => by
      change b.constr ℝ _ (explicitBounds_6 (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => sumReprSumInduction_2 (by simp) (fun x y p q => by
    simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, mulCommSmulDefEq_2, mulCommSmulDefEq_2, map_smul]

end

structure MatrixAdjPosConstrData (Ω : Matrix n n ℂ) (P : FinInProof n ≃ₗ[ℝ] (n →
    ℂ)) (J : FinInProof n →ₗ[ℝ] FinInProof n)
    (j : (ℝ →ₗ[ℚ] ℚ) → ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n) : Prop where
  p : ∀ a, P a = explicitBounds_3 Ω a
  i : ∀ a, P (J a) = Complex.I • P a
  j : ∀ l a, j l a = compLeftProdMap_2 l (J (explicitBounds_6 a))
  adj : ∀ a b, explicitBounds (J a) b = explicitBounds (J b) a
  pos : ∀ a ≠ 0, 0 < explicitBounds (J a) a

theorem existsExistsSurjectiveInjective (h : IsSymmPosDefCondition Ω) :
    ∃ P J j, MatrixAdjPosConstrData Ω P J j := by
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  obtain ⟨J, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := existsSurjective h
  rw [← hP] at j1Impl
  let J' : FinInProof n →ₗ[ℝ] FinInProof n :=
    ⟨⟨J, fun a b => P.injective (by simp only [j1Impl, map_add, smul_add])⟩,
    fun t a => P.injective (by simp only [j1Impl, map_smul, RingHom.id_apply]; exact smul_comm _ _ _)⟩
  exact ⟨P.toLinearEquiv, J', fun l =>
    compLeftProdMap_2 l ∘ₗ J'.restrictScalars ℚ ∘ₗ addMonoidHomMk_5, congrFun hP, j1Impl,
    fun _ _ => rfl, fun a b => (j2Impl a b).2, hValuationSubringGtPowerSeries⟩

variable {P : FinInProof n ≃ₗ[ℝ] (n → ℂ)} {J : FinInProof n →ₗ[ℝ] FinInProof n} {j : (ℝ →ₗ[ℚ] ℚ) →
    ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n}
  {P' : FinInProof n' ≃ₗ[ℝ] (n' → ℂ)} {J' : FinInProof n' →ₗ[ℝ] FinInProof n'} {j' : (ℝ →ₗ[ℚ] ℚ) →
    ExplicitBoundsCarrier n' →ₗ[ℚ] ExplicitBoundsCarrier n'}

theorem MatrixAdjPosConstrData.matrixConditionIff (h : MatrixAdjPosConstrData Ω P J j)
    (h' : MatrixAdjPosConstrData Ω' P' J' j') {φ : ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n'} :
    MatrixCondition_23 Ω Ω' φ ↔ ∀ l a, φ (j l a) = j' l (φ a) := by
  obtain ⟨φ', p, q⟩ := existsConstrLinearMap_2 φ
  constructor
  · rintro ⟨N, hN⟩ l a
    have : ∀ x, P' (φ' x) = N *ᵥ P x := sumReprSumInduction_2 (by simp)
      (fun x y p q => by simp only [map_add, p, q, mulVec_add]) fun t a => by
        rw [map_smul, map_smul, map_smul, mulVec_smul, p, h.p, h'.p, hN]
    rw [h.j, h'.j, ← q, ← p]
    refine congrArg _ (P'.injective ?_)
    rw [this, h.i, h'.i, this, mulVec_smul]
  · intro k
    have c : ∀ x, φ' (J x) = J' (φ' x) := sumReprSumInduction_2 (by simp)
      (fun x y p q => by simp only [map_add, p, q]) fun t a => by
        simp only [map_smul]
        exact congrArg _ (xEqY_97 fun l => by rw [q, ← h.j, k, h'.j, p])
    have c' : ∀ z, P' (φ' (P.symm (Complex.I • z))) = Complex.I • P' (φ' (P.symm z)) := fun z => by
      rw [← h'.i, ← c]
      refine congrArg _ (congrArg _ (P.injective ?_))
      rw [h.i, P.apply_symm_apply, P.apply_symm_apply]
    let f : (n → ℂ) →ₗ[ℂ] n' → ℂ := ⟨⟨fun z => P' (φ' (P.symm z)), fun _ _ => by
      simp only [map_add]⟩, fun s z => by
        have e : ∀ {m : Type} (z : m → ℂ), s • z = s.re • z + s.im • Complex.I • z := fun z => by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          linear_combination (-z i) * Complex.re_add_im s
        simp only [RingHom.id_apply]
        rw [e, e]
        simp only [map_add, map_smul, c']⟩
    refine ⟨LinearMap.toMatrix' f, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← h.p, ← h'.p, ← p]
    exact congrArg _ (congrArg _ (P.symm_apply_apply _).symm)

end ExplicitBounds.ThetaFunctions

end

end
