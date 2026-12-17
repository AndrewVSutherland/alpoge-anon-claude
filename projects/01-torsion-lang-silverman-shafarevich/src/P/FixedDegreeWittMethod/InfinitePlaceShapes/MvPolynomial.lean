import P.FixedDegreeWittMethod.InfinitePlaceShapes.ArithmeticFixedDegreeCondition2
import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.RelativeForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Fintype (card)

namespace MatrixRelativeInequalityAtCondition

variable {F : Type} [Field F]

theorem derivationEqAeval {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationInProof_2 c x P = aeval (Sum.elim c x) P := by
  rw [derivationInProof_2, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aevalIdentity_15 {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderivEqAeval_2 {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aevalIdentity_44 {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = derivationInProof_2 c x (pderiv (Sum.inr l) q) := by
  rw [pderivEqAeval_2, aevalIdentity_15, derivationEqAeval]

theorem detEqUpdateCol_2 {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CommRing S] (f : R →+* S) (M : Matrix ι ι R) (b : ι → R) (v : ι → S)
    (h : (f.mapMatrix M).mulVec v = f ∘ b) (l : ι) :
    f M.det * v l = f (M.updateCol l b).det := by
  have key : (f.mapMatrix M).cramer (f ∘ b) = (f.mapMatrix M).det • v := by
    rw [← h, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hl := congrFun key l
  rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hl
  rw [RingHom.map_det, RingHom.map_det, ← hl, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_updateCol]

theorem boundedDegreeMvPolynomial_17 {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    Bounded g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  · simpa using MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (σ := τ) (g := g) (m := 0) (by simp)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)

def matrixCard : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l =>
    Sum.elim (fun j => if l = .inl j then 1 else 0) (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def mvPolynomialInProof_654 (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

omit [Fintype σ] in
theorem boundedDegreeMatrixCard {g : ℕ} (hS : 𝓛.CardNatAbsCondition g) (a l : σ ⊕ Fin r) :
    Bounded (2 * g) (matrixCard 𝓛 a l) := by
  rcases a with j | i
  · exact boundedDegreeMvPolynomial_17 _ _
  · exact MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_5 (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem boundedDegreeMvPolynomial_49 (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    Bounded (2 * g) (mvPolynomialInProof_654 𝓛 i a) := by
  rcases a with j | i'
  · exact boundedDegreeMvPolynomial_17 _ _
  · simpa [mvPolynomialInProof_654] using boundedDegreeMvPolynomial_17 (τ := 𝓛.γ ⊕ (σ ⊕ Fin r)) (2 * g) False

variable {𝓛} {c : 𝓛.γ → F} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
  {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

theorem uEqZero_7 (isIntegralInProof_181 : EtalePointTangentFrames 𝓛 c x V A) (u : σ ⊕ Fin r → F)
    (hu : ((derivationInProof_2 c x).mapMatrix (matrixCard 𝓛)).mulVec u = 0) : u = 0 := by
  have hσ : ∀ j, u (.inl j) = 0 := fun j => by
    have h := congrFun hu (.inl j)
    simpa [matrixCard, Matrix.mulVec, dotProduct, apply_ite] using h
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => derivationInProof_2 c x (pderiv (.inr (.inr m)) (𝓛.ρ i)) with hJImpl
  have hdetImpl : J.det ≠ 0 := by
    have h := isIntegralInProof_181.hAevalNeZero
    rw [matrixDependent, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [hJImpl, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      AlgHom.coe_toRingHom]
    rw [aevalIdentity_44]
  have hvImpl : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := congrFun hu (.inr i)
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, matrixCard,
      Matrix.of_apply, Sum.elim_inr, Pi.zero_apply, Fintype.sum_sum_type, hσ, mul_zero,
      Finset.sum_const_zero, zero_add] at h
    simpa [hJImpl, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdetImpl hvImpl
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

theorem derivationNeZero (isIntegralInProof_181 : EtalePointTangentFrames 𝓛 c x V A) : derivationInProof_2 c x (matrixCard 𝓛).det ≠ 0 := by
  intro h0
  rw [RingHom.map_det] at h0
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hu0 (uEqZero_7 isIntegralInProof_181 u hu)

theorem derivationIdentity_46 (isIntegralInProof_181 : EtalePointTangentFrames 𝓛 c x V A) (i : σ) :
    ((derivationInProof_2 c x).mapMatrix (matrixCard 𝓛)).mulVec (V i) = derivationInProof_2 c x ∘ mvPolynomialInProof_654 𝓛 i := by
  funext a
  rcases a with j | i'
  · simp [Matrix.mulVec, dotProduct, matrixCard, mvPolynomialInProof_654, apply_ite, isIntegralInProof_181.dual i j]
  · simpa [Matrix.mulVec, dotProduct, matrixCard, mvPolynomialInProof_654] using isIntegralInProof_181.tangent i i'

end MatrixRelativeInequalityAtCondition

open MatrixRelativeInequalityAtCondition in
theorem hcardAeval_2 : MatrixRelativeInequalityAtCondition := by
  intro F _ _ s r g 𝓛 c x V A hS hg isIntegralInProof_181 a l
  have hsize : card (Fin s ⊕ Fin r) * (2 * g + card (Fin s ⊕ Fin r)) ≤ (g + 1) ^ 3 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have h1 : (s + r) * (2 * g + (s + r)) ≤ g * (3 * g) :=
      Nat.mul_le_mul hg (by omega)
    have h2 : (g + 1) ^ 3 = g * (3 * g) + (g ^ 3 + 3 * g + 1) := by ring
    exact h1.trans (h2 ▸ Nat.le_add_right _ _)
  refine ⟨((matrixCard 𝓛).updateCol l (mvPolynomialInProof_654 𝓛 a)).det, (matrixCard 𝓛).det, ?_, ?_, ?_, ?_⟩
  · refine MvPolynomialBoundedDegreeCondition.boundedDegree hsize (MvPolynomialBoundedDegreeCondition.boundedDegreeCard _ fun i j => ?_)
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact boundedDegreeMvPolynomial_49 𝓛 g a i
    · exact boundedDegreeMatrixCard 𝓛 hS i j
  · exact MvPolynomialBoundedDegreeCondition.boundedDegree hsize
      (MvPolynomialBoundedDegreeCondition.boundedDegreeCard _ fun i j => boundedDegreeMatrixCard 𝓛 hS i j)
  · rw [← derivationEqAeval]
    exact derivationNeZero isIntegralInProof_181
  · rw [← derivationEqAeval, ← derivationEqAeval]
    exact detEqUpdateCol_2 _ _ _ _ (derivationIdentity_46 isIntegralInProof_181 a) l

end Arithmetic.FixedDegree
