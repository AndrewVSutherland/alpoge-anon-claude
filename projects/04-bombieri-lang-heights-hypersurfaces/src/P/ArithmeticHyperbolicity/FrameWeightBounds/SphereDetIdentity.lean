import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.Frame

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.ConjTransposeToConeTheory

open ConjTransposeContDiffTheory Matrix

variable {N n : ℕ}

private theorem algebraMapGt_2 {C : Cone N n} {y : Space N} {k : ℕ} {W : Fin k → Space N} (u : Fin k → ℂ)
    (hW : ∀ a, C.EqnCondition y (W a)) : C.EqnCondition y (∑ a, u a • W a) := by
  intro j
  rw [dotProduct_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [dotProduct_smul, hW a j, smul_zero]

private theorem matrixIdentity_1109 (ξ : Space N) (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → Space N) (z : ℂ)
    (j : Fin n) : ξ ⬝ᵥ frameInProof_18 U B z j = (Matrix.of (U z) *ᵥ fun a => ξ ⬝ᵥ B z a) j := by
  simp only [frameInProof_18, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rfl

private theorem starEqDetIdentity_6 {k : ℕ} (v : Space k) : (star v ⬝ᵥ v).re = detIdentity v := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, detIdentity]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem linearIndependentCons_3 {y : Space N} {B : Fin n → Space N} {U : Matrix (Fin n) (Fin n) ℂ}
    (hB : LinearIndependent ℂ (Fin.cons y B : Fin (n + 1) → Space N)) (hU : U.det ≠ 0) :
    LinearIndependent ℂ (Fin.cons y (fun j => ∑ a, U j a • B a) : Fin (n + 1) → Space N) := by
  rw [Fintype.linearIndependent_iff] at hB ⊢
  intro g hg
  rw [Fin.sum_univ_succ] at hg
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.smul_sum, smul_smul] at hg
  rw [Finset.sum_comm] at hg
  simp_rw [← Finset.sum_smul] at hg
  have h := hB (Fin.cons (g 0) fun a => ∑ j, g j.succ * U j a)
    (by rw [Fin.sum_univ_succ]; simpa only [Fin.cons_zero, Fin.cons_succ] using hg)
  have h0 : g 0 = 0 := by simpa using h 0
  have hvImpl : (fun j => g j.succ) ᵥ* U = 0 := by
    ext a
    simpa [Matrix.vecMul, dotProduct] using h a.succ
  have hz := Matrix.eq_zero_of_vecMul_eq_zero hU hvImpl
  intro i
  refine Fin.cases h0 (fun j => ?_) i
  exact congrFun hz j

theorem sphereDetIdentity (hclosedInProof_3 : ConeIsCompactCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.IsHomogeneousPtsCondition δ φ e σ c) {T : ℝ} {X : ℂ → Space N}
    {B : ℂ → Fin n → Space N} {L : ℂ → Fin (n + 1) → Space N} {U : ℂ → Fin n → Fin n → ℂ}
    (hX : C.EqnCondition_2 T X B L) : (∀ z ∈ sphere (0 : ℂ) 1, detIdentity (X z) = 1) → AnalyticOnNhd ℂ U (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0) →
      (∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (valueConjTranspose σ c L X z)) →
    (∀ z ∈ closedBall (0 : ℂ) 1, C.OrthonormalCondition (X z) (Fin.cons (X z) (frameInProof_18 U B z))) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.natDegreeIdentity δ φ (X z) (frameInProof_18 U B z j) ≤ n ∧
        Real.exp (-φ (X z)) ≤ cardEqT (Fin.cons (X z) (frameInProof_18 U B z) : Fin (n + 1) → Space N) := by
  intro h1 _ hdetImpl hSphereMembership_3
  have hframe : ∀ z ∈ closedBall (0 : ℂ) 1, C.OrthonormalCondition (X z) (Fin.cons (X z) (frameInProof_18 U B z)) := by
    intro z hz
    obtain ⟨⟨hpts, htan, hind⟩, _⟩ := hX.1 z hz
    refine ⟨hpts, fun a => ?_, linearIndependentCons_3 hind (hdetImpl z hz)⟩
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa using htan 0
    · simp only [Fin.cons_succ, frameInProof_18]
      exact algebraMapGt_2 _ fun b => by simpa using htan b.succ
  refine ⟨hframe, fun z hz => ?_⟩
  have hzcImpl : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  obtain ⟨⟨hpts, htan, hind⟩, hSpanGtWithLp⟩ := hX.1 z hzcImpl
  obtain ⟨hHcert, -, -, hcert⟩ := hc.2 (X z) hpts (h1 z hz)
  apply hcert _ (hframe z hzcImpl)
  intro ξ hξ
  have hspanImpl := ((hclosedInProof_3 N n C.toCone).2.2 (X z) hpts).2.2.1 _ ⟨hpts, htan, hind⟩
  have hσ : ∀ i, (ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      (imLmEqReLm σ L X z *ᵥ fun a => ξ ⬝ᵥ B z a) i := by
    intro i
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspanImpl _ (hHcert i))
    have hGLeSize : ∀ a, (L z a ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) = g a := by
      intro a
      rw [← hg, dotProduct_sum]
      simp only [dotProduct_smul, hSpanGtWithLp, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    simp only [Matrix.mulVec, imLmEqReLm, Matrix.of_apply, hGLeSize]
    rw [← hg, dotProduct_sum, Fin.sum_univ_succ]
    simp only [dotProduct_smul, Fin.cons_zero, Fin.cons_succ, hξ, smul_eq_mul, mul_zero, zero_add]
    rfl
  have hw : (fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      imLmEqReLm σ L X z *ᵥ fun a => ξ ⬝ᵥ B z a := funext hσ
  have hMatrixIdentity_225 : (Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (c i j)) =
      matrixInProof_115 c (X z) := by
    ext i j
    simp [matrixInProof_115, h1 z hz]
  have hH : Matrix.of (valueConjTranspose σ c L X z) =
      (imLmEqReLm σ L X z).conjTranspose * matrixInProof_115 c (X z) * imLmEqReLm σ L X z := by
    ext a b
    rfl
  have key : detIdentity (fun j => ξ ⬝ᵥ frameInProof_18 U B z j) = detIdentity (Matrix.of (U z) *ᵥ fun a => ξ ⬝ᵥ B z a) := by
    congr 1
    funext j
    exact matrixIdentity_1109 ξ U B z j
  have e1 : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ),
      star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ (Mᴴ * M) *ᵥ v := by
    intro M v
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have e2 : ∀ (s : Matrix (Fin R) (Fin n) ℂ) (M : Matrix (Fin R) (Fin R) ℂ) (v : Fin n → ℂ),
      star (s *ᵥ v) ⬝ᵥ (M *ᵥ (s *ᵥ v)) = star v ⬝ᵥ (sᴴ * M * s) *ᵥ v := by
    intro s M v
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [hw, hMatrixIdentity_225, key, distBound_4, ← starEqDetIdentity_6, e1, e2, hSphereMembership_3 z hz, hH]


end Arithmetic.Hyperbolic.ConjTransposeToConeTheory
