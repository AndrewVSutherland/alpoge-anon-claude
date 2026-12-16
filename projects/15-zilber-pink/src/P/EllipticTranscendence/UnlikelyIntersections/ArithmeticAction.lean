import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.RingKrullDimRingKrullDimEqOfRingEquiv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections

open UpperHalfPlane Metric

noncomputable section

def eeImpl (u : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * u)

def HsInProof : Set ℂ := {u | 0 < u.im}

def R : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ 1 ≤ u.im}

def upperHalfPlaneOfComplex (z : ℂ) : ℂ := discriminantInProof (UpperHalfPlane.ofComplex z)

def ballInProof {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun k => upperHalfPlaneOfComplex (z k)

def ofRealIdentity_2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (l : ℕ) (f : ℂ → F) (ζ : ℂ) : F :=
  ((l.factorial : ℂ)⁻¹) • iteratedDeriv l f ζ

structure cardCharZero (n : ℕ) where
  e : Fin n → ℕ
  φ : Fin n → ℂ → ℂ
  B : ℝ
  y0Impl : ℝ
  diff : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 1)
  bound : ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B
  hValuePos_16 : 0 < y0Impl
  hBallBound : ∀ k, ∀ q ∈ ball (0 : ℂ) 1, y0Impl ≤ (φ k q).im

def cardCharZero.β {n : ℕ} (P : cardCharZero n) (u : ℂ) : Fin n → ℂ :=
  fun k => (P.e k : ℂ) * u + P.φ k (eeImpl u)

def mvPolynomialEval_6 {n : ℕ} (G : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | ∀ F ∈ G, MvPolynomial.eval x F = 0}

structure MvPolynomialPolynomialConstBallData (n : ℕ) where
  G : Finset (MvPolynomial (Fin n) ℂ)
  S : Finset (Fin n)
  c : Fin n → ℂ
  polynomialInProof_32 : Fin n → Fin n → Polynomial (Polynomial ℂ)
  const : ∀ k, k ∉ S → ∀ x ∈ mvPolynomialEval_6 G, x k = c k
  hPolynomialNeZero : ∀ i ∈ S, ∀ k ∈ S, polynomialInProof_32 i k ≠ 0
  hPolynomialEqZero : ∀ i ∈ S, ∀ k ∈ S, ∀ x ∈ mvPolynomialEval_6 G, Polynomial.evalEval (x i) (x k) (polynomialInProof_32 i k) = 0
  fibre : ∀ i ∈ S, ∀ a : ℂ, {x | x ∈ mvPolynomialEval_6 G ∧ x i = a}.Finite

def MvPolynomialPolynomialConstBallData.V {n : ℕ} (C : MvPolynomialPolynomialConstBallData n) : Set (Fin n → ℂ) := mvPolynomialEval_6 C.G

def Over {n : ℕ} (P : cardCharZero n) (C : MvPolynomialPolynomialConstBallData n) : Prop :=
  (∀ u ∈ HsInProof, ballInProof (P.β u) ∈ C.V) ∧
    (∀ k, k ∉ C.S → P.e k = 0 ∧ ∃ z : ℂ, ∀ u ∈ HsInProof, P.β u k = z) ∧
      ∀ k ∈ C.S, ¬ ∃ z : ℂ, ∀ u ∈ HsInProof, P.β u k = z

def MvPolynomialEvalCondition_34 {n : ℕ} (f : ℂ → Fin n → ℂ) (S : Finset (Fin n)) : Prop :=
  ∀ Q : MvPolynomial S ℂ, (∀ u ∈ HsInProof, MvPolynomial.eval (fun k : S => f u k) Q = 0) → Q = 0

def Indep {n : ℕ} (P : cardCharZero n) (S : Finset (Fin n)) : Prop := MvPolynomialEvalCondition_34 P.β S

def DetCondition (g : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ) : Prop :=
  0 < g.det ∧ (g 0 0 : ℂ) * z + (g 0 1 : ℂ) = w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def FrameTopSideSideData {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) : Prop :=
  ∃ (t : ℂ → ℂ) (ch : (a : ι) → ℂ → κ a → ℂ),
    (∀ u ∈ U, ‖t u‖ ≤ r) ∧
      (∀ a, DifferentiableOn ℂ (ch a) (ball 0 1)) ∧
        (∀ a, ∀ q ∈ ball (0 : ℂ) 1, ‖ch a q‖ ≤ 2) ∧
          (∀ a, ‖ch a 0‖ = 1) ∧
            ∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - ch a (t u)‖ ≤ η

def MvPolynomialSubmoduleSubgroupData {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) (N : ℝ) : Prop :=
  ∃ (m : ℕ) (W : Fin m → Set ℂ), (m : ℝ) ≤ N ∧ U ⊆ ⋃ j, W j ∧
    ∀ j, FrameTopSideSideData c r η (W j) ∨ (W j).Subsingleton

def BallCondition_7 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r r' η η' : ℝ) (U U' : Set ℂ), r ≤ r' → η ≤ η' → U' ⊆ U → FrameTopSideSideData c r η U → FrameTopSideSideData c r' η' U'

def BallCondition_4 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r r' η η' : ℝ) (U U' : Set ℂ) (N N' : ℝ), r ≤ r' → η ≤ η' → U' ⊆ U → N ≤ N' →
      MvPolynomialSubmoduleSubgroupData c r η U N → MvPolynomialSubmoduleSubgroupData c r' η' U' N'

def BallCondition_12 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r η : ℝ) (U U' : Set ℂ) (N N' : ℝ), MvPolynomialSubmoduleSubgroupData c r η U N → MvPolynomialSubmoduleSubgroupData c r η U' N' →
      MvPolynomialSubmoduleSubgroupData c r η (U ∪ U') (N + N')

def BallCondition_5 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r η : ℝ) (m : ℕ) (U : Fin m → Set ℂ) (N : Fin m → ℝ), (∀ j, MvPolynomialSubmoduleSubgroupData c r η (U j) (N j)) →
      MvPolynomialSubmoduleSubgroupData c r η (⋃ j, U j) (∑ j, N j)

def algebraMapInProof_7 (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def arithmeticActionImpl {n : ℕ} (γ : Fin n → Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun k => algebraMapInProof_7 (γ k) (z k)

def ValuationSubmonoidCondition {n : ℕ} (N : ℕ) (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  DiscriminantCondition N (x i) (x k) ∧ (i = k → 2 ≤ N)

def ballInProof_6 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (i k i' k' : Fin n) (X : ℝ) : Set (Fin n → ℂ) :=
  {x | x ∈ mvPolynomialAeval_3 p ∧ ∃ N N' : ℕ, (N : ℝ) ≤ X ∧ (N' : ℝ) ≤ X ∧ ValuationSubmonoidCondition N x i k ∧ ValuationSubmonoidCondition N' x i' k'}

def IsCMAlgebraMapCondition {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (T : Finset (Fin n))
    (p : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  (∀ i ∈ T, ∀ c : ℂ, IsCMImpl c → ∃ x ∈ mvPolynomialEval_8 p, algebraMap K ℂ (x i) ≠ c) ∧
    ∀ i ∈ T, ∀ k ∈ T, ∀ N : ℕ, i ≠ k →
      ∃ x ∈ mvPolynomialEval_8 p, ¬ DiscriminantCondition N (algebraMap K ℂ (x i)) (algebraMap K ℂ (x k))

def IsAlgClosedIdealCondition : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    p.IsPrime → ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
      ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → IsCMAlgebraMapCondition {i, k, i', k'} p → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
          (ballInProof_6 p i k i' k' X).Finite ∧ ((ballInProof_6 p i k i' k' X).ncard : ℝ) ≤ C * X ^ ε

def IntermediateFieldFiniteDimensional_2 : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
      (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ IsCMImpl x → DiscriminantCondition N x y →
          (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
        ∀ x : ℂ, x ∈ F → IsCMImpl x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ DiscriminantCondition N x x

theorem normEqExp (u : ℂ) : ‖eeImpl u‖ = Real.exp (-2 * Real.pi * u.im) := by
  unfold eeImpl
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem addIdentity_566 (u : ℂ) : eeImpl (u + 1) = eeImpl u := by
  unfold eeImpl
  rw [mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]

theorem periodicIdentity_3 (u : ℂ) : eeImpl u = Function.Periodic.qParam 1 u := by
  unfold eeImpl Function.Periodic.qParam
  congr 1
  push_cast
  ring

theorem rMembership_12 : Complex.I ∈ R := by
  simp [R]

theorem rInclusion : R ⊆ HsInProof := fun u hu => by
  have h : 1 ≤ u.im := hu.2.2
  show 0 < u.im
  linarith

theorem unfoldUpperHalfPlaneEq (τ : ℍ) : upperHalfPlaneOfComplex (τ : ℂ) = discriminantInProof τ := by
  unfold upperHalfPlaneOfComplex
  rw [UpperHalfPlane.ofComplex_apply]

theorem normIff_16 {ι : Type} [Fintype ι] (v : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    ‖v‖ ≤ C ↔ ∀ k, ‖v k‖ ≤ C :=
  pi_norm_le_iff_of_nonneg hC

theorem cardCharZero.addIdentity_289 {n : ℕ} (P : cardCharZero n) (u : ℂ) (k : Fin n) :
    P.β (u + 1) k = P.β u k + P.e k := by
  simp only [cardCharZero.β, addIdentity_566]
  ring

def cardCharZero.diffDifferentiableOnConst_2 (n : ℕ) : cardCharZero n where
  e := fun _ => 0
  φ := fun _ _ => Complex.I
  B := 1
  y0Impl := 1
  diff := fun _ => differentiableOn_const _
  bound := fun _ _ _ => by simp
  hValuePos_16 := one_pos
  hBallBound := fun _ _ _ => by simp

instance (n : ℕ) : Inhabited (cardCharZero n) := ⟨cardCharZero.diffDifferentiableOnConst_2 n⟩

theorem detCondition_9 (z : ℂ) : DetCondition 1 z z := by
  refine ⟨by simp, ?_⟩
  simp

theorem ValuationSubmonoidCondition.logBound_2 {n : ℕ} {N : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : ValuationSubmonoidCondition N x i k) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact absurd h.1 (notImPosUpperHalfPlane _ _)
  · exact h0

theorem memIUnionInr {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) {U : Set ℂ} (hU : U.Subsingleton) : MvPolynomialSubmoduleSubgroupData c r η U 1 :=
  ⟨1, fun _ => U, by simp, fun u hu => Set.mem_iUnion.2 ⟨0, hu⟩, fun _ => Or.inr hU⟩

theorem emptySubset {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) : MvPolynomialSubmoduleSubgroupData c r η ∅ 0 :=
  ⟨0, Fin.elim0, by simp, Set.empty_subset _, fun j => Fin.elim0 j⟩

theorem algebraMapMembership_19 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (x : Fin n → K) (hx : x ∈ mvPolynomialEval_8 p) : (fun k => algebraMap K ℂ (x k)) ∈ mvPolynomialAeval_3 p := by
  intro F hF
  have h := hx F hF
  have : MvPolynomial.aeval (fun k => algebraMap K ℂ (x k)) F = algebraMap K ℂ (MvPolynomial.eval x F) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
    rfl
  rw [this, h, map_zero]

end

end JInvariantUnlikelyIntersections
