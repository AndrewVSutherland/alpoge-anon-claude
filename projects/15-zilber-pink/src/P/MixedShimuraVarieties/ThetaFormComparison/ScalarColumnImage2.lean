import P.MixedShimuraVarieties.ThetaFormComparison.SingleIdentityLeD
import P.MixedShimuraVarieties.ThetaFormComparison.CommuteRefl
import P.PureShimuraBounds.ZariskiClosureBounds.Vright
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.MixedSiegelBounds.OfAssociativeAlgebraOfAssociativeRing

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.ProjectiveVarietiesImpl.N
open Matrix Complex PureShimura PureShimura.L MixedShimura.S AddSubgroup Kronecker
open SiegelModularVarieties (idealMvPowerSeries_2 SubringIsHomogeneousOneData matrixSymplecticGroup ofRealIdentity derivationInProof submoduleAddSubmonoid)
open OptimalSubvarieties (analyticAtIdentity bkImpl detEqFromCols e3Impl subringInProof_9 subalgebraInProof_3 rankLeMinpoly matrixInProof_12 baseVarInProof mapMatrixIdentity_2)
open SiegelOptimalBounds (ContainsSpecialLinearImpl E Le)
open PureShimuraBounds (matrixInProof_38)
open PureShimuraBounds.B (subgroupInProof_24 ProjectiveVarietiesCondition_4)

class subalgebraInProof_5 (Ω : ℕ) (a : Type) [Fintype a] : Prop where
  le : Fintype.card a ≤ Ω
def TotalDegreeCondition {a b : Type} (ν Ω : ℕ) (A : Matrix a b ℚ) : Prop := ∀ x y, matrixInProof_38 (E ν Ω) (A x y)
def addSubgroupInProof (ν Ω : ℕ) (P : ℕ → Prop) : Prop := ∀ M, 0 < M → (E ν Ω).factorial ∣ M → P M
variable {Ω ν ν' : ℕ} [factorialBoundIdentity : Fact (ContainsSpecialLinearImpl Ω)]
section
variable {a b c d : Type} {P Q : ℕ → Prop}
theorem addSubgroupInProof.mono (h : addSubgroupInProof ν Ω P) (l : ν ≤ ν' := by omega) : addSubgroupInProof ν' Ω P := fun M o e =>
  h M o ((Nat.factorial_dvd_factorial (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe l Ω)).trans e)
theorem addSubgroupInProof.ex (h : addSubgroupInProof ν Ω P) : ∃ M, 0 < M ∧ M ≤ E (ν + 1) Ω ∧ P M :=
  ⟨_, Nat.factorial_pos _, SiegelOptimalBounds.polynomialIdentity_2 factorialBoundIdentity.1 (Le.primrecGtFactorial (.subInProof_2 le_rfl)), h _ (Nat.factorial_pos _) dvd_rfl⟩
theorem addSubgroupGt_3 (h : addSubgroupInProof ν Ω P) (h' : addSubgroupInProof ν Ω Q) : addSubgroupInProof ν Ω fun M => P M ∧ Q M := fun M o e => ⟨h M o e, h' M o e⟩
theorem powDvdPowZModLe (h : addSubgroupInProof ν Ω P) (i : ∀ M, 0 < M → P M → Q M) : addSubgroupInProof ν Ω Q := fun M o e => i M o (h M o e)
theorem addSubgroupGt {P : a → ℕ → Prop} (h : ∀ i, addSubgroupInProof ν Ω (P i)) : addSubgroupInProof ν Ω fun M => ∀ i, P i M := fun M o e i => h i M o e
theorem logHeightLeLog : 2 ≤ E ν Ω := le_trans (by norm_num) (factorialBoundIdentity.1.E ν)
namespace TotalDegreeCondition
variable {A A' : Matrix a b ℚ} {q : ℚ}
theorem mvPolynomialIsHomogeneous_2 (h : TotalDegreeCondition ν Ω A) : ProjectiveVarietiesCondition_4 0 (E ν Ω) A := fun x y => .subInProof_2 (h x y) le_rfl
theorem mono (h : TotalDegreeCondition ν Ω A) (l : ν ≤ ν' := by omega) : TotalDegreeCondition ν' Ω A := fun x y => PureShimuraBounds.B.logHeightBound_2 (h x y) (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe l Ω)
theorem algebraicIndependentEqZero (h : TotalDegreeCondition ν Ω A) : TotalDegreeCondition ν Ω Aᵀ := fun x y => h y x
theorem existsCharZeroIsAlgClosed (h : TotalDegreeCondition ν Ω A) : TotalDegreeCondition ν Ω (-A) := fun x y => (h.mvPolynomialIsHomogeneous_2 x y).existsCharZeroIsAlgClosed.matrixAckMembership (factorialBoundIdentity.1.E ν)
theorem aevalIff : TotalDegreeCondition ν Ω (0 : Matrix a b ℚ) := fun _ _ => ⟨by simp, one_le_two.trans logHeightLeLog⟩
theorem ackMembership [DecidableEq a] : TotalDegreeCondition ν Ω (1 : Matrix a a ℚ) := fun x y => (ProjectiveVarietiesCondition_4.ackMembership (j := 0) x y).matrixAckMembership (factorialBoundIdentity.1.E ν)
theorem add (h : TotalDegreeCondition ν Ω A) (h' : TotalDegreeCondition ν Ω A') : TotalDegreeCondition (ν + 1) Ω (A + A') := fun x y => (h.mvPolynomialIsHomogeneous_2.add h'.mvPolynomialIsHomogeneous_2 x y).polynomialIdentity_2 factorialBoundIdentity.1
theorem intermediateFieldGt (h : TotalDegreeCondition ν Ω A) (h' : TotalDegreeCondition ν Ω A') : TotalDegreeCondition (ν + 1) Ω (A - A') := fun x y => (h.mvPolynomialIsHomogeneous_2.intermediateFieldGt h'.mvPolynomialIsHomogeneous_2 x y).polynomialIdentity_2 factorialBoundIdentity.1
theorem smul (h : matrixInProof_38 (E ν Ω) q) (h' : TotalDegreeCondition ν Ω A) : TotalDegreeCondition (ν + 1) Ω (q • A) := fun x y => (ProjectiveVarietiesCondition_4.smul (.subInProof_2 h le_rfl) h'.mvPolynomialIsHomogeneous_2 x y).polynomialIdentity_2 factorialBoundIdentity.1
theorem kroneckerMapEqTrace {C : Matrix c d ℚ} (h : TotalDegreeCondition ν Ω A) (h' : TotalDegreeCondition ν Ω C) : TotalDegreeCondition (ν + 1) Ω (A ⊗ₖ C) := fun x y =>
  ((h.mvPolynomialIsHomogeneous_2 x.1 y.1).mul (h'.mvPolynomialIsHomogeneous_2 x.2 y.2)).polynomialIdentity_2 factorialBoundIdentity.1
theorem detEqFromCols {B : Matrix a d ℚ} {C : Matrix c b ℚ} {Y : Matrix c d ℚ} (h : TotalDegreeCondition ν Ω A) (h' : TotalDegreeCondition ν Ω B) (k : TotalDegreeCondition ν Ω C) (k' : TotalDegreeCondition ν Ω Y) :
    TotalDegreeCondition ν Ω (fromBlocks A B C Y) := by
  rintro (i | i) (j | j)
  exacts [h i j, h' i j, k i j, k' i j]
theorem mvPolynomialIffEval {C : Matrix c b ℚ} (h : TotalDegreeCondition ν Ω A) (k : TotalDegreeCondition ν Ω C) : TotalDegreeCondition ν Ω (fromRows A C) := by
  rintro (i | i)
  exacts [h i, k i]
theorem boundRangeBound {g : ℕ} : TotalDegreeCondition ν Ω (-J (Fin g) ℚ) := existsCharZeroIsAlgClosed (detEqFromCols aevalIff ackMembership.existsCharZeroIsAlgClosed ackMembership aevalIff)
variable [Fintype b] [subalgebraInProof_5 Ω b]
theorem scalarColumnImage [DecidableEq b] (h : ∀ k i, matrixInProof_38 (E ν Ω) ((A *ᵥ Pi.single k 1) i)) : TotalDegreeCondition ν Ω A := fun i k => by
  have := h k i
  rwa [mulVec_single_one] at this
theorem mul {C : Matrix b c ℚ} (h : TotalDegreeCondition ν Ω A) (h' : TotalDegreeCondition ν Ω C) : TotalDegreeCondition (ν + 1) Ω (A * C) := fun x y =>
  (ProjectiveVarietiesCondition_4.mul (factorialBoundIdentity.1.E ν) (SiegelOptimalBounds.cardLeMinpoly ν subalgebraInProof_5.le) h.mvPolynomialIsHomogeneous_2 h'.mvPolynomialIsHomogeneous_2 x y).polynomialIdentity_2 factorialBoundIdentity.1
theorem mprInProof {f : b → Matrix a c ℚ} (h : ∀ i, TotalDegreeCondition ν Ω (f i)) : TotalDegreeCondition (ν + 1) Ω (∑ i, f i) := fun x y =>
  (ProjectiveVarietiesCondition_4.mprInProof (factorialBoundIdentity.1.E ν) (SiegelOptimalBounds.cardLeMinpoly ν subalgebraInProof_5.le) (fun i => (h i).mvPolynomialIsHomogeneous_2) x y).polynomialIdentity_2 factorialBoundIdentity.1
theorem totalDegreeEqTrace {C : Matrix b b ℚ} (h : TotalDegreeCondition ν Ω C) : matrixInProof_38 (E (ν + 1) Ω) C.trace :=
  (subgroupInProof_24.mprInProof (factorialBoundIdentity.1.E ν) (.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly ν subalgebraInProof_5.le)) fun i => h.mvPolynomialIsHomogeneous_2 i i).polynomialIdentity_2 factorialBoundIdentity.1
theorem fderivIdentity [DecidableEq b] {C : Matrix b b ℚ} (h : TotalDegreeCondition ν Ω C) : TotalDegreeCondition (ν + 1) Ω C⁻¹ := fun x y =>
  (PureShimuraBounds.B.TopHidingTheory.invDefInverseEqInv (factorialBoundIdentity.1.E ν) (SiegelOptimalBounds.cardLeMinpoly ν subalgebraInProof_5.le) h.mvPolynomialIsHomogeneous_2 x y).polynomialIdentity_2 factorialBoundIdentity.1
theorem cardEqA [Fintype a] [subalgebraInProof_5 Ω a] (h : TotalDegreeCondition ν Ω A) : ∃ C : Matrix b a ℚ, A * C * A = A ∧ TotalDegreeCondition (ν + 1) Ω C :=
  PureShimuraBounds.B.TopHidingTheory.natDegreeNeEval a b _ A (factorialBoundIdentity.1.E ν) (SiegelOptimalBounds.cardLeMinpoly ν subalgebraInProof_5.le) (SiegelOptimalBounds.cardLeMinpoly ν subalgebraInProof_5.le) h
end TotalDegreeCondition
variable [Fintype a] [Fintype b] [Fintype c] [Fintype d]
theorem addSubgroupSubalgebra_2 {f : Matrix a b ℚ → Matrix c d ℚ} (l : IsLinearMap ℚ f) {N : ℕ} (hN : 0 < N) (n : N ≤ E ν Ω)
    (s : ∀ X, (∀ ν, TotalDegreeCondition ν Ω X) → TotalDegreeCondition ν Ω (f X)) : addSubgroupInProof (ν + 1) Ω fun M => ∀ X, subalgebraInProof M X → subalgebraInProof N (f X) := by
  classical
  refine powDvdPowZModLe (addSubgroupGt (P := fun (p : (a × b) × c × d) M => (M : ℚ) * f (single p.1.1 p.1.2 1) p.2.1 p.2.2 ∈ zmultiples (N : ℚ)) fun p M _ o => ?_)
    fun M _ h X x i j => ?_
  · have u := (s (single p.1.1 p.1.2 1) (fun ν x y => (subgroupInProof_24.computableGt_2 (j := 0) _ subgroupInProof_24.ackMembership).matrixAckMembership (factorialBoundIdentity.1.E ν)) p.2.1 p.2.2).2
    generalize f (single p.1.1 p.1.2 1) p.2.1 p.2.2 = t at u
    obtain ⟨k, rfl⟩ := (Nat.dvd_factorial (Nat.mul_pos t.den_pos hN) (SiegelOptimalBounds.polynomialIdentity_2 factorialBoundIdentity.1 (.mul (.subInProof_2 u) (.subInProof_2 n)))).trans o
    exact ⟨k * t.num, by simp only [zsmul_eq_mul]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  · rw [show f X = ∑ p, ∑ p', X p p' • f (single p p' 1) by
      conv_lhs => rw [matrix_eq_sum_single X, ← l.mk'_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ => (map_sum _ _ _).trans (Finset.sum_congr rfl fun p' _ => ?_)
      rw [l.mk'_apply, ← l.map_smul, smul_single, smul_eq_mul, mul_one]]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine sum_mem fun p _ => sum_mem fun p' _ => ?_
    obtain ⟨k, e⟩ := x p p'
    rw [← e, smul_mul_assoc]
    exact zsmul_mem (h ((p, p'), i, j)) k
variable [DecidableEq a] [DecidableEq b] [subalgebraInProof_5 Ω a]
theorem mvPolynomialIdentity_405 {K e : Matrix a a ℚ} (submoduleMatrix_6 : TotalDegreeCondition ν Ω K) (starIdentity_2 : TotalDegreeCondition ν Ω e) : addSubgroupInProof (ν + 9) Ω fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ), g * g' = 1 → subalgebraInProof M (g - 1) → subalgebraInProof 1 g' →
    gᵀ * K * g = K → (mvPolynomialInProof_5 ℝ K * θ').PosDef → mvPolynomialInProof_5 ℝ e * θ = θ * mvPolynomialInProof_5 ℝ e → mvPolynomialInProof_5 ℝ e * θ' = θ' * mvPolynomialInProof_5 ℝ e → mvPolynomialInProof_5 ℝ g * θ = θ' * mvPolynomialInProof_5 ℝ g →
      g * e = e * g := by
  obtain ⟨k, hk, kl⟩ : ∃ k : ℕ, 4 * (K⁻¹ * eᵀ * K * e).trace < k ∧ k + 1 ≤ E (ν + 6) Ω := ⟨4 * E (ν + 5) Ω + 1, by
    have := (le_abs_self _).trans (PureShimuraBounds.B.arithmeticActionLeC (TotalDegreeCondition.totalDegreeEqTrace (ν := ν + 4) (((submoduleMatrix_6.fderivIdentity.mul starIdentity_2.algebraicIndependentEqZero.mono).mul submoduleMatrix_6.mono).mul starIdentity_2.mono)))
    push_cast; linarith, SiegelOptimalBounds.polynomialIdentity_2 factorialBoundIdentity.1 (.add (.add (.mul .ackBound (.subInProof_2 le_rfl)) .ackBound) .ackBound)⟩
  obtain ⟨N, hN, idealInProof_8, l⟩ := addSubgroupInProof.ex (addSubgroupSubalgebra_2 (f := fun X => K⁻¹ * Xᵀ * K) ⟨by simp [mul_add, add_mul], by simp⟩ k.succ_pos kl
    fun X x => (submoduleMatrix_6.fderivIdentity.mono.mul (x _).algebraicIndependentEqZero).mul submoduleMatrix_6.mono)
  refine powDvdPowZModLe (addSubgroupSubalgebra_2 (f := fun X => X * e - e * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ hN idealInProof_8
    fun X x => ((x _).mul starIdentity_2.mono).intermediateFieldGt (starIdentity_2.mono.mul (x _)))
    fun M _ h g g' θ θ' i m m' s p c c' t => ?_
  have i' := mul_eq_one_comm.1 i
  have d : subalgebraInProof N (g * e * g' - e) := by
    convert (h _ m).matrixInProof_6 m' using 1
    linear_combination (norm := noncomm_ring) e * i
  have iR : mvPolynomialInProof_5 ℝ g * mvPolynomialInProof_5 ℝ g' = 1 := by rw [← mvPolynomialIdentity_15, i, mvPolynomialEqOne]
  have x : mvPolynomialInProof_5 ℝ (g * e * g') * θ' = θ' * mvPolynomialInProof_5 ℝ (g * e * g') := by
    have := mul_eq_one_comm.1 iR
    rw [mvPolynomialIdentity_15, mvPolynomialIdentity_15, ← mul_assoc, ← mul_assoc, ← t, mul_assoc _ θ, ← c, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    rw [← mul_one θ', ← iR, ← mul_assoc θ', ← t, ← mul_assoc (mvPolynomialInProof_5 ℝ g'), ← mul_assoc (mvPolynomialInProof_5 ℝ g'), this, one_mul]
  have kkImpl : g' * K⁻¹ * g'ᵀ = K⁻¹ := (inv_eq_left_inv (by
    conv_lhs => enter [2]; rw [← s]
    rw [mul_assoc, ← mul_assoc g'ᵀ, ← mul_assoc g'ᵀ, ← transpose_mul, i, transpose_one, one_mul, mul_assoc, ← mul_assoc K⁻¹, detIdentity_3 p,
      one_mul, i'])).symm
  have n : (K⁻¹ * (g * e * g')ᵀ * K * (g * e * g')).trace = (K⁻¹ * eᵀ * K * e).trace := by
    rw [← mul_assoc, trace_mul_comm]
    congr 1
    conv_rhs => rw [← kkImpl]; enter [1, 2]; rw [← s]
    simp only [transpose_mul, mul_assoc]
  generalize hx : g * e * g' = y at d x n
  have n1 := idealEqLog (x := y + e) p (by rw [show mvPolynomialInProof_5 ℝ (y + e) = mvPolynomialInProof_5 ℝ y + mvPolynomialInProof_5 ℝ e from Matrix.ext fun _ _ => Rat.cast_add _ _, add_mul, mul_add, x, c'])
  rcases idealEqLog (x := y - e) p (by rw [show mvPolynomialInProof_5 ℝ (y - e) = mvPolynomialInProof_5 ℝ y - mvPolynomialInProof_5 ℝ e from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mul, mul_sub, x, c'])
    with z | z
  · rw [← mul_one (g * e), ← i', ← mul_assoc, hx, sub_eq_zero.1 z]
  obtain ⟨j, hj⟩ : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ∈ zmultiples (k.succ : ℚ) := sum_mem fun i _ => (l _ d).matrixInProof_6 d.ackMembership i i
  have n2Impl : 0 ≤ (K⁻¹ * (y + e)ᵀ * K * (y + e)).trace := n1.elim (fun z => by simp [z]) le_of_lt
  have toNNRealSubmodule : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ≤ 4 * (K⁻¹ * eᵀ * K * e).trace := by
    simp only [transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub] at n2Impl ⊢
    linarith
  rw [← hj] at z toNNRealSubmodule
  simp only [zsmul_eq_mul, Nat.cast_succ] at z toNNRealSubmodule
  have mvPolynomialInProof : (0 : ℚ) < k + 1 := by positivity
  have : (1 : ℚ) ≤ j := by exact_mod_cast (show (0 : ℤ) < j by exact_mod_cast (mul_pos_iff_of_pos_right mvPolynomialInProof).1 z)
  nlinarith
theorem mulIdentity_1071 [subalgebraInProof_5 Ω b] {K : Matrix a a ℚ} (hK : Kᵀ = K) {A : Matrix a b ℚ} (submoduleMatrix_6 : TotalDegreeCondition ν Ω K) (sAImpl : TotalDegreeCondition ν Ω A) :
    addSubgroupInProof (ν + 17) Ω fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ) (t t' : Matrix b b ℝ),
    g * g' = 1 → subalgebraInProof M (g - 1) → subalgebraInProof 1 g' → gᵀ * K * g = K → (mvPolynomialInProof_5 ℝ K * θ).PosDef → (mvPolynomialInProof_5 ℝ K * θ').PosDef → θ * mvPolynomialInProof_5 ℝ A = mvPolynomialInProof_5 ℝ A * t →
      θ' * mvPolynomialInProof_5 ℝ A = mvPolynomialInProof_5 ℝ A * t' → mvPolynomialInProof_5 ℝ g * θ = θ' * mvPolynomialInProof_5 ℝ g → ∃ h : Matrix b b ℚ, g * A = A * h := by
  obtain ⟨C, intermediateFieldSubmatrix, matrixInProof_49, hC⟩ : ∃ C : Matrix b b ℚ, Cᵀ = C ∧ TotalDegreeCondition (ν + 5) Ω C ∧ Aᵀ * K * A * C * (Aᵀ * K * A) = Aᵀ * K * A := by
    obtain ⟨C, h, z⟩ := ((sAImpl.algebraicIndependentEqZero.mul submoduleMatrix_6).mul sAImpl.mono).cardEqA
    have s : (Aᵀ * K * A)ᵀ = Aᵀ * K * A := by simp [transpose_mul, hK, Matrix.mul_assoc]
    have h' := congrArg transpose h
    rw [transpose_mul, s, transpose_mul, s, ← mul_assoc] at h'
    refine ⟨(2 : ℚ)⁻¹ • (C + Cᵀ), by simp [add_comm], .smul (PureShimuraBounds.B.TopHidingTheory.unfoldLogHeightEq ⟨logHeightLeLog, one_le_two.trans logHeightLeLog⟩) (z.add z.algebraicIndependentEqZero), ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, h', ← two_smul ℚ, smul_smul]; simp
  have key : ∀ (θ : Matrix a a ℝ) (t : Matrix b b ℝ), (mvPolynomialInProof_5 ℝ K * θ).PosDef → θ * mvPolynomialInProof_5 ℝ A = mvPolynomialInProof_5 ℝ A * t → A * C * Aᵀ * K * A = A ∧
      mvPolynomialInProof_5 ℝ (A * C * Aᵀ * K) * θ = θ * mvPolynomialInProof_5 ℝ (A * C * Aᵀ * K) := fun θ t p h => by
    have k : mvPolynomialInProof_5 ℝ K⁻¹ * mvPolynomialInProof_5 ℝ K = 1 := by rw [← mvPolynomialIdentity_15, detIdentity_3 p, mvPolynomialEqOne]
    have hC := congrArg (mvPolynomialInProof_5 ℝ) hC
    have hK := congrArg (mvPolynomialInProof_5 ℝ) hK
    have intermediateFieldSubmatrix := congrArg (mvPolynomialInProof_5 ℝ) intermediateFieldSubmatrix
    suffices mvPolynomialInProof_5 ℝ (A * C * Aᵀ * K * A) = mvPolynomialInProof_5 ℝ A ∧ _ from ⟨aEqB_29 this.1, this.2⟩
    simp only [mvPolynomialIdentity_15, mvPolynomialIdentity_111] at *
    generalize mvPolynomialInProof_5 ℝ K = K, mvPolynomialInProof_5 ℝ A = A, mvPolynomialInProof_5 ℝ C = C, mvPolynomialInProof_5 ℝ K⁻¹ = K' at *
    have e1 : A * C * Aᵀ * K * A = A := sub_eq_zero.1 (aEqB_2 fun v => by
      by_contra z
      have := p.dotProduct_mulVec_pos (by simpa using z)
      have z0 : (A * C * Aᵀ * K * A - A)ᵀ * K * A = 0 := by
        simpa [transpose_mul, hK, intermediateFieldSubmatrix, Matrix.mul_assoc, Matrix.sub_mul, sub_eq_zero] using hC
      rw [star_trivial, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, show K * θ * (A * C * Aᵀ * K * A - A) =
        K * A * (t * (C * Aᵀ * K * A - 1)) by simp [Matrix.mul_sub, Matrix.mul_assoc, h, ← Matrix.mul_assoc θ A], ← Matrix.mul_assoc,
        ← Matrix.mul_assoc _ K, z0] at this
      simp at this)
    refine ⟨e1, ?_⟩
    have e2 : θ * (A * C * Aᵀ * K) = A * C * Aᵀ * K * θ * (A * C * Aᵀ * K) := by
      simp only [← Matrix.mul_assoc] at e1 ⊢
      rw [Matrix.mul_assoc _ θ A, h, ← Matrix.mul_assoc _ A t, e1]
    have e3Impl := congrArg transpose (congrArg (K * ·) e2)
    have s := qIdentity_9 p
    simp only [transpose_mul, hK, intermediateFieldSubmatrix, transpose_transpose, Matrix.mul_assoc] at e3Impl s e2 ⊢
    rw [← Matrix.mul_assoc θᵀ, s, Matrix.mul_assoc, ← e2] at e3Impl
    simpa only [← Matrix.mul_assoc, k, Matrix.one_mul] using congrArg (K' * ·) e3Impl
  refine powDvdPowZModLe (mvPolynomialIdentity_405 submoduleMatrix_6.mono (((sAImpl.mono.mul matrixInProof_49).mul sAImpl.algebraicIndependentEqZero.mono).mul submoduleMatrix_6.mono))
    fun M _ h g g' θ θ' t t' i m m' s p p' c c' w => ⟨C * Aᵀ * K * g * A, ?_⟩
  have := congrArg (· * A) (h g g' θ θ' i m m' s p' (key _ _ p c).2 (key _ _ p' c').2 w)
  simp only [Matrix.mul_assoc g, (key _ _ p c).1] at this
  simpa only [Matrix.mul_assoc] using this
end
variable {n g r : ℕ} {D : Datum n} {μ₀ μ μ' : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲)
structure subringInProof_5 (Ω : ℕ) : Prop where
  ρ : ∀ i ν, TotalDegreeCondition ν Ω (e.ρ (Pi.single i 1))
  α : ∀ ν, TotalDegreeCondition ν Ω e.α
  w : ∀ ν, TotalDegreeCondition ν Ω (of fun i (_ : Unit) => D.w i)
  c : ∀ i, TotalDegreeCondition 0 Ω ((D.L.c i).map (Int.cast : ℤ → ℚ))
  k : TotalDegreeCondition 2 Ω (isKillingDistinct B.D.L ℚ)
theorem singleIdentity_20 (v : MatrixMvPolynomialCondition n ℚ) : e.ρ v = ∑ i, v i • e.ρ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul]
variable {e}
theorem idealSpan_18 {x} (h : TotalDegreeCondition ν Ω (e.ρ x)) : TotalDegreeCondition ν Ω (primrecEqAdd e x) ∧ TotalDegreeCondition ν Ω (idealSpan e x) ∧ TotalDegreeCondition ν Ω (psImpl e x) :=
  ⟨fun i j => h (Sum.map (Fin.castAdd r) (Fin.castAdd r) i) (Sum.map (Fin.castAdd r) (Fin.castAdd r) j),
    fun i j => h (e3Impl g r (.inl i)) (e3Impl g r (.inr (.inr j))), fun i j => h (e3Impl g r (.inr (.inl i))) (e3Impl g r (.inr (.inr j)))⟩
variable [subalgebraInProof_5 Ω (Fin n)] [subalgebraInProof_5 Ω (Fin B.D.n)] [subalgebraInProof_5 Ω (Fin r)] [subalgebraInProof_5 Ω (idealMvPowerSeries_2 g)] [subalgebraInProof_5 Ω (idealMvPowerSeries_2 (g + r))] [subalgebraInProof_5 Ω (Fin r × Fin n)]
  [subalgebraInProof_5 Ω (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g ⊕ Fin B.D.n)] [subalgebraInProof_5 Ω (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) ⊕ Fin B.D.n)] (ζ : subringInProof_5 e Ω)
include ζ
theorem subringInProof_5.rw {X : FlipCondition n ℚ} (h : TotalDegreeCondition ν Ω X) : TotalDegreeCondition (ν + 3) Ω (e.ρ (X *ᵥ D.w)) := by
  rw [singleIdentity_20]; exact .mprInProof fun i => .smul (h.mul (ζ.w _) i ()) (ζ.ρ i _)
theorem subringInProof_5.isAlgClosedIsLocalRing (j ν) : TotalDegreeCondition ν Ω (isAlgClosedIsLocalRing e j) := .scalarColumnImage fun k i => by rw [idealSpanIdentity_5]; exact (idealSpan_18 (ζ.ρ k ν)).2.1 i j
theorem subringInProof_5.hasDerivAtGtAeval : TotalDegreeCondition 2 Ω (submoduleMatrix_10 e) := .scalarColumnImage fun k i => by
  rw [submoduleMatrixEqVec, ← neg_neg (J _ ℚ)]; exact (idealSpan_18 (ζ.ρ k 1)).1.mul TotalDegreeCondition.boundRangeBound.existsCharZeroIsAlgClosed i.2 i.1
theorem subringInProof_5.valuationEqOne_3 : TotalDegreeCondition 4 Ω (colIdentityMemValuationSubring D ℚ) := by
  have w : TotalDegreeCondition 2 Ω (W D ℚ) := .mprInProof fun i => .smul (ζ.w 0 i ()) (ζ.c i)
  rw [colIdentityMemValuationSubring, ← one_add_one_eq_two]
  exact w.mono.mul ((TotalDegreeCondition.ackMembership.add .ackMembership).intermediateFieldGt w)
theorem addSubgroupSubalgebra : addSubgroupInProof 6 Ω fun M => ∀ β β' δ γ, ValuationSubmonoidCondition e β δ γ → β * β' = 1 → subalgebraInProof M (β - 1) → subalgebraInProof 2⁻¹ β' → subalgebraInProof M (δ - 1) → subalgebraInProof 1 γ := by
  obtain ⟨l, hl, sl⟩ := (TotalDegreeCondition.mvPolynomialIffEval (A := of fun (p : idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) i => e.ρ (Pi.single i 1) p.1 p.2)
    (fun p i => ζ.ρ i 0 p.1 p.2) (ζ.α 0)).cardEqA
  generalize hA : fromRows _ e.α = A at hl
  have c : ∀ v, A *ᵥ v = Sum.elim (fun p => e.ρ v p.1 p.2) (e.α *ᵥ v) := fun v => by
    rw [← hA, fromRows_mulVec, singleIdentity_20 e v]
    congr 1
    exact funext fun p => by simp [mulVec, dotProduct, Matrix.sum_apply, mul_comm]
  have i1Impl : l * A = 1 := aEqB_2 fun v => by
    have : A *ᵥ (l * A) *ᵥ v = A *ᵥ v := by rw [mulVec_mulVec, ← Matrix.mul_assoc, hl]
    rw [c, c] at this
    rw [one_mulVec]
    exact inj e (Matrix.ext fun i j => congrFun this (.inl (i, j))) (funext fun i => congrFun this (.inr i))
  obtain ⟨N, hN, idealInProof_8, h1⟩ := (addSubgroupSubalgebra_2 (ν := 2) (f := fun X : Matrix _ (Fin n) ℚ => l * X) ⟨Matrix.mul_add l, by simp⟩ one_pos
    (one_le_two.trans logHeightLeLog) fun X x => sl.mul (x _)).ex
  refine powDvdPowZModLe (addSubgroupGt_3 (addSubgroupSubalgebra_2 (f := fun X : FlipCondition B.D.n ℚ => X * e.α) ⟨by simp [Matrix.add_mul], by simp⟩ hN (SiegelOptimalBounds.up idealInProof_8)
    fun X x => (x _).mul (ζ.α _)) (addSubgroupGt fun k => addSubgroupSubalgebra_2
      (f := fun X => X * e.ρ (Pi.single k 1) - e.ρ (Pi.single k 1) * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ (Nat.mul_pos hN two_pos)
        (SiegelOptimalBounds.polynomialIdentity_2 factorialBoundIdentity.1 (.mul (.subInProof_2 idealInProof_8) .ackBound)) fun X x => ((x _).mul (ζ.ρ k _)).intermediateFieldGt ((ζ.ρ k _).mul (x _)))) ?_
  rintro M - ⟨h2, h3⟩ β β' δ γ h i p p' q
  suffices subalgebraInProof (1 : ℕ) (γ - 1) by simpa using this.ackMembership.add submoduleEqElim
  rw [show γ - 1 = l * (A * (γ - 1)) by rw [← Matrix.mul_assoc, i1Impl, Matrix.one_mul]]
  refine h1 _ fun o k => ?_
  have c1 : ∀ v, e.ρ ((γ - 1) *ᵥ v) = ((β - 1) * e.ρ v - e.ρ v * (β - 1)) * β' := fun v => by
    rw [show (β - 1) * e.ρ v - e.ρ v * (β - 1) = (e.ρ (γ *ᵥ v) - e.ρ v) * β by rw [sub_mul (e.ρ _), h.2]; noncomm_ring, mul_assoc, i, mul_one,
      sub_mulVec, one_mulVec, map_sub]
  rw [show (A * (γ - 1) : Matrix _ (Fin n) ℚ) o k = (A *ᵥ (γ - 1) *ᵥ Pi.single k 1) o by rw [mulVec_single_one]; rfl, c, c1, mulVec_mulVec,
    show e.α * (γ - 1) = (δ - 1) * e.α by rw [Matrix.mul_sub, Matrix.sub_mul, h.1]; simp, mulVec_single_one]
  rcases o with o | o
  exacts [((h3 k _ p).mul p').mono 1 (by simp) o.1 o.2, h2 _ q o k]
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (h₀ : μ₀ ∈ pts D)
include a
theorem schemeAt_2 : ∃ F, submonoidInProof_6 e F ∧ ∀ j, TotalDegreeCondition 5 Ω (F j) := by
  obtain ⟨F, hF⟩ := projectiveVarieties e a
  obtain ⟨C, h, s⟩ := TotalDegreeCondition.cardEqA (A := of fun i (p : Fin r × Fin n) => isAlgClosedIsLocalRing e p.1 i p.2) fun i p => ζ.isAlgClosedIsLocalRing p.1 3 i p.2
  have m : ∀ X : Matrix (Fin r × Fin n) (idealMvPowerSeries_2 g) ℚ, (of fun i (p : Fin r × Fin n) => isAlgClosedIsLocalRing e p.1 i p.2) * X = ∑ j, isAlgClosedIsLocalRing e j * of fun k i => X (j, k) i :=
    fun X => by ext; simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have h1 := (m (of fun p i => F p.1 p.2 i)).trans hF.1
  have h2 := h1
  rw [← h, Matrix.mul_assoc, h1, Matrix.mul_one, m] at h2
  refine ⟨F, hF, fun j => ?_⟩
  rw [← Matrix.mul_one (F j), ← h2, Matrix.mul_sum, Finset.sum_eq_single j (fun k _ o => by
    rw [← Matrix.mul_assoc, hF.2.2, if_neg o.symm, Matrix.zero_mul]) (by simp), ← Matrix.mul_assoc, hF.2.2, if_pos rfl]
  exact ζ.valuationEqOne_3.mul fun k i => s _ _
include h₀
theorem derivationMemLinearMap : addSubgroupInProof 19 Ω fun M => ∀ μ ∈ hermitianDomain D μ₀, ∀ μ' ∈ hermitianDomain D μ₀, ∀ (γ : submoduleAddSubmonoid g) δ, PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ → SiegelModularVarieties.CoreCondition M γ.1 1 → expSym M δ.1 1 →
    mvPolynomialInProof_5 ℝ (derivationInProof γ.1) * ofRealIdentity (rankLeMinpoly (e.σ μ).1) = ofRealIdentity (rankLeMinpoly (e.σ μ').1) * mvPolynomialInProof_5 ℝ (derivationInProof γ.1) → (e.σ μ').2 = arithmeticAction δ (e.σ μ).2 → ∀ x,
      (∃ y, primrecEqAdd e y = derivationInProof γ.1 * primrecEqAdd e x * (derivationInProof γ.1)⁻¹ ∧ e.α *ᵥ y = algebraMapIffMul δ *ᵥ e.α *ᵥ x) ∧ derivationInProof γ.1 * idealSpan e x ∈ LinearMap.range (idealSpan e) := by
  obtain ⟨F, hF, sF⟩ := schemeAt_2 ζ a
  refine powDvdPowZModLe (addSubgroupGt_3 (mulIdentity_1071 (K := fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-isKillingDistinct B.D.L ℚ)) ?_
    (.detEqFromCols (TotalDegreeCondition.boundRangeBound.kroneckerMapEqTrace .boundRangeBound) .aevalIff .aevalIff ζ.k.existsCharZeroIsAlgClosed) (ζ.hasDerivAtGtAeval.mvPolynomialIffEval (ζ.α 2)))
    (addSubgroupGt fun i => addSubgroupGt fun j => mvPolynomialIdentity_405 (ν := 10) .boundRangeBound ((ζ.isAlgClosedIsLocalRing i _).mul (sF j).mono))) ?_
  · rw [fromBlocks_transpose, ← kroneckerMap_transpose, transpose_neg, transpose_neg, matrixCastEq, J_transpose]
    ext (i | i) (j | j) <;> simp
  rintro M - ⟨h, h'⟩ μ m μ' m' γ δ d p q c y x
  have s := ((a.G.f.coeffX g).2.1 γ).1
  have s' : (derivationInProof γ.1)ᵀ * -J (Fin g) ℚ * derivationInProof γ.1 = -J (Fin g) ℚ := by rw [mul_neg, neg_mul, SymplecticGroup.mem_iff'.1 s]
  have p : subalgebraInProof M (derivationInProof γ.1 - 1) := subalgebraCast_2 p
  constructor
  · obtain ⟨u, hu⟩ := h (fromBlocks (derivationInProof γ.1 ⊗ₖ derivationInProof γ.1) 0 0 (algebraMapIffMul δ)) (fromBlocks (derivationInProof γ⁻¹.1 ⊗ₖ derivationInProof γ⁻¹.1) 0 0 (algebraMapIffMul δ⁻¹)) _ _ _ _
      (by simp [fromBlocks_multiply, ← mul_kronecker_mul, (logBoundEqOne γ).1, (invEqRightInvMemPtsEq δ).1, -SymplecticGroup.coe_inv]) (subalgebraFromBlocks p (subalgebraCast _) (subalgebraCast_2 q))
      (.detEqFromCols (((subalgebraCast _).kroneckerMapEqTrace (subalgebraCast _)).mono 1 (by simp)) subalgebraMatrix_5 subalgebraMatrix_5 (subalgebraCast _))
      (by simp only [fromBlocks_transpose, ← kroneckerMap_transpose, fromBlocks_multiply, ← mul_kronecker_mul, s', transpose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rw [mul_neg, neg_mul, (charZeroSubEqZero d).isKillingDistinct (invEqRightInvMemPtsEq δ).1])
      (mvPolynomialIdentity_282 e a h₀ m rfl).1 (mvPolynomialIdentity_282 e a h₀ m' rfl).1 (mvPolynomialIdentity_282 e a h₀ m rfl).2 (mvPolynomialIdentity_282 e a h₀ m' rfl).2 (by
        simp only [mvPolynomialEqFromBlocks, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, c]
        rw [y, arithmeticAction, ← mvPolynomialEqCast, (hmqImpl.1 (charZeroSubEqZero d)).matrixInProof_21 (g' := mvPolynomialInProof_5 ℝ (algebraMapIffMul δ⁻¹)) (by rw [← mvPolynomialIdentity_15, (invEqRightInvMemPtsEq δ).1, mvPolynomialEqOne]), mul_assoc, ← mvPolynomialIdentity_15,
          (invEqRightInvMemPtsEq δ).2, mvPolynomialEqOne, mul_one])
    rw [fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at hu
    simp only [Matrix.zero_mul, add_zero, zero_add] at hu
    refine ⟨u *ᵥ x, ?_, by rw [mulVec_mulVec, ← hu.2, mulVec_mulVec]⟩
    have := congrArg (· *ᵥ x) hu.1
    simp only [← mulVec_mulVec, submoduleMatrixEqVec, kronecker_mulVec_vec, vec_inj] at this
    rw [SymplecticGroup.inv_eq_symplectic_inv _ s]
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ + primrecEqAdd e (u *ᵥ x) * J_squared (Fin g) ℚ
  · obtain ⟨u, hu⟩ := (hF.singleEqDiagonal a).2 fun i j => h' i j _ _ _ _ (logBoundEqOne γ).1 p (subalgebraCast _) s' (mvPolynomialPosDef e a m') (hF.mvPolynomialIdentity_103 a h₀ m i j) (hF.mvPolynomialIdentity_103 a h₀ m' i j) c
    exact ⟨u *ᵥ x, ((closedIffMvPolynomial e).2 fun j => by rw [mulVec_mulVec, hu, mulVec_mulVec]).symm⟩
theorem addSubgroupBaseVar : addSubgroupInProof 19 Ω fun M => ∀ μ ∈ hermitianDomain D μ₀, ∀ μ' ∈ hermitianDomain D μ₀, ∀ (β : submoduleAddSubmonoid (g + r)) δ, baseVarInProof β → PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ →
    SiegelModularVarieties.CoreCondition M (OptimalSubvarieties.coeffMembership β.1) 1 → (∀ i j, (M : ℤ) ∣ β.1 (e3Impl g r (.inl i)) (.inr (Fin.natAdd g j))) → expSym M δ.1 1 →
      e.σ μ' = (SiegelModularVarieties.arithmeticActionImpl β.1 (e.σ μ).1, arithmeticAction δ (e.σ μ).2) → ∃ γ, subalgebraInProof 1 γ ∧ ValuationSubmonoidCondition e (derivationInProof β.1) (algebraMapIffMul δ) γ := by
  refine powDvdPowZModLe (addSubgroupGt_3 (addSubgroupGt_3 (derivationMemLinearMap ζ a h₀) (addSubgroupSubalgebra ζ).mono) (Q := (2 ∣ ·)) fun _ _ => (Nat.dvd_factorial two_pos logHeightLeLog).trans) ?_
  rintro M - ⟨⟨h, h'⟩, k, hk⟩ μ m μ' m' β δ p d c1 c2 c3Impl w
  obtain ⟨-, γ, b, c, e1, e2⟩ := (a.l.extInProof_10 g r).2.2.1 β p
  have s := ((a.G.f.coeffX g).2.1 γ).1
  have hb : subalgebraInProof M (b.map (Int.cast : ℤ → ℚ)) := by
    rw [← (congrArg (matrixInProof_328 _ _) e2).trans (submatrixEqV ..)]
    exact subalgebraCast_3 (Z := β.1.submatrix _ _) c2
  have hc := subalgebraCast c
  generalize b.map (Int.cast : ℤ → ℚ) = b, c.map (Int.cast : ℤ → ℚ) = c at e2 hb hc
  have key := fun (φ : ℂ →ₗ[ℚ] ℚ) t A v S (u : e.ρ (φ ∘ ((2 * I) • μ)) = analyticAtIdentity t A v S) (i : SubringIsHomogeneousOneData A) => evalEqUniv_2 e a (x := φ ∘ ((2 * I) • μ'))
    ((IsUnit.of_mul_eq_one _ (e2 ▸ (logBoundEqOne β).1)).mul_right_cancel (.trans (by
      have := congrArg (Matrix.map · φ) (arithmeticActionEqMvPolynomial a p (vMembership_4 e m).1.1).2
      simp only [algebraMapEqMul_2, algebraMapEqMul_3, show SiegelModularVarieties.arithmeticActionImpl β.1 (e.σ μ).1 = _ from (congrArg Prod.fst w).symm, (vMembership_4 e m).2.2, (vMembership_4 e m').2.2, piEqSumUnivMapSumEq] at this
      rwa [← e2, ← u]) (cjImpl a s b ((2 : ℚ)⁻¹ • c) t v S i)))
  replace h := h μ m μ' m' γ δ d (e1 ▸ c1) c3Impl (mEqN fun φ => by
    rw [algebraMapEqMul_2, algebraMapEqMul_3, mvPolynomialIdentity_70 e a m, mvPolynomialIdentity_70 e a m', show primrecEqAdd e (φ ∘ mvPolynomialInProof_22 μ') = _ from (key (φ ∘ₗ reLm.restrictScalars ℚ) _ _ _ _ (natDegreeIdentity e a h₀ _)
      (idealSpanIdentity_4 e a _).2.1).1, inv_eq_right_inv (logBoundEqOne γ).1, mul_assoc, (logBoundEqOne γ).2, mul_one]; rfl) (congrArg Prod.snd w)
  have r1 : ∀ x, ∀ v ∈ LinearMap.range (idealSpan e), primrecEqAdd e x * v ∈ LinearMap.range (idealSpan e) := by
    rintro x _ ⟨y, rfl⟩
    exact ⟨_, by rw [← avImpl e a h₀ x (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 y)).1, (pPImpl e a y).2.1]⟩
  have r2 : ∀ v ∈ LinearMap.range (idealSpan e), ∀ v' ∈ LinearMap.range (idealSpan e), bkImpl v v' ∈ LinearMap.range (psImpl e) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, by rw [← sumLeIsNonarchimedean e a h₀ (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 x)).1 (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 y)).1, (pPImpl e a y).2.1, (pPImpl e a x).2.1]⟩
  obtain ⟨φ, q⟩ := mvPolynomialEqMul e a
  obtain ⟨-, k1Impl, k2Impl⟩ := key φ _ _ _ _ (q μ m _ rfl).1 (by simp [SubringIsHomogeneousOneData])
  simp only [mul_zero, zero_mul, Matrix.zero_mul, sub_zero, one_smul, (valueEqZero_104 _).2.1, smul_zero, mul_one, smul_smul] at k1Impl k2Impl
  have submoduleInProof_8 : b ∈ LinearMap.range (idealSpan e) := by
    rw [← sub_eq_iff_eq_add'.2 k1Impl]; exact sub_mem ⟨_, rfl⟩ (h _).2
  obtain ⟨z, hz⟩ : (2 : ℚ)⁻¹ • c ∈ LinearMap.range (psImpl e) := Submodule.smul_mem _ _ (by
    rw [mul_inv_cancel₀ two_ne_zero, one_smul] at k2Impl
    rw [← sub_eq_iff_eq_add'.2 k2Impl]; exact sub_mem ⟨_, rfl⟩ (add_mem ⟨_, rfl⟩ (r2 _ submoduleInProof_8 _ (h _).2)))
  rw [← (pPImpl e a z).2.2] at hz
  have prodEqMul := prodEqMul (D := D) z
  generalize BinaryPolynomialImpl D ℚ *ᵥ z = z at hz prodEqMul
  obtain ⟨u, hu⟩ := mvPolynomialDistinct_10 e (β := OptimalSubvarieties.mulMembership (derivationInProof γ.1) b 0) (δ := algebraMapIffMul δ) fun x => by
    obtain ⟨⟨y, y1Impl, y2⟩, hRLeY⟩ := h x
    obtain ⟨v, hvImpl⟩ := add_mem (sub_mem hRLeY (r1 y _ submoduleInProof_8)) (Submodule.smul_mem _ (-mapDomainEqDegree D ℚ x) submoduleInProof_8)
    obtain ⟨t, ht⟩ := sub_mem (add_mem (LinearMap.mem_range_self _ x) (r2 _ submoduleInProof_8 _ hRLeY)) (Submodule.smul_mem _ (2 : ℚ)⁻¹ (r2 _ submoduleInProof_8 _ (r1 y _ submoduleInProof_8)))
    obtain ⟨u, u1, primrecGtUnpair⟩ := mk e a (-mapDomainEqDegree D ℚ x) y v t
    exact ⟨u, by rw [natDegreeIdentity e a h₀ x, cjImpl a s _ _ _ _ _ (idealSpanIdentity_4 e a x).2.1, u1, hvImpl, ht, y1Impl, smul_zero, add_zero], primrecGtUnpair.trans y2⟩
  have e3Impl : OptimalSubvarieties.mulMembership 1 0 (psImpl e z) * OptimalSubvarieties.mulMembership (derivationInProof γ.1) b 0 = derivationInProof β.1 := by
    rw [(((a.l.extInProof_10 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, e2, hz]; simp [bkImpl]
  have i1Impl : subalgebraInProof 2⁻¹ (OptimalSubvarieties.mulMembership 1 (0 : subringInProof_9 g r ℚ) (psImpl e z) - 1) :=
    subalgebraMulMembership (by simpa using subalgebraMatrix_5) subalgebraMatrix_5 (by simpa using subalgebraMatrix_5) (by simpa [hz] using hc.smImpl 2⁻¹)
  have isIntegralInProof : subalgebraInProof 1 (ad D.L ℚ z) := by
    have := e.weierstrassPIdentity z prodEqMul fun i j => by
      obtain ⟨k, hk⟩ := i1Impl i j
      rw [univIdentity_2 e a prodEqMul, show analyticAtIdentity 0 0 0 (psImpl e z) i j = (OptimalSubvarieties.mulMembership 1 (0 : subringInProof_9 g r ℚ) (psImpl e z) - 1) i j by
        obtain ⟨i, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective i
        obtain ⟨j, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective j
        rcases i with i | i | i <;> rcases j with j | j | j <;> simp [OptimalSubvarieties.mulMembership, analyticAtIdentity, detEqFromCols, one_apply], ← hk]
      simp [mul_left_comm]
    intro i j
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mem fun k _ => ⟨(z k).num * D.L.c k i j, by simp [Rat.coe_int_num_of_den_eq_one (this k)]⟩
  refine ⟨_, (submoduleEqElim.add isIntegralInProof).matrixInProof_6 (h' _ (derivationInProof β⁻¹.1 * OptimalSubvarieties.mulMembership 1 0 (psImpl e z)) _ _ hu (mul_eq_one_comm.1 (by rw [mul_assoc, e3Impl, (logBoundEqOne β).2]))
    (subalgebraMulMembership (subalgebraCast_2 (e1 ▸ c1)) hb ((hb.algebraicIndependentEqZero.matrixInProof_6 subalgebraInProof_68).matrixInProof_6 (subalgebraCast _)) (subalgebraMatrix_5.intermediateFieldGt ((((hb.algebraicIndependentEqZero.matrixInProof_6 subalgebraInProof_68).mul hb).smImpl _).mono k ?_)))
    ((subalgebraCast _).matrixIdentity_5 ?_) (subalgebraCast_2 c3Impl)), by simpa [e3Impl] using (mulMembership_39 e a h₀ prodEqMul).mul hu⟩
  · rw [hk]; push_cast; ring
  · simpa using i1Impl.add (submoduleEqElim.mono 2 (by simp))
theorem existsMemPtsCast : ∃ N, 0 < N ∧ N ≤ E 23 Ω ∧ ∀ γ : memPts n, ArithmeticActionCondition_2 D μ₀ (γ.1.map Int.cast) → ArithmeticActionCondition_2 D μ₀ (γ⁻¹.1.map Int.cast) → expSym N γ.1 1 →
    ∃ (β : submoduleAddSubmonoid (g + r)) (δ : memPts B.D.n), baseVarInProof β ∧ PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ ∧ ValuationSubmonoidCondition e (derivationInProof β.1) (algebraMapIffMul δ) (algebraMapIffMul γ) := by
  obtain ⟨F, hF, sF⟩ := schemeAt_2 ζ a
  obtain ⟨s, hs, ssImpl⟩ := (ζ.α 0).cardEqA
  replace hs : e.α * s = 1 := (freeAlgebraLePow e).elim fun t k => by rw [← Matrix.mul_one (_ * s), ← k, ← Matrix.mul_assoc, hs]
  generalize hK : ∑ j, (isAlgClosedIsLocalRing e j * F j)ᵀ * -J (Fin g) ℚ * (isAlgClosedIsLocalRing e j * F j) = K
  have submoduleMatrix_6 : TotalDegreeCondition 9 Ω K := hK ▸ TotalDegreeCondition.mprInProof fun j => (((ζ.isAlgClosedIsLocalRing j _).mul (sF j)).algebraicIndependentEqZero.mul .boundRangeBound).mul ((ζ.isAlgClosedIsLocalRing j _).mul (sF j).mono)
  have pd : ∀ μ ∈ hermitianDomain D μ₀, (mvPolynomialInProof_5 ℝ K * ofRealIdentity (rankLeMinpoly (e.σ μ).1)).PosDef := fun μ m => by
    convert posDefInProof_2 (mvPolynomialPosDef e a m) (E := fun j => mvPolynomialInProof_5 ℝ (isAlgClosedIsLocalRing e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show mvPolynomialInProof_5 ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change mvPolynomialInProof_5 ℝ _ * _ = _
    rw [mvPolynomialIdentity_15 _ (isAlgClosedIsLocalRing e j * F j), mvPolynomialIdentity_15 _ (-J _ ℚ), mvPolynomialIdentity_111, mul_assoc, hF.mvPolynomialIdentity_103 a h₀ m]
    simp only [mul_assoc]
  have cm := fun μ (m : μ ∈ hermitianDomain D μ₀) => isHomogeneousEqEval (by simp [← hK, transpose_sum, mul_assoc, -transpose_mul, transpose_mul (_ : matrixSymplecticGroup g ℚ)])
    (by simp) (pd μ m) (mvPolynomialPosDef e a m)
  obtain ⟨M, hM, LowGenExceptionalUncurryData, h⟩ := (mvPolynomialIdentity_405 (ν := 11) submoduleMatrix_6.mono (submoduleMatrix_6.fderivIdentity.mul .boundRangeBound)).ex
  have mvPolynomialInProof_15 : IsLinearMap ℚ (existsIsUnitFactorial e F) := ⟨by simp [existsIsUnitFactorial, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], by simp [existsIsUnitFactorial, Finset.smul_sum]⟩
  obtain ⟨N, hN, idealInProof_8, ⟨h1, h2⟩, h3, h4⟩ := addSubgroupInProof.ex (ν := 22) (addSubgroupGt_3 (addSubgroupGt_3 (addSubgroupSubalgebra_2 mvPolynomialInProof_15 hM LowGenExceptionalUncurryData fun X x => .mprInProof fun j =>
    ((ζ.isAlgClosedIsLocalRing j _).mul (x _)).mul (sF j).mono) (addSubgroupSubalgebra_2 (f := fun X : FlipCondition n ℚ => e.α * X * s)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos (one_le_two.trans logHeightLeLog) fun X x => ((ζ.α _).mul (x _)).mul ssImpl.mono)) (addSubgroupGt_3
    (addSubgroupSubalgebra_2 (f := fun X : FlipCondition n ℚ => idealSpan e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos logHeightLeLog
      fun X x => (idealSpan_18 (ζ.rw (x 18))).2.1)
    (addSubgroupSubalgebra_2 (f := fun X : FlipCondition n ℚ => psImpl e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos logHeightLeLog
      fun X x => (idealSpan_18 (ζ.rw (x 18))).2.2)))
  refine ⟨N, hN, idealInProof_8, fun γ A A' c => ?_⟩
  have q := matrixInProof_10 e a h₀ A
  have q' := matrixInProof_10 e a h₀ A'
  obtain ⟨i, i'⟩ := invEqRightInvMemPtsEq γ
  have c : subalgebraInProof N (algebraMapIffMul γ - 1) := subalgebraCast_2 c
  have c' : subalgebraInProof N (algebraMapIffMul γ⁻¹ - 1) := by simpa [sub_mul, i] using (c.matrixInProof_6 (B := algebraMapIffMul γ⁻¹) (subalgebraCast _)).existsCharZeroIsAlgClosed
  generalize algebraMapIffMul γ = u, algebraMapIffMul γ⁻¹ = u' at q q' i i' c c'
  have m := mem_connectedComponentIn h₀
  replace h1 : ∀ X, subalgebraInProof N (X - 1) → subalgebraInProof M (existsIsUnitFactorial e F X - 1) ∧ subalgebraInProof 1 (existsIsUnitFactorial e F X) ∧ subalgebraInProof 1 (e.α * X * s) := fun X c => by
    have := h1 _ c
    rw [mvPolynomialInProof_15.map_sub, show existsIsUnitFactorial e F 1 = 1 by simpa [existsIsUnitFactorial] using hF.1] at this
    exact ⟨this, by simpa using this.ackMembership.add submoduleEqElim, by simpa [Matrix.mul_sub, Matrix.sub_mul, hs] using (h2 _ c).ackMembership.add submoduleEqElim⟩
  have jjImpl : mvPolynomialInProof_22 (mvPolynomialInProof_5 ℂ u *ᵥ μ₀) = mvPolynomialInProof_5 ℝ u *ᵥ mvPolynomialInProof_22 μ₀ := xEqY_38 fun φ => by
    rw [castHomIdentity_2]
    exact .trans (by rw [mulVec_smul]; rfl) (castHomIdentity_2 (φ ∘ₗ reLm.restrictScalars ℚ) u ((2 * I) • μ₀))
  have sp : existsIsUnitFactorial e F u ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.mem_iff'.2 (by
    have k := hK ▸ hF.dotProductInProof a h₀ q
    have k' := mul_eq_one_comm.1 (detIdentity_3 (pd _ m))
    have := h _ _ _ _ (hF.ext fun y o => by
      rw [Matrix.mul_assoc, (hF.inrLeValuation a q' y).2 o, (hF.inrLeValuation a q _).2 (q'.hi _ o), mulVec_mulVec, i, one_mulVec, Matrix.one_mul])
      (h1 _ c).1 (h1 _ c').2.1 k (pd _ q.mem) (cm _ m) (cm _ q.mem)
      (mEqN fun φ => by rw [algebraMapEqMul_2, algebraMapEqMul_3, mvPolynomialIdentity_70 e a m, mvPolynomialIdentity_70 e a q.mem, jjImpl, castHomIdentity_2, hF.adjugateEqDet a h₀ q i])
    linear_combination (norm := noncomm_ring) (existsIsUnitFactorial e F u)ᵀ * K * this + k * K⁻¹ * J (Fin g) ℚ + k' * J (Fin g) ℚ -
      (existsIsUnitFactorial e F u)ᵀ * k' * J (Fin g) ℚ * existsIsUnitFactorial e F u)
  have b := (h3 _ c).existsCharZeroIsAlgClosed
  have d := (h4 _ c).smImpl (-2⁻¹)
  rw [sub_mulVec, one_mulVec, map_sub] at b d
  rw [(evalEqUniv_2 e a (opMvPolynomial e a)).2.1, sub_zero] at b
  rw [(evalEqUniv_2 e a (opMvPolynomial e a)).2.2, sub_zero] at d
  obtain ⟨β, p, e1⟩ := baseVarIdentity (by simpa using subalgebraInProof.add (subalgebraMulMembership (h1 _ c).1.ackMembership b.ackMembership ((b.ackMembership.algebraicIndependentEqZero.matrixInProof_6 subalgebraInProof_68).matrixInProof_6 (h1 _ c).2.1)
      ((d.mono (-1) (by simp)).intermediateFieldGt ((((b.algebraicIndependentEqZero.matrixInProof_6 subalgebraInProof_68).matrixInProof_6 b.ackMembership).smImpl _).mono 1 (by simp)))) submoduleEqElim)
    ((((a.l.extInProof_10 g r).1 ℚ).1 _).2 ⟨_, sp, -idealSpan e (u *ᵥ D.w), -(2 : ℚ)⁻¹ • psImpl e (u *ᵥ D.w), (idealSpanIdentity_4 e a _).2.2.smul _, rfl⟩)
  obtain ⟨δ, e2⟩ := uIdentity_14 (h1 _ c).2.2 (h1 _ c').2.2 (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← q.coeffGt e i hs, Matrix.mul_assoc e.α, i, Matrix.mul_one, hs])
  have R : ValuationSubmonoidCondition e (derivationInProof β.1) (algebraMapIffMul δ) u := ⟨e2 ▸ q.coeffGt e i hs, e1 ▸ hF.rel a h₀ q i sp⟩
  refine ⟨β, δ, p, invMemNonunitsIff (fun x => aEqB_2 fun y => ?_) (vMembership_4 e m).1.2 ?_, R⟩
  · rw [← one_mulVec x, ← one_mulVec y, ← hs]
    simp only [← mulVec_mulVec, ← mvPolynomialIdentity_56, ← R.coeffGt, q.hm.colIdentity]
  · convert (vMembership_4 e q.mem).1.2 using 1
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [arithmeticAction, ← mvPolynomialEqCast, ← mulVec_smul, ← iioInProof e m, ← iioInProof e q.mem, jjImpl, mulVec_mulVec, ← mvPolynomialIdentity_15, R.1]
omit ζ a h₀ in
theorem existsCard_9 {G F : Type} [Group G] [Finite F] {P Q : G → Prop} (f : ∀ x, P x → F) (h : ∀ x p y q, f x p = f y q → Q (x⁻¹ * y)) :
    ∃ T : Finset G, T.card ≤ Nat.card F ∧ ∀ x, P x → ∃ t ∈ T, Q (t⁻¹ * x) := by
  classical
  have := Fintype.ofFinite F
  choose t p k using fun y : {y // ∃ x p, f x p = y} => y.2
  exact ⟨Finset.univ.image t, Finset.card_image_le.trans ((Fintype.card_subtype_le _).trans Nat.card_eq_fintype_card.ge),
    fun x q => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨_, x, q, rfl⟩), h _ _ _ _ (k _)⟩⟩
omit ζ a h₀ in
theorem cardEqPow_26 (n N : ℕ) : Nat.card (FlipCondition n (ZMod N)) = (N ^ n) ^ n := by
  change Nat.card (Fin n → Fin n → ZMod N) = _
  simp [Nat.card_fun]
theorem cardCarrierCard (x : LieCanonicalHeightsAddBoundGraphData) {M c 𝒯} (hM : 0 < M) (G : OptimalSubvarieties.ValuationCondition g M c 𝒯) (natDegreeBound : (E 19 Ω).factorial ∣ M) {S : Finset (submoduleAddSubmonoid (g + r))}
    (hS : ∀ γ, baseVarInProof γ → ∃ γ' ∈ S, baseVarInProof γ' ∧ γ'⁻¹ * γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M) :
    e.SubgroupSubMembershipCondition M (singleIdentityLeD e M) ∧ MixedShimuraBounds.Index D μ₀ (singleIdentityLeD e M) ((E 23 Ω ^ n) ^ n * (S.card * (M ^ B.D.n) ^ B.D.n)) := by
  classical
  obtain ⟨N, hN, idealInProof_8, l⟩ := existsMemPtsCast ζ a h₀
  have d := addSubgroupBaseVar ζ a h₀ M hM natDegreeBound
  have b := a.b.extInProof_2 g r M c 𝒯 G
  have p : ∀ {β}, β ∈ OptimalSubvarieties.subgroupInProof_5 g r M → baseVarInProof β := fun h => ((b.mem _).1 h).1
  have lv := fun M => (x.lv B.D M).1
  replace d : ∀ μ ∈ hermitianDomain D μ₀, ∀ μ' ∈ hermitianDomain D μ₀, ∀ β ∈ OptimalSubvarieties.subgroupInProof_5 g r M, ∀ δ ∈ B.D.subMembership M, _ → _ := fun μ m μ' m' β s δ t =>
    d μ m μ' m' β δ (p s) ((lv M δ).1 t).1 (fun i j => (b.idealIdentity_2 β s).1.elim (fun h => .trans ⟨2, by push_cast; ring⟩ (h i j)) fun h => by
      obtain ⟨F, hF, -⟩ := projectiveVarieties e a
      obtain rfl := h.1
      simpa using congrFun (congrFun hF i) i) (b.idealIdentity_2 β s).2 ((lv M δ).1 t).2
  have c1 : ∀ μ ∈ hermitianDomain D μ₀, ∀ μ' ∈ hermitianDomain D μ₀, e.σ μ' ∈ SubmoduleFinAttributeCandData.fixedFieldMemIcc M {e.σ μ} ↔ ∃ γ ∈ singleIdentityLeD e M, μ' = mvPolynomialInProof_5 ℂ (algebraMapIffMul γ) *ᵥ μ := fun μ m μ' m' => by
    constructor
    · rintro ⟨β, s, δ, t, _, rfl, w⟩
      obtain ⟨u, i, R⟩ := d μ m μ' m' β s δ t w
      obtain ⟨u', i', R'⟩ := d μ' m' μ m _ (inv_mem s) _ (inv_mem t) (Prod.ext (by
        have q := fun β s => ((a.l.extInProof_10 g r).2.2.1 β (p s)).1
        simp only [w, (a.G.f.coeffX _).1]
        rw [← ((a.l.extInProof_9 g r _ (vMembership_4 e m).1.1).2.2.2 _ (q _ s)).2.2 _ (q _ (inv_mem s)), (logBoundEqOne β).2, ((a.G.f.coeffX _).2.2.1 _).1])
        (by simp only [w, arithmeticAction]; rw [mulVec_mulVec, (idealIdentityIdentity δ).2, one_mulVec]))
      have := R.mul R'
      rw [(logBoundEqOne β).1, (invEqRightInvMemPtsEq δ).1] at this
      obtain ⟨γ, rfl⟩ := uIdentity_14 i i' this.ackMembership
      have v := R.matrixEqExp a (p s) ((lv M δ).1 t).1 m
      exact ⟨γ, ⟨β, s, δ, t, R⟩, vMembershipMulVecSmulEq e m' v.1 (w.trans v.2)⟩
    · rintro ⟨γ, ⟨β, s, δ, t, R⟩, rfl⟩
      exact ⟨β, s, δ, t, _, rfl, (R.matrixEqExp a (p s) ((lv M δ).1 t).1 m).2.symm⟩
  refine (fun ixImpl : MixedShimuraBounds.Index D μ₀ (singleIdentityLeD e M) _ => ⟨⟨⟨ixImpl.1, ixImpl.2.elim fun T h => ⟨T, T.finite_toSet, h.2⟩⟩, fun γ h => h,
    fun μ m μ' m' => ⟨(c1 μ m μ' m').trans (exists_congr fun γ => and_congr_right fun _ => ?_), ?_, ?_⟩⟩, ixImpl⟩)
    ⟨fun γ ⟨β, s, δ, t, R⟩ => R.subgroupEquiv_2 a (p s) ((lv M δ).1 t).1 (p (inv_mem s)) ((lv M _).1 (inv_mem t)).1, ?_⟩
  · have := NeZero.of_pos hN
    have := NeZero.of_pos hM
    obtain ⟨T, f, h⟩ := existsCard_9 (Q := fun γ => ∃ (β : submoduleAddSubmonoid (g + r)) (δ : memPts B.D.n), baseVarInProof β ∧ PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ ∧
      ValuationSubmonoidCondition e (derivationInProof β.1) (algebraMapIffMul δ) (algebraMapIffMul γ)) (fun γ _ => idealIdentity (ZMod N) γ) fun γ i γ' i' h => l _ (castInProof_30 i i') (by simpa using castInProof_30 i' i) (expSym_12 h)
    choose β δ p1 p2 p3Impl using fun (γ : memPts n) (h : ∃ (β : submoduleAddSubmonoid (g + r)) (δ : memPts B.D.n), baseVarInProof β ∧ PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ ∧
      ValuationSubmonoidCondition e (derivationInProof β.1) (algebraMapIffMul δ) (algebraMapIffMul γ)) => h
    choose t t1 _ t2 using hS
    have o := fun γ h => (lv 1 _).2 ⟨p2 γ h, fun _ _ => one_dvd _⟩
    obtain ⟨T', f', h'⟩ := existsCard_9 (Q := (· ∈ singleIdentityLeD e M)) (fun γ h => ((⟨_, t1 _ (p1 γ h)⟩ : S), idealIdentity (ZMod M) (δ γ h))) fun γ i γ' i' h =>
      ⟨(β γ i)⁻¹ * β γ' i', by
        have := mul_mem (inv_mem (t2 _ (p1 γ i))) (t2 _ (p1 γ' i'))
        rwa [show t _ (p1 γ i) = t _ (p1 γ' i') from congrArg (·.1.1) h, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this,
      _, (lv M _).2 ⟨((lv 1 _).1 (mul_mem (inv_mem (o γ i)) (o γ' i'))).1, expSym_12 (congrArg Prod.snd h)⟩, by
        rw [logBoundIdentity, show algebraMapIffMul _ = _ from idealIdentityIdentity_2 _ _, show algebraMapIffMul _ = _ from idealIdentityIdentity_2 _ _]
        exact ((p3Impl γ i).fderivIdentity (logBoundEqOne _).2 (invEqRightInvMemPtsEq _).2 (invEqRightInvMemPtsEq _).1).mul (p3Impl γ' i')⟩
    rw [Nat.card_prod, cardEqPow_26, Nat.card_eq_finsetCard] at f'
    refine ⟨T.image₂ (· * ·) T', (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul (f.trans ((cardEqPow_26 _ _).trans_le (by gcongr))) f'),
      fun γ i => ?_⟩
    obtain ⟨u, m, k⟩ := h γ i
    obtain ⟨v, m', k'⟩ := h' _ k
    exact ⟨_, Finset.mem_image₂_of_mem m m', by rwa [_root_.mul_inv_rev, mul_assoc]⟩
  · rw [mvPolynomialEqCast]
    refine ⟨fun h => ⟨0, zero_mem _, by rwa [valueEqZero, add_zero, mul_one]⟩, fun ⟨s, o, h⟩ => ?_⟩
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) o,
      valueEqZero, add_zero, mul_one] at h
  · rintro ⟨β, s, δ, t, z, w, k⟩
    obtain ⟨v, o, m1, rfl⟩ := (submoduleSubmoduleIffSubmodule e a m).1 w
    obtain ⟨γ, i, h⟩ := (c1 _ m1 _ m').1 ⟨β, s, δ, t, _, rfl, k⟩
    exact ⟨γ, i, v, o, by rwa [← mulVec_mulVec, addIdentity_295 e a m h₀ (existsAevalIff o), ← mvPolynomialEqCast]⟩
  · rintro ⟨γ, i, v, o, h⟩
    rw [← mulVec_mulVec, addIdentity_295 e a m h₀ (existsAevalIff o), ← mvPolynomialEqCast] at h
    obtain ⟨β, s, δ, t, R⟩ := inv_mem i
    have m1 := (R.matrixEqExp a (p s) ((lv M δ).1 t).1 m').1
    rw [h, mulVec_mulVec, ← mvPolynomialIdentity_15, (invEqRightInvMemPtsEq γ).2, mvPolynomialEqOne, one_mulVec] at m1
    obtain ⟨β, s, δ, t, _, rfl, k⟩ := (c1 _ m1 _ m').2 ⟨γ, i, h⟩
    exact ⟨β, s, δ, t, _, (submoduleSubmoduleIffSubmodule e a m).2 ⟨v, o, m1, rfl⟩, k⟩
end MixedShimura.ProjectiveVarietiesImpl.N
namespace MixedShimuraBounds.VecInjInvEqSymplecticInvTheory
open Matrix PureShimura MixedShimura MixedShimura.ProjectiveVarietiesImpl MixedShimura.ProjectiveVarietiesImpl.N
open PureShimuraBounds (submoduleCompletion subalgebraInProof_3)
open SiegelModularVarieties (idealMvPowerSeries_2)
open SiegelOptimalBounds (ContainsSpecialLinearImpl E Le)
def KernelIsMarkovKernelCondition : Prop := ∀ g r M, 0 < M → 2 ∣ M → ∃ G : Finset (SiegelModularVarieties.submoduleAddSubmonoid (g + r)),
  G.card ≤ (Fintype.card (SiegelModularVarieties.toLexInProof g M)).factorial * (4 * M) ^ Fintype.card (OptimalSubvarieties.elimAddCases g r M) ∧
    ∀ γ, OptimalSubvarieties.baseVarInProof γ → ∃ γ' ∈ G, OptimalSubvarieties.baseVarInProof γ' ∧ γ'⁻¹ * γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M
theorem castHomToIntAlgHom (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) {a b : Type} {A : Matrix a b ℚ} {R : ℕ} (h : subalgebraInProof_3 R A) (ν : ℕ) : N.TotalDegreeCondition ν (E 1 R) A := fun i j => by
  obtain ⟨P, p0, p1, p2, p3Impl⟩ := h i j
  have := (denIsIntegral R (A i j) ⟨P, p0, p1, p2, by
    rw [show ((A i j : ℚ) : ℂ) = (Rat.castHom ℂ).toIntAlgHom (A i j) from rfl, Polynomial.aeval_algHom_apply, p3Impl, map_zero]⟩).2.2.2.2.2.2 _ rfl
  exact PureShimuraBounds.B.logHeightBound_2 ⟨by have := this.2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, this.1⟩ (SiegelOptimalBounds.cardLeMinpoly ν (SiegelOptimalBounds.rBound 1 R))
theorem factorialInProof_139 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) (go : OptimalSubvarieties.InfinitePlaceValuationCondition 9) (cos : KernelIsMarkovKernelCondition) : MvPolynomialSubringCondition_3 fun _ D μ₀ _ _ _ _ e => ∀ R, AevalIffMatrixCondition e R → ∀ M, 0 < M →
    (E 20 R).factorial ∣ M → e.SubgroupSubMembershipCondition M (singleIdentityLeD e M) ∧ Index D μ₀ (singleIdentityLeD e M) (E 25 (R + M)) := by
  rintro n D μ₀ h₀ g r B 𝔲 e R ⟨⟨nR, matrixInProof_11, isLocalizationMk, -⟩, matrixGeneralLinearGroup_2, ⟨⟨b, ⟨valuationSubringInProof_125, hMatrixIdentity_22⟩, -⟩, -⟩, sα, subalgebraInProof_270, -⟩ M hM natDegreeBound
  replace b : ContainsSpecialLinearImpl R := b
  have := Fact.mk (b.E 1)
  have g1 : g ≤ R := le_self_add.trans matrixGeneralLinearGroup_2
  have r1 : r ≤ R := le_add_self.trans matrixGeneralLinearGroup_2
  have cd : ∀ (a : Type) [Fintype a], Fintype.card a ≤ (R + R) * (R + R) + R → subalgebraInProof_5 (E 1 R) a := fun a _ h =>
    ⟨h.trans (SiegelOptimalBounds.integralBoundEqMin b (.add (.mul (.add (.subInProof_2 le_rfl) (.subInProof_2 le_rfl)) (.add (.subInProof_2 le_rfl) (.subInProof_2 le_rfl))) (.subInProof_2 le_rfl)))⟩
  have R1Impl : R + R ≤ (R + R) * (R + R) := Nat.le_mul_self _
  have := cd (Fin n) (by rw [Fintype.card_fin]; omega)
  have := cd (Fin B.D.n) (by rw [Fintype.card_fin]; omega)
  have := cd (Fin r) (by rw [Fintype.card_fin]; omega)
  have := cd (idealMvPowerSeries_2 g) (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have := cd (idealMvPowerSeries_2 (g + r)) (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have := cd (Fin r × Fin n) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact le_add_right (Nat.mul_le_mul (by omega) (by omega)))
  have := cd (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g ⊕ Fin B.D.n) (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; gcongr)
  have := cd (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) ⊕ Fin B.D.n) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) valuationSubringInProof_125)
  have existsEqNegOfNatSmul : ∀ {m} {L : LieLattice m}, (∀ i j k, |L.c i j k| ≤ R) → ∀ i, N.TotalDegreeCondition 0 (E 1 R) ((L.c i).map (Int.cast : ℤ → ℚ)) := fun h i j k =>
    PureShimuraBounds.B.logHeightBound_2 (PureShimuraBounds.B.mulHeightLeFinrank (h i j k) (lt_of_lt_of_le (by norm_num) b)) (SiegelOptimalBounds.rBound 1 R)
  rw [← SiegelOptimalBounds.addIdentity_3 19 1] at natDegreeBound
  obtain ⟨c, 𝒯, G⟩ := go g M ⟨hM, (Nat.factorial_dvd_factorial (SiegelOptimalBounds.up (SiegelOptimalBounds.stepIffWIdentityLe 9 (SiegelOptimalBounds.integralBoundEqMin b (.add (.subInProof_2 g1) .ackBound))))).trans natDegreeBound⟩
  obtain ⟨S, cS, hS⟩ := cos g r M hM ((Nat.dvd_factorial two_pos logHeightLeLog).trans natDegreeBound)
  obtain ⟨h, i, T, gam_2, hT⟩ := cardCarrierCard (e := e) ⟨fun i => castHomToIntAlgHom denIsIntegral (subalgebraInProof_270 i), castHomToIntAlgHom denIsIntegral sα, fun ν i _ => PureShimuraBounds.B.logHeightBound_2 (isLocalizationMk i) (SiegelOptimalBounds.cardLeMinpoly ν (SiegelOptimalBounds.rBound 1 R)),
    existsEqNegOfNatSmul matrixInProof_11, fun i j => by
      convert ((existsEqNegOfNatSmul hMatrixIdentity_22 i).mul (existsEqNegOfNatSmul hMatrixIdentity_22 j)).totalDegreeEqTrace using 1
      simp [isKillingDistinct, trace, mul_apply]⟩ a h₀ x hM G natDegreeBound hS
  refine ⟨h, i, T, gam_2.trans ?_, hT⟩
  have k : Fintype.card (OptimalSubvarieties.elimAddCases g r M) ≤ (r * r + 1) * M ^ (g + g) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun]
    simp only [Fintype.card_sum, Fintype.card_fin]
    gcongr
    exact (Fintype.card_subtype_le _).trans (by simp)
  replace cS := cS.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) k))
  rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at cS
  have u : ∀ {y j}, y ≤ R → Le j (E 24 (R + M)) y := fun h => .subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (le_add_right h))
  have m : ∀ {j}, Le j (E 24 (R + M)) M := .subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ le_add_self)
  rw [SiegelOptimalBounds.addIdentity_3]
  exact SiegelOptimalBounds.polynomialIdentity_2 (b.mono le_self_add) (.mul (.pow (.pow (.subInProof_2 (SiegelOptimalBounds.stepIffWIdentityLe _ le_self_add)) (u nR)) (u nR)) (.mul (.lamInProof_2 cS
    (.mul (.primrecGtFactorial (.pow m (.add (u g1) (u g1)))) (.pow (.mul .ackBound m) (.mul (.add (.mul (u r1) (u r1)) .ackBound) (.pow m (.add (u g1) (u g1)))))))
    (.pow (.pow m (u valuationSubringInProof_125)) (u valuationSubringInProof_125))))
theorem factorialCos (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) (go : OptimalSubvarieties.InfinitePlaceValuationCondition 9) (cos : KernelIsMarkovKernelCondition) (F : ℕ → ℕ) (f : submoduleCompletion F) : FactorialCardCarrierCondition F :=
  fun n D μ₀ h₀ g r B 𝔲 e R s M hM natDegreeBound =>
  have b := s.2.2.1.1.1
  let ⟨h, i, T, c, t⟩ := factorialInProof_139 a x denIsIntegral go cos n D μ₀ h₀ g r B 𝔲 e R s M hM ((Nat.factorial_dvd_factorial (ackBoundPowBound (m := 0) f b le_rfl)).trans natDegreeBound)
  ⟨_, h, i, T, c.trans (ackBoundPowBound (m := 0) f (le_add_right b) le_rfl), t⟩
end MixedShimuraBounds.VecInjInvEqSymplecticInvTheory
