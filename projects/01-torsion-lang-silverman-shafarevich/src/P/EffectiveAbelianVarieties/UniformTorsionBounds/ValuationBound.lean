import P.PureShimuraBounds.AlgebraicPointConditions.CcOfRealHom
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.ValuationSubmonoidCondition
open Matrix PureShimura PureShimura.ProjectiveEmbedding.MapBindKerTheory PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition Polynomial
open ThetaFunctions (isAlgebraicIff)

abbrev cardIdentity_2 {ι : Type} (a : Matrix ι ι ℤ) : Matrix ι ι ℝ := a.map Int.cast

theorem cardEqLinearMap {n R : ℕ} (g : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (l : n ≤ R) : ∃ c ≤ SiegelOptimalBounds.E 1 R, CutOutInWeightContainsSpecial n c := by
  obtain ⟨c, lc, H⟩ := ThetaFunctions.Z.submoduleExistsFunFinFinrankSpanEq (Fin n) R g ((Fintype.card_fin n).trans_le l)
  refine ⟨c, lc, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : FlipCondition n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (zeroLocusGt s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ ThetaFunctions.matrixInProof_78 _ from fun _ => ThetaFunctions.Z.traceEqZero_3 (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (isAlgebraicIff z) (zeroLocusGt s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩

def SubmoduleMatrixCondition (m x : ℕ) (t : ℝ) : Prop := ∃ (q : ℤ[X]) (τ : Fin m → ℂ), (q.Monic ∧ q.natDegree ≤ 1 + m) ∧ (∀ μ : ℂ, aeval μ q = 0 → μ.re = 0 ∧ ‖μ‖ ≤ (m * x : ℕ)) ∧
  (∀ k, aeval (τ k) q = 0) ∧ ∑ k, τ k = Complex.I / 2 * t

theorem normLeDeriv {m x : ℕ} {J Q : FlipCondition m ℝ} {B : FlipCondition m ℤ} (j : J * J = -1) (c : J * cardIdentity_2 B = cardIdentity_2 B * J) (p : Q.PosDef) (s : (cardIdentity_2 B)ᵀ * Q = -(Q * cardIdentity_2 B))
    (b : ∀ i j, |B i j| ≤ x) : SubmoduleMatrixCondition m x (J * cardIdentity_2 B).trace := by
  let f : FlipCondition m ℝ →+* FlipCondition m ℂ := Complex.ofRealHom.mapMatrix
  have e : f (cardIdentity_2 B) = B.map (algebraMap ℤ ℂ) := Matrix.ext fun _ _ => by simp [f]
  have aevalMemSubmodule_2 : ∀ A, (f A).trace = (A.trace : ℝ) := fun A => by simp [f, trace]
  have j' : f J * f J = -1 := by rw [← map_mul, j, map_neg, map_one]
  have c' : Commute (f J) (f (cardIdentity_2 B)) := Commute.map c f
  obtain ⟨τ, t1, t2⟩ := evalEqCoeff (e := (1 / 2 : ℂ) • (1 + Complex.I • f J)) (B := f (cardIdentity_2 B)) (by
    have : Complex.I • f J * Complex.I • f J = 1 := by rw [smul_mul_smul_comm, j', Complex.I_mul_I, neg_smul_neg, one_smul]
    generalize Complex.I • f J = K at this
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, this]
    module) (((Commute.one_left _).add_left (c'.smul_left _)).smul_left _)
  have r : ∀ μ : ℂ, aeval μ (X * B.charpoly) = 0 → μ.re = 0 ∧ ‖μ‖ ≤ (m * x : ℕ) := fun μ z => by
    simp only [map_mul, aeval_X, mul_eq_zero, ← aevalIdentity_104] at z
    rcases z with rfl | z
    exacts [⟨rfl, norm_zero.trans_le (Nat.cast_nonneg _)⟩, ⟨valueEqZero_375 p s (show subringInProof_10 (f (cardIdentity_2 B)) μ from e ▸ z), evalLeUniv_2 b z⟩]
  have z : ∀ k, aeval (τ k) (X * B.charpoly) = 0 := fun k => by
    simp only [map_mul, aeval_X, mul_eq_zero, ← aevalIdentity_104, ← e]
    exact t2 k
  refine ⟨_, τ, ⟨monic_X.mul (charpoly_monic _), natDegree_mul_le.trans (add_le_add natDegree_X_le (by simp))⟩, r, z, Complex.ext ?_ ?_⟩
  · simp [fun k => (r _ (z k)).1]
  · rw [← t1, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, ← map_mul, trace_smul, trace_add, trace_smul, aevalMemSubmodule_2, aevalMemSubmodule_2]
    simp

variable {ι : Type}
theorem ackMembership [Fintype ι] [DecidableEq ι] {m x : ℕ} (e : Fin m ≃ ι) {J Q : Matrix ι ι ℝ} {B : Matrix ι ι ℤ} (j : J * J = -1) (c : J * cardIdentity_2 B = cardIdentity_2 B * J) (p : Q.PosDef)
    (s : (cardIdentity_2 B)ᵀ * Q = -(Q * cardIdentity_2 B)) (b : ∀ i j, |B i j| ≤ x) : SubmoduleMatrixCondition m x (J * cardIdentity_2 B).trace := by
  have z : cardIdentity_2 (B.submatrix e e) = (cardIdentity_2 B).submatrix e e := rfl
  have := normLeDeriv (J := J.submatrix e e) (Q := Q.submatrix e e) (B := B.submatrix e e) (by rw [submatrix_mul_equiv, j, ← submatrix_one_equiv e]; rfl)
    (by rw [z, submatrix_mul_equiv, submatrix_mul_equiv, c]) (p.submatrix e.injective)
    (by rw [z, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, s]; rfl) fun i j => b _ _
  rw [z, submatrix_mul_equiv] at this
  rwa [show ((J * cardIdentity_2 B).submatrix e e).trace = (J * cardIdentity_2 B).trace from e.sum_comp (J * cardIdentity_2 B).diag] at this

def valuationBound {n : ℕ} (ε : ι × ι ≃ Fin n) : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] Matrix ι ι ℚ := ⟨⟨fun v => of fun a b => v (ε (a, b)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem valuationBoundIdentity_45 {n : ℕ} (ε : ι × ι ≃ Fin n) (v : MatrixMvPolynomialCondition n ℚ) (a b : ι) : valuationBound ε v a b = v (ε (a, b)) := rfl

theorem aevalEqSpan {n x : ℕ} (ε : ι × ι ≃ Fin n) {V : Submodule ℚ (Matrix ι ι ℚ)} (h : ThetaFunctions.MatrixDerivationCondition (V : Set (Matrix ι ι ℚ)) x) : AdelicGaloisAction.SubmoduleSpanCondition (V.comap (valuationBound ε)) x := fun v hvImpl => by
  obtain ⟨w, hw, e⟩ := (Submodule.span_le (p := (Submodule.span ℚ {v ∈ V.comap (valuationBound ε) | ∃ a, v = zeroLocusGt a ∧ ∀ i, |a i| ≤ x}).map (valuationBound ε))).2 (by
    rintro _ ⟨m, z, rfl, b⟩
    have e : valuationBound ε (zeroLocusGt fun k => z (ε.symm k).1 (ε.symm k).2) = isAlgebraicIff z := Matrix.ext fun a b => by simp [valuationBoundIdentity_45, zeroLocusGt, isAlgebraicIff]
    exact ⟨_, Submodule.subset_span ⟨Submodule.mem_comap.2 (e ▸ m), _, rfl, fun i => by exact_mod_cast b _ _⟩, e⟩) (h hvImpl)
  rwa [show v = w from funext fun k => by obtain ⟨⟨a, b⟩, rfl⟩ := ε.surjective k; exact (congrFun (congrFun e a) b).symm]

theorem cardDistinct {n x y : ℕ} (ε : ι × ι ≃ Fin n) {V : Submodule ℚ (Matrix ι ι ℚ)} (h : AdelicGaloisAction.SubmoduleSpanCondition (V.comap (valuationBound ε)) x) (l : x ≤ y) : ThetaFunctions.MatrixDerivationCondition (V : Set (Matrix ι ι ℚ)) y := fun z hz => by
  obtain ⟨v, rfl⟩ : ∃ v, valuationBound ε v = z := ⟨fun k => z (ε.symm k).1 (ε.symm k).2, Matrix.ext fun a b => by simp [valuationBoundIdentity_45]⟩
  refine Submodule.mem_comap.1 (adjoinEqTop h (fun a m b => ?_) hz)
  exact Submodule.subset_span ⟨m, of fun i j => a (ε (i, j)), rfl, fun i j => by exact_mod_cast (b _).trans (Int.ofNat_le.2 l)⟩

theorem ackBound (n m c x : ℕ) : n * (((1 + m) ^ (n * m) * (m * (m * x)) ^ 2 + 2) ^ c * x) ≤ (x + 2) ^ (n + (((1 + m) ^ (n * m) * m ^ 4 + 2) * c + 1)) := by
  have a : ∀ k, k < (x + 2) ^ k := fun k => Nat.lt_pow_self (by omega)
  rw [pow_add (x + 2), pow_succ (x + 2), pow_mul (x + 2)]
  refine Nat.mul_le_mul (a n).le (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ c) (by omega))
  rw [show (1 + m) ^ (n * m) * (m * (m * x)) ^ 2 = (1 + m) ^ (n * m) * m ^ 4 * x ^ 2 by ring, pow_add (x + 2)]
  generalize (1 + m) ^ (n * m) * m ^ 4 = K
  exact le_trans (show _ ≤ (K + 1) * (x + 2) ^ 2 by nlinarith [Nat.zero_le (K * x), Nat.zero_le (x ^ 2)]) (Nat.mul_le_mul_right ((x + 2) ^ 2) (a K))

open SiegelModularVarieties SiegelOptimalBounds in
theorem rangeEqIdeal (h R x : ℕ) (τ : Pt h) (U : Submodule ℚ (matrixSymplecticGroup h ℚ)) (factorialBound : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (hR : 4 * h ≤ R) (hτ : τ ∈ pNeEval h)
    (hU : ∀ z ∈ U, SubringIsHomogeneousOneData z ∧ ofRealIdentity τ * toR z = toR z * ofRealIdentity τ) (hs : ThetaFunctions.MatrixDerivationCondition (U : Set (matrixSymplecticGroup h ℚ)) x) :
    ThetaFunctions.MatrixDerivationCondition {z | z ∈ U ∧ (ofRealIdentity τ * toR z).trace = 0} ((x + 2) ^ E 5 R : ℕ) := by
  obtain ⟨j1Impl, j2Impl, hValuationSubringGtPowerSeries, -⟩ := (coefficientNormInProof_2 h).1 τ hτ
  obtain ⟨m, hm, ⟨e⟩⟩ : ∃ m ≤ R, Nonempty (Fin m ≃ idealMvPowerSeries_2 h) := ⟨h + h, by omega, ⟨finSumFinEquiv.symm⟩⟩
  let ε : idealMvPowerSeries_2 h × idealMvPowerSeries_2 h ≃ Fin (m * m) := (e.prodCongr e).symm.trans finProdFinEquiv
  obtain ⟨c, lc, toSubringInProof⟩ := cardEqLinearMap (n := m * m) (factorialBound.E 1) (integralBoundEqMin factorialBound (.mul (.subInProof_2 hm) (.subInProof_2 hm)))
  rw [addIdentity_3] at lc
  obtain ⟨A, a1, a2, a3⟩ := evalEqZero_3 (aevalEqSpan ε hs)
  let l : matrixSymplecticGroup h ℚ →ₗ[ℚ] ℝ := AddMonoidHom.toRatLinearMap (AddMonoidHom.mk' (fun z => (ofRealIdentity τ * toR z).trace) fun a b => by
    rw [← trace_add, ← mul_add]; congr 2; ext; simp [toR])
  have r : ∀ j, SubmoduleMatrixCondition m x (l (valuationBound ε (zeroLocusGt (A j)))) := fun j => by
    have z : toR (valuationBound ε (zeroLocusGt (A j))) = cardIdentity_2 (of fun a b => A j (ε (a, b))) := Matrix.ext fun a b => by simp [toR, valuationBoundIdentity_45, zeroLocusGt]
    obtain ⟨u1, primrecGtUnpair⟩ := hU _ (a2 j)
    have wittVector : SubringIsHomogeneousOneData (toR (valuationBound ε (zeroLocusGt (A j)))) := by
      have := congrArg (Rat.castHom ℝ).mapMatrix u1
      rw [map_add, map_mul, map_mul, map_zero, show (Rat.castHom ℝ).mapMatrix (J (Fin h) ℚ) = J (Fin h) ℝ by simp [J, fromBlocks_map, Matrix.map_neg]] at this
      exact this
    change SubmoduleMatrixCondition m x (ofRealIdentity τ * toR _).trace
    rw [z] at primrecGtUnpair wittVector ⊢
    refine ackMembership e j1Impl primrecGtUnpair hValuationSubringGtPowerSeries ?_ fun _ _ => a1 _ _
    rw [SubringIsHomogeneousOneData] at wittVector
    rw [SiegelModularVarieties.matrixInProof_17]
    linear_combination (norm := noncomm_ring) -(wittVector * ofRealIdentity τ) - J (Fin h) ℝ * primrecGtUnpair
  choose q t q1Impl q2Impl q3Impl q4Impl using r
  obtain ⟨G, g1, g2⟩ := PureShimura.ProjectiveEmbedding.MapBindKerTheory.rel q q1Impl q2Impl (fun p => t p.1 p.2) fun p => q3Impl p.1 p.2
  rw [Fintype.card_fin] at g1
  have hm' := hm.trans (rBound 2 R)
  refine cardDistinct (V := U ⊓ LinearMap.ker l) ε (PureShimura.ProjectiveEmbedding.MapBindKerTheory.intermediateFieldGt toSubringInProof _ A G x _ a1 g1 (fun v hvImpl => (a3 v).1 hvImpl.1) fun s => ?_) ((ackBound _ m c x).trans
    (Nat.pow_le_pow_right (by omega) (up (polynomialIdentity_2 (k := 2) factorialBound (.add (.mul (.subInProof_2 hm') (.subInProof_2 hm')) (.add (.mul (.add (.mul (.pow (.add .ackBound (.subInProof_2 hm'))
      (.mul (.mul (.subInProof_2 hm') (.subInProof_2 hm')) (.subInProof_2 hm'))) (.pow (.subInProof_2 hm') .ackBound)) .ackBound) (.subInProof_2 lc)) .ackBound))))))
  rw [← g2]
  have : ∑ j, s j • ∑ k, t j k = Complex.I / 2 * (l (valuationBound ε (s ᵥ* ThetaFunctions.isAlgebraicIff A)) : ℝ) := by
    simp only [zModMatrix, map_sum, map_smul, q4Impl, Rat.smul_def]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, mul_eq_zero, or_iff_right (by simp), Complex.ofReal_eq_zero]
  exact and_iff_right ((a3 _).2 ⟨s, rfl⟩)

end TorsionPoints.P.ValuationSubmonoidCondition
