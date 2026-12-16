import P.PureShimuraBounds.EffectiveWitnesses.SubmoduleIsHomogeneousCondition
import P.PureShimuraBounds.EffectiveWitnesses.BpEx

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.T
open Matrix PureShimura.IsAlgebraicSubringCondition_2.Q PureShimura.AlgebraicCoordinates.K
open W (aevalIff_2 matrixInProof_6 PrimeMatrixCondition IsStarProjectionCondition SubmoduleMvPolynomialCondition PowLePowRightOneLeTwoCondition CardCondition KeepKeepData RankMatrixCondition SubringLamCondition_2 submoduleAddSubmonoid matrixInProof_7 DenMatrixCondition TrdegOverCondition_2 submoduleRatFunc)
open InvariantKernel (KInProof Span submonoidInProof_4)
open FixedLocusForms.Bc (impDenIdentity denIdentity impGcongrSubset)
open W.BaseChangeLmulCharpolyBaseChangeTheory (mvPolynomialLin)
section
variable (D₀ : Dt) (y₀ : MatrixMvPolynomialCondition D₀.n ℝ) (t₀ : Fin 2 → FlipCondition D₀.n ℚ) (n w₀ : ℕ)
def evalGtAddSubgroup := PureShimuraBounds.ValInvImpTheory.evalGt_3 fun h : FixedLocusForms.AddSubgroupLinearIndependent ∧ InvariantKernel.addSubgroupInProof_2 D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n
def evalGtCutOutInWeight_2 (c : ℕ) := PureShimuraBounds.ValInvImpTheory.evalGt_3 (fun h : InvariantKernel.IsAlgClosedAlgCondition ∧ 0 < w₀ ∧ InvariantKernel.CutOutInWeightImpl D₀ y₀ t₀ => h.1 w₀ h.2.1 D₀ y₀ t₀ h.2.2 n) c ()
def evalGtCutOutInWeight_3 (c : ℕ) := PureShimuraBounds.ValInvImpTheory.evalGt_3 (fun h : InvariantKernel.EvalExpCondition ∧ InvariantKernel.CutOutInWeightImpl D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n) c ()
def evalGtCutOutInWeight (c : ℕ) := PureShimuraBounds.ValInvImpTheory.evalGt_3 (fun h : FixedLocusForms.IsNoetherianRingSubmoduleCondition ∧ InvariantKernel.CutOutInWeightImpl D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n) c ()
def matrixCondition_87 := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : W.ProConditionRelativeInequalityAt => h n
def subgroupSubalgebraSubmonoid := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : ValuationSubringOverCondition_4 => h n
def CardMvPolynomialCondition_10 := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : W.LamDetCondition => h n
def matrixCondition_68 := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : InvariantKernel.ForAllDataIdealCondition => h n
def matrixConditionMatrix_4 := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : FixedLocusForms.EvalInlCondition => h n
variable {D₀}
def matrixConditionMatrix_5 := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : subringMvPolynomial_4 t₀ n w₀ => h
def matrixConditionMatrix_6 := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : MatrixCondition_25 t₀ n => h
def matrixSubmodule_18 := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : SubfieldAlgebraicIndependent t₀ n w₀ => h
def matrixSubmodule_16 := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : matrixInProof_45 t₀ n w₀ => h
def submoduleContainsSpecialLinear_2 := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : MvPolynomialTotalDegreeCondition_18 t₀ n w₀ => h
def submoduleContainsSpecialLinear_3 := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : SubmoduleValuationConditionCondition t₀ n w₀ => h
end
theorem addLePow_217 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {C a : ℕ} (p : C + 6 ≤ submoduleInProof_30) (q : a ≤ submoduleInProof_30) (k : ℕ) : ∃ c ≤ PureShimuraBounds.A (2 * k + 3) submoduleInProof_30, ∀ (X : ℕ) (L : ℝ), 0 ≤ L → (cardEqA C (X + a + ⌈L⌉₊) k : ℝ) ≤ (X + L + 2) ^ c := by
  induction k with
  | zero => exact ⟨0 + (a + 1) * 1, show _ ≤ PureShimuraBounds.A 3 submoduleInProof_30 from by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun X L l => le_trans (by
      rw [cardEqA]; push_cast; linarith [Nat.ceil_lt_add_one l]) (powBoundInProof_29 (t := X + L + 2) (le_add_of_nonneg_left (by positivity)) a 0 1)⟩
  | succ k ih =>
    obtain ⟨c, u₀, h⟩ := ih
    refine ⟨(7 + c) * (C + 6), PureShimuraBounds.ValInvImpTheory.evalGtIdentity (j := 2 * k + 3 + 1) factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)) u₀) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 p), fun X L l => ?_⟩
    have t : (2 : ℝ) ≤ X + L + 2 := le_add_of_nonneg_left (by positivity)
    have u := one_le_pow₀ (n := c) (one_le_two.trans t)
    have v := mul_le_mul_of_nonneg_right (uniformPoints_5 t 7) (zero_le_one.trans u)
    rw [cardEqA, pow_mul, pow_add _ 7]
    push_cast at v ⊢
    exact pow_le_pow_left₀ (by positivity) (by linarith [h X L l]) _
end PureShimura.AlgebraicCoordinates.T
namespace PureShimura.AlgebraicCoordinates.T
open Matrix PureShimura.IsAlgebraicSubringCondition_2.Q PureShimura.AlgebraicCoordinates.K
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition PowLePowRightOneLeTwoCondition CardCondition KeepKeepData RankMatrixCondition SubringLamCondition_2 matrixInProof_7 submoduleRatFunc ZsImpl Int AlgebraicIndependentIntermediate MvPolynomialExpCondition ProConditionRelativeInequalityAt existsFderivContDiff)
open InvariantKernel (addSubgroupInProof_2 CutOutInWeightImpl)
open InvariantKernel.J (arithmeticActionIff subMembership_6 maxIdentity)
variable {D₀ : Dt} {y₀ : MatrixMvPolynomialCondition D₀.n ℝ} {t₀ : Fin 2 → FlipCondition D₀.n ℚ} {n w₀ : ℕ}
theorem existsSubmodule_41 {submoduleInProof_30 : ℕ} (h : ∃ c ≤ submoduleInProof_30, evalGtAddSubgroup D₀ y₀ t₀ n c w₀) : ∃ c ≤ submoduleInProof_30, matrixConditionMatrix_5 t₀ n w₀ c := by
  obtain ⟨c, p, -, h⟩ := h
  refine ⟨c, p, fun D ι X t M ⟨a1, a2, a3, a4Impl, m0, maxLeMaxRightMap, _⟩ w B d => ?_⟩
  obtain ⟨r, z, k, v, li, sp, l, nz, q⟩ := h D ι X t a1 a2 a3 a4Impl M w B m0 maxLeMaxRightMap d
  exact ⟨r, z, ⟨li, sp⟩, k, l, v, arithmeticActionIff.1 nz.1, nz.2, fun y ⟨f, a, b, c⟩ u u' =>
    cardCondition_3 (q f y a b c u u') (le_of_eq (by norm_cast))⟩
theorem existsSubmodule_57 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (colIdentity : ElimMvPolynomialCondition) (_ : n ≤ submoduleInProof_30) (h : ∃ c ≤ submoduleInProof_30, evalGtCutOutInWeight_3 D₀ y₀ t₀ n c) : ∃ c ≤ PureShimuraBounds.A 5 submoduleInProof_30, matrixConditionMatrix_6 t₀ n c := by
  obtain ⟨c, _, -, h⟩ := h
  refine ⟨c + n ^ 2, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun s q D ι t M ⟨a1, a2, a3, a4Impl, m0, _, l, _⟩ P ⟨k, prodEqZero, v, f, nz, p⟩ => ⟨{y | subringInProof_3 D t (s 2) y ∧ v y ≠ 0},
    ⟨fun y o => o.1.choose_spec.2.2.1.1, fun j valuationEqMatrix g fg z => vanishingIdealEqIdeal_2 colIdentity fg.1.1 f.1.1 nz (h D ι _ t a1 a2 a3 a4Impl _ _ _ (s 2) _
      (maxIdentity L.canonicalHeights m0) ?_ (subMembership_6 (subringGtMul fg f)) fun l' y a b c => ?_)⟩, fun y o => ⟨o.1.choose_spec.2.2.2.1, p y o.1 o.2⟩⟩⟩
  · have := Nat.pow_le_pow_left a2 2
    have := q.p 0 1 (a := M) (c := D.n ^ 2) (by omega)
    have := q.submatrixIdentity 0 1
    exact q.p 1 2 (by omega)
  · by_cases e : v y = 0
    exacts [mul_eq_zero_of_right _ e, mul_eq_zero_of_left (z y ⟨⟨l', a, b, c⟩, e⟩) _]
theorem existsSubmoduleMatrixSubmodule_2 {submoduleInProof_30 : ℕ} (h : ∃ c ≤ submoduleInProof_30, evalGtCutOutInWeight_2 D₀ y₀ t₀ n w₀ c) (zp : subringMvPolynomial_4 t₀ n w₀) : ∃ c ≤ submoduleInProof_30, matrixSubmodule_18 t₀ n w₀ c := by
  obtain ⟨c, p, -, h⟩ := h
  refine ⟨c, p, fun s q D ι t M a => ?_⟩
  obtain ⟨a1, a2, a3, a4Impl, m0, maxLeMaxRightMap, l, -⟩ := id a
  obtain ⟨w, d, e⟩ := h D ι _ t a1 a2 a3 a4Impl M m0 maxLeMaxRightMap
  have e' : ∀ r (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), MvPolynomialMemEvalIsPrimeData D M w z → RankMatrixCondition D M w z (s 1) := fun r z b =>
    supIdentityBound (e r z b.1 b.2) (q.p 0 1 (by omega))
  obtain ⟨r, z, b, -⟩ := zp.choose_spec D ι _ t M a w 0 d
  exact ⟨w, d, le_self_add.trans (e' r z b).pos.2.2.2.2, e'⟩
theorem existsSubmoduleMatrixSubmodule {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (colIdentity : ElimMvPolynomialCondition) (zp : ∃ c ≤ submoduleInProof_30, matrixConditionMatrix_5 t₀ n w₀ c) (starIdentity_2 : ∃ c ≤ submoduleInProof_30, matrixConditionMatrix_6 t₀ n c) : ∃ c ≤ PureShimuraBounds.A 5 submoduleInProof_30, matrixSubmodule_16 t₀ n w₀ c := by
  obtain ⟨c, _, zp⟩ := zp
  obtain ⟨C, _, starIdentity_2⟩ := starIdentity_2
  refine ⟨c + C, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun s q D ι t M a w P d l nz p => ?_⟩
  have valueEqZero_22 := a.2.2.2.2.2.2.1
  have := q.submatrixIdentity 0 1
  have := q.submatrixIdentity 1 2
  have := q.submatrixIdentity 2 3
  have := q.submatrixIdentity 3 5
  obtain ⟨r, u, b, z⟩ := zp D ι _ t M a w (s 5) d
  have := q.p 1 2 (a := s 0 + M + w + 2) (c := c) (by omega)
  obtain ⟨S, h1, h2⟩ := starIdentity_2 _ (q.mvPolynomialPolynomial_2 3).totalDegreeIffEval D ι t M (a.mono (show s 0 ≤ s 3 by omega)) _ ((p.depGt colIdentity z).instMaxInProof dvd_rfl le_rfl
    (show _ ≤ s 3 by omega) fun _ _ => id)
  refine ⟨r, u, S, b, h1, fun y m => ⟨(h2 y m).2.1, cardCondition_3 ((h2 y m).2.2 fun o => ?_) (Nat.cast_le.2 (q.p 5 6 (by omega)))⟩⟩
  obtain ⟨f, f1, f2⟩ := nz y (h1.1 m)
  obtain ⟨x, e⟩ := b.2.2 f f1
  exact f2 ((e y (h1.1 m)).trans (by rw [o, dotProduct_zero]))
theorem existsSubmodule_55 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (colIdentity : ElimMvPolynomialCondition) (h : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.NumberFieldFullCondition.algAlg n c) (zp : subringMvPolynomial_4 t₀ n w₀) (em : ∃ c ≤ submoduleInProof_30, matrixSubmodule_18 t₀ n w₀ c)
    (mvPolynomialEqDet : ∃ c ≤ submoduleInProof_30, matrixSubmodule_16 t₀ n w₀ c) : ∃ c ≤ PureShimuraBounds.A 5 submoduleInProof_30, submoduleContainsSpecialLinear_2 t₀ n w₀ c := by
  obtain ⟨c, _, h⟩ := h
  obtain ⟨C, _, em⟩ := em
  obtain ⟨C', _, mvPolynomialEqDet⟩ := mvPolynomialEqDet
  refine ⟨c + C + C', by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun s q D ι t M a k k' m m' A b M' Δ mvPolynomialInProof d l fa evalIdentity matrixInProof_35 ia p => ?_⟩
  have valueEqZero_22 := a.2.2.2.2.2.2.1
  have := q.submatrixIdentity 0 1
  have := q.submatrixIdentity 1 6
  obtain ⟨w, mulIdentity_9, -, e⟩ := em s q.totalDegreeIffEval D ι t M a
  obtain ⟨r, z, elimInProof_5, -⟩ := zp.choose_spec D ι _ t M a w 0 mulIdentity_9
  obtain ⟨r', u, S, bu, starIdentity_2, hp⟩ := mvPolynomialEqDet s q.totalDegreeIffEval D ι t M a (k * k') _ (d.mul_left k) (q.m 0 1 (by omega) (by omega)) (subringNeZero_3 evalIdentity matrixInProof_35 k) p
  obtain ⟨d, ρ, d0, hz, mapDomainEqDegree⟩ := h D r M w z (s 1) a.2.1 (by omega) (e r z elimInProof_5) k k' m m' r' A b u S (s 6) (Nat.cast_nonneg _) mvPolynomialInProof
    evalIdentity.pos.2.2.2.1 (by omega) (lamImp starIdentity_2 (q.p 1 3 (by omega))) fa (fun i => subringInProof_38 (evalIdentity.isHomogeneousIdentity i) matrixInProof_35) bu.1 bu.iff
    (fun i => ⟨ia _ (bu.2.1 i), evalIdentity.int M k _ a.2.2.2.2.1 (by rw [mul_comm]; exact bu.2.1 i)⟩) (existsColIdentityImm colIdentity evalIdentity)
    (fun _ => supIdentityEqNone evalIdentity) fun y m => ⟨(hp y m).1.1, (hp y m).1.2, (hp y m).2⟩
  have : ((s 1 : ℝ) + s 6 + 2) ^ c ≤ s 7 := by exact_mod_cast q.p 6 7 (a := s 1 + s 6 + 2) (by omega)
  exact ⟨d, ρ, d0, W.ConsInjectiveIffLinearIndependentTheory.mono hz this, leRflMulPow mapDomainEqDegree this⟩
theorem existsSubmodule_56 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (colIdentity : ElimMvPolynomialCondition) (h : ∃ c ≤ submoduleInProof_30, matrixCondition_87 n c) (mvPolynomialEqDet : ∃ c ≤ submoduleInProof_30, matrixSubmodule_16 t₀ n w₀ c) : ∃ c ≤ PureShimuraBounds.A 5 submoduleInProof_30, submoduleContainsSpecialLinear_3 t₀ n w₀ c := by
  obtain ⟨c, _, h⟩ := h
  obtain ⟨C, _, mvPolynomialEqDet⟩ := mvPolynomialEqDet
  refine ⟨c + C, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun s q D ι t M a w r z d e p => ?_⟩
  obtain ⟨β, b⟩ := (colIdentity D).1
  have totalDegreeIffEval : existsFderivContDiff D ≤ s 0 := le_trans (by simpa using b.1.fintype_card_le_finrank) (a.2.1.trans a.2.2.2.2.2.2.2)
  have lw := le_self_add.trans e.pos.2.2.2.2
  have := q.submatrixIdentity 0 6
  obtain ⟨r', u, S, bu, starIdentity_2, hp⟩ := mvPolynomialEqDet s q.totalDegreeIffEval D ι t M a (w * (w * (existsFderivContDiff D + 1) + 1)) _ (d.mul_right _)
    (calc _ ≤ s 0 * (s 0 * (s 0 + 1) + 1) := by gcongr
      _ ≤ (s 0 + 1) ^ 3 := Nat.le.intro (k := 2 * s 0 ^ 2 + 2 * s 0 + 1) (by ring)
      _ ≤ _ := q.p 0 1 (by omega)) (by rw [mul_comm]; exact subringNeZero_3 e dvd_rfl _) p
  obtain ⟨lam, h⟩ := h D r M w z (s 0) a.2.1 a.2.2.2.2.2.2.1 e r' u β (s 3) S (s 6) (Nat.cast_nonneg _) b (q.p 0 3 (by omega)) starIdentity_2
    bu.1 bu.iff hp
  exact ⟨β, lam, lamInProof_32 h le_rfl (by exact_mod_cast q.p 6 7 (a := s 0 + s 6 + 2) (by omega))⟩
theorem existsSubmodule_49 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {S : EvenAevalIdentityValuationData} (colIdentity : ElimMvPolynomialCondition) (logDetEqMax : InvariantKernel.ContainsSpecialLinearSpanCondition S) (b₀ : InvariantKernel.ContainsSpecialLinearImpl D₀) (zp : ∃ c ≤ submoduleInProof_30, matrixConditionMatrix_5 t₀ n w₀ c) {C₁ : ℕ} (_ : C₁ ≤ submoduleInProof_30)
    (starIdentity_2 : matrixConditionMatrix_6 t₀ n C₁) (em : ∃ c ≤ submoduleInProof_30, matrixSubmodule_18 t₀ n w₀ c) (submoduleInProof_2 : ∃ c ≤ submoduleInProof_30, submoduleContainsSpecialLinear_2 t₀ n w₀ c) (lm : ∃ c ≤ submoduleInProof_30, submoduleContainsSpecialLinear_3 t₀ n w₀ c) :
    ∃ C ≤ PureShimuraBounds.A 5 submoduleInProof_30, C₁ ≤ C ∧ ContainsSpecialLinearCardCondition_3 t₀ n w₀ S C := by
  obtain ⟨c, _, zp⟩ := zp
  obtain ⟨C₂, _, em⟩ := em
  obtain ⟨C₃, _, submoduleInProof_2⟩ := submoduleInProof_2
  obtain ⟨C₄, _, lm⟩ := lm
  refine ⟨c + C₁ + C₂ + C₃ + C₄, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, by omega, fun D ι Y t M a => ?_⟩
  obtain ⟨r, q, rfl, ge⟩ : ∃ r, subalgebraInProof_3 (c + C₁ + C₂ + C₃ + C₄) r ∧ r 0 = Y ∧
      ∀ s, subalgebraInProof_3 (c + C₁ + C₂ + C₃ + C₄) s → Y ≤ s 0 → ∀ k, r k ≤ s k := ⟨cardEqA _ Y, subalgebraInProof_64, rfl, fun _ => subalgebraInProof_3.oneLeFinrank⟩
  have valueEqZero_22 := a.2.2.2.2.2.2.1
  obtain ⟨w, d, lw, e⟩ := em r q.totalDegreeIffEval D ι t M a
  obtain ⟨m, z, b, p⟩ := zp D ι _ t M a w (r 7) d
  have ez := e m z b
  have finsuppStrictBound := ez.pos.2.2.2.1
  have := ez.pos.2.2.2.2
  have := q.submatrixIdentity 0 1
  have := q.submatrixIdentity 1 2
  have := q.submatrixIdentity 2 3
  have := q.submatrixIdentity 2 4
  have := q.submatrixIdentity 4 7
  have k2Impl := q.p 1 2 (a := r 0 + M + w + 2) (c := c) (by omega)
  replace p : TotalDegreeCondition D t M (r 7) (r 2) fun y => CardCondition (r 8) (z y) := p.instMaxInProof dvd_rfl le_rfl k2Impl fun y m h =>
    cardCondition_3 (h (supIdentityEqNone ez m)) (Nat.cast_le.2 (q.p 7 8 (by omega)))
  have a2 := a.mono (show r 0 ≤ r 2 by omega)
  have key : ∀ s, subalgebraInProof_3 (c + C₁ + C₂ + C₃ + C₄) s → r 0 ≤ s 0 → TotalDegreeCondition D t M (s 0) (r 2) fun y => CardCondition (s 10) (z y) := fun s q' l => by
    have g := ge s q' l
    have := g 1
    have := q'.submatrixIdentity 0 1
    have := q'.submatrixIdentity 1 7
    have := q'.submatrixIdentity 7 8
    have := q'.submatrixIdentity 9 10
    have := q'.m 8 9 (a := w) (b := s 8) (by omega) (by omega)
    obtain ⟨m', z', b', p'⟩ := zp D ι _ t M a w (s 7) d
    have hBp := e m' z' b'
    have := hBp.pos.2.2.2.2
    replace p' : TotalDegreeCondition D t M (s 7) (r 2) fun y => CardCondition (s 8) (z' y) := p'.instMaxInProof dvd_rfl le_rfl k2Impl fun y m h =>
      cardCondition_3 (h (supIdentityEqNone hBp m)) (Nat.cast_le.2 (q'.p 7 8 (by omega)))
    obtain ⟨δ, ρ, δ0, -, mapDomainEqDegree⟩ := submoduleInProof_2 _ (q.normLeBoundedContinuousFunction q' g 2 2).totalDegreeIffEval D ι t M a2 w w m m' z z' M _ finsuppStrictBound d (show _ ≤ r 2 by omega) ez.isHomogeneousIdentity hBp dvd_rfl
      (fun f => ez.int M w f a.2.2.2.2.1) ((p.depGt colIdentity (p'.instMaxInProof dvd_rfl (g 7) le_rfl fun _ _ => id)).instMaxInProof dvd_rfl le_rfl
        (show _ ≤ r 3 by omega) fun y _ h => ⟨cardCondition_3 h.1 (Nat.cast_le.2 (g 8)), h.2⟩)
    exact p'.instMaxInProof dvd_rfl (by omega) le_rfl fun y m h => cardCondition_3 (cardCondition_29 (cardCondition_20 (B := s 9) mapDomainEqDegree δ0 finsuppStrictBound (by positivity) m h))
      (by exact_mod_cast (show s 9 + w * s 8 ≤ s 10 by omega))
  obtain ⟨A, h1, h2⟩ := starIdentity_2 _ (q.mvPolynomialPolynomial_2 2).totalDegreeIffEval D ι t M a2 _ (p.instMaxInProof dvd_rfl (show r 4 ≤ _ by omega) le_rfl fun _ _ => id)
  refine ⟨w, m, z, d, logDetEqMax D M w m z _ A _ (InvariantKernel.J.factorialBound b₀ a.2.2.1) ez b.2 (lamImp h1 (show _ ≤ r 2 by omega)) h2, fun s q' l => ?_⟩
  have k : ∀ i, TotalDegreeCondition D t M (s i) (s 2) fun y => CardCondition (s (i + 10)) (z y) := fun i => (key _ (q'.mvPolynomialPolynomial_2 i) (l.trans (by
    rcases i with _ | i
    exacts [le_rfl, le_trans (by omega) (q'.submatrixIdentity 0 (i + 1))]))).instMaxInProof dvd_rfl le_rfl (ge s q' l 2) fun _ _ => id
  have e1 := supIdentityBound ez (ge s q' l 1)
  have := q'.submatrixIdentity 0 1
  exact ⟨e1, lm _ (q'.normLeBoundedContinuousFunction q' (fun _ => le_rfl) 1 10).totalDegreeIffEval D ι t M (a.mono (show r 0 ≤ s 1 by omega)) w m z d e1 (k 6), k⟩
end PureShimura.AlgebraicCoordinates.T
namespace PureShimura.AlgebraicCoordinates.T
open Matrix PureShimura.IsAlgebraicSubringCondition_2.Q PureShimura.AlgebraicCoordinates.K
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition PowLePowRightOneLeTwoCondition CardCondition KeepKeepData RankMatrixCondition matrixInProof_7 MvPolynomialAnalyticOnNhdCondition LamDetCondition EtaleCoordinates)
open InvariantKernel (CutOutInWeightImpl)
open InvariantKernel.J (arithmeticActionIff)
variable {D₀ : Dt} {y₀ : MatrixMvPolynomialCondition D₀.n ℝ} {t₀ : Fin 2 → FlipCondition D₀.n ℚ} {n w₀ C₀ : ℕ} {S : EvenAevalIdentityValuationData}
theorem matInProof_3 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (colIdentity : ElimMvPolynomialCondition) (aevalMemSubmodule : MvPolynomialAnalyticOnNhdCondition S) (hk : ∃ c ≤ submoduleInProof_30, CardMvPolynomialCondition_10 n c) (avImpl : ∃ c ≤ submoduleInProof_30, evalGtCutOutInWeight D₀ y₀ t₀ n c)
    (mulIdentity_9 : ∃ c ≤ submoduleInProof_30, matrixConditionMatrix_4 n c) (cut : CutOutInWeightImpl D₀ y₀ t₀) (submoduleInProof_2 : ∃ c ≤ submoduleInProof_30, submoduleContainsSpecialLinear_2 t₀ n w₀ c) (_ : C₀ ≤ submoduleInProof_30) (valuationLtOne : ContainsSpecialLinearCardCondition_3 t₀ n w₀ S C₀) : ∃ C ≤ PureShimuraBounds.A 5 submoduleInProof_30, C₀ ≤ C ∧ ∀ s, subalgebraInProof_3 C s → ∀ D ι t M w r (z : _ → Fin r → ℂ) D' ι' t' M' w' r' (z' : _ → Fin r' → ℂ)
      (E : Dt) p q, AdImpl t₀ n D ι (s 0) t M → TwoFamGenSymData w₀ S C₀ D t M (s 0) w z → AdImpl t₀ n D' ι' (s 0) t' M' →
      TwoFamGenSymData w₀ S C₀ D' t' M' (s 0) w' z' → 0 < D.n / D'.n → IsStarProjectionCondition E → E.n = D.n → PrimeMatrixCondition D' E p 1 (s 1) →
      (∀ finrankEqLinearMap y, matrixInProof_7 E p t' finrankEqLinearMap → subringInProof_3 D' t' (s 11) y → subringInProof_3 E finrankEqLinearMap (s 12) (aevalIff_2 p y)) → 0 < q → q ≤ s 1 → ∃ m, 0 < m ∧ m ≤ s 2 ∧
        ∀ (N : ℕ) s', subalgebraInProof_3 C s' → 0 < N → s 24 ≤ s' 0 → Real.log N ≤ s' 0 → ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition (s' 5) d ∧ ∀ η, E.subsemiringDep D η →
          (∀ i k, (η i k).den ∣ q * N) → ∃ j, D'.OpensDifferentiableAtToMulData j ∧
            KeepKeepData D'.X (s' 5) d (m * w') (m * (D.n / D'.n * w)) (fun y => j y • z (aevalIff_2 (η * p) y)) z' := by
  obtain ⟨c₁, x₁, hk⟩ := hk
  obtain ⟨c₂, x₂, -, avImpl⟩ := avImpl
  obtain ⟨c₃, x₃, mulIdentity_9⟩ := mulIdentity_9
  obtain ⟨C₁, x₄, submoduleInProof_2⟩ := submoduleInProof_2
  refine ⟨C₀ + C₁ + c₁ + c₂ + c₃, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, by omega, ?_⟩
  clear x₁ x₂ x₃ x₄
  intro s Q D ι t M w r z D' ι' t' M' w' r' z' E p q a g a' g' e0 toNNRealInProof en bp up q0 lq
  obtain ⟨-, totalDegreeIffEval, hSubmoduleSubfieldNatural, -, -, -, valueEqZero_22, ln⟩ := a
  obtain ⟨hSaIdentity, hAddEqCastLe, hEx_2, ex', hCastNonnegIdentity_6, -, hLogEqBy_30, -⟩ := a'
  have := Q.submatrixIdentity 0 1
  have := Q.submatrixIdentity 1 2
  have := Q.submatrixIdentity 2 3
  have := Q.submatrixIdentity 3 4
  have := Q.submatrixIdentity 4 5
  have := Q.submatrixIdentity 5 6
  have := Q.submatrixIdentity 6 7
  have := Q.submatrixIdentity 7 12
  have := Q.submatrixIdentity 12 18
  have := Q.submatrixIdentity 18 21
  have := Q.submatrixIdentity 21 23
  have := Q.submatrixIdentity 23 24
  have : 3 ≤ s 1 := le_trans (by norm_num) (Q.p 0 1 (a := 2) (c := 2) (by omega))
  have le := Nat.div_le_self D.n D'.n
  obtain ⟨finrankEqLinearMap, algebraMapInl_3⟩ := FixedLocusForms.Bc.mulIdentityFlipCondition D' E p 1 (s 1) t' hSaIdentity toNNRealInProof bp fun i => (ex' i).2
  have aE : AdImpl t₀ n E (p * ι') (s 1) finrankEqLinearMap 3 := ⟨toNNRealInProof, en.trans_le totalDegreeIffEval, impOfNatLe_3 (denIdentityRankMulLeRight hSaIdentity hEx_2 bp) (by omega) le_rfl, fun i => ⟨by
    rw [← Matrix.mul_assoc, (algebraMapInl_3 i).1, Matrix.mul_assoc, (ex' i).1, Matrix.mul_assoc], (algebraMapInl_3 i).2⟩, three_pos, dvd_rfl, this, by omega⟩
  obtain ⟨heightOneSpectrum_37, matrixZModEqEval, hEMembership_4, -, hInl_2, inlInProof_2⟩ := valuationLtOne E _ _ _ _ aE
  obtain ⟨cardInProof_2, ⟨hCardInl, lE, LE⟩, pE⟩ := inlInProof_2 _ (Q.mvPolynomialPolynomial_2 1).totalDegreeIffEval le_rfl
  obtain ⟨eD, ⟨β, lam, MatrixPosDefCondition⟩, -⟩ := g.2.2 _ (Q.mvPolynomialPolynomial_2 1).totalDegreeIffEval (show s 0 ≤ s 1 by omega)
  obtain ⟨hLeRfl_6, -, hLeRfl_7⟩ := g'.2.2 s Q.totalDegreeIffEval le_rfl
  obtain ⟨k, prodEqZero, v, stepSub, normedFieldEqNorm, hvImpl⟩ : TotalDegreeCondition E finrankEqLinearMap 3 (s 13) (s 3) fun y => CardCondition (s 23) (hEMembership_4 y) := pE 12
  change RankMatrixCondition E 3 heightOneSpectrum_37 hEMembership_4 (s 2) at cardInProof_2
  change RankMatrixCondition D M w z (s 2) at eD
  obtain ⟨A, iA, hAuxBnd⟩ := avImpl E _ _ finrankEqLinearMap toNNRealInProof aE.2.1 aE.2.2.1 aE.2.2.2.1 (E.subMembership 3) 1 k v ⟨le_rfl, by simp, by simp⟩ ⟨arithmeticActionIff.2 stepSub, normedFieldEqNorm⟩
  replace iA : InvariantKernel.submonoidInProof_4 E (s 4) A := ⟨iA.1, iA.2.1, FixedLocusForms.Bc.impDenIdentity iA.2.2 (Q.p 3 4 (by omega))⟩
  have vIdentity_4 := bp.2.2.2.2.1
  have primeWittVector := hSubmoduleSubfieldNatural.2.2.2.2.1
  have bp' : PrimeMatrixCondition D' E (A * p) (s 4) (s 4) := impOfNatLe_3 (denIdentityRankMulLeRight toNNRealInProof bp (sumProdMatrix iA.1 iA.2.2 vIdentity_4)) (by omega) (by omega)
  obtain ⟨q', j₁, q1Impl, frameIterateAddApply, hj, j0Impl, isHomogeneousIdentity, it⟩ := mulIdentity_9 E D' (A * p) (s 4) aE.2.1 toNNRealInProof hSaIdentity bp'
    (hEx_2.2.2.2.2.1.trans (Int.ofNat_le.2 (by omega)))
  replace frameIterateAddApply := frameIterateAddApply.trans (Q.p 4 5 (by omega))
  have eeImpl : E.n / D'.n = D.n / D'.n := congrArg (· / D'.n) en
  simp only [eeImpl] at isHomogeneousIdentity it
  generalize D.n / D'.n = e at e0 le isHomogeneousIdentity it ⊢
  obtain ⟨-, -, -, hCardPos, hCardPos_2⟩ := cardInProof_2.pos
  obtain ⟨-, -, -, finsuppStrictBound, hPosInProof_3⟩ := eD.pos
  obtain ⟨-, -, -, hNormIdentity_3, hPosInProof_2⟩ := hLeRfl_6.pos
  have m1 := Q.m 5 6 (a := M') (b := 3 * q') (by omega) (by omega)
  have prodEqMul := Q.m 2 3 (a := e) (b := heightOneSpectrum_37) (by omega) (by omega)
  have M1Impl : 0 < M' * (3 * q') := by positivity
  have y' := hEx_2.2.2.2.1 _ cut.existsMvPolynomialIdeal.2.2.2
  have sz : TotalDegreeCondition D' t' (3 * q') (s 11) (s 4) fun y => CardCondition (s 23) (j₁ y ^ heightOneSpectrum_37 • hEMembership_4 (aevalIff_2 (A * p) y)) := ⟨e * k,
    Q.m 3 4 (by omega) (by omega), _, isHomogeneousIdentity 3 k v stepSub, ⟨_, y', mul_ne_zero (pow_ne_zero _ (j0Impl _ y')) (by
      rwa [aevalIffIdentity, ← aevalIffIdentity p])⟩, fun y o nz => cardCondition_22 (hvImpl _ (by
        rw [aevalIffIdentity]
        exact (up finrankEqLinearMap y algebraMapInl_3 o).valuationStrictBound iA vIdentity_4 (Q.m 12 13 (by omega) (by omega)) (
          calc _ ≤ s 12 * (s 12 * s 12) ^ 2 * s 12 := by gcongr <;> omega
            _ = s 12 ^ 6 := by ring
            _ ≤ _ := Q.p 12 13 (by omega))) (right_ne_zero_of_mul nz)) (pow_ne_zero _ (j0Impl y o.choose_spec.2.2.1.1))⟩
  obtain ⟨d₁, ρ, hZModIdentity_16, z1Impl, T2Impl⟩ := submoduleInProof_2 _ (Q.normLeBoundedContinuousFunction Q (fun _ => le_rfl) 6 17).totalDegreeIffEval D' ι' t' (M' * (3 * q')) ⟨hSaIdentity, hAddEqCastLe,
    impOfNatLe_3 hEx_2 (show _ ≤ s 6 by omega) (show _ ≤ s 6 by omega), ex', M1Impl, (dvd_mul_right 3 q').mul_left _, m1,
      show _ ≤ s 6 by omega⟩ (e * heightOneSpectrum_37) w' matrixZModEqEval r' (fun y => j₁ y ^ heightOneSpectrum_37 • hEMembership_4 (aevalIff_2 (A * p) y)) z' M' _ (mul_pos e0 hCardPos) g'.1
    (show _ ≤ s 6 by omega) (fun i => subringInProof_38 (isHomogeneousIdentity 3 heightOneSpectrum_37 _ (cardInProof_2.isHomogeneousIdentity i)) (dvd_mul_left _ _)) hLeRfl_6 (dvd_mul_right _ _)
    (fun f => it 3 heightOneSpectrum_37 matrixZModEqEval hEMembership_4 _ _ w' f cardInProof_2 M1Impl) (((sz.instMaxInProof (dvd_mul_left _ M') le_rfl le_rfl fun _ _ => id).depGt colIdentity
      ((hLeRfl_7 11).instMaxInProof (dvd_mul_right _ _) le_rfl le_rfl fun _ _ => id)).instMaxInProof dvd_rfl le_rfl (show _ ≤ s 7 by omega)
        fun y _ h => ⟨h.1, cardCondition_3 h.2 (Nat.cast_le.2 (show s 21 ≤ s 23 by omega))⟩)
  change PowLePowRightOneLeTwoCondition (s 24) d₁ at z1Impl
  simp only [smul_smul] at T2Impl
  obtain ⟨matrixInProof_10, hMatrixMemDet_2, hMatrixMemDet, dA⟩ := FixedLocusForms.Bc.memDet iA.1 vIdentity_4 iA.2.2
  replace hMatrixMemDet := hMatrixMemDet.trans (Q.m 4 5 (by omega) (by omega))
  obtain ⟨ρ', hElimIdentity_5⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w) hCardPos
  obtain ⟨c', -⟩ := addBound_2 D'
  obtain ⟨subalgebraMatrixOfReal, -⟩ := addBound_2 E
  refine ⟨heightOneSpectrum_37, hCardPos, by omega, fun N s' Q' inlInr_2 l1 l2Impl => ?_⟩
  have submoduleMatrix : 0 < q * N * matrixInProof_10 := by positivity
  obtain ⟨ν, hValuePos_28, placeMax_2, co⟩ := aevalMemSubmodule D E r matrixZModEqEval M 3 w heightOneSpectrum_37 z hEMembership_4 _ _ submoduleMatrix eD cardInProof_2 g.2.1 hInl_2
  obtain ⟨d₂, hAdjoinSimple, z2Impl, T1⟩ := hk D E r matrixZModEqEval M 3 w heightOneSpectrum_37 z hEMembership_4 (s 2) β hCardInl lam lE (s 18) _ ν totalDegreeIffEval (by omega) (by omega)
    (primeWittVector.trans (Int.ofNat_le.2 (by omega))) (vIdentity_4.trans (Int.ofNat_le.2 (by omega))) (Nat.cast_nonneg _) submoduleMatrix hValuePos_28 eD cardInProof_2
    (lamInProof_32 MatrixPosDefCondition (Q.p 2 5 (by omega)) le_rfl) (lamInProof_32 LE (Q.p 2 5 (by omega)) le_rfl)
  have := Q'.submatrixIdentity 0 1
  have := Q'.submatrixIdentity 1 2
  have := Q'.submatrixIdentity 2 3
  have := Q'.submatrixIdentity 4 5
  have lb : ((s 2 : ℝ) + s 18 + Real.log ((q * N * matrixInProof_10 : ℕ) * ν) + 2) ^ c₁ ≤ s' 3 := by
    have k1Impl := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le primeWittVector)
    have k2Impl := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le vIdentity_4)
    generalize (isKillingDistinct D.L ℤ).det.natAbs = a at placeMax_2 k1Impl
    generalize (isKillingDistinct E.L ℤ).det.natAbs = b at placeMax_2 k2Impl
    have b1Impl := Q.m 1 2 (a := a) (b := b) (by omega) (by omega)
    have b2Impl := Q.m 2 3 (a := a * b) (b := M * 3) (by omega) (by omega)
    have b3Impl := Q.p 0 1 (a := D.n) (c := 2) (by omega)
    have logLeNatAbs := logBound_7 (b := a * b * (M * 3)) (e := D.n ^ 2) inlInr_2 q0 hMatrixMemDet_2 hValuePos_28 (placeMax_2.trans_eq (by simp only [mul_assoc])) l2Impl
    generalize a * b * (M * 3) = c at b2Impl logLeNatAbs
    generalize D.n ^ 2 = f at b3Impl logLeNatAbs
    have b4Impl := Q'.m 1 2 (a := 2 * (q + s' 0 + matrixInProof_10) + c) (b := f) (by omega) (by omega)
    generalize (2 * (q + s' 0 + matrixInProof_10) + c) * f = u at b4Impl logLeNatAbs
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 submoduleMatrix) (Nat.one_le_cast.2 hValuePos_28))
    exact (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl logLeNatAbs) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 2 3 (a := s 2 + s 18 + (q + s' 0 + matrixInProof_10 + u) + 2) (by omega))
  have expLeNorm : (s 24 : ℝ) ≤ s' 3 := Nat.cast_le.2 (by omega)
  replace z1Impl := W.ConsInjectiveIffLinearIndependentTheory.mono z1Impl expLeNorm
  replace z2Impl := W.ConsInjectiveIffLinearIndependentTheory.mono z2Impl lb
  have linearIndependentInProof_56 : ((w' + e * heightOneSpectrum_37 : ℕ) : ℝ) * s' 3 + (heightOneSpectrum_37 + w : ℕ) * s' 3 ≤ s' 5 := by
    have b1Impl := Q'.m 3 4 (a := w' + e * heightOneSpectrum_37) (b := s' 3) (by omega) (by omega)
    have b2Impl := Q'.m 3 4 (a := heightOneSpectrum_37 + w) (b := s' 3) (by omega) (by omega)
    exact_mod_cast (add_le_add b1Impl b2Impl).trans (by omega)
  refine ⟨_, mul_ne_zero (pow_ne_zero _ hAdjoinSimple) (pow_ne_zero _ hZModIdentity_16), W.ConsInjectiveIffLinearIndependentTheory.mono (W.ConsInjectiveIffLinearIndependentTheory.mul (W.ConsInjectiveIffLinearIndependentTheory.pow z2Impl _) (W.ConsInjectiveIffLinearIndependentTheory.pow z1Impl _)) linearIndependentInProof_56,
    fun η hIsIntegralIdentity_11 hPowBoundIdentity => ?_⟩
  have i' := padicAlgClEquiv hIsIntegralIdentity_11 (FixedLocusForms.Bc.subsemiringDep_3 iA.1)
  have d' := sumProd (mul_pos q0 inlInr_2) hMatrixMemDet_2 hPowBoundIdentity dA
  obtain ⟨j, hj', T1⟩ := T1 _ i' d' (co _ i' d').1 (co _ i' d').2
  have SpanBoundArithmeticActionCondition := onePosLeRflGt (σ := fun y => ρ' * j₁ y ^ w) (τ := fun y => ρ * j₁ y ^ heightOneSpectrum_37) (show KeepKeepData D'.X _ d₂ heightOneSpectrum_37 w
    (fun y => j (aevalIff_2 (A * p) y) • z (aevalIff_2 (η * A⁻¹) (aevalIff_2 (A * p) y))) fun y => hEMembership_4 (aevalIff_2 (A * p) y) from
      ⟨fun i => impGt_2 (T1.1 i) bp'.2.2.2.1, fun i => impGt_2 (T1.2 i) bp'.2.2.2.1⟩) fun y => by
    rw [mul_pow, mul_pow, hElimIdentity_5, ← pow_mul, ← pow_mul, mul_comm w]
  have e1 : ∀ y, aevalIff_2 (η * A⁻¹) (aevalIff_2 (A * p) y) = aevalIff_2 (η * p) y := fun y => by
    rw [← aevalIffIdentity, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (Z.subringInProof.isUnitDet_4 iA.1)]
  simp only [smul_smul, e1] at SpanBoundArithmeticActionCondition
  rw [show heightOneSpectrum_37 * (e * w) = w * (e * heightOneSpectrum_37) by ring]
  exact ⟨_, (submoduleInProof_44 D').mul_mem ((submoduleInProof_44 D').smul_mem ((submoduleInProof_44 D').pow_mem hj w) ρ') (bijPullIffGt L.lieInProof_3 L.lieInProof_6 c' subalgebraMatrixOfReal
    (L.matrixIdentity_14 ⟨bp'.2.2.1, bp'.2.2.2.1⟩) bp'.2.2.2.1 hj'),
    leRflMulPow (mulCommLeOfEq (leRflMulPow SpanBoundArithmeticActionCondition lb) (leRflMulPow T2Impl expLeNorm) z2Impl z1Impl hCardPos finsuppStrictBound hNormIdentity_3 (mul_pos e0 hCardPos)) linearIndependentInProof_56⟩
theorem submoduleInProof_234 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (colIdentity : ElimMvPolynomialCondition) (logDetEqMax : InvariantKernel.ContainsSpecialLinearSpanCondition S) (aevalMemSubmodule : MvPolynomialAnalyticOnNhdCondition S) (cut : CutOutInWeightImpl D₀ y₀ t₀) (ln : n ≤ submoduleInProof_30) (d₀ : D₀.n ≤ n)
    (zp : ∃ c ≤ submoduleInProof_30, evalGtAddSubgroup D₀ y₀ t₀ n c w₀) (em : ∃ c ≤ submoduleInProof_30, evalGtCutOutInWeight_2 D₀ y₀ t₀ n w₀ c) (starIdentity_2 : ∃ c ≤ submoduleInProof_30, evalGtCutOutInWeight_3 D₀ y₀ t₀ n c)
    (avImpl : ∃ c ≤ submoduleInProof_30, evalGtCutOutInWeight D₀ y₀ t₀ n c) (la : ∃ c ≤ submoduleInProof_30, matrixCondition_87 n c) (ch : ∃ c ≤ submoduleInProof_30, subgroupSubalgebraSubmonoid n c) (hk : ∃ c ≤ submoduleInProof_30, CardMvPolynomialCondition_10 n c)
    (re : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.NumberFieldFullCondition.algAlg n c) (fa : ∃ c ≤ submoduleInProof_30, matrixCondition_68 n c) (mulIdentity_9 : ∃ c ≤ submoduleInProof_30, matrixConditionMatrix_4 n c) : PureShimuraBounds.NumberFieldFullCondition.submoduleInProof_61 S D₀ n (PureShimuraBounds.A 99 submoduleInProof_30) := by
  classical
  replace zp := existsSubmodule_41 zp
  have valueNonpos : subringMvPolynomial_4 t₀ n w₀ := zp.imp fun _ h => h.2
  replace starIdentity_2 := existsSubmodule_57 factorialBoundIdentity colIdentity ln starIdentity_2
  replace em := existsSubmoduleMatrixSubmodule_2 em valueNonpos
  have mvPolynomialEqDet := PureShimuraBounds.ValInvImpTheory.filterInProof_4 (i := 10) (existsSubmoduleMatrixSubmodule (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity) colIdentity (PureShimuraBounds.ValInvImpTheory.analyticAtInProof zp) starIdentity_2)
  have submoduleInProof_2 := PureShimuraBounds.ValInvImpTheory.filterInProof_4 (i := 15) (existsSubmodule_55 (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity) colIdentity (PureShimuraBounds.ValInvImpTheory.analyticAtInProof re) valueNonpos (PureShimuraBounds.ValInvImpTheory.analyticAtInProof em) mvPolynomialEqDet)
  obtain ⟨CsImpl, xs, starIdentity_2⟩ := starIdentity_2
  obtain ⟨C₀, x₀, leCiSupBddAboveRangeLe, valuationLtOne⟩ := PureShimuraBounds.ValInvImpTheory.filterInProof_4 (i := 20) (existsSubmodule_49 (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity) colIdentity logDetEqMax cut.existsMvPolynomialIdeal.2.1 (PureShimuraBounds.ValInvImpTheory.analyticAtInProof zp) (PureShimuraBounds.ValInvImpTheory.up xs) starIdentity_2 (PureShimuraBounds.ValInvImpTheory.analyticAtInProof em) submoduleInProof_2
    (PureShimuraBounds.ValInvImpTheory.filterInProof_4 (existsSubmodule_56 (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity) colIdentity (PureShimuraBounds.ValInvImpTheory.analyticAtInProof la) mvPolynomialEqDet)))
  obtain ⟨C₁, x₁, hInjectiveDistinct, mvPolynomialIff⟩ := PureShimuraBounds.ValInvImpTheory.filterInProof_4 (i := 25) (matInProof_3 (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity) addBound_2 colIdentity aevalMemSubmodule (PureShimuraBounds.ValInvImpTheory.analyticAtInProof hk) (PureShimuraBounds.ValInvImpTheory.analyticAtInProof avImpl) (PureShimuraBounds.ValInvImpTheory.analyticAtInProof mulIdentity_9) cut (PureShimuraBounds.ValInvImpTheory.natDegreeEqQ submoduleInProof_2) x₀ valuationLtOne)
  obtain ⟨c₁, x₂, ch⟩ := ch
  obtain ⟨c₂, x₃, fa⟩ := fa
  choose r z hz using comapEqValuation cut valuationLtOne
  obtain ⟨c, pointSubmodule, hc⟩ := PureShimuraBounds.ValInvImpTheory.filterInProof_4 (i := 99) (addLePow_217 (C := C₁ + c₁ + c₂ + n) (PureShimuraBounds.ValInvImpTheory.factorialBound (j := 30) factorialBoundIdentity) (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 ln) 31)
  refine ⟨c, pointSubmodule, r, z, fun D ι X M sD totalDegreeIffEval hSubmoduleSubfieldNatural M0 M3Impl valueEqZero_22 => ?_, fun Q₀ => ?_⟩
  swap
  · obtain ⟨ι₀, t, w, a, g⟩ := hz D₀ 3 1 _ cut.existsMvPolynomialIdeal.1 d₀ detNatAbs three_pos dvd_rfl le_add_self
    have q := subalgebraInProof_64 (C := C₁ + c₁ + c₂ + n) (Y := PureShimuraBounds.NumberFieldFullCondition.detBound D₀ + 3 + n + Q₀)
    have l := hc (PureShimuraBounds.NumberFieldFullCondition.detBound D₀ + 3) Q₀ Q₀.cast_nonneg
    rw [Nat.ceil_natCast] at l
    replace l : cardEqA (C₁ + c₁ + c₂ + n) (PureShimuraBounds.NumberFieldFullCondition.detBound D₀ + 3 + n + Q₀) 31 ≤ (PureShimuraBounds.NumberFieldFullCondition.detBound D₀ + Q₀ + 5) ^ c := Nat.cast_le.1 (l.trans_eq (by push_cast; ring))
    have s0 : cardEqA (C₁ + c₁ + c₂ + n) (PureShimuraBounds.NumberFieldFullCondition.detBound D₀ + 3 + n + Q₀) 0 = PureShimuraBounds.NumberFieldFullCondition.detBound D₀ + 3 + n + Q₀ := rfl
    generalize cardEqA (C₁ + c₁ + c₂ + n) (PureShimuraBounds.NumberFieldFullCondition.detBound D₀ + 3 + n + Q₀) = s at q l s0
    have := q.submatrixIdentity 0 2
    have := q.submatrixIdentity 4 14
    have := q.submatrixIdentity 14 31
    obtain ⟨k, prodEqZero, v, f, nz, p⟩ := (g.2.2 s q.totalDegreeIffEval (le_self_add.trans s0.ge)).2.2 4
    obtain ⟨Ξ, h1, h2⟩ := starIdentity_2 _ (q.mvPolynomialPolynomial_2 2).totalDegreeIffEval D₀ ι₀ t 3 (a.mono ((le_self_add.trans s0.ge).trans (show s 0 ≤ s 2 by omega)))
      (fun y => W.submoduleAddSubmonoid D₀ (s 4) y ∧ CardCondition (s 14) (z D₀ 3 y)) ⟨k, prodEqZero, v, f, nz, fun y o n => ⟨o.choose_spec.2.2, p y o n⟩⟩
    exact ⟨Ξ, lamImp h1 (show Q₀ ≤ s 2 by omega), fun y m => ⟨FixedLocusForms.Bc.impGcongrSubset (h2 y m).2.1 (by omega),
      cardCondition_3 (h2 y m).2.2 (Nat.cast_le.2 (by omega))⟩⟩
  clear xs x₀ x₁ x₂ x₃ pointSubmodule ln
  obtain ⟨s, Q, s0, factorialBound⟩ : ∃ s, subalgebraInProof_3 (C₁ + c₁ + c₂ + n) s ∧ X + n = s 0 ∧ ∀ L : ℝ, 0 ≤ L → ∃ s', subalgebraInProof_3 (C₁ + c₁ + c₂ + n) s' ∧
      s 24 ≤ s' 0 ∧ L ≤ s' 0 ∧ (s' 7 : ℝ) ≤ (X + L + 2) ^ c := ⟨cardEqA _ (X + n), subalgebraInProof_64, rfl, fun L l =>
    ⟨_, (subalgebraInProof_64 (Y := X + n + ⌈L⌉₊)).mvPolynomialPolynomial_2 24, subalgebraInProof_64.oneLeFinrank le_self_add 24, (Nat.le_ceil L).trans (Nat.cast_le.2
      (le_trans (show _ ≤ 6 * (X + n + ⌈L⌉₊) + 2 by omega) (subalgebraInProof_64.submatrixIdentity 0 24))), hc X L l⟩⟩
  have := Q.submatrixIdentity 0 1
  have := Q.submatrixIdentity 1 2
  have := Q.submatrixIdentity 2 3
  have := Q.submatrixIdentity 3 4
  have := Q.submatrixIdentity 4 11
  have := Q.submatrixIdentity 11 17
  have := Q.submatrixIdentity 17 24
  have nat : s 24 ≤ (X + 2) ^ c := by
    obtain ⟨s', Q', l1, -, expLeNorm⟩ := factorialBound 0 le_rfl
    have := Q'.submatrixIdentity 0 7
    rw [add_zero] at expLeNorm
    exact le_trans (show _ ≤ s' 7 by omega) (by exact_mod_cast expLeNorm)
  obtain ⟨ι₀, t, w, a, g⟩ := hz D M ι X sD totalDegreeIffEval hSubmoduleSubfieldNatural M0 M3Impl valueEqZero_22
  rw [s0] at a g
  obtain ⟨eD, ⟨β, lam, MatrixPosDefCondition⟩, -⟩ := g.2.2 s Q.totalDegreeIffEval le_rfl
  refine ⟨⟨w, supIdentityBound eD (by omega), g.2.1, fun Ξ q => ?_⟩, fun D' ι' M' hSaIdentity hEx_2 hCastNonnegIdentity_6 bpInProof hLogEqBy_30 => ?_⟩
  · obtain ⟨σ, 𝔇, h1, ⟨h, h2⟩, -⟩ := ch D _ M w _ (s 1) totalDegreeIffEval (by omega) eD β lam (s 17) (Nat.cast_nonneg _)
      (lamInProof_32 MatrixPosDefCondition (Q.p 1 4 (by omega)) le_rfl) Ξ q
    have analyticAtInProof : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    obtain ⟨s', Q', l1, l2Impl, expLeNorm⟩ := factorialBound _ analyticAtInProof
    exact ⟨σ, 𝔇, β, h, etaleCoordinates_3 h1 (((pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl l2Impl) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 0 7 (a := s 1 + s 17 + s' 0 + 2) (by omega))).trans expLeNorm), h2⟩
  by_cases ddImpl : D'.n ≤ D.n
  swap
  · exact ⟨1, 1, one_pos, one_pos, by omega, fun N _ => ⟨1, one_ne_zero, W.ConsInjectiveIffLinearIndependentTheory.mono W.ConsInjectiveIffLinearIndependentTheory.ackMembership (by
      have := Real.log_natCast_nonneg N; positivity), fun α b _ => (ddImpl (b.2.1.symm.trans_le α.rank_le_height)).elim⟩⟩
  obtain ⟨ι₁, t', w', a', g'⟩ := hz D' M' ι' X hSaIdentity (ddImpl.trans totalDegreeIffEval) hEx_2 hCastNonnegIdentity_6 bpInProof hLogEqBy_30
  rw [s0] at a' g'
  obtain ⟨-, -, -, w1Impl, lw⟩ := eD.pos
  obtain ⟨-, -, -, hSuccIdentity, lw'⟩ := (g'.2.2 s Q.totalDegreeIffEval le_rfl).1.pos
  obtain ⟨𝓓, q, _, cd, q0, lq, -, -, f1, f2⟩ := fa D D' X totalDegreeIffEval sD hSaIdentity hEx_2.2.2.2.2.1
  have e0 : 0 < D.n / D'.n := Nat.div_pos ddImpl (Nat.pos_of_ne_zero fun z => hSaIdentity.1 (funext fun i => (Fin.cast z i).elim0))
  have le := Nat.div_le_self D.n D'.n
  have mulVecLinArithmeticAction := Q.p 11 12 (a := X + s 11 + 2) (c := c₂) (by omega)
  choose! m m0 lm hm using fun p (hp : p ∈ 𝓓) => mvPolynomialIff s Q.totalDegreeIffEval D ι₀ t M w _ _ D' ι₁ t' M' w' _ _ p.1 p.2 q a g a' g' e0 (f2 p hp).1
    (f2 p hp).2.1 (impOfNatLe_3 (f2 p hp).2.2.1 le_rfl (Q.p 0 1 (by omega))) (fun finrankEqLinearMap y x ⟨l', b1Impl, b2Impl, b3Impl⟩ =>
      subringInProof_3.mono ((f2 p hp).2.2.2.1 t' finrankEqLinearMap _ l' y x b1Impl b2Impl b3Impl) mulVecLinArithmeticAction) q0 (lq.trans (Q.p 0 1 (by omega)))
  generalize D.n / D'.n = e at e0 le hm
  have p0 := Finset.prod_pos m0
  have lp := (Finset.prod_le_pow_card 𝓓 m _ lm).trans (Q.p 2 3 (by omega))
  have natDegreeBound := fun p => Finset.dvd_prod_of_mem m (s := 𝓓) (a := p)
  generalize ∏ p ∈ 𝓓, m p = μ at p0 lp natDegreeBound
  have b1Impl := Q.m 1 2 (a := e) (b := w) (by omega) (by omega)
  have b2Impl := add_le_add (Q.m 3 4 (a := μ) (b := w') (by omega) (by omega)) (Q.m 3 4 (a := μ) (b := e * w) (by omega) (by omega))
  refine ⟨_, _, mul_pos p0 hSuccIdentity, mul_pos p0 (mul_pos e0 w1Impl), b2Impl.trans (by omega), fun N inlInr_2 => ?_⟩
  obtain ⟨s', Q', l1, l2Impl, expLeNorm⟩ := factorialBound _ (Real.log_natCast_nonneg N)
  choose! d d0 totalDegreeEqElim hd using fun p hp => hm p hp N s' Q'.totalDegreeIffEval inlInr_2 l1 l2Impl
  have := Q'.submatrixIdentity 0 5
  have := Q'.submatrixIdentity 5 6
  have hT : ∀ T ⊆ 𝓓, PowLePowRightOneLeTwoCondition (s' 6 - s' 5) (∏ p ∈ T, d p) := fun T i => W.ConsInjectiveIffLinearIndependentTheory.mono (W.ConsInjectiveIffLinearIndependentTheory.inlMemInr T d _ fun p m => totalDegreeEqElim p (i m)) (by
    have := Finset.card_le_card i
    rw [Finset.sum_const, nsmul_eq_mul, le_sub_iff_add_le, ← add_one_mul]
    exact_mod_cast Q'.m 5 6 (a := T.card + 1) (by omega) (by omega))
  have zp := W.ConsInjectiveIffLinearIndependentTheory.mono (hT _ subset_rfl) (sub_le_self _ (Nat.cast_nonneg _))
  have logLeMul : (μ : ℝ) * s' 6 ≤ _ := le_trans (by exact_mod_cast Q'.m 6 7 (a := μ) (by omega) (by omega)) expLeNorm
  refine ⟨_, pow_ne_zero μ (Finset.prod_ne_zero_iff.2 d0), W.ConsInjectiveIffLinearIndependentTheory.mono (W.ConsInjectiveIffLinearIndependentTheory.pow zp μ) logLeMul, fun α b dα => ?_⟩
  obtain ⟨p, hp, η, hIsIntegralIdentity_11, rfl, hPowBoundIdentity⟩ := f1 α N b dα
  obtain ⟨k, rfl⟩ := natDegreeBound p hp
  refine (hd p hp η hIsIntegralIdentity_11 hPowBoundIdentity).imp fun j T => ⟨T.1, ?_⟩
  have T1 := bInProof_2 T.2 (hT _ (𝓓.erase_subset p)) (add_sub_cancel _ _).le
  rw [Finset.prod_erase_mul _ _ hp] at T1
  have prodEqZero := Nat.le_mul_of_pos_left k (m0 p hp)
  have T2Impl := bInProof_2 (powLeExp_3 T1 (Nat.pos_of_mul_pos_left p0)) (W.ConsInjectiveIffLinearIndependentTheory.pow zp (m p * k - k))
    (le_of_eq_of_le (by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le prodEqZero]) logLeMul)
  rwa [← pow_add, Nat.sub_add_cancel prodEqZero, mul_right_comm (m p) w', mul_right_comm (m p) (e * w)] at T2Impl
end PureShimura.AlgebraicCoordinates.T
