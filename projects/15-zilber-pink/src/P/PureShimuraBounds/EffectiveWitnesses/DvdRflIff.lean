import P.InvariantKernelsAndNorms.TraceFormEmbeddings.BSpan
set_option autoImplicit false
noncomputable section

namespace PureShimura.AlgebraicCoordinates.T
open Matrix PureShimura.IsAlgebraicSubringCondition_2.Q PureShimura.AlgebraicCoordinates.K
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition PowLePowRightOneLeTwoCondition CardCondition KeepKeepData RankMatrixCondition SubringLamCondition_2 matrixInProof_7 submoduleRatFunc ZsImpl Int AlgebraicIndependentIntermediate MvPolynomialExpCondition ProConditionRelativeInequalityAt existsFderivContDiff)
open InvariantKernel (addSubgroupInProof_2 CutOutInWeightImpl)
open InvariantKernel.J (arithmeticActionIff subMembership_6 maxIdentity)
variable {D₀ : Dt} {y₀ : MatrixMvPolynomialCondition D₀.n ℝ} (t₀ : Fin 2 → FlipCondition D₀.n ℚ) (n w₀ : ℕ)

def AdImpl (D : Dt) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (t : Fin 2 → FlipCondition D.n ℚ) (M : ℕ) : Prop :=
  IsStarProjectionCondition D ∧ D.n ≤ n ∧ PrimeMatrixCondition D₀ D ι X X ∧ matrixInProof_7 D ι t₀ t ∧ 0 < M ∧ 3 ∣ M ∧ M ≤ X ∧ n ≤ X
def DerivationSubringCondition (P : (ℕ → ℕ) → ∀ D : Dt, (Fin 2 → FlipCondition D.n ℚ) → ℕ → Prop) : Prop :=
  ∃ C, ∀ s, subalgebraInProof_3 C s → ∀ D ι t M, AdImpl t₀ n D ι (s 0) t M → P s D t M
def subringMvPolynomial_4 : Prop := ∃ c : ℕ, ∀ D ι X t M, AdImpl t₀ n D ι X t M → ∀ w B, w₀ ∣ w → ∃ (r : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), MvPolynomialMemEvalIsPrimeData D M w z ∧
  TotalDegreeCondition D t M B ((X + M + w + 2) ^ c) fun y => z y ≠ 0 → CardCondition ((X + M + w + B + 2) ^ c : ℕ) (z y)
def MatrixCondition_25 : Prop := DerivationSubringCondition t₀ n fun s D t M => ∀ P, TotalDegreeCondition D t M (s 2) (s 0) P → ∃ S, SubringLamCondition_2 D M (s 0) S ∧ ∀ y ∈ S, D.sd y = 0 ∧ P y
def SubfieldAlgebraicIndependent : Prop := DerivationSubringCondition t₀ n fun s D _ M => ∃ w, w₀ ∣ w ∧ w ≤ s 1 ∧ ∀ r (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), MvPolynomialMemEvalIsPrimeData D M w z → RankMatrixCondition D M w z (s 1)
def matrixInProof_45 : Prop := DerivationSubringCondition t₀ n fun s D t M => ∀ w P, w₀ ∣ w → w ≤ s 1 → (∀ y ∈ D.X, ∃ f, D.subringInProof_4 M w f ∧ f y ≠ 0) →
  TotalDegreeCondition D t M (s 5) (s 1) P → ∃ (r : ℕ) (u : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (S : _), MvPolynomialMemEvalIsPrimeData D M w u ∧ SubringLamCondition_2 D M (s 3) S ∧
    ∀ y ∈ S, P y ∧ CardCondition (s 6) (u y)
def MvPolynomialTotalDegreeCondition_18 : Prop := DerivationSubringCondition t₀ n fun s D t M => ∀ (k k' m m' : ℕ) (a : MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ) (b : MatrixMvPolynomialCondition D.n ℝ → Fin m' → ℂ) M' Δ, 0 < k →
  w₀ ∣ k' → k + k' + m + m' ≤ s 0 → (∀ i, D.subringInProof_4 M k (a · i)) → RankMatrixCondition D M' k' b Δ → M' ∣ M →
  (∀ f, D.subringInProof_4 M (k * k') f → Int D.X Set.univ k' f a) → TotalDegreeCondition D t M (s 5) (s 1) (fun y => CardCondition (s 6) (a y) ∧ CardCondition (s 6) (b y)) →
    ∃ d ρ : ℂ, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition (s 7) d ∧ KeepKeepData D.X (s 7) d k' k (fun y => ρ • a y) b
def SubmoduleValuationConditionCondition : Prop := DerivationSubringCondition t₀ n fun s D t M => ∀ w r (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), w₀ ∣ w → RankMatrixCondition D M w z (s 0) →
  TotalDegreeCondition D t M (s 5) (s 1) (fun y => CardCondition (s 6) (z y)) → ∃ β lam, submoduleRatFunc D M w z β lam (s 3) (s 7)
def TwoFamGenSymData (S : EvenAevalIdentityValuationData) (C : ℕ) (D : Dt) (t : Fin 2 → FlipCondition D.n ℚ) (M Y w : ℕ) {r : ℕ} (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) : Prop :=
  w₀ ∣ w ∧ ZsImpl D M w ((S.C D).θ M) z ∧ ∀ s, subalgebraInProof_3 C s → Y ≤ s 0 → RankMatrixCondition D M w z (s 1) ∧
    (∃ β lam, submoduleRatFunc D M w z β lam (s 4) (s 17)) ∧ ∀ i, TotalDegreeCondition D t M (s i) (s 2) fun y => CardCondition (s (i + 10)) (z y)
def ContainsSpecialLinearCardCondition_3 (S : EvenAevalIdentityValuationData) (C : ℕ) : Prop := ∀ D ι Y t M, AdImpl t₀ n D ι Y t M → ∃ (w r : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), TwoFamGenSymData w₀ S C D t M Y w z
variable {t₀ n w₀}

theorem AdImpl.mono {D ι X X' t M} (h : AdImpl t₀ n D ι X t M) (l : X ≤ X') : AdImpl t₀ n D ι X' t M :=
  let ⟨a, b, c, d, e, f, g, i⟩ := h; ⟨a, b, impOfNatLe_3 c l l, d, e, f, g.trans l, i.trans l⟩
theorem valuePos_153 (h : FixedLocusForms.AddSubgroupLinearIndependent) (c : addSubgroupInProof_2 D₀ y₀ t₀) (n : ℕ) : ∃ w₀, 0 < w₀ ∧ subringMvPolynomial_4 t₀ n w₀ := by
  obtain ⟨c, w₀, p, h⟩ := h D₀ y₀ t₀ c n
  refine ⟨w₀, p, c, fun D ι X t M ⟨a1, a2, a3, a4Impl, m0, maxLeMaxRightMap, _⟩ w B d => ?_⟩
  obtain ⟨r, z, k, v, li, sp, l, nz, q⟩ := h D ι X t a1 a2 a3 a4Impl M w B m0 maxLeMaxRightMap d
  exact ⟨r, z, ⟨li, sp⟩, k, l, v, arithmeticActionIff.1 nz.1, nz.2, fun y ⟨f, a, b, c⟩ u u' =>
    cardCondition_3 (q f y a b c u u') (le_of_eq (by norm_cast))⟩
theorem matrixCondition_49 (colIdentity : ElimMvPolynomialCondition) (h : InvariantKernel.EvalExpCondition) (c : CutOutInWeightImpl D₀ y₀ t₀) : MatrixCondition_25 t₀ n := by
  obtain ⟨c, _, -, h⟩ := h D₀ y₀ t₀ c n
  refine ⟨c + n ^ 2, fun s q D ι t M ⟨a1, a2, a3, a4Impl, m0, _, l, _⟩ P ⟨k, prodEqZero, v, f, nz, p⟩ => ⟨{y | subringInProof_3 D t (s 2) y ∧ v y ≠ 0},
    ⟨fun y o => o.1.choose_spec.2.2.1.1, fun j valuationEqMatrix g fg z => vanishingIdealEqIdeal_2 colIdentity fg.1.1 f.1.1 nz (h D ι _ t a1 a2 a3 a4Impl _ _ _ (s 2) _
      (maxIdentity L.canonicalHeights m0) ?_ (subMembership_6 (subringGtMul fg f)) fun l' y a b c => ?_)⟩, fun y o => ⟨o.1.choose_spec.2.2.2.1, p y o.1 o.2⟩⟩⟩
  · have := Nat.pow_le_pow_left a2 2
    have := q.p 0 1 (a := M) (c := D.n ^ 2) (by omega)
    have := q.submatrixIdentity 0 1
    exact q.p 1 2 (by omega)
  · by_cases e : v y = 0
    exacts [mul_eq_zero_of_right _ e, mul_eq_zero_of_left (z y ⟨⟨l', a, b, c⟩, e⟩) _]
theorem matrixInj_2 (h : InvariantKernel.IsAlgClosedAlgCondition) (c : CutOutInWeightImpl D₀ y₀ t₀) (p : 0 < w₀) (zp : subringMvPolynomial_4 t₀ n w₀) : SubfieldAlgebraicIndependent t₀ n w₀ := by
  obtain ⟨c, _, -, h⟩ := h w₀ p D₀ y₀ t₀ c n
  refine ⟨c, fun s q D ι t M a => ?_⟩
  obtain ⟨a1, a2, a3, a4Impl, m0, maxLeMaxRightMap, l, -⟩ := id a
  obtain ⟨w, d, e⟩ := h D ι _ t a1 a2 a3 a4Impl M m0 maxLeMaxRightMap
  have e' : ∀ r (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), MvPolynomialMemEvalIsPrimeData D M w z → RankMatrixCondition D M w z (s 1) := fun r z b =>
    supIdentityBound (e r z b.1 b.2) (q.p 0 1 (by omega))
  obtain ⟨r, z, b, -⟩ := zp.choose_spec D ι _ t M a w 0 d
  exact ⟨w, d, le_self_add.trans (e' r z b).pos.2.2.2.2, e'⟩
theorem matrixInProof_576 (colIdentity : ElimMvPolynomialCondition) (zp : subringMvPolynomial_4 t₀ n w₀) (starIdentity_2 : MatrixCondition_25 t₀ n) : matrixInProof_45 t₀ n w₀ := by
  obtain ⟨c, zp⟩ := zp
  obtain ⟨C, starIdentity_2⟩ := starIdentity_2
  refine ⟨c + C, fun s q D ι t M a w P d l nz p => ?_⟩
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
theorem subringNeZero_3 {D : Dt} {r M M' w Δ : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (e : RankMatrixCondition D M' w z Δ) (d : M' ∣ M) (k : ℕ) :
    ∀ y ∈ D.X, ∃ f, D.subringInProof_4 M (k * w) f ∧ f y ≠ 0 := fun _ m => (Function.ne_iff.1 (supIdentityEqNone e m)).elim fun i n =>
  ⟨_, subringGtPow (subringInProof_38 (e.isHomogeneousIdentity i) d) k, pow_ne_zero k n⟩
theorem submoduleEqZero_3 (colIdentity : ElimMvPolynomialCondition) (h : MvPolynomialExpCondition) (zp : subringMvPolynomial_4 t₀ n w₀) (em : SubfieldAlgebraicIndependent t₀ n w₀) (mvPolynomialEqDet : matrixInProof_45 t₀ n w₀) : MvPolynomialTotalDegreeCondition_18 t₀ n w₀ := by
  obtain ⟨c, h⟩ := h n
  obtain ⟨C, em⟩ := em
  obtain ⟨C', mvPolynomialEqDet⟩ := mvPolynomialEqDet
  refine ⟨c + C + C', fun s q D ι t M a k k' m m' A b M' Δ mvPolynomialInProof d l fa evalIdentity matrixInProof_35 ia p => ?_⟩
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
theorem valuationRelativeInequalityAt (colIdentity : ElimMvPolynomialCondition) (h : ProConditionRelativeInequalityAt) (mvPolynomialEqDet : matrixInProof_45 t₀ n w₀) : SubmoduleValuationConditionCondition t₀ n w₀ := by
  obtain ⟨c, h⟩ := h n
  obtain ⟨C, mvPolynomialEqDet⟩ := mvPolynomialEqDet
  refine ⟨c + C, fun s q D ι t M a w r z d e p => ?_⟩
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
theorem intermediateFieldIff {S : EvenAevalIdentityValuationData} (colIdentity : ElimMvPolynomialCondition) (logDetEqMax : InvariantKernel.ContainsSpecialLinearSpanCondition S) (factorialBoundIdentity : InvariantKernel.ContainsSpecialLinearImpl D₀) (zp : subringMvPolynomial_4 t₀ n w₀) (starIdentity_2 : MatrixCondition_25 t₀ n) (em : SubfieldAlgebraicIndependent t₀ n w₀)
    (submoduleInProof_2 : MvPolynomialTotalDegreeCondition_18 t₀ n w₀) (lm : SubmoduleValuationConditionCondition t₀ n w₀) : ∃ C, ContainsSpecialLinearCardCondition_3 t₀ n w₀ S C := by
  obtain ⟨c, zp⟩ := zp
  obtain ⟨C₁, starIdentity_2⟩ := starIdentity_2
  obtain ⟨C₂, em⟩ := em
  obtain ⟨C₃, submoduleInProof_2⟩ := submoduleInProof_2
  obtain ⟨C₄, lm⟩ := lm
  refine ⟨c + C₁ + C₂ + C₃ + C₄, fun D ι Y t M a => ?_⟩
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
  refine ⟨w, m, z, d, logDetEqMax D M w m z _ A _ (InvariantKernel.J.factorialBound factorialBoundIdentity a.2.2.1) ez b.2 (lamImp h1 (show _ ≤ r 2 by omega)) h2, fun s q' l => ?_⟩
  have k : ∀ i, TotalDegreeCondition D t M (s i) (s 2) fun y => CardCondition (s (i + 10)) (z y) := fun i => (key _ (q'.mvPolynomialPolynomial_2 i) (l.trans (by
    rcases i with _ | i
    exacts [le_rfl, le_trans (by omega) (q'.submatrixIdentity 0 (i + 1))]))).instMaxInProof dvd_rfl le_rfl (ge s q' l 2) fun _ _ => id
  have e1 := supIdentityBound ez (ge s q' l 1)
  have := q'.submatrixIdentity 0 1
  exact ⟨e1, lm _ (q'.normLeBoundedContinuousFunction q' (fun _ => le_rfl) 1 10).totalDegreeIffEval D ι t M (a.mono (show r 0 ≤ s 1 by omega)) w m z d e1 (k 6), k⟩

end PureShimura.AlgebraicCoordinates.T
