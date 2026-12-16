import P.TranscendenceValuations.AckermannDegreeBounds.BindTotalDegreeLeOfDvdOfIsDomain
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveElimination.C
open MvPolynomial Module Matrix ProjectiveDynamics.CurveOrbitUltraproduct
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ValuationHeightToolkit (affineHeightImpl)
noncomputable section
attribute [local irreducible] EffectiveElimination.iteratedTower

theorem PullAddSubmonoidCondition.mono {f : subringInProof_17 2} {J β β' : ℕ} {H H' : ℝ} (h : PullAddSubmonoidCondition f J β H) (a : β ≤ β') (b : H ≤ H') : PullAddSubmonoidCondition f J β' H' :=
  let ⟨E, V, ⟨e1, e2⟩, v⟩ := h
  ⟨E, V, ⟨fun i => ⟨(e1 i).1, (e1 i).2.1, (e1 i).2.2.trans a⟩, e2⟩, fun i =>
    ⟨⟨(v i).1.1, (v i).1.2.trans a⟩, (v i).2.1.trans b, (v i).2.2⟩⟩
theorem PrimePullCondition.mono {f : subringInProof_17 2} {E : AddSubmonoidSubmoduleCarrier 2} {L L' : ℕ} (h : PrimePullCondition f E L) (a : L' ≤ L) : PrimePullCondition f E L' :=
  ⟨h.1, h.2.1, fun s t x y => h.2.2 s t x (y.trans a)⟩
theorem addBoundLe_2 {k x y : ℕ} (h : k + x + 4 ≤ y) : T k x ≤ iteratedTower y 1 := (addBound_131 k x).trans (monotoneNatOfLeSuccAddBoundLe h 1)

theorem xBoundAddSubgroup (one : SubringPullCondition_2) (phiInProof_2 : MvPowerSeriesSliceCondition) (a7 : LieVanishingIdealCondition) (subringCondition_50 : SubringCondition_23) (evalLeN : SubringEvalCondition_4) (valuationSubringMembership : SubmoduleCondition_9) (srcInProof_8 : LinearIndependentPullCondition) : SubmoduleEvalCondition_2 := by
  intro f n J c j hn hj w
  have d2 := c.smImpl.1
  obtain ⟨L, hL⟩ : ∃ L, L = T (220 * f.d) f.d := ⟨_, rfl⟩
  rw [← hL] at w
  have matrixIdentityToLieHom : f.d ≤ L := hL ▸ xBound_2 _ _
  have bL : 65536 ≤ L := hL ▸ containsSpecialLinear _ _
  have addSubgroupInProof : ∀ k ≤ 150, T k L ≤ n := fun k a => (boxInProof (addBound_16 hL.le)).trans hn
  have matrixInProof_25 : ∀ k ≤ 150, T k L ≤ c.m j := fun k a => (addBoundLe_2 ((show k + L + 4 ≤ L + 65536 by omega).trans
    (xBound 25 _))).trans w.2.2.1
  have L1 : L + f.d ≤ T 1 L := cMFieldProperties 1 0 ((Le.subInProof_2 (xBound_2 0 L)).add (Le.subInProof_2 (cardLeMinpoly 0 matrixIdentityToLieHom)))
  have U0Impl : 0 ≤ c.U := zero_le_one.trans c.smImpl.2.1
  have LamAlgebraicNumbersCondition : 15 * T 34 L ≤ J := c.xLeJ (cMFieldProperties 1 34 (Le.mul Le.ackBound (Le.subInProof_2 le_rfl)) le_rfl) (cardLeMinpoly _ matrixIdentityToLieHom) (addSubgroupInProof _ (by omega))
  have NumberFieldIsCMCondition : 65536 ≤ T 34 L := containsSpecialLinear _ _
  have src : ∀ β k : ℕ, β ≤ T 34 L → k ≤ T 34 L → ¬ PullAddSubmonoidCondition f J β (k * c.U) := fun β k a b h => valuationSubringMembership f n J c _ j (cardLeMinpoly _ matrixIdentityToLieHom)
    ((addBound_16 le_rfl).trans (addSubgroupInProof _ (by omega))) (by omega) (h.mono a (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) U0Impl))
    ((addBound_16 le_rfl).trans (matrixInProof_25 _ (by omega)))
  by_cases logLeNatAbs : ∃ E, E ∣ f.arithmeticEqMvPolynomial ∧ PrimePullCondition f E L
  · obtain ⟨E, e1, e2⟩ := logLeNatAbs
    by_cases mvPolynomialLeFinrank : ∀ i ≤ 4, (T 20 f.d : ℕ) * (ZsImpl (c.ι (j + i)) E).encard ≤ c.m (j + i)
    · obtain ⟨e, he, P, p1, p2, p3Impl⟩ := a7 f _ c.toHasDerivAtCondition j E d2 (by omega) (e2.mono (by omega)) e1
        ((unfoldContainsSpecialLinearLe le_rfl matrixIdentityToLieHom).trans (matrixInProof_25 30 (by omega))) mvPolynomialLeFinrank
      have e3Impl : f.d + 1 + e ≤ T 12 L := by
        have := boxInProof he le_rfl matrixIdentityToLieHom
        exact cMFieldProperties 2 10 (((Le.subInProof_2 (cardLeMinpoly _ matrixIdentityToLieHom)).add Le.ackBound).add (Le.subInProof_2 this))
      have := (srcInProof_8 f n J c 1 e P one_pos ((addBound_16 e3Impl).trans (addSubgroupInProof _ (by omega))) p1 p2 (by rwa [f.fIdentity_7]) j (by omega)).le (c.pr j) p1 p2
      have := matrixInProof_25 12 (by omega)
      omega
    push Not at mvPolynomialLeFinrank
    obtain ⟨i, i4Impl, hi⟩ := mvPolynomialLeFinrank
    obtain ⟨B, b1Impl, b2Impl⟩ := phiInProof_2 f _ c.toHasDerivAtCondition _ L j (j + i) E d2 (le_trans (leRflLtPowSelf _ (cMFieldProperties 1 20
      ((Le.subInProof_2 (xBound_2 _ _)).add (Le.subInProof_2 le_rfl)) le_rfl)) hL.ge) w (by omega) (by omega) e2 e1 hi
    have := (xBound_2 _ _).trans b1Impl
    exact src _ _ (cardLeMinpoly _) (boxInProof (maxBound (j := 10) b1Impl)) (subringCondition_50 f _ B E J c.smImpl (e2.mono b1Impl) b2Impl)
  rcases evalLeN f _ L J c.smImpl (by omega) (fun E a b => logLeNatAbs ⟨E, a, b⟩) with h | ⟨G, g1, ⟨G', g2⟩, continuousLinearMapInProof⟩
  · exact src _ _ (leRflLtPowSelf 34 L1) (leRflLtPowSelf 34 L1) h
  obtain ⟨k1Impl, a, a0, k2Impl⟩ := aevalIdentity_5 f _ c.toHasDerivAtCondition j J (by omega)
  have k3 := one _ _ _ _ _ _ a (c.pr j) a0 k2Impl ((c.one j (by omega) 1 _ G {y | eval y G = 0} one_pos g1 ((cMFieldProperties 3 3
    ((Le.subInProof_2 (unfoldContainsSpecialLinearLe le_rfl matrixIdentityToLieHom)).mul ((Le.subInProof_2 (cardLeMinpoly _ matrixIdentityToLieHom)).pow Le.ackBound)) le_rfl).trans (addSubgroupInProof 6 (by omega))) (fun _ => id)
    (fun y h x => (ProjectiveDynamics.mvPolynomialIdentity_13 g1.1.2 x y).trans (mul_eq_zero_of_right _ h)) (by rw [f.fIdentity_7]; exact continuousLinearMapInProof)).anti fun t h => by
      obtain ⟨s, h⟩ := evalEqZero_97 f h
      replace h : eval (f.eNNRealIdentity^[s] (mvPolynomialEqAeval (c.ι j) t.rep)) G = 0 := by rw [g2, map_mul, h, zero_mul]
      induction s with
      | zero => exact h
      | succ s ih => exact ih ((continuousLinearMapInProof _).2 (by rwa [Function.iterate_succ_apply'] at h)))
  have k4 := c.le (j + J) (by omega)
  have k5 : 2 * c.D ≤ f.d ^ J := (Nat.mul_le_mul (by have := addSubgroupInProof 34 (by omega); omega)
    (Nat.le_self_pow (show ex f.d ≠ 0 by rw [ex]; omega) _)).trans c.factorialBound
  exact ((Nat.mul_le_mul_right _ k5).trans (k1Impl.ge.trans (Nat.mul_le_mul_left _ k4))).not_gt
    ((Nat.mul_lt_mul_of_pos_right k3 c.valuePos_26).trans_eq (mul_right_comm _ _ _))

theorem jumpImpl {m : ℕ → ℕ} {δ D M R : ℕ} (h2 : 2 ≤ δ) (h : ∀ j ≤ R, m j ≤ D) (r j : ℕ) (a : D < δ ^ r * m j) (b : j + r * M ≤ R) :
    ∃ j', j ≤ j' ∧ j' + M ≤ R ∧ m j ≤ m j' ∧ ∀ i ≤ M, m (j' + i) ≤ δ * m j' := by
  induction r generalizing j with
  | zero => rw [pow_zero, one_mul] at a; exact absurd (h j (by omega)) (by omega)
  | succ r ih =>
    rw [Nat.succ_mul] at b
    by_cases e : ∀ i ≤ M, m (j + i) ≤ δ * m j
    · exact ⟨j, le_rfl, by omega, le_rfl, e⟩
    push Not at e
    obtain ⟨i, e1, e2⟩ := e
    obtain ⟨j', c, c1, c2, c'⟩ := ih (j + i) (a.trans_le (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ e2.le)) (by omega)
    exact ⟨j', by omega, c1, ((Nat.le_mul_of_pos_left _ (by omega)).trans e2.le).trans c2, c'⟩

theorem submoduleCondition_65 : SubmoduleCondition_69 := fun colIdentity matrixOfId logHeightBound δ h2 => by
  obtain ⟨L, hL⟩ : ∃ L, L = T (220 * δ) δ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = iteratedTower (T 25 L) 1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = T 120 b := ⟨_, rfl⟩
  have matrixIdentityToLieHom : δ ≤ T 0 L := cardLeMinpoly 0 (hL ▸ xBound_2 _ _)
  have b1Impl : T (300 * δ) δ ≤ b := hb ▸ addBoundLe_2 (cMFieldProperties 3 0 (((Le.mul Le.ackBound (Le.subInProof_2 matrixIdentityToLieHom)).add (Le.subInProof_2 matrixIdentityToLieHom)).add Le.ackBound))
  have FrameCondition : L ≤ b := hL ▸ (unfoldContainsSpecialLinearLe (by omega) le_rfl).trans b1Impl
  have dbImpl : δ ≤ b := (xBound_2 _ _).trans b1Impl
  have normIff : b ≤ n := hn ▸ xBound_2 _ _
  refine ⟨n * n, ?_, ⟨fun d => ?_⟩⟩
  · have l : Le (120 + (0 + 1)) b n := hn ▸ (Le.subInProof_2 le_rfl).T 120
    refine ((l.mul l) ((containsSpecialLinear _ _).mono b1Impl)).trans ?_
    rw [hb, addIdentity_19]
    exact monotoneNatOfLeSuccAddBoundLe (cMFieldProperties 1 (220 * δ + 26) (Le.add Le.ackBound (Le.subInProof_2 (leRflLtPowSelf _ hL.le)))) 1
  obtain ⟨F, rfl, ⟨c⟩⟩ := colIdentity δ n h2 (((unfoldContainsSpecialLinearLe (by omega) le_rfl).trans b1Impl).trans normIff) d
  generalize d.J = J at c
  have w : F.d ^ (L + T 60 b + L) ≤ n := le_trans (cMFieldProperties 4 60 ((Le.subInProof_2 (cardLeMinpoly _ dbImpl)).pow
    (((Le.subInProof_2 (cardLeMinpoly _ FrameCondition)).add (Le.subInProof_2 le_rfl)).add (Le.subInProof_2 (cardLeMinpoly _ FrameCondition))))) hn.ge
  have w' := c.subMembership w
  obtain ⟨i, i1Impl, i2Impl⟩ := logHeightBound F n J c b L dbImpl hn.ge (by omega)
  have a : L + T 60 b + L + Nat.log F.d c.D * L ≤ J := (Nat.pow_le_pow_iff_right h2).1 (le_trans (by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul w ((Nat.pow_le_pow_left (Nat.pow_log_le_self _ c.valuePos_26.ne') L).trans
      (Nat.pow_le_pow_right c.valuePos_26 hL.le))) c.factorialBound)
  obtain ⟨j, j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := jumpImpl (R := J) (M := L) h2 (fun j e => c.le j (by omega)) (Nat.log F.d c.D + 1) (L + i)
    ((Nat.lt_pow_succ_log_self h2 _).trans_le (Nat.le_mul_of_pos_right _ (c.pr _).aIdentity)) (by rw [Nat.succ_mul]; omega)
  exact matrixOfId F n J c j (b1Impl.trans normIff) (by omega) (hL ▸ ⟨by omega, by omega, by omega, hPowerSeriesGt⟩)

end
end EffectiveElimination.C
