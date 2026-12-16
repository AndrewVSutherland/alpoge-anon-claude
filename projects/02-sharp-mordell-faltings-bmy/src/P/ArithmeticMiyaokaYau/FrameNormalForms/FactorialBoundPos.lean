import P.ArithmeticMiyaokaYau.FrameNormalForms.MulLePow
import P.ArithmeticMiyaokaYau.BranchFrames.FrameConst

noncomputable section

namespace Arithmetic.Parshin.SlopeInequality.MatrixAddRightEmbeddingData

open Module FunctionFieldCurves SpecialisationHeights UnivFilterCondition DataImpl

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g s M N : ℕ} {D : FramePlaceDimDimData k K g s M}

theorem sumIdentity_787 {I : Type} [Fintype I] {r : ℕ} (x : I → k) (α : I → Fin r → k) (p : Fin r → K) :
    ∑ l, (∑ i, x i • α i) l • p l = ∑ i, x i • ∑ l, α i l • p l := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem FramePlaceDimDimData.pderivDivisibilityIdentity_8 {I J : Type} [Fintype I] [Fintype J] (x y : I → k) (z : J → k) (α α' : I → Fin (dim g 7) → k)
    (γ : J → Fin (dim g 17) → k) : D.pderivDivisibility (∑ i, x i • α i) (∑ i, y i • α' i) (∑ i, z i • γ i) =
      ∑ t : I × I × J, (x t.1 * y t.2.1 * z t.2.2) • D.pderivDivisibility (α t.1) (α' t.2.1) (γ t.2.2) := by
  have h1 (a' c) : D.pderivDivisibility (∑ i, x i • α i) a' c = ∑ i, x i • D.pderivDivisibility (α i) a' c := by
    rw [pderivDivisibility, sumIdentity_787, map_sum D.X.D (fun i => x i • _), Finset.sum_mul, Finset.mul_sum _ _ (∑ i, a' i • D.p i),
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [pderivDivisibility, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
  have h2 (a c) : D.pderivDivisibility a (∑ i, y i • α' i) c = ∑ i, y i • D.pderivDivisibility a (α' i) c := by
    rw [pderivDivisibility, sumIdentity_787, map_sum D.X.D (fun i => y i • _), Finset.mul_sum _ _ (∑ i, a i • D.p i),
      Finset.sum_mul _ _ (D.X.D _), ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [pderivDivisibility, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
  have h3 (a a') : D.pderivDivisibility a a' (∑ i, z i • γ i) = ∑ i, z i • D.pderivDivisibility a a' (γ i) := by
    rw [pderivDivisibility, sumIdentity_787, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pderivDivisibility, mul_smul_comm]
  rw [h1]
  simp only [h2]
  simp only [h3, Fintype.sum_prod_type, Finset.smul_sum, smul_smul, mul_assoc]

theorem FramePlaceDimDimData.pderivDivisibilityIdentity_4 (x y z : k) (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) :
    D.pderivDivisibility (x • a) (y • a') (z • c) = (x * y * z) • D.pderivDivisibility a a' c := by
  simpa using D.pderivDivisibilityIdentity_8 (fun _ : Unit => x) (fun _ => y) (fun _ : Unit => z) (fun _ => a) (fun _ => a') fun _ => c

theorem addMemIcc {X : Frame k K} {w r : ℕ} {f : Fin r → K} (h : BijectiveOfRealCondition X w f) (a : Fin r → k) :
    ∑ i, a i • f i ∈ X.R w 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (BijectiveOfRealCondition.zModIff h i)

theorem sumIdentity_405 {X : Frame k K} {w r : ℕ} {f : Fin r → K} (h : BijectiveOfRealCondition X w f) {φ : K} (hφ : φ ∈ X.R w 0) :
    ∃ a : Fin r → k, ∑ i, a i • f i = φ := (Submodule.mem_span_range_iff_exists_fun k).mp (h.2 ▸ hφ)

variable [IrreducibleSubmoduleCondition k K] (h : D.InjOnSubmoduleCondition N) (v : AbsoluteValue k ℝ)
include h

namespace FramePlaceDimDimData.InjOnSubmoduleCondition

theorem cDistinct_9 (evalIdentity_4 : PointsImpl) {w : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (j : Fin M) :
    ∃ c, c ≠ 0 ∧ wt v D.matrixEqAeval.b D.matrixEqAeval.ξ w j = v c :=
  ((evalIdentity_4 k K D.X s D.b h.branch N w M D.Q 0 Fin.elim0 h0 (h.valuationBound_2.mono h1) h.normLePow fun i => i.elim0).2.2 v).1 j

theorem valuePos_27 (evalIdentity_4 : PointsImpl) {w : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (j : Fin M) : 0 < wt v D.matrixEqAeval.b D.matrixEqAeval.ξ w j := by
  obtain ⟨c, h2, h3⟩ := h.cDistinct_9 v evalIdentity_4 h0 h1 j
  exact h3 ▸ v.pos h2

theorem pderivDivisibilityMembership (re : RegularImpl) (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) : D.pderivDivisibility a a' c ∈ D.X.R (32 : ℕ) 0 :=
  (re k K D.X s D.b h.branch (2 * 7 + 1) _
    ((re k K D.X s D.b h.branch 7 _ (addMemIcc h.p a)).2.1 _ (addMemIcc h.p a'))).1 17 _ (addMemIcc h.q c)

theorem valuationBoundGt_3 (cl : CardInjectiveSupportMonomialPrimes) (re : RegularImpl) {w r : ℕ} {f : Fin r → K} (hf : BijectiveOfRealCondition D.X w f) (a : Fin r → k)
    (j : Fin M) : SrcCompatAevalIffTgtData (D.Q j) (∑ i, a i • f i) (∑ i, a i * valuationBound_9 D.Q f i j) ∧
      SrcCompatAevalIffTgtData (D.Q j) (D.X.D (∑ i, a i • f i)) (∑ i, a i * valuationBound_9 D.Q (fun i => D.X.D (f i)) i j) := by
  have hj : D.Q j ∈ UnivFilterCondition.normLePow D.X D.b N := h.normLePow ▸ ⟨j, rfl⟩
  have h1 (i) := (re k K D.X s D.b h.branch w _ (BijectiveOfRealCondition.zModIff hf i)).2.2.2 _ hj.1 hj.2.1
  simp only [map_sum, Derivation.map_smul]
  exact ⟨SrcCompatAevalIffTgtData.mprInProof cl _ fun i _ => SrcCompatAevalIffTgtData.smul cl ⟨(h1 i).1, rfl⟩ _, SrcCompatAevalIffTgtData.mprInProof cl _ fun i _ => SrcCompatAevalIffTgtData.smul cl ⟨(h1 i).2, rfl⟩ _⟩

theorem genRow (cl : CardInjectiveSupportMonomialPrimes) (re : RegularImpl) (t : ConstVarSaturationData g M) (j : Fin M) : SrcCompatAevalIffTgtData (D.Q j) (D.gen t) (D.matrixEqAeval.row t j) := by
  simp only [MatrixInProof.row, Matrix.of_apply, sumIdentity_262]
  exact (((h.valuationBoundGt_3 cl re h.p _ j).1.mul cl (h.valuationBoundGt_3 cl re h.p _ j).2).intermediateFieldGt cl
    ((h.valuationBoundGt_3 cl re h.p _ j).1.mul cl (h.valuationBoundGt_3 cl re h.p _ j).2)).mul cl (h.valuationBoundGt_3 cl re h.q _ j).1

theorem submoduleNonneg (evalIdentity_4 : PointsImpl) (t : ConstVarSaturationData g M) : 0 ≤ D.matrixEqAeval.submoduleInProof_112 v t := by
  obtain ⟨_, h1, -⟩ := aMemSubfield v D.matrixEqAeval.B (h.cDistinct_9 v evalIdentity_4 (w := 7) (by omega) (by omega)) t.1
  obtain ⟨_, h2, -⟩ := aMemSubfield v D.matrixEqAeval.B (h.cDistinct_9 v evalIdentity_4 (w := 7) (by omega) (by omega)) t.2.1
  obtain ⟨_, h3, -⟩ := aMemSubfield v D.matrixEqAeval.C (h.cDistinct_9 v evalIdentity_4 (w := 17) (by omega) (by omega)) t.2.2
  rw [MatrixInProof.submoduleInProof_112, h1, h2, h3]
  positivity

theorem factorialBoundNonneg_2 (evalIdentity_4 : PointsImpl) : 0 ≤ D.matrixEqAeval.factorialBound v :=
  Real.iSup_nonneg fun _ => mul_nonneg (Real.iSup_nonneg fun _ => mul_nonneg (v.nonneg _)
    (Finset.prod_nonneg fun _ _ => (h.valuePos_27 v evalIdentity_4 (by omega) le_rfl _).le))
    (Finset.prod_nonneg fun _ _ => h.submoduleNonneg v evalIdentity_4 _)

variable (cl : CardInjectiveSupportMonomialPrimes) (re : RegularImpl) (evalIdentity_4 : PointsImpl) (toPArithmeticAction : TruncCarrier)
include cl re evalIdentity_4

theorem integralIdentityLeEvalDistinct (hvImpl : IsNonarchimedean v) {T : Type} [Fintype T] (ι : T → ConstVarSaturationData g M) (c : Fin (dim g 32) → T → k) {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ i a, v (c i a) ≤ t * D.matrixEqAeval.submoduleInProof_112 v (ι a)) :
    submatrixDet v (valuationBound_9 D.Q fun i => ∑ a, c i a • D.gen (ι a)) (wt v D.matrixEqAeval.b D.matrixEqAeval.ξ 32) ≤ t ^ dim g 32 * D.matrixEqAeval.factorialBound v := by
  have e : (valuationBound_9 D.Q fun i => ∑ a, c i a • D.gen (ι a)) = Matrix.of c * D.matrixEqAeval.row.submatrix ι id := by
    ext i j
    exact (SrcCompatAevalIffTgtData.mprInProof cl _ fun a _ => (h.genRow cl re (ι a) j).smul cl _).2
  rw [e]
  exact mulLePow_58 v hvImpl (h.valuePos_27 v evalIdentity_4 (by omega) le_rfl) _ _ (fun a => D.matrixEqAeval.submoduleInProof_112 v (ι a)) ht (h.factorialBoundNonneg_2 v evalIdentity_4) hc
    fun a => le_ciSup (f := fun a : Fin (dim g 32) → ConstVarSaturationData g M => submatrixDet v (D.matrixEqAeval.row.submatrix a id)
      (wt v D.matrixEqAeval.b D.matrixEqAeval.ξ 32) * ∏ i, D.matrixEqAeval.submoduleInProof_112 v (a i)) (Set.finite_range _).bddAbove fun i => ι (a i)

include toPArithmeticAction

omit cl re in
theorem valuationIdentity_6 : ∃ ι : Fin (dim g 7) × Fin (dim g 7) × Fin (dim g 17) → ConstVarSaturationData g M, (∀ t, 0 < D.matrixEqAeval.submoduleInProof_112 v (ι t)) ∧
    ∀ a a' c, ∃ x : _ → k, D.pderivDivisibility a a' c = ∑ t, x t • D.gen (ι t) ∧ (idealEqLog v D.matrixEqAeval.B (wt v D.matrixEqAeval.b D.matrixEqAeval.ξ 7) a ≤ 1 →
      idealEqLog v D.matrixEqAeval.B (wt v D.matrixEqAeval.b D.matrixEqAeval.ξ 7) a' ≤ 1 → idealEqLog v D.matrixEqAeval.C (wt v D.matrixEqAeval.b D.matrixEqAeval.ξ 17) c ≤ 1 →
        ∀ t, v (x t) ≤ D.matrixEqAeval.submoduleInProof_112 v (ι t)) := by
  obtain ⟨σ, p1, p2⟩ := appIdentity_2 v D.matrixEqAeval.B toPArithmeticAction (h.valuePos_27 v evalIdentity_4 (w := 7) (by omega) (by omega))
    ((evalIdentity_4 k K D.X s D.b h.branch N 7 M D.Q _ D.p (by omega) (h.valuationBound_2.mono (by omega)) h.normLePow (BijectiveOfRealCondition.zModIff h.p)).1 h.p.1)
  obtain ⟨σ', q1Impl, q2Impl⟩ := appIdentity_2 v D.matrixEqAeval.C toPArithmeticAction (h.valuePos_27 v evalIdentity_4 (w := 17) (by omega) (by omega))
    ((evalIdentity_4 k K D.X s D.b h.branch N 17 M D.Q _ D.q (by omega) (h.valuationBound_2.mono (by omega)) h.normLePow (BijectiveOfRealCondition.zModIff h.q)).1 h.q.1)
  refine ⟨fun t => ((σ, t.1), (σ, t.2.1), (σ', t.2.2)), fun t => mul_pos (mul_pos (p1 _) (p1 _)) (q1Impl _),
    fun a a' c => ?_⟩
  obtain ⟨x, x1, x2Impl⟩ := p2 a
  obtain ⟨y, y1Impl, y2⟩ := p2 a'
  obtain ⟨z, z1Impl, z2Impl⟩ := q2Impl c
  refine ⟨fun t => x t.1 * y t.2.1 * z t.2.2, ?_, fun h1 h2 h3 t => ?_⟩
  · rw [x1, y1Impl, z1Impl, pderivDivisibilityIdentity_8]
    rfl
  · rw [map_mul, map_mul]
    exact mul_le_mul (mul_le_mul (x2Impl h1 _) (y2 h2 _) (v.nonneg _) (p1 _).le) (z2Impl h3 _) (v.nonneg _)
      (mul_pos (p1 _) (p1 _)).le

theorem evalIffLeOne (hvImpl : IsNonarchimedean v) (φ : Fin (dim g 32) → K) (hφ : ∀ i, φ i ∈ gramEqDet v {ψ | ∃ a a' c,
    idealEqLog v D.matrixEqAeval.B (wt v D.matrixEqAeval.b D.matrixEqAeval.ξ 7) a ≤ 1 ∧ idealEqLog v D.matrixEqAeval.B (wt v D.matrixEqAeval.b D.matrixEqAeval.ξ 7) a' ≤ 1 ∧
      idealEqLog v D.matrixEqAeval.C (wt v D.matrixEqAeval.b D.matrixEqAeval.ξ 17) c ≤ 1 ∧ ψ = D.pderivDivisibility a a' c}) :
    submatrixDet v (valuationBound_9 D.Q φ) (wt v D.matrixEqAeval.b D.matrixEqAeval.ξ 32) ≤ D.matrixEqAeval.factorialBound v := by
  obtain ⟨ι, h1, h2⟩ := h.valuationIdentity_6 v evalIdentity_4 toPArithmeticAction
  have key (i) : ∃ c : _ → k, (∀ a, v (c a) ≤ 1 * D.matrixEqAeval.submoduleInProof_112 v (ι a)) ∧ φ i = ∑ a, c a • D.gen (ι a) := by
    obtain ⟨n, c, q, h3, h4⟩ := hφ i
    choose a a' c' n1 n2Impl toNNRealSubmodule e using fun l => (h3 l).1
    choose x x1 x2Impl using fun l => h2 (a l) (a' l) (c' l)
    refine ⟨fun t => ∑ l, c l * x l t, fun t => SdiffSingletonEqEraseApplyUpdateTheory.infinitePlaceLeLogHeight hvImpl _ _ (by simpa using (h1 t).le) fun l _ => ?_, ?_⟩
    · rw [map_mul]
      exact mul_le_mul (h3 l).2 (x2Impl l (n1 l) (n2Impl l) (toNNRealSubmodule l) t) (v.nonneg _) zero_le_one
    · simp only [h4, e, x1, Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
  choose c c1 c2 using key
  simpa [← c2] using h.integralIdentityLeEvalDistinct v cl re evalIdentity_4 hvImpl ι c zero_le_one c1

theorem factorialBoundPos (sp : UnivFilterCondition.ModelCondition) (valuationSubringInProof_3 : FrameGenusCondition) (hvImpl : IsNonarchimedean v) : 0 < D.matrixEqAeval.factorialBound v := by
  obtain ⟨ι, h1, h2⟩ := h.valuationIdentity_6 v evalIdentity_4 toPArithmeticAction
  obtain ⟨e, he⟩ := (submoduleEqLinearMap sp D.X h.genusImpl h.two).2 32 (by omega)
  have key (i) : ∃ c : _ → k, ∑ a, c a • D.gen (ι a) = e i := by
    refine (Submodule.mem_span_range_iff_exists_fun k).mp (Submodule.span_le.mpr ?_
      (valuationSubringInProof_3 k K D.X (h.genusImpl ▸ h.two) (BijectiveOfRealCondition.zModIff he i)))
    rintro _ ⟨a, ha, a', ha', c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := sumIdentity_405 h.p ha
    obtain ⟨a', rfl⟩ := sumIdentity_405 h.p ha'
    obtain ⟨c, rfl⟩ := sumIdentity_405 h.q hc
    obtain ⟨x, hx, -⟩ := h2 a a' c
    exact (Submodule.mem_span_range_iff_exists_fun k).mpr ⟨x, hx.symm⟩
  choose c hc using key
  obtain ⟨t, ht⟩ := (Set.finite_range fun x : _ × _ => v (c x.1 x.2) / D.matrixEqAeval.submoduleInProof_112 v (ι x.2)).bddAbove
  have h3 := h.integralIdentityLeEvalDistinct v cl re evalIdentity_4 hvImpl ι c (le_max_left 0 t) fun i a =>
    (div_le_iff₀ (h1 a)).mp ((ht ⟨(i, a), rfl⟩).trans (le_max_right _ _))
  simp only [hc] at h3
  have h4 := ((toPArithmeticAction k _ _ (valuationBound_9 D.Q e)).2 v _ fun j => (h.valuePos_27 v evalIdentity_4 (by omega) le_rfl j).le).2.2.2.2
    ((evalIdentity_4 k K D.X s D.b h.branch N 32 M D.Q _ e (by omega) h.valuationBound_2 h.normLePow (BijectiveOfRealCondition.zModIff he)).1 he.1)
    (h.valuePos_27 v evalIdentity_4 (by omega) le_rfl)
  exact pos_of_mul_pos_right (h4.trans_le h3) (by positivity)

end FramePlaceDimDimData.InjOnSubmoduleCondition

end Arithmetic.Parshin.SlopeInequality.MatrixAddRightEmbeddingData
