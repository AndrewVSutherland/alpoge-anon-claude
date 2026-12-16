import P.PadicFrobeniusMethod.WeightSupportedMatrices.ExtIffMulVecRankMulLeLeft
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SNeMass
import P.PureShimuraVarieties.HermitianSymmetricDomains.DiagonalFMembership
import P.PadicFrobeniusMethod.WeightSupportedMatrices.GrpLoc

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.Q
open Matrix Complex PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K PureShimura.L Filter Topology
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
variable {D : Dt} {s : submoduleInProof_7} {E E' : frameInProof s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : FlipCondition s.s.N ℂ} {x y : MatrixMvPolynomialCondition D.n ℝ}
  {Z : MatrixMvPolynomialCondition s.s.N ℂ} {Λ : ChevalleyGroups.LtImpl s.l}

theorem expIdentity_7 (Z : MatrixMvPolynomialCondition s.s.N ℂ) : ex s.H Z = toFunInvFun_2 (ad s.H.L ℂ Z) := by rw [ex, Ring.inverse_eq_inv', toFunInvFun_2]
theorem mulEqOne_44 (h : ad s.H.L ℂ Z ^ 3 = 0) : MvPolynomialIsHomogeneousCondition s.H.L (ex s.H Z) ∧ ex s.H Z * ex s.H (-Z) = 1 := by
  rw [expIdentity_7, expIdentity_7, matrixMapNegEq]; exact ⟨powThreeMulVecMulVec h, mulEqOne_20 h⟩
theorem powEqZero_12 (h : SubmoduleCondition s.H s.μ Λ Z) : ad s.H.L ℂ Z ^ 3 = 0 := (pow_three _).trans ((valuationLtOne s).triImpl h h h)
theorem contDiffAtGtFderiv (h : ad s.H.L ℂ Z ^ 3 = 0) (z : ℂ) : ad s.H.L ℂ (z • Z) ^ 3 = 0 := by rw [matrixMapSmulEq, smul_pow, h, smul_zero]
theorem rightNeZeroOfMulMatrixIff (h : SubmoduleCondition s.H s.μ Λ Z) (z : ℂ) : SubmoduleCondition s.H s.μ Λ (z • Z) := fun i e => h i (right_ne_zero_of_mul e)
theorem matrixIffMatrix (h : SubmoduleCondition s.H s.μ Λ Z) : SubmoduleCondition s.H s.μ ⊤ Z := fun i e => ⟨(h i e).1, trivial⟩
theorem valueNeZero_15 : ex s.H (0 : MatrixMvPolynomialCondition s.s.N ℂ) = 1 := by simp [ex, valueEqZero]
theorem matrixIff_9 : matrixInProof_9 s (ex s.H (-Z) * E) 0 x ↔ matrixInProof_9 s E Z x := by rw [matrixInProof_9, neg_zero, valueNeZero_15, Matrix.one_mul, matrixInProof_9]
theorem matrixMvPolynomial_5 : matrixInProof_9 s E 0 y ↔ y ∈ D.X ∧ (∃ S, mvPowerSeries_2 E S) ∧ mvPolynomialInProof_6 s.H.L (coeffEqF s) (coeffEqF s - E *ᵥ comapIdentity y) := by
  rw [matrixInProof_9, neg_zero, valueNeZero_15, Matrix.one_mul]; exact and_congr_right matrixIffMvPolynomial
theorem xEqY_83 (a : matrixInProof_9 s E Z x) (b : matrixInProof_9 s E Z y) : x = y := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := matrixMvPolynomial_5.1 (matrixIff_9.2 a)
  obtain ⟨k, -, v⟩ := matrixMvPolynomial_5.1 (matrixIff_9.2 b)
  have := congrArg (S *ᵥ ·) ((v.statement_eq_proof_type matrixIdentity_497.1 (h.cbImpl k) _).1 (v.intermediateFieldGt u))
  simp only [← (h.smulMulVecSubMulVecEq _ _).1, sub_sub_sub_cancel_left] at this
  rw [mulVec_sub S, h.starIdentity_2 m, h.starIdentity_2 k, show comapIdentity x - comapIdentity y = comapIdentity (x - y) from funext fun _ => (ofReal_sub _ _).symm] at this
  exact sub_eq_zero.1 (valueEqZero_298 (mvPolynomialInProof_6.wt (comapIdentity_5 (connectedComponentIn_subset _ _ k)) this))
theorem matrixInProof_249 (p : matrixInProof_9 s E 0 y) (a : Lie.IsUnitCondition s.H.L q) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q) : matrixInProof_9 s (q * E) 0 y := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := matrixMvPolynomial_5.1 p
  obtain ⟨q', e⟩ := a.1.exists_right_inv
  have k := (mvPolynomialIff_10 a.2 e).1 f
  refine matrixMvPolynomial_5.2 ⟨m, ⟨_, h.subgroupEquiv_2 a.2 e⟩, ?_⟩
  simpa only [mulVec_sub, sub_add_sub_cancel, mulVec_mulVec] using
    k.add ((k.statement_eq_proof_type matrixIdentity_497.1 (MvPolynomialIsHomogeneousCondition.cbImpl a.2 e matrixIdentity_497.1) _).2 (MvPolynomialIsHomogeneousCondition.up a.2 e u))
theorem lieEqMul (p : matrixInProof_9 s E 0 y) (p' : matrixInProof_9 s E' 0 y) : ∃ q, Lie.IsUnitCondition s.H.L q ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q ∧ E' = q * E := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := matrixMvPolynomial_5.1 p
  obtain ⟨-, ⟨S', h'⟩, u'⟩ := matrixMvPolynomial_5.1 p'
  have k : ∀ v, E' *ᵥ S *ᵥ E *ᵥ v = E' *ᵥ v := fun v => by
    rw [← sub_eq_zero, ← mulVec_sub, h'.ker, ← h.ker, mulVec_sub, h.mvPolynomialSubring, sub_self]
  have e : E' * S * (E * S') = 1 := ext_iff_mulVec.2 fun z => by simp only [← mulVec_mulVec, k, h'.mvPolynomialSubring, one_mulVec]
  have a : MvPolynomialIsHomogeneousCondition s.H.L (E' * S) := fun z => ext_iff_mulVec.2 fun v => by simp only [← mulVec_mulVec, ← h'.singleIdentity, h.as, h.mvPolynomialSubring]
  have w := a.up e u
  rw [mulVec_sub, ← mulVec_mulVec (E *ᵥ _), k] at w
  exact ⟨_, ⟨IsUnit.of_mul_eq_one _ e, a⟩, (mvPolynomialIff_10 a e).2 (by
    simpa only [sub_sub_sub_cancel_right] using u'.intermediateFieldGt ((u'.statement_eq_proof_type matrixIdentity_497.1 (h'.cbImpl m) _).2
      ((w.statement_eq_proof_type (a.cbImpl e matrixIdentity_497.1) (h'.cbImpl m) _).1 w))), ext_iff_mulVec.2 fun v =>
        (k v).symm.trans ((mulVec_mulVec _ _ _).trans (mulVec_mulVec _ _ _))⟩
theorem matrixSingle_2 {d α} (h : DenEqvCondition D D d α) : MvPolynomialIsHomogeneousCondition D.L (idealEqFinrank α) ∧ ∀ y, comapIdentity (algebraicIndependentEqZero α y) = idealEqFinrank α *ᵥ comapIdentity y := by
  rw [← show (matrixInProof_4 α).map ofReal = idealEqFinrank α from Matrix.ext fun i j => ofReal_ratCast _]
  exact ⟨(AdelicGaloisAction.Ab.ofRealInProof_3 ⟨isUnit_det_of_right_inverse (B := matrixInProof_4 α⁻¹) (by rw [← mulIdentity_4, mulEqOne_3 h, matrixEqOne]), matrixIdentity_14 h.2.1⟩).2,
    comapIdentityEqOfReal _⟩
theorem matrixInProof_273 {d α} (p : matrixInProof_9 s E 0 y) (k : DenEqvCondition D D d α) (e : E' * idealEqFinrank α = E) : matrixInProof_9 s E' 0 (algebraicIndependentEqZero α y) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := matrixMvPolynomial_5.1 p
  obtain ⟨a, b⟩ := matrixSingle_2 k
  have i : idealEqFinrank α * idealEqFinrank α⁻¹ = 1 := by rw [← K.castEqMatrix, mulEqOne_3 k, K.singleIdentity_4]
  have o : Function.Surjective (idealEqFinrank α).mulVec := fun v => ⟨idealEqFinrank α⁻¹ *ᵥ v, by rw [mulVec_mulVec, i, one_mulVec]⟩
  have g : ∀ v, E' *ᵥ idealEqFinrank α *ᵥ v = E *ᵥ v := fun v => by rw [mulVec_mulVec, e]
  refine matrixMvPolynomial_5.2 ⟨k.2.1.2 y m, ⟨idealEqFinrank α * S, fun z => by rw [← mulVec_mulVec, g, h.mvPolynomialSubring], o.forall₂.2 fun c v => by
    rw [← a.colIdentity, g, g, g, h.singleIdentity], o.forall.2 fun c z => by rw [← mulVec_mulVec, ← mulVec_mulVec, ← a.colIdentity, g, h.as],
    o.forall.2 fun v => ?_⟩, by rwa [b, g]⟩
  have t : ∀ x, D.ofRealIdentity_2 (algebraicIndependentEqZero α x) *ᵥ idealEqFinrank α *ᵥ v = 0 ↔ D.ofRealIdentity_2 x *ᵥ v = 0 := fun x => by
    rw [Dt.ofRealIdentity_2, b, ← a.colIdentity]
    exact map_eq_zero_iff (idealEqFinrank α).mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ i))
  rw [g, h.ker]
  exact ⟨fun c x n => by
    rw [← adjoinIff x, ← mulEqOne_3 k, mulIdentity_6, t]; exact c _ ((addIff k).2.1.2 x n), fun c x n => (t x).1 (c _ (k.2.1.2 x n))⟩

theorem memConnectedComponentInMem (fixedFieldMemIcc : N.NumberFieldSubmoduleCondition) (subringInProof_26 : MonodromyFramework.BasisDifferentiableCondition) : MatrixLieCondition_2 := fun D s E y p => by
  refine ⟨fun x a => xEqY_83 a p, fun q => matrixInProof_249 p, fun E' => lieEqMul p, fun d α E' => matrixInProof_273 p, fun Z h3 => ?_⟩
  obtain ⟨m, ⟨S, h⟩, u⟩ := matrixMvPolynomial_5.1 p
  obtain ⟨Φ, f1, -, f2⟩ := fixedFieldMemIcc D _ (mem_connectedComponentIn D.mem) y m
  have analyticAtGtPolynomial : AnalyticAt ℂ (fun (z : ℂ) i j => lift E S (ex s.H (z • Z)) i j) 0 := analyticAt_pi_iff.2 fun i =>
    analyticAt_pi_iff.2 fun j => by
      simp only [lift, ex, matrixMapSmulEq, smul_pow, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
  have g0Impl : lift E S (ex s.H ((0 : ℂ) • Z)) = 1 := by rw [zero_smul, valueNeZero_15, liftEqOne]
  have ev : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ x, matrixInProof_9 s E (z • Z) x ∧ D.co D.y₀ x = Φ (lift E S (ex s.H (z • Z))) :=
    (analyticAtGtPolynomial.continuousAt.tendsto.eventually ((congrArg 𝓝 g0Impl).le (f2 _ univ_mem))).mono fun z k => by
      obtain ⟨a, e⟩ := mulEqOne_44 (contDiffAtGtFderiv h3 z)
      obtain ⟨x, -, b, c⟩ := k ⟨isUnit_det_of_right_inverse (h.liftIdentity_2.trans (by rw [e, liftEqOne])), h.liftInProof_20 a⟩
      exact ⟨x, (h.expOfReal u m a e).2 b, c⟩
  refine ⟨ev.choice.imp fun w k => ⟨h3, k.mono fun z => And.left⟩, fun w k => ?_⟩
  have a : AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0 := (f1.comp_of_eq analyticAtGtPolynomial g0Impl).congr ((ev.and k.2).mono
    fun z ⟨⟨x, b, c⟩, d⟩ => (xEqY_83 b d ▸ c :).symm)
  obtain ⟨c, -⟩ := subringInProof_26 D
  obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e : ∀ x ∈ D.X, l (D.co D.y₀ x) = c.cd x := fun x n =>
    (congrArg l (c.bij.2 x n).2.2.symm).trans (LinearMap.congr_fun hl _)
  obtain rfl : w 0 = y := xEqY_83 (zero_smul ℂ Z ▸ k.2.self_of_nhds) p
  have b : AnalyticAt ℝ w 0 := ((c.analyticAtGtPolynomial.1 _ (c.bij.2 _ m).1).comp_of_eq
    (((LinearMap.toContinuousLinearMap l).analyticAt _).comp a).restrictScalars (e _ m)).congr
      (k.2.mono fun z n => (congrArg c.pt (e _ n.1)).trans (c.bij.2 _ n.1).2.1)
  exact ⟨a, by simpa only [sub_zero] using b.differentiableAt.isBigO_sub⟩

def AddSubmonoidSubmoduleCarrier {N : ℕ} {ι : Type} (F : MatrixMvPolynomialCondition N ℂ → ι → ℂ) : Prop := ∀ i, (F · i) ∈ (MvPolynomial.aeval (R := ℂ) fun j (Z : MatrixMvPolynomialCondition N ℂ) => Z j).range
section
variable {N : ℕ} {ι κ : Type} {F G : MatrixMvPolynomialCondition N ℂ → ι → ℂ}
theorem AddSubmonoidSubmoduleCarrier.ev (h : AddSubmonoidSubmoduleCarrier F) (i : ι) : ∃ P, ∀ Z, MvPolynomial.eval Z P = F Z i := (h i).imp fun P e Z =>
  (MvPolynomial.comp_aeval_apply (fun j (Z : MatrixMvPolynomialCondition N ℂ) => Z j) (Pi.evalAlgHom ℂ _ Z) P).symm.trans (congrFun e Z)
theorem AddSubmonoidSubmoduleCarrier.const (v : ι → ℂ) : AddSubmonoidSubmoduleCarrier fun _ : MatrixMvPolynomialCondition N ℂ => v := fun i => Subalgebra.algebraMap_mem _ (v i)
theorem AddSubmonoidSubmoduleCarrier.idImpl : AddSubmonoidSubmoduleCarrier fun Z : MatrixMvPolynomialCondition N ℂ => Z := fun i => ⟨.X i, MvPolynomial.aeval_X _ i⟩
theorem AddSubmonoidSubmoduleCarrier.add (h : AddSubmonoidSubmoduleCarrier F) (k : AddSubmonoidSubmoduleCarrier G) : AddSubmonoidSubmoduleCarrier fun Z => F Z + G Z := fun i => add_mem (h i) (k i)
theorem AddSubmonoidSubmoduleCarrier.intermediateFieldGt (h : AddSubmonoidSubmoduleCarrier F) (k : AddSubmonoidSubmoduleCarrier G) : AddSubmonoidSubmoduleCarrier fun Z => F Z - G Z := fun i => sub_mem (h i) (k i)
theorem AddSubmonoidSubmoduleCarrier.smul (h : AddSubmonoidSubmoduleCarrier F) (c : ℂ) : AddSubmonoidSubmoduleCarrier fun Z => c • F Z := fun i => Subalgebra.smul_mem _ (h i) c
theorem AddSubmonoidSubmoduleCarrier.valuationStrictBound [Fintype ι] {M : MatrixMvPolynomialCondition N ℂ → Matrix κ ι ℂ} (k : ∀ a, AddSubmonoidSubmoduleCarrier (M · a)) (h : AddSubmonoidSubmoduleCarrier F) : AddSubmonoidSubmoduleCarrier fun Z => M Z *ᵥ F Z := fun a =>
  (congrArg (· ∈ _) (funext fun Z => Finset.sum_apply Z _ _)).mp (sum_mem fun i _ => mul_mem (k a i) (h i))
theorem AddSubmonoidSubmoduleCarrier.natDegreeNeEval [Fintype ι] (h : AddSubmonoidSubmoduleCarrier F) (M : Matrix κ ι ℂ) : AddSubmonoidSubmoduleCarrier fun Z => M *ᵥ F Z := .valuationStrictBound (fun a => .const (M a)) h
theorem AddSubmonoidSubmoduleCarrier.ex {F G : MatrixMvPolynomialCondition N ℂ → MatrixMvPolynomialCondition s.s.N ℂ} (h : AddSubmonoidSubmoduleCarrier F) (k : AddSubmonoidSubmoduleCarrier G) : AddSubmonoidSubmoduleCarrier fun Z => ex s.H (F Z) *ᵥ G Z := by
  have a : ∀ a, AddSubmonoidSubmoduleCarrier fun Z => ad s.H.L ℂ (F Z) a := fun a b => (congrArg (· ∈ _) (funext fun Z => (dotProduct_comm _ _).trans
    (sumIdentity_18 (F Z) a b).symm)).mp (h.natDegreeNeEval (of fun (_ : Unit) c => (s.H.L.c c a b : ℂ)) ())
  simpa only [PadicFrobenius.ex, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec] using
    (k.add (.valuationStrictBound a k)).add ((AddSubmonoidSubmoduleCarrier.valuationStrictBound a (.valuationStrictBound a k)).smul _)
theorem AddSubmonoidSubmoduleCarrier.lift {F : MatrixMvPolynomialCondition N ℂ → MatrixMvPolynomialCondition s.s.N ℂ} {G : MatrixMvPolynomialCondition N ℂ → MatrixMvPolynomialCondition D.n ℂ} (h : AddSubmonoidSubmoduleCarrier F) (k : AddSubmonoidSubmoduleCarrier G) :
    AddSubmonoidSubmoduleCarrier fun Z => lift E S (PadicFrobenius.ex s.H (F Z)) *ᵥ G Z := by
  simpa only [mvPolynomialEqF] using ((h.ex (k.natDegreeNeEval E)).natDegreeNeEval S).add (k.intermediateFieldGt ((k.natDegreeNeEval E).natDegreeNeEval S))
end
theorem proj {V : CoeffConstantZeroCondition D.n} (o : D.SubSubmoduleCondition V y) : ∃ π : FlipCondition D.n ℝ, (∀ w, π *ᵥ w = 0 ↔ w ∈ submoduleInProof_2 V) ∧
    ∀ t, (∀ z ∈ submoduleInProof_2 V, ad D.L ℝ t *ᵥ z ∈ submoduleInProof_2 V) → Commute (π.map ofReal) (ad D.L ℂ (comapIdentity t)) := by
  obtain ⟨N, v, p⟩ := existsCastEqZeroSubmoduleMembership o
  have P : H.OfRealHomEqCoeDiagonalMulVecSingleTheory.diagonalFMembership D (submoduleInProof_2 V) N _ := ⟨AdelicGaloisAction.LeAddOneMapMonoTheory.valuationEqOne_3 p, fun a _ m => AdelicGaloisAction.LeAddOneMapMonoTheory.subInProof_7 p a m, wEqZero_2 o⟩
  refine ⟨(N : ℝ) • 1 - _, fun w => ?_, fun t k => (congrArg (Commute _) (comapIdentityEqOfRealHom t)).mpr
    ((((Commute.one_left _).smul_left _).sub_left (P.comapIffValuation_2 k)).map ofRealHom.mapMatrix)⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  exact ⟨fun e => ((submoduleInProof_2 V).smul_mem_iff (AdelicGaloisAction.LeAddOneMapMonoTheory.valuationBound_7 p).ne').1 (e ▸ P.mem w), fun m => (P.aevalEqU m).symm⟩

theorem vIdentity_3 (p : matrixInProof_9 s E 0 y) : ∃ g : MatrixMvPolynomialCondition s.s.N ℂ → FlipCondition D.n ℂ, (∀ (c : ℂ) F, AddSubmonoidSubmoduleCarrier F → AddSubmonoidSubmoduleCarrier fun Z => g (c • Z) *ᵥ F Z) ∧
    ∀ Z x, SubmoduleCondition s.H s.μ ⊤ Z → matrixInProof_9 s E Z x → (∀ v, g Z *ᵥ g (-Z) *ᵥ v = v ∧ g (-Z) *ᵥ g Z *ᵥ v = v ∧
      (mvPolynomialInProof_6 D.L (comapIdentity x) v ↔ mvPolynomialInProof_6 D.L (comapIdentity y) (g (-Z) *ᵥ v))) ∧ mvPolynomialInProof_6 D.L (comapIdentity x) (comapIdentity x - g Z *ᵥ comapIdentity y) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := matrixMvPolynomial_5.1 p
  refine ⟨fun Z => lift E S (ex s.H Z), fun c F => (AddSubmonoidSubmoduleCarrier.idImpl.smul c).lift, fun Z x l k => ?_⟩
  obtain ⟨a, e⟩ := mulEqOne_44 (powEqZero_12 l)
  have b := ((h.expOfReal u m a e).1 k).2
  rw [comapIdentityIdentity_2] at b
  have e1 := h.liftIdentity_2.trans ((congrArg _ e).trans liftEqOne)
  have e2 := mul_eq_one_comm.1 e1
  have g := h.liftInProof_20 a
  refine ⟨fun v => ⟨by rw [mulVec_mulVec, e1, one_mulVec], by rw [mulVec_mulVec, e2, one_mulVec], (mvPolynomialInProof_6.statement_eq_proof_type
    (comapIdentity_5 (connectedComponentIn_subset _ _ k.1)) (g.cbImpl e1 (comapIdentity_5 (connectedComponentIn_subset _ _ m))) b v).trans
      ⟨fun c => ?_, fun c => ?_⟩⟩, b⟩
  · have := (g.fderivIdentity e1).up e2 c
    rwa [mulVec_mulVec (comapIdentity y), e2, one_mulVec] at this
  · have := g.up e1 c
    rwa [mulVec_mulVec v, e1, one_mulVec] at this
theorem evalIdentity_58 : MvPolynomialMatrixCondition_12 := fun D s E y p V y₁ o => by
  obtain ⟨π, p1, p2⟩ := proj o
  obtain ⟨g, evalIdentity_4, t⟩ := vIdentity_3 p
  have p3Impl := evalIdentity_4 1
  have primrecGtPair := evalIdentity_4 (-1)
  simp only [neg_smul, one_smul] at p3Impl primrecGtPair
  have cs : ∀ x, comapIdentity (π *ᵥ (x - y₁)) = π.map ofReal *ᵥ (comapIdentity x - comapIdentity y₁) := fun x =>
    (comapIdentityEqOfReal _ _).trans (congrArg _ (funext fun _ => ofReal_sub _ _))
  have mvPolynomialIff : ∀ x ∈ D.submoduleSubmodule V y₁, ∀ v, mvPolynomialInProof_6 D.L (comapIdentity x) v → mvPolynomialInProof_6 D.L (comapIdentity x) (π.map ofReal *ᵥ v) := fun x n v c => by
    have := (p2 x (wMembership (subAddCancelAddMulVec o n).2.2)).smul_right I
    rw [mvPolynomialInProof_6, mulVec_mulVec, noncommRing, homogeneousComponentEqBind, ← (((this.mul_right this).sub_right this).smul_right _).eq, ← mulVec_mulVec]
    exact congrArg _ c
  generalize π.map ofReal = ϖ at cs mvPolynomialIff
  refine ⟨{P | ∀ Z x, SubmoduleCondition s.H s.μ ⊤ Z → matrixInProof_9 s E Z x → x ∈ D.submoduleSubmodule V y₁ → MvPolynomial.eval Z P = 0}, fun Z x l k =>
    ⟨fun n P a => a Z x l k n, fun a => ⟨k.1, (p1 _).1 (valueEqZero_298 (mvPolynomialInProof_6.wt (comapIdentity_5 (connectedComponentIn_subset _ _ k.1)) ?_))⟩⟩⟩
  have us : ∀ F, AddSubmonoidSubmoduleCarrier F → (∀ Z x, SubmoduleCondition s.H s.μ ⊤ Z → matrixInProof_9 s E Z x → x ∈ D.submoduleSubmodule V y₁ → mvPolynomialInProof_6 D.L (comapIdentity x) (F Z)) → mvPolynomialInProof_6 D.L (comapIdentity x) (F Z) :=
    fun F f b => ((t Z x l k).1 _).2.2.2 (sub_eq_zero.1 (funext fun i => by
      obtain ⟨P, e⟩ := (((primrecGtPair F f).natDegreeNeEval (noncommRing (homogeneousComponentEqBind D.L (comapIdentity y)))).intermediateFieldGt (primrecGtPair F f)).ev i
      exact (e Z).symm.trans (a P fun Z x l k n => (e Z).trans (congrFun (sub_eq_zero.2
        (((t Z x l k).1 _).2.2.1 (b Z x l k n))) i))))
  have u1 := us _ (((p3Impl _ (.const (comapIdentity y))).intermediateFieldGt (.const (comapIdentity y₁))).natDegreeNeEval ϖ) fun Z x l k n => by
    have := mvPolynomialInProof_6.intermediateFieldGt (v := comapIdentity (π *ᵥ (x - y₁))) (by rw [(p1 _).2 n.2]; exact mulVec_zero _) (mvPolynomialIff x n _ (t Z x l k).2)
    rwa [cs, ← mulVec_sub, sub_sub_sub_cancel_left] at this
  have primrecGtUnpair := us _ ((p3Impl _ (.const (g (-Z) *ᵥ (comapIdentity x - g Z *ᵥ comapIdentity y)))).natDegreeNeEval ϖ) fun Z' x' l' k' n => mvPolynomialIff x' n _
    (((t Z' x' l' k').1 _).2.2.2 (by rw [((t Z' x' l' k').1 _).2.1]; exact ((t Z x l k).1 _).2.2.1 (t Z x l k).2))
  have wittVector := primrecGtUnpair.add u1
  rwa [((t Z x l k).1 _).1, ← mulVec_add, sub_add_sub_cancel, ← cs] at wittVector

theorem ballEval (ln : MatrixLieCondition_2) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) : PolynomialMvPowerSeriesCondition := fun D s E y p Λ M U y₀ o g => by
  classical
  have k := fun γ : D.subMembership M => mulVecLinArithmeticAction D D _ U y₀ (subsemiringDep_5 (subMembershipAddIff γ.2)) o
  simp only [show ∀ γ : memPts D.n, (matrixInProof_4 (algebraMapIffMul γ)).mulVec = arithmeticAction γ from fun γ => funext (arithmeticActionMulIdentity γ)] at k
  choose T hT using fun γ : D.subMembership M => evalIdentity_58 D s E y p _ _ (k γ).1
  obtain ⟨A, a1, a2⟩ : ∃ A : MatrixMvPolynomialCondition s.s.N ℂ →ₗ[ℂ] MatrixMvPolynomialCondition s.s.N ℂ, (∀ v, SubmoduleCondition s.H s.μ Λ (A v)) ∧ ∀ v, SubmoduleCondition s.H s.μ Λ v → A v = v :=
    ⟨(diagonal fun i => if s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ then 1 else 0).mulVecLin, fun v i e => by_contra fun n =>
      e ((mulVec_diagonal _ _ i).trans (by rw [if_neg n, zero_mul])), fun v l => funext fun i =>
        (mulVec_diagonal _ _ i).trans (by
          split_ifs with n
          exacts [one_mul _, (zero_mul _).trans (by_contra fun e => n (l i (Ne.symm e)))])⟩
  have : Countable (FlipCondition D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (memPts D.n) := Units.val_injective.countable
  have analyticAtGtPolynomial := fun (c : ℂ) => AnalyticOnNhd.eval_linearMap (c • A)
  obtain ⟨⟨γ, n⟩, v, hvImpl⟩ := nonempty_interior_of_iUnion_of_closed (f := fun a : D.subMembership M × ℕ => ⋂ P ∈ T a.1,
    {v | MvPolynomial.eval (((1 / ((a.2 : ℂ) + 1)) • A) v) P = 0}) (fun a => isClosed_biInter fun P _ =>
      isClosed_eq (analyticAtGtPolynomial _ P).continuous continuous_const) (Set.eq_univ_of_forall fun v => by
      obtain ⟨w, l⟩ := ((ln D s E y p).2.2.2.2 _ (powEqZero_12 (a1 v))).1
      obtain ⟨n, b, γ, c, x, d, e⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (l.2.and (g _ w (a1 v) l))).exists
      exact Set.mem_iUnion.2 ⟨(⟨γ, c⟩, n), Set.mem_iInter₂.2 ((hT ⟨γ, c⟩ _ _ (matrixIffMatrix (rightNeZeroOfMulMatrixIff (a1 v) _)) b).1
        ((k ⟨γ, c⟩).2.1.le ⟨x, d, e.symm⟩))⟩)
  refine ⟨γ, γ.2, fun x ⟨Z, l, b⟩ => (k γ).2.1.ge ((hT γ Z x (matrixIffMatrix l) b).2 fun P a => ?_)⟩
  have := congrFun ((analyticAtGtPolynomial _ P).eq_of_eventuallyEq analyticOnNhd_const (Eventually.mono (mem_interior_iff_mem_nhds.1 hvImpl)
    fun v c => Set.mem_iInter₂.1 c P a)) (((n : ℂ) + 1) • Z)
  rwa [LinearMap.smul_apply, map_smul, a2 Z l, one_div, inv_smul_smul₀ n.cast_add_one_ne_zero] at this

theorem oneLeValuation (a : DerivationSubmoduleDiagonalCondition s.H Λ q) (u : IsUnit (renameEqCoeff s.H s.μ q)) (p : matrixInProof_9 s (q * E) 0 x) : x ∈ dualNumber s Λ E := by
  obtain ⟨Z, ⟨l, f⟩, -⟩ := (valuationLtOne s).factorialBound a u
  have b := addMemIsUnitNonsingInvIff a ((valuationLtOne s).submoduleIsUnitIffIsUnitDet l)
  have := matrixInProof_249 p (isAlgebraicValuation b).1 (insertDistinct f (analyticAtGtDet b))
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet a), inv_eq_right_inv (mulEqOne_44 (powEqZero_12 l)).2]
    at this
  exact ⟨Z, l, matrixIff_9.1 this⟩
theorem isUnitInProof_45 {A : Type} [TopologicalSpace A] {a : A} {g : A → FlipCondition s.s.N ℂ} {B : Set A} (c : ContinuousWithinAt g B a)
    (u : IsUnit (renameEqCoeff s.H s.μ (g a))) : ∀ᶠ z in 𝓝[B] a, IsUnit (renameEqCoeff s.H s.μ (g z)) :=
  (((show Continuous fun g : FlipCondition s.s.N ℂ => (renameEqCoeff s.H s.μ g).det by unfold renameEqCoeff; fun_prop).continuousAt.comp_continuousWithinAt
    c).eventually_ne ((isUnit_iff_isUnit_det _).1 u).ne_zero).mono fun _ h => (isUnit_iff_isUnit_det _).2 h.isUnit
theorem continuousInProof_26 : Continuous fun Z : MatrixMvPolynomialCondition s.s.N ℂ => ex s.H Z := by
  have : Continuous (ad s.H.L ℂ) := (matrixInProof_14 s.H.L ℂ).continuous_of_finiteDimensional
  unfold ex; fun_prop
theorem subalgebraInProof_154 (a : DerivationSubmoduleDiagonalCondition s.H Λ q) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q) : subalgebraInProof_8 s Λ (q * E) (dualNumber s Λ E) := fun Z w l k =>
  (k.2.and (nhdsWithin_univ (0 : ℂ) ▸ isUnitInProof_45 (g := fun z : ℂ => ex s.H (-(z • Z)) * q)
    ((continuousInProof_26.comp (by fun_prop)).mul continuous_const).continuousWithinAt (by
      simpa only [zero_smul, neg_zero, valueNeZero_15, one_mul] using (valuationLtOne s).isUnitInProof_14 a f))).mono fun z b =>
    oneLeValuation (addMemIsUnitNonsingInvIff ((valuationLtOne s).submoduleIsUnitIffIsUnitDet (neg_smul z Z ▸ rightNeZeroOfMulMatrixIff l (-z))) a) b.2 (by rw [Matrix.mul_assoc]; exact matrixIff_9.2 b.1)
theorem submonoidAddMem {A : Subring ℂ} (h : q ∈ ChevalleyGroups.G s.H Λ A) : DerivationSubmoduleDiagonalCondition s.H Λ q := by
  have one : DerivationSubmoduleDiagonalCondition s.H Λ (1 : FlipCondition s.s.N ℂ) := isUnitOneDiagonal
  let M : Submonoid (FlipCondition s.s.N ℂ) := ⟨⟨{g | submoduleAddSubmonoid s.H Λ g}, fun a b => submoduleAddSubmonoid.mul a b fun _ s _ t => Λ.add_mem s t⟩, one.2⟩
  refine ⟨(intermediateFieldIff s.hH.1 ℂ).lieInProof_4 h, (sup_le (ChevalleyGroups.maxBound fun _ _ _ _ => diagonalInProof_2 Λ.zero_mem _) (ChevalleyGroups.monotoneLe fun i _ b _ _ => ?_) : _ ≤ M) h⟩
  have k : submoduleAddSubmonoid s.H Λ (ad s.H.L ℂ (Pi.single i 1)) := submoduleInProof_32.ad fun j e => by
    obtain rfl : j = i := by_contra fun c => e (Pi.single_eq_of_ne c _)
    exact b
  exact (submoduleAddSubmonoid.add one.2 (k.smul _)).add (submoduleAddSubmonoid.smul (M.pow_mem k 2) _)
theorem subalgebraInProof_120 : SubalgebraFrameCondition := fun _ _ _ _ _ _ _ h => subalgebraInProof_154 (submonoidAddMem h)

end PureShimura.PowerSeriesExpansions.Q
