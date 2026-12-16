import P.PureShimuraVarieties.GaloisActionOnPoints.FderivAnalyticAt
import P.PureShimuraVarieties.GaloisActionOnPoints.VanishingIdealEqIdeal
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.PureShimuraVarieties.GaloisActionOnPoints.GrindMatchScalars
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.S
open Matrix Complex Filter Topology MvPolynomial
open AutomorphicForms (adjoinEqA)
open AutomorphicForms.P (E subalgebraInProof_6 chartMulIdentity chartImpl mulEqArithmeticAction arithmeticActionMembership mvPolynomialEqSum)
variable {D : Dt} (K : HasDerivAtCondition D) {x y : MatrixMvPolynomialCondition D.n ℝ} {f : DerivationMatrixCondition D} {k m r : ℕ} {S : Set (MatrixMvPolynomialCondition D.n ℝ)} {s : ℂ}

theorem starIdentity_12 : D.natDegreeNeEval_2 D.y₀ = K.B.map star * K.A.map star ∧ K.A.map star * K.B.map star = 1 := by
  refine ⟨Eq.trans ?_ ((congrArg (·.map (starRingEnd ℂ)) K.differentiableOnIdentity.2.symm).trans Matrix.map_mul),
    (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans
      ((congrArg (·.map (starRingEnd ℂ)) K.differentiableOnIdentity.1).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
  rw [Dt.natDegreeNeEval_2, Dt.pm, N.AddEqOfEqSubTransposePowTheory.comapIdentityEqOfRealHom_2, show (ad D.L ℝ D.y₀).map ofReal ^ 2 = (ad D.L ℝ D.y₀ ^ 2).map ofReal from
    (map_pow ofRealHom.mapMatrix _ 2).symm]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_mul,
    map_sub, conj_I, conj_ofReal, map_inv₀, map_ofNat]
  ring
def addSubgroupLam (S : Set (MatrixMvPolynomialCondition D.n ℝ)) : Set (ℂ × (Fin K.N → ℂ)) := {0}ᶜ ×ˢ (K.cd '' S)
theorem submoduleInProof_117 : submoduleInProof_28 D D.X := fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem prodMemNhdsIsOpenNeMem (h : submoduleInProof_28 D S) (hx : x ∈ S) (s0 : s ≠ 0) : addSubgroupLam K S ∈ 𝓝 (s, K.cd x) := prod_mem_nhds (isOpen_ne.mem_nhds s0)
  ((((Ab.tendstoInProof K.toMatrixIsOpenConvexIsConnectedData (h x hx).1).eventually (h x hx).2).and (K.op.1.eventually_mem (K.bij.2 x (h x hx).1).1)).mono
    fun v a => ⟨_, a.1, (K.bij.1 v a.2).2⟩)
def subringIdentity (L : Matrix (Fin K.N) (Fin D.n) ℂ) (q : ℂ × (Fin K.N → ℂ)) : ℂ := q.1⁻¹ * (L * K.starIdentity_3 q).det
def aevalIdentityEqArithmeticAction (Q : addSubmonoidInProof D.n r) (k m : ℕ) (σ : ℂ →+* ℂ) (h : FlipCondition D.n ℂ) (θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (G : MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℂ)
    (ω : Matrix (Fin K.N) (Fin D.n) ℂ → ℂ) (q : ℂ × (Fin K.N → ℂ)) : Prop :=
  EvenAevalIdentityValuationData Q D.L.c (K.B.map star) k σ (fun i => K.hat k (θ · i) q) (of fun i j => K.hat (k * m) (G · i j) q)
    (fun l i => natDegreeBound K.V (0, h *ᵥ Pi.single l 1) (K.hat k (θ · i)) q)
    (fun l i j => natDegreeBound K.V (0, h *ᵥ Pi.single l 1) (K.hat (k * m) (G · i j)) q) ω
theorem singleIdentity_116 (mvPolynomialEqEval_2 : ModelHeightCondition) (z : MatrixMvPolynomialCondition D.n ℂ) : K.derivationMvPolynomial k z f y = ∑ l, z l * K.derivationMvPolynomial k (Pi.single l 1) f y :=
  (congrArg ((fderiv ℂ (K.hat k f) (1, K.cd y)).toLinearMap ∘ₗ ((mvPolynomialEqEval_2 D K).2.1 (1, K.cd y)).1.mk' ∘ₗ LinearMap.inr ℂ ℂ _)
    (pi_eq_sum_univ' z)).trans (by simp only [map_sum, map_smul]; rfl)

section
variable (hy : y ∈ D.X)
include hy
theorem powIdentity_125 : K.hat k f (s, K.cd y) = s ^ k * f y := congrArg (s ^ k * f ·) (K.bij.2 y hy).2.1
theorem powIdentity_188 (G : MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℂ) : (of fun i j => K.hat k (G · i j) (s, K.cd y)) = s ^ k • G y :=
  Matrix.ext fun i j => powIdentity_125 K (f := (G · i j)) hy
theorem reindexEqFromCols : K.starIdentity_3 (s, K.cd y) = E D y * K.B.map star := congrArg (D.e2 · * K.B.map star) (K.bij.2 y hy).2.2
theorem analyticAtInProof_3 (h : AnalyticAtCondition_2 D f y) : AnalyticAt ℂ (K.hat k f) (s, K.cd y) :=
  (analyticAt_fst.pow k).mul (((Ab.analyticAtIff K.toMatrixIsOpenConvexIsConnectedData hy).1 h).comp_of_eq analyticAt_snd rfl)
theorem inrIdentity_5 (mvPolynomialEqEval_2 : ModelHeightCondition) (h : AnalyticAtCondition_2 D f y) (z : ℂ × MatrixMvPolynomialCondition D.n ℂ) :
    natDegreeBound K.V z (K.hat k f) (s, K.cd y) = s ^ k * (k * z.1 * f y + K.derivationMvPolynomial k z.2 f y) :=
  (((((mvPolynomialEqEval_2 D K).2.2.2.2 y hy).2 s).2 k f).2 h z).self_of_nhds.trans (powIdentity_125 K hy)
theorem evalIdentity_29 (mvPolynomialEqEval_2 : ModelHeightCondition) (h : AnalyticAtCondition_2 D f y) (g : FlipCondition D.n ℂ) :
    natDegreeBound K.V (1, g *ᵥ 0) (K.hat k f) (s, K.cd y) = k * K.hat k f (s, K.cd y) := by
  rw [inrIdentity_5 K hy mvPolynomialEqEval_2 h, powIdentity_125 K hy, singleIdentity_116 K mvPolynomialEqEval_2]
  simp [mul_left_comm]
theorem castGtIdentity_16 (cn : AutomorphicForms.BasisAevalIdentityCondition) (it : DifferentiableAnalyticOnNhdCondition) (mvPolynomialEqEval_2 : ModelHeightCondition) (ofRealIdentity : ToRCondition) {γ : memPts D.n} (a : ArithmeticActionCondition_2 D.L D.y₀ γ) {ι : Type} [Fintype ι]
    {u : ι → DerivationMatrixCondition D} {c : ι → ℂ} (hf : f ∈ D.castGtDet) (hu : ∀ i, u i ∈ D.castGtDet)
    (e : ∀ x ∈ D.X, f (arithmeticAction γ x) = D.castGt (adjoinEqA D γ) x ^ k * ∑ i, c i * u i x) (G : FlipCondition D.n ℂ) (b : Fin D.n) :
    ∑ l, (D.castGt (adjoinEqA D γ) y ^ m • (adjoinEqA D γ * G)) l b * K.derivationMvPolynomial k (Pi.single l 1) f (arithmeticAction γ y) =
      D.castGt (adjoinEqA D γ) y ^ (m + k) * ∑ i, c i * ∑ l, G l b * K.derivationMvPolynomial k (Pi.single l 1) (u i) y := by
  have t := fun x hx => ofRealIdentity D K _ (mulEqArithmeticAction a).1 x hx _ ((mulEqArithmeticAction a).2.2 x hx)
  have n := fun x hx => pow_ne_zero k (AutomorphicForms.P.valuationSubringValuation (y := x) cn a hx).1
  have q : K.derivationMvPolynomial k (G · b) (isHomogeneousEqEval_3 D (adjoinEqA D γ) k f) y = ∑ i, c i * K.derivationMvPolynomial k (G · b) (u i) y :=
    sumMemSubmodule (fun i => analyticAtInProof_3 K hy ((it D _).1.1 (hu i).1 y hy)) (Eventually.mono (prodMemNhdsIsOpenNeMem K submoduleInProof_117 hy one_ne_zero) (by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      simp only [powIdentity_125 K hx, isHomogeneousEqEval_3, (t x hx).1, e x hx, mul_div_cancel_left₀ _ (n x hx), Finset.mul_sum _ _ (s ^ k),
        mul_left_comm (s ^ k)])) _
  rw [((t y hy).2.2.2 k f ((it D _).1.1 hf.1 _ (arithmeticActionMembership a hy))).2, isHomogeneousEqEval_3, (t y hy).1, div_eq_iff (n y hy), singleIdentity_116 K mvPolynomialEqEval_2] at q
  simp only [singleIdentity_116 K mvPolynomialEqEval_2 (G · b)] at q
  rw [pow_add, mul_assoc, mul_comm (_ ^ k), ← q, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
variable (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition)
include ch auImpl
theorem starIdentity_3 : D.natDegreeNeEval_2 y * (E D y * K.B.map star) = E D y * K.B.map star ∧
    E D y * K.B.map star * (K.A.map star * D.natDegreeNeEval_2 y) = D.natDegreeNeEval_2 y ∧ K.A.map star * (E D y * K.B.map star) = 1 := by
  obtain ⟨p, q⟩ := starIdentity_12 K
  have b : D.natDegreeNeEval_2 D.y₀ * K.B.map star = K.B.map star := by rw [p, Matrix.mul_assoc, q, Matrix.mul_one]
  have a : K.A.map star * D.natDegreeNeEval_2 D.y₀ = K.A.map star := by rw [p, ← Matrix.mul_assoc, q, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← b, ← Matrix.mul_assoc (E D y), ← Matrix.mul_assoc, (chartMulIdentity ch auImpl hy).a]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K.B.map star), ← p, AutomorphicForms.P.natDegreeEqEval ch auImpl hy,
      mul_nonsing_inv_cancel_left _ _ (chartMulIdentity ch auImpl hy).u]
  · rw [← a, Matrix.mul_assoc, ← Matrix.mul_assoc (D.natDegreeNeEval_2 _), (chartImpl ch auImpl hy).2.2, b, q]
theorem vEqZero {G : FlipCondition D.n ℂ} (h : (1 - D.natDegreeNeEval_2 y) * G * D.natDegreeNeEval_2 D.y₀ = 0) :
    G * K.B.map star = E D y * K.B.map star * (K.A.map star * G * K.B.map star) := by
  have e := congrArg (· * K.B.map star) h
  simp only [(starIdentity_12 K).1, Matrix.mul_assoc, (starIdentity_12 K).2, Matrix.mul_one, Matrix.zero_mul, Matrix.sub_mul, Matrix.one_mul,
    sub_eq_zero] at e
  rw [Matrix.mul_assoc (K.A.map star), e, ← Matrix.mul_assoc (K.A.map star), ← Matrix.mul_assoc (E D y * _), (starIdentity_3 K hy ch auImpl).2.1]
end

theorem linearIndependentEqInl (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (lv : F.CanonicalHeightsImpl) (psImpl : AutomorphicForms.AtTopDetCondition) (it : DifferentiableAnalyticOnNhdCondition) (mvPolynomialEqEval_2 : ModelHeightCondition) (ofRealIdentity : ToRCondition) : MatrixSubmoduleCondition_2 := by
  intro D K k r θ bs
  have ia := fun γ h => (((lv D 3).1 γ).1 h).1
  have d1 : ∀ γ ∈ D.subMembership 3, (adjoinEqA D γ).det = 1 := fun γ h => matrixEqOne_11 γ (((lv D 3).1 γ).1 h).2
  have isHomogeneousIdentity := fun j (f : DerivationMatrixCondition D) (a : f ∈ subalgebraInProof_6 D) (b : ∀ γ ∈ D.subMembership 3, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ (k * j) * f y) =>
    bs.2.2.2.2 j f ⟨a, b⟩
  have h1 := fun m G (h : ModelEmbZetaZetaData D (k * m) G) => isHomogeneousIdentity (m * D.n) _ (detMemAdjugate h.1).1 fun γ a y b => by
    simp only [(h.2 y b).2 γ a, det_smul, det_mul, d1 γ a, one_mul, Fintype.card_fin, ← pow_mul, mul_assoc]
  have zilberPinkConjectureEqToL := (mvPolynomialEqEval_2 D K).2.2.2.1
  refine ⟨?_, fun m G h => ?_⟩
  · choose P _ hP using fun a : {a : ℕ × (MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℂ) // ModelEmbZetaZetaData D (k * a.1) a.2} => h1 _ _ a.2
    obtain ⟨T, t1, t2⟩ := valuationIdentity_6 P
    refine ⟨_, t1.image Subtype.val, fun _ ⟨a, _, e⟩ => e ▸ a.2, fun y hy => ?_⟩
    obtain ⟨m, hm⟩ := eventually_atTop.1 (psImpl D 3 three_pos dvd_rfl y hy)
    obtain ⟨G, g1, g2, continuousLinearMapInProof⟩ := hm (k * m) (Nat.le_mul_of_pos_left m bs.2.1)
    obtain ⟨a, u, v⟩ := t2 (θ y) ⟨(m, G), g1, continuousLinearMapInProof⟩ ((hP _ y hy).symm.trans_ne g2)
    exact ⟨a, ⟨a, u, rfl⟩, (hP a y hy).trans_ne v⟩
  have h6Impl := fun j w (F : MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℂ) (e : k * j = k * m * (D.n - 1) + w) (a : ∀ i j, (F · i j) ∈ subalgebraInProof_6 D)
      (b : ∀ y ∈ D.X, ∀ γ ∈ D.subMembership 3, F (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ w • (adjoinEqA D γ * F y)) i l =>
    isHomogeneousIdentity j (fun y => ((G y).adjugate * F y) i l) (rootMultiplicityEqD ((detMemAdjugate h.1).2 i) fun p => a p l) fun γ u y v => by
      simp only [(h.2 y v).2 γ u, b y v γ u, adjugate_smul, adjugate_mul_distrib, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc (G y).adjugate, ← Matrix.mul_assoc (adjoinEqA D γ).adjugate, adjugate_mul, d1 γ u, one_smul,
        Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin, e]
      ring
  refine ⟨h1 m G h, isHomogeneousIdentity _ _ (pow_mem (detMemAdjugate (F := fun y => K.A.map star * G y * K.B.map star) fun i j => rootMultiplicityEqD
    (fun l => rootMultiplicityEqD (fun _ => (subalgebraInProof_6 D).algebraMap_mem _) fun p => h.1 p l) fun _ => (subalgebraInProof_6 D).algebraMap_mem _).1 k)
    fun γ u y v => ?_, fun a => ⟨fun i => isHomogeneousIdentity _ _ (rootMultiplicityEqD (fun l => h.1 l a) fun l => zilberPinkConjectureEqToL _ _ _ (bs.2.2.1 i).1) fun γ u y v => ?_,
      fun i j => ?_⟩⟩
  · have e : K.A.map star * (adjoinEqA D γ * G y) * K.B.map star =
        K.A.map star * adjoinEqA D γ * E D y * K.B.map star * (K.A.map star * G y * K.B.map star) := by
      simpa only [Matrix.mul_assoc] using congrArg (K.A.map star * adjoinEqA D γ * ·) (vEqZero K v ch auImpl (h.2 y v).1)
    show (K.A.map star * G (arithmeticAction γ y) * K.B.map star).det ^ k = _ * (K.A.map star * G y * K.B.map star).det ^ k
    rw [(h.2 y v).2 γ u, Matrix.mul_smul, Matrix.smul_mul, det_smul, e, det_mul, ← ((mvPolynomialEqEval_2 D K).2.2.2.2 y v).1, Fintype.card_fin]
    ring
  · simp only [(h.2 y v).2 γ u]
    simpa only [Finset.univ_unique, Finset.sum_singleton, one_mul, Nat.mul_succ] using castGtIdentity_16 K v cn it mvPolynomialEqEval_2 ofRealIdentity (ia γ u)
      (u := fun _ : Unit => (θ · i)) (c := fun _ => 1) (bs.2.2.1 i).1 (fun _ => (bs.2.2.1 i).1) (fun x hx => by
        rw [Fintype.sum_unique, one_mul]
        exact (bs.2.2.1 i).2 γ u x hx) (G y) a
  have e : k * (m * (D.n + 1)) = k * m * (D.n - 1) + (k * m + k * m) := by
    rw [show D.n + 1 = D.n - 1 + 2 by have := a.pos; omega]
    ring
  refine ⟨h6Impl _ _ _ e (fun i j => rootMultiplicityEqD (fun l => h.1 l a) fun l => zilberPinkConjectureEqToL _ _ _ (h.1 i j)) (fun y v γ u => Matrix.ext fun i j => ?_) i j,
    ?_, fun m' G' h' => h6Impl _ _ G' (by ring) h'.1 (fun y v => (h'.2 y v).2) i j⟩
  · simp only [(h.2 y v).2 γ u]
    exact castGtIdentity_16 K v cn it mvPolynomialEqEval_2 ofRealIdentity (ia γ u) (h.1 i j) (fun p => h.1 p j)
      (fun x hx => congrFun (congrFun ((h.2 x hx).2 γ u) i) j) (G y) a
  · simp only [Matrix.mul_assoc]
    refine h6Impl _ _ (fun y => ad D.L ℂ (G y · a) * G y) e (N.AddEqOfEqSubTransposePowTheory.submonoidInProof_3.mul (N.AddEqOfEqSubTransposePowTheory.ElimSubmonoidCondition.ad fun l => h.1 l a) h.1) (fun y v γ u => ?_) i j
    simp only [(h.2 y v).2 γ u]
    refine (congrArg (· * _) (L.matrixMapSmulEq _ (adjoinEqA D γ *ᵥ (G y · a)))).trans ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, ← Matrix.mul_assoc, (mulEqArithmeticAction (ia γ u)).1.2]

variable {θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {G : MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℂ}
theorem bindEqAdd (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (it : DifferentiableAnalyticOnNhdCondition) (mvPolynomialEqEval_2 : ModelHeightCondition) (subIsSymm : MatrixSubmoduleCondition_2) (bs : BsImpl 3 k θ) (h : ModelEmbZetaZetaData D (k * m) G) :
    (∀ x ∈ D.X, (∀ i, AnalyticAtCondition_2 D (θ · i) x) ∧ ∀ a b, AnalyticAtCondition_2 D (G · a b) x) ∧
      ∃ Q : addSubmonoidInProof D.n r, ∀ q ∈ addSubgroupLam K D.X, aevalIdentityEqArithmeticAction K Q k m (.id ℂ) 1 θ G (subringIdentity K · q) q := by
  have h0 := fun x hx => And.intro (fun i => (it D _).1.1 (bs.2.2.1 i).1.1 x hx) fun a b => (it D _).1.1 (h.1 a b).1 x hx
  obtain ⟨⟨colIdentityMemValuationSubring, a1, b1Impl⟩, ⟨BinaryPolynomialImpl, a2, b2Impl⟩, c⟩ := (subIsSymm D K k r θ bs).2 m G h
  choose subIff a3 b3Impl using fun a => (c a).1
  choose ModelSpecCondition a4Impl b4Impl using fun a i j => ((c a).2 i j).1
  choose ModelSpecCondition_2 ackBound_2 pointSubmoduleLePow using fun a i j => ((c a).2 i j).2.1
  refine ⟨h0, ⟨colIdentityMemValuationSubring, BinaryPolynomialImpl, subIff, ModelSpecCondition, ModelSpecCondition_2⟩, ?_⟩
  rintro ⟨s, _⟩ ⟨s0, y, hy, rfl⟩
  simp only [aevalIdentityEqArithmeticAction, subringIdentity, powIdentity_125 K hy, reindexEqFromCols K hy, inrIdentity_5 K hy mvPolynomialEqEval_2 ((h0 y hy).1 _), inrIdentity_5 K hy mvPolynomialEqEval_2 ((h0 y hy).2 _ _), one_mulVec,
    mul_zero, zero_mul, zero_add]
  refine EvenAevalIdentityValuationData.smul (Q := ⟨colIdentityMemValuationSubring, BinaryPolynomialImpl, subIff, ModelSpecCondition, ModelSpecCondition_2⟩) (t := θ y) (g := G y) (dt := fun l i => K.derivationMvPolynomial k (Pi.single l 1) (θ · i) y)
    (dg := fun l i j => K.derivationMvPolynomial (k * m) (Pi.single l 1) (G · i j) y) (ω := fun L => (L * (E D y * K.B.map star)).det)
    ⟨b1Impl y hy, fun L => ?_, (b3Impl · · y hy), (b4Impl · · · y hy), (pointSubmoduleLePow · · · y hy)⟩ a1 a2 a3 a4Impl ackBound_2 s0
  show (L * G y * K.B.map star).det ^ k = eval (θ y) BinaryPolynomialImpl * (L * (E D y * K.B.map star)).det ^ k
  rw [← b2Impl y hy, Matrix.mul_assoc L, vEqZero K hy ch auImpl (h.2 y hy).1, ← Matrix.mul_assoc L, det_mul, mul_pow, mul_comm]

abbrev maxFactorial (k m : ℕ) (θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (G : MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℂ) (w : FlipCondition D.n ℂ) :=
  evalEqZero_3 (fun i => K.hat k (θ · i)) (fun i j => K.hat (k * m) (G · i j)) w⁻¹
theorem idealInclusion (mvPolynomialEqEval_2 : ModelHeightCondition) (Q : addSubmonoidInProof D.n r) (k m : ℕ) : ∃ R : ℂ × MatrixMvPolynomialCondition D.n ℂ → _ → MvPolynomial (Fin r ⊕ (Fin D.n × Fin D.n) ⊕ Unit) ℂ,
    ∀ (σ : ℂ →+* ℂ) h θ G S (w : FlipCondition D.n ℂ), w.det = 1 → submoduleInProof_28 D S →
      (∀ x ∈ S, (∀ i, AnalyticAtCondition_2 D (θ · i) x) ∧ ∀ a b, AnalyticAtCondition_2 D (G · a b) x) → (∀ q ∈ addSubgroupLam K S, ∃ ω, aevalIdentityEqArithmeticAction K Q k m σ h θ G ω q) →
      ∀ s ≠ 0, ∀ x ∈ S, (G x).det ≠ 0 → ∀ j, AnalyticAt ℂ (maxFactorial K k m θ G w j) (s, K.cd x) ∧ ∀ z : ℂ × MatrixMvPolynomialCondition D.n ℂ,
        natDegreeBound K.V (σ z.1, (h * w) *ᵥ (σ ∘ z.2)) (maxFactorial K k m θ G w j) =ᶠ[𝓝 (s, K.cd x)]
          fun q => eval₂ σ (maxFactorial K k m θ G w · q) (R z j) := by
  refine (fderivEqMul (E := ℂ × (Fin K.N → ℂ)) Q D.L.c (K.B.map star) k (k * m)).imp fun R hR σ h θ G S w w1Impl op ho mulBoundInProof s s0 x hx d => ?_
  have hX := (op x hx).1
  simp only [← mulVec_mulVec]
  refine hR σ _ (fun z => K.V (z.1, h *ᵥ z.2)) _ _ w w1Impl
    (fun q => (((mvPolynomialEqEval_2 D K).2.1 q).1.mk' ∘ₗ LinearMap.prodMap .id h.mulVecLin).isLinear) (fun i => analyticAtInProof_3 K hX ((ho x hx).1 i))
    (fun i j => analyticAtInProof_3 K hX ((ho x hx).2 i j)) ((congrArg det (powIdentity_188 K hX G)).trans_ne ((det_smul _ _).trans_ne
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d))) (Eventually.mono (prodMemNhdsIsOpenNeMem K op hx s0) fun q hq => ⟨mulBoundInProof q hq, ?_⟩)
  obtain ⟨s, _⟩ := q
  obtain ⟨-, x, hx, rfl⟩ := hq
  exact ⟨fun i => evalIdentity_29 K (op x hx).1 mvPolynomialEqEval_2 ((ho x hx).1 i) h, fun i j => evalIdentity_29 K (op x hx).1 mvPolynomialEqEval_2 ((ho x hx).2 i j) h⟩
theorem detIdentity_2 (z : ℂ × MatrixMvPolynomialCondition D.n ℂ) : (RingHom.id ℂ z.1, (1 * 1 : FlipCondition D.n ℂ) *ᵥ (RingHom.id ℂ ∘ z.2)) = z :=
  Prod.ext rfl (by rw [mul_one, one_mulVec]; rfl)

end PureShimura.GaloisActionOnPoints.S
