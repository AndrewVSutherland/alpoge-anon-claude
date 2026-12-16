import P.PadicFrobeniusMethod.FrobeniusEigenvalues.LieCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.Subalgebra
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.DiagonalLieDerivation

set_option autoImplicit false
noncomputable section
namespace PureShimura.NumberFieldLamCondition
open Matrix PureShimura.L PureShimura.PadicFrobenius
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)

variable {n l : ℕ} {L : LieLattice n} {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℝ}
theorem linearIndependentAdjoin (h : (isKillingDistinct L ℚ).det ≠ 0) : StarIdentityConstantCoeffCondition L.c := ⟨fun _ _ => mulVecDotProductEq, fun _ _ => mulIdentity_3, fun K _ _ y e => eq_zero_of_mulVec_eq_zero (M := isKillingDistinct L K) (by
  rw [show isKillingDistinct L K = (algebraMap ℚ K).mapMatrix (isKillingDistinct L ℚ) by ext; simp [isKillingDistinct], ← RingHom.map_det]
  exact (map_ne_zero _).2 h) (funext fun i => by simpa using (traceIdentity _ y).trans (e (Pi.single i 1)))⟩
theorem mvPolynomialEqAeval (h : x ∈ D.X) : x ∈ pts D.L := connectedComponentIn_subset _ _ h
theorem mapMatrixPiEqSumUniv (h : x ∈ D.X) : StarIdentityConstantCoeffCondition D.L.c := linearIndependentAdjoin (detNeZero (mvPolynomialEqAeval h))
theorem mapMatrixInProof {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g : FlipCondition n R} (h : MvPolynomialIsHomogeneousCondition L g) : MvPolynomialIsHomogeneousCondition L (g.map φ) := fun y => by
  rw [pi_eq_sum_univ' y]
  simp only [mulVec_sum, mulVec_smul, sumIdentity_2, matrixMapSmulEq, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have := congrArg (Matrix.map · φ) (h (Pi.single i 1))
  simp only [Matrix.map_mul] at this
  rw [show Pi.single i 1 = φ ∘ Pi.single i 1 from funext fun a => by simp [Pi.single_apply, apply_ite φ], ← mapMatrixIdentity_7]
  exact (congrArg _ (algebraMapIdentity_2 (c := L.c) φ _).symm).trans (this.trans (congrArg (· * _) (algebraMapIdentity_2 (c := L.c) φ _)))
theorem differentiableOnIdentity (h : DetTopCondition_2 D 𝔱 x) : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, matrixInProof_158 D.L.c ℚ a *ᵥ b = 0 := fun a p b q => (h.2 b).1 q a p
theorem inlEqMvPolynomial (h : DetTopCondition_2 D 𝔱 x) (z) (e : ∀ a ∈ 𝔱, matrixInProof_158 D.L.c ℚ a *ᵥ z ∈ 𝔱) : z ∈ 𝔱 := (h.2 z).2 fun a p => by_contra fun q => by
  have m : ad D.L ℚ a *ᵥ z ∈ 𝔱 := e a p
  have mvPolynomialInProof : (ad D.L ℚ a *ᵥ z) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ ad D.L ℚ a *ᵥ z = 0 := by
    rw [vecMulTransposeDotProductMulVecEq, (h.2 _).1 m a p, mulVec_zero, dotProduct_zero, neg_zero]
  generalize ad D.L ℚ a *ᵥ z = w at q m mvPolynomialInProof
  have k1Impl : ad D.L ℝ x *ᵥ isAdicCompleteIdeal w = 0 := by
    rw [mulVecDotProductEq, neg_eq_zero]
    exact wMembership (W := ⊥) (fun b r => by rw [matrixIdentityMapNegEq_2, (h.2 b).1 r w m]; exact funext fun _ => Rat.cast_zero) x h.1.2.2
  have := (mvPolynomialEqAeval h.1.1).2.dotProduct_mulVec_pos (x := isAdicCompleteIdeal w) fun t => q (funext fun i => Rat.cast_eq_zero.1 (congrFun t i))
  rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, k1Impl, mulVec_zero, smul_zero, add_zero,
    one_mulVec, star_trivial, dotProduct_neg, show isAdicCompleteIdeal w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal w = (w ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ w : ℚ) by
      simp [isAdicCompleteIdeal, isKillingDistinct, mulVec, dotProduct], mvPolynomialInProof] at this
  simp at this
theorem withLpEqStar {F : Type} [Field F] [CharZero F] {g : FlipCondition n F} (h : StarIdentityConstantCoeffCondition L.c) (a : AlgebraMapAlgebraicClosureCondition L g) :
    g.map (algebraMap F (AlgebraicClosure F)) ∈ submonoidMatrix _ L.c :=
  Submonoid.closure_le.2 (by rintro _ ⟨x, b, rfl⟩; exact h.mulEqPosDef b) a
theorem pderivDivisibilityEqCard (h : DetTopCondition_2 D 𝔱 x) {δ} (hm : MvPolynomialIsHomogeneousCondition D.L δ) (u : δ.det ≠ 0) (fx : ∀ a ∈ 𝔱, δ *ᵥ a = a)
    (coeffIffRange : ∀ m : ℕ, 0 < m → ∀ a, δ ^ m *ᵥ a = a → a ∈ 𝔱) (F : Type) [Field F] [CharZero F] (g : FlipCondition D.n F) (i : AlgebraMapAlgebraicClosureCondition D.L g)
    (r : g * δ.map (algebraMap ℚ F) = δ.map (algebraMap ℚ F) * g) (a) (m : a ∈ 𝔱) : g *ᵥ (algebraMap ℚ F ∘ a) = algebraMap ℚ F ∘ a := by
  have q := mapMatrixPiEqSumUniv h.1.1
  obtain ⟨t, t1, t2, t3Impl⟩ := q.totalDegreeEqAeval_2 𝔱 (differentiableOnIdentity h) (inlEqMvPolynomial h)
  replace i := withLpEqStar q i
  obtain ⟨k, _, _, _, ψ, i⟩ : ∃ (k : Type) (_ : Field k) (_ : CharZero k) (_ : IsAlgClosed k) (ψ : F →+* k), g.map ψ ∈ submonoidMatrix k D.L.c :=
    ⟨_, _, inferInstance, inferInstance, _, i⟩
  have e : ψ.comp (algebraMap ℚ F) = algebraMap ℚ k := Subsingleton.elim _ _
  have := q.vIdentity_7 (t := algebraMap ℚ k ∘ t) (δ := δ.map (algebraMap ℚ k)) (v := algebraMap ℚ k ∘ a) (by rw [← algebraMapIdentity_2]; exact t3Impl.map _)
    (fun u v a b => q.matrixSubring_4 (differentiableOnIdentity h) u (yMembership_10 t2 (by rwa [algebraMapIdentity_2])) v (yMembership_10 t2 (by rwa [algebraMapIdentity_2]))) (mapMatrixInProof _ hm)
    ((algebraMap ℚ k).map_det δ ▸ (map_ne_zero _).2 u :)
    (fun v a => by rw [← matrixIff_8, ← subIdentity_43]; exact toAffinePoint (fun v b => matrixIff_8.2 (fx v (t2 v b))) v (by rwa [algebraMapIdentity_2]))
    (fun j j0Impl v a => by
      rw [← algebraMapIdentity_2]
      exact toAffinePoint (fun v b => differentiableOnIdentity h t t1 v (coeffIffRange j j0Impl v (matrixIff_8.1 b))) v (by rwa [subIdentity_43, Matrix.map_pow])) i
    (by rw [← e]; exact Matrix.map_mul.symm.trans ((congrArg (Matrix.map · ψ) r.symm).trans Matrix.map_mul))
    (by rw [← algebraMapIdentity_2, totalDegreeIffEval, differentiableOnIdentity h t t1 a m])
  rw [← e, ← matrixIff_8, ← subIdentity_43] at this
  exact matrixIff_8.1 ((totalDegreeIffEval ψ).1 this)
theorem vIdentity_7 : CharZeroCastCondition := fun D 𝔱 x h => ⟨fun δ a b => pderivDivisibilityEqCard h a.1.1 a.2.1 a.2.2 b, by
  have q := mapMatrixPiEqSumUniv h.1.1
  obtain ⟨t, t1, t2, t3Impl⟩ := q.totalDegreeEqAeval_2 𝔱 (differentiableOnIdentity h) (inlEqMvPolynomial h)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose z hz using hb
  have b0Impl : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)
  have e : zeroLocusGt z = ((b : ℤ) : ℚ) • t := funext fun i => (hz i).trans (zsmul_eq_mul _ _)
  refine ⟨z, e ▸ 𝔱.smul_mem _ t1, ?_⟩
  rw [e, matrixMapSmulEq]
  refine (Fintype.card_fin _).ge.trans ((t3Impl.smul b0Impl).asIdealEqP (fun v p => t2 v ?_) ((eq_or_ne t 0).imp (fun p => ?_) fun p => ⟨t, p, ?_⟩))
  · rwa [smul_mulVec, smul_eq_zero_iff_right b0Impl] at p
  · rw [p, matrixIdentity_243, map_zero, smul_zero]
  · rw [smul_mulVec, q.fderivIdentity_5, smul_zero]⟩
theorem torsionPoints_19 : ElimInrFrameCondition := fun D 𝔱 x h => by
  obtain ⟨t, t1, t2, t3Impl⟩ := (mapMatrixPiEqSumUniv h.1.1).totalDegreeEqAeval_2 𝔱 (differentiableOnIdentity h) (inlEqMvPolynomial h)
  refine ⟨t, t1, fun F _ _ g a b => submoduleAddSubmonoid.mNePolynomial (A := matrixInProof_158 D.L.c F (algebraMap ℚ F ∘ t)) (by rw [← algebraMapIdentity_2]; exact t3Impl.map _) ?_ fun v p =>
    matrixIff_8.1 (valueEqZero_253 (fun y r => matrixIff_8.2 (b y r)) (yMembership_10 t2 (by rwa [algebraMapIdentity_2])))⟩
  have := a.2 (polynomialInProof_5 F t)
  rw [b t t1] at this
  exact this.symm
theorem powEqZero_2 (auImpl : SpecialPointFrobenius.DetMatrixCondition_2) : CharZeroMatrixCondition_2 := fun D y hy d δ F _ _ hk tr i c => by
  obtain ⟨-, ⟨hm, -⟩, β, -, -, e, -⟩ := hk
  have u : δ.det ≠ 0 := left_ne_zero_of_mul ((det_mul δ β).symm.trans_ne (by rw [e, det_one]; exact one_ne_zero))
  obtain ⟨s, M, M0, f, z⟩ := (mapMatrixPiEqSumUniv hy).powEqZero_2 hm u (auImpl D y hy δ hm u tr).2.1
  have finrankEqSubmodule : ∀ {R : Type} [CommRing R] {g : FlipCondition D.n R} {a} (m : ℕ), g *ᵥ a = a → g ^ m *ᵥ a = a := fun m p => by
    induction m with
    | zero => rw [pow_zero, one_mulVec]
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, p, ih]
  have hp : ∀ m : ℕ, MvPolynomialIsHomogeneousCondition D.L (δ ^ m) := fun m => by
    induction m with
    | zero => exact fun x => by simp
    | succ m ih => rw [pow_succ]; exact ih.mul hm
  have c' : ∀ a ∈ LinearMap.ker (δ ^ M - 1).mulVecLin, ∀ b ∈ LinearMap.ker (δ ^ M - 1).mulVecLin, ad D.L ℚ a *ᵥ b = 0 :=
    fun a p b q => c M M0 a b (matrixIff_8.1 p) (matrixIff_8.1 q)
  have h : DetTopCondition_2 D (LinearMap.ker (δ ^ M - 1).mulVecLin) y := ⟨⟨hy, fun a p b q => c' a p b q ▸ zero_mem _,
    toRMemSubmodule.2 fun φ => matrixIff_8.2 (finrankEqSubmodule M ((matrixIdentity_24 φ δ y).symm.trans (congrArg _ tr)))⟩, fun b => ⟨fun q a p => c' a p b q, z b⟩⟩
  have k := fun a p => pderivDivisibilityEqCard h (hp M) (by rw [det_pow]; exact pow_ne_zero _ u) (fun a => matrixIff_8.1)
    (fun m m0 a p => f (M * m) (mul_pos M0 m0) a (matrixIff_8.2 (by rwa [pow_mul]))) F (δ.map (algebraMap ℚ F)) i
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, ← pow_succ, ← pow_succ']) a p
  refine ⟨_, h, fun m m0 => ⟨fun a => ⟨fun p => f m m0 a (matrixIff_8.2 p), fun p => finrankEqSubmodule m ?_⟩, fun x => ?_⟩⟩
  · exact matrixIff_8.1 ((totalDegreeIffEval (algebraMap ℚ F)).1 (by rw [subIdentity_43, matrixIff_8]; exact k a p))
  · obtain ⟨a, w, p, q⟩ := oneLtLog (s m) x
    exact ⟨a, f m m0 a p, w, q⟩

open ChevalleyGroups
variable {H : SingleSubmoduleSpanCoprimeData n l} {F : Type} [Field F] [CharZero F] {g : FlipCondition n F}
theorem existsIsUnitFactorial (σ : Std H) (R : Type) [CommRing R] [Algebra ℚ R] : StdIsUnitSepData H R ∧ Decompositions.StdIsUnitSepKaData H R ∧ subalgebraInProof_8 H R :=
  have u : ∀ c : ℕ, IsUnit (c.factorial : R) := fun c =>
    map_natCast (algebraMap ℚ R) _ ▸ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit.map (algebraMap ℚ R)
  let ⟨c, _, a⟩ := σ.existsIsUnitFactorial; let ⟨d, b⟩ := ringHomEqP (H := H)
  ⟨(a c le_rfl R (u c)).1, (a c le_rfl R (u c)).2, b d le_rfl R (u d)⟩
theorem subringLeSubmonoidMatrix (σ : Std H) : G H ⊤ (⊤ : Subring F) ≤ submonoidMatrix F H.L.c := by
  have γ := (existsIsUnitFactorial σ (R2Impl F)).1
  have p : ∀ {η g}, η ∈ G H ⊤ (⊤ : Subring (R2Impl F)) → (toAffinePoint_6 F).toRingHom.mapMatrix η = 1 → (expIdentity_5 F).toRingHom.mapMatrix η = g →
    g ∈ submonoidMatrix F H.L.c := fun a b c => ⟨_, (γ.lieInProof_4 a).1, (γ.lieInProof_4 a).2, b, c⟩
  obtain ⟨s, h0, h1⟩ : ∃ s, toAffinePoint_6 F s = 0 ∧ expIdentity_5 F s = 1 := ⟨_, (algebraMapEqEval .X).trans Polynomial.eval_X, (expIdentityEqEval .X).trans Polynomial.eval_X⟩
  refine sup_le (maxBound fun ν u _ _ => ?_) (monotoneLe fun i a b z _ => p (leSupRightMvPolynomialMem a b (a := s * algebraMap F _ z) trivial) ?_ ?_)
  · obtain ⟨v, hvImpl⟩ := isUnitInProof_57 (1 + s * (algebraMap F _ u - 1)) (by simp [h0]) (by simp [h1])
    exact p (gMembership (submonoidSubsetClosureMem ν (u := v) trivial trivial))
      (by rw [mapMatrixEqUnits, ← singleIdentity_10 (H := H) ν]; exact congrArg _ (Units.ext (by simp [hvImpl, h0])))
      (by rw [mapMatrixEqUnits]; exact congrArg _ (Units.ext (by simp [hvImpl, h1])))
  · rw [mapMatrixIdentity_3 _ γ.two, ← oneIdentity_9 (H := H) i]; exact congrArg _ (by simp [h0])
  · rw [mapMatrixIdentity_3 _ γ.two]; exact congrArg _ (by simp [h1])
theorem gMemTop_3 (σ : Std H) {A : Type} [AddCommGroup A] (χ : (Fin l → ℤ) →+ A) (oneLtValuation : ∀ i, H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → m • χ (H.wt i) ≠ 0)
    (h : g ∈ G H ⊤ (⊤ : Subring F)) (e : ∀ a b, g a b ≠ 0 → χ (H.wt a) = χ (H.wt b)) : g ∈ T H ⊤ := by
  obtain ⟨γ, δ, -⟩ := existsIsUnitFactorial σ F
  obtain ⟨g', -, u, -⟩ := γ.mulEqOne h
  have o : ∀ i, (1 : FlipCondition n F)ᵀ i = Pi.single i 1 := fun i => funext fun a => (Pi.single_apply i 1 a).symm
  have := lamInjEq (linearIndependentAdjoin σ.isKillingDistinct).inj (P := 1) (P' := 1) (mul_one _) (fun i => χ (H.wt i))
    (fun i p => oneLtValuation i fun q => p (by rw [q, map_zero])) (fun i a b p => by
      rw [one_mul, mul_one, o] at p
      have q : H.L.c i a b ≠ 0 := fun q => p ((congrFun₂ (derivativeEqCoeff (H := H) i) a b).trans (by simp [q]))
      exact ⟨by rw [H.grImpl i b a q, map_add], fun z => (Decompositions.aIdentity_34 (by_contra fun w => oneLtValuation i w 1 one_pos (by rwa [one_smul])) q).1⟩)
    (subringLeSubmonoidMatrix σ h) fun a b p => by rw [one_mul, mul_one]; exact by_contra fun q => p (e a b q)
  refine δ.tor (γ.lieInProof_4 h).2 u (δ.aevalEqU (γ.lieInProof_4 h).2 (Matrix.ext fun a b => ?_)) fun _ => trivial
  rw [Decompositions.diagonalFMembership, mul_diagonal]
  split_ifs with p
  · have := congrFun (this b (by rw [p, map_zero])) a
    rw [o, mulVec_single_one] at this
    rw [mul_one, diagonal_apply]
    refine this.trans ((Pi.single_apply _ _ _).trans ?_)
    split_ifs with q r
    exacts [rfl, (r (q ▸ p)).elim, rfl]
  · rw [mul_zero, diagonal_apply]
    split_ifs with q r
    exacts [(p (q ▸ r)).elim, rfl, rfl]
theorem dEqSingle : SubalgebraStdCondition_4 := fun n l H σ F _ _ t ht oneLtValuation g hg e => by
  obtain ⟨u, -, rfl⟩ := Decompositions.coeffIff.1 ht
  refine gMemTop_3 σ (AddMonoidHom.mk' (fun v => Additive.ofMul (Decompositions.subMemSubmodule u v)) (Decompositions.addEqMul_4 u)) (fun i p m m0 q => oneLtValuation i p m m0 ?_) hg
    fun a b p => Units.ext (mul_left_cancel₀ p ?_)
  · rw [Decompositions.logBound_4, diagonal_apply_eq]; exact congrArg Units.val q
  · have := congrFun₂ e a b
    rw [Decompositions.logBound_4, mul_diagonal, diagonal_mul] at this
    exact (mul_comm _ _).trans this.symm

end PureShimura.NumberFieldLamCondition
