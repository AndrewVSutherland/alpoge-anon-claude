import P.PureShimuraVarieties.GaloisActionOnPoints.FStar
import P.SiegelModularVarieties.UniformizingMaps.AnalyticAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.FderivFstSndSumTheory
open Matrix Complex Filter Topology UnivMemAnalyticAtTheory
open SiegelModularVarieties.SequenceOfBlowupsCondition (AnalyticOnNhdMatrixCondition matrixInProof_35 hfInProof analyticAtMemSingleton)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (ElimSubmonoidCondition subalgebraIffAnalyticAt)
open PureShimura.AutomorphicForms.P (mvPolynomialEqSum)
section
variable {E l m n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype m] {s : Set E} {F : E → Matrix m n ℂ} {q v : E}

omit [Fintype m] in
theorem analyticAtGt_4 (A : Matrix m n ℂ) : AnalyticOnNhdMatrixCondition ℂ (fun _ : E => A) s := fun _ _ => analyticOnNhd_const
theorem mulLeAdd_7 (A : Matrix l m ℂ) (h : AnalyticOnNhdMatrixCondition ℂ F s) :
    AnalyticOnNhdMatrixCondition ℂ (fun x => A * F x) s ∧ ∀ x ∈ s, ∀ v, matrixInProof_35 ℂ (fun y => A * F y) x v = A * matrixInProof_35 ℂ F x v :=
  ((hfInProof ℂ E s).1 l m n _ F (analyticAtGt_4 A) h).imp_right fun k x hx v => by
    rw [k x hx, show matrixInProof_35 ℂ (fun _ : E => A) x v = 0 from Matrix.ext fun i j => by simp [matrixInProof_35], Matrix.zero_mul, zero_add]
theorem matrixEqFderiv [Fintype n] [DecidableEq n] (A : Matrix n m ℂ) (G : Matrix m m ℂ) (h : AnalyticOnNhdMatrixCondition ℂ F {q}) (u : (A * G * F q).det ≠ 0) :
    AnalyticOnNhdMatrixCondition ℂ (fun p => G * F p * (A * G * F p)⁻¹) {q} ∧ ∀ v (X Y : Matrix m m ℂ) (W : Matrix n n ℂ), G * X = Y * G →
      matrixInProof_35 ℂ F q v = X * F q - F q * W →
      ∀ Z : Matrix m n ℂ, Z = G * F q * (A * G * F q)⁻¹ → matrixInProof_35 ℂ (fun p => G * F p * (A * G * F p)⁻¹) q v = Y * Z - Z * (A * (Y * Z)) ∧
        fderiv ℂ (fun p => (A * G * F p).det) q v = (A * G * F q).det * ((A * (Y * Z)).trace - W.trace) := by
  obtain ⟨a1, a2⟩ := mulLeAdd_7 G h
  obtain ⟨b1Impl, b2Impl⟩ := mulLeAdd_7 (A * G) h
  obtain ⟨c1, c2⟩ := (hfInProof ℂ E {q}).1 _ _ _ _ _ a1 (((hfInProof ℂ E {q}).2.2 n _ b1Impl).2.2 fun x hx => hx ▸ u)
  refine ⟨c1, fun v X Y W e d Z z => ?_⟩
  obtain ⟨d1, d2⟩ := analyticAtMemSingleton ℂ E n _ q v b1Impl u
  have e1 : G * matrixInProof_35 ℂ F q v = Y * (G * F q) - G * F q * W := by
    rw [d, Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc]
  have e2 : (A * G * F q)⁻¹ * (A * G * matrixInProof_35 ℂ F q v) = (A * G * F q)⁻¹ * (A * (Y * (G * F q))) - W := by
    rw [Matrix.mul_assoc A G (matrixInProof_35 _ _ _ _), e1, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc A _ W, ← Matrix.mul_assoc A G,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  rw [c2 q rfl, d1, d2, a2 q rfl, b2Impl q rfl, e1, e2, trace_sub, trace_mul_comm, z]
  generalize (A * G * F q)⁻¹ = R
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc, and_true]
  abel
end
section
variable {E l m n : Type} [Fintype m] {S : Subring ((E → ℂ) × (E → ℂ))}
def subalgebraInProof_6 (S : Subring ((E → ℂ) × (E → ℂ))) (F F' : E → Matrix l n ℂ) : Prop := ∀ i j, ((F · i j), (F' · i j)) ∈ S
theorem subalgebraInProof_6.mul {F F' : E → Matrix l m ℂ} {G G' : E → Matrix m n ℂ} (h : subalgebraInProof_6 S F F') (k : subalgebraInProof_6 S G G') :
    subalgebraInProof_6 S (fun q => F q * G q) fun q => F' q * G' q := fun i j => by
  convert S.sum_mem fun l (_ : l ∈ Finset.univ) => mul_mem (h i l) (k l j) using 1
  ext q <;> simp [mul_apply, Prod.fst_sum, Prod.snd_sum]
theorem subalgebraInProof_6.algebraicIndependentEqZero {F F' : E → Matrix m m ℂ} (h : subalgebraInProof_6 S F F') : (fun q => (F q).trace, fun q => (F' q).trace) ∈ S := by
  convert S.sum_mem fun l (_ : l ∈ Finset.univ) => h l l using 1
  ext q <;> simp [trace, Prod.fst_sum, Prod.snd_sum]
end
variable {D : Dt} (K : HasDerivAtCondition D) (auImpl : N.SubfieldCountableCondition)

theorem starIdentity_66 (s : Set (ℂ × (Fin K.N → ℂ))) : AnalyticOnNhdMatrixCondition ℂ K.starIdentity_3 s := ((hfInProof ℂ _ s).1 _ _ _ _ _ (fun i j _ _ =>
  ElimSubmonoidCondition.e2 (subalgebraIffAnalyticAt.2 ((MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval K.B.mulVecLin _).comp analyticAt_snd)) i j) (analyticAtGt_4 _)).1
include auImpl
theorem matrixEqStar_9 (p q : ℂ × (Fin K.N → ℂ)) : matrixInProof_35 ℂ K.starIdentity_3 p q = D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) * K.B.map star := by
  have c : ad D.L ℂ (K.B *ᵥ q.2) * ad D.L ℂ (K.B *ᵥ p.2) = ad D.L ℂ (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) := by
    rw [← sub_eq_zero, ← L.mulIdentity_3, isDiscreteValuationRingIdentity (mulVecMulVecCoeffGtEq K _) (mulVecMulVecCoeffGtEq K _), L.valueEqZero]
  have t := triImpl c (aevalEqZero_2 auImpl (mulVecMulVecCoeffGtEq K _)) (by rw [← L.addIdentity_2, ← mulVec_add, aevalEqZero_2 auImpl (mulVecMulVecCoeffGtEq K _)])
    (by rw [← L.subIdentity, ← mulVec_sub, aevalEqZero_2 auImpl (mulVecMulVecCoeffGtEq K _)])
  have e : ∀ s : ℂ, D.e2 (K.B *ᵥ (p.2 + s • q.2)) = D.e2 (K.B *ᵥ p.2) + s • (D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) +
      s • ((2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2)) := fun s => by
    simp only [Dt.e2, mulVec_add, mulVec_smul, L.addIdentity_2, L.matrixMapSmulEq, sq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      one_mul, c, mul_assoc, t]
    module
  generalize D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) = M at e ⊢
  generalize (2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2 = M' at e
  ext i a
  refine (N.AddEqOfEqSubTransposePowTheory.fderivIdentity_3 (c := K.starIdentity_3 p i a) (ψ := fun s => (M * K.B.map star) i a + s * (M' * K.B.map star) i a)
    (starIdentity_66 K {p} i a p rfl).differentiableAt (by fun_prop) fun s => ?_).trans (by simp)
  rw [HasDerivAtCondition.starIdentity_3, Prod.snd_add, Prod.smul_snd, e, Matrix.add_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul]
  rfl
theorem matrixEqStarIdentity (x : ℂ × MatrixMvPolynomialCondition D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : matrixInProof_35 ℂ K.starIdentity_3 p (K.V x p) =
    ad D.L ℂ x.2 * K.starIdentity_3 p - K.starIdentity_3 p * (K.A.map star * (ad D.L ℂ x.2 * K.starIdentity_3 p)) ∧
    (K.V x p).1 = p.1 * (x.1 - (K.A.map star * (ad D.L ℂ x.2 * K.starIdentity_3 p)).trace) := by
  obtain ⟨p1, p2⟩ := starIdentity_12 K
  have i := mul_eq_one_comm.1 (MonodromyFramework.AlgImpl.mulEqOne_11 D.mem (N.AddEqOfEqSubTransposePowTheory.mulVecMulVecSmulMulVecEq_2 (N.AddEqOfEqSubTransposePowTheory.expIdentity mvPolynomialEqSum) (mulVecMulVecCoeffGtEq K p.2)))
  rw [matrixEqStar_9 K auImpl, submoduleIdentityEqvEq, coeffGtIdentity_2]
  have g := ((auImpl D).1 _ (aevalEqZero_2 auImpl (mulVecMulVecCoeffGtEq K p.2))).2 (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2)
  rw [mulVec_mulVec, i, one_mulVec] at g
  generalize D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2 = b at g ⊢
  have m : D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ b = D.pm D.y₀ *ᵥ b := by rw [← coeffGtIdentity_2 K b, mulVecMulVecCoeffGtEq]
  have k := ArtinLSeriesCutOutInWeightCondition mvPolynomialEqSum (Z := b - D.pm D.y₀ *ᵥ b) (by rw [mulVec_sub, m, sub_self])
  have pb : D.natDegreeNeEval_2 D.y₀ * K.B.map star = K.B.map star := by rw [p1, Matrix.mul_assoc, p2, Matrix.mul_one]
  have ae : K.A.map star * D.e2 (K.B *ᵥ p.2) = K.A.map star := by
    have : K.A.map star * D.natDegreeNeEval_2 D.y₀ = K.A.map star := by rw [p1, ← Matrix.mul_assoc, p2, Matrix.one_mul]
    rw [← this, Matrix.mul_assoc, AutomorphicForms.P.boundedDegreePolynomial mvPolynomialEqSum (mulVecMulVecCoeffGtEq K _)]
  replace k := congrArg (· * K.B.map star) k
  simp only [Matrix.mul_assoc, pb] at k
  rw [← Matrix.mul_assoc, L.subIdentity, mul_sub, mulEqZero_22 m, sub_zero, Matrix.sub_mul, p1] at k
  simp only [Matrix.mul_assoc] at k
  rw [HasDerivAtCondition.starIdentity_3, ← Matrix.mul_assoc (ad D.L ℂ x.2), ← g, Matrix.mul_assoc _ (ad D.L ℂ b), ← Matrix.mul_assoc (K.A.map star), ae,
    Matrix.mul_assoc _ (K.B.map star), k, ← Matrix.mul_sub, sub_sub_cancel, Matrix.mul_assoc]
  refine ⟨rfl, congrArg (fun t => p.1 * (x.1 - t)) ?_⟩
  change (D.natDegreeNeEval_2 D.y₀ * ad D.L ℂ b).trace = _
  rw [p1, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

omit K in
theorem starIdentity_3 (ch : N.EqvSymCondition) : MvPolynomialSubringCondition_2 := by
  intro D K c n
  have u := c.ok.2.2.1.1
  have pairIdentity : ∀ y ∈ D.X, ∀ s, K.starIdentity_3 (s, K.cd y) = AutomorphicForms.P.E D y * K.B.map star := fun y hy s =>
    congrArg (D.e2 · * K.B.map star) (K.bij.2 y hy).2.2
  obtain ⟨Λ, l1, l2Impl⟩ : ∃ Λ : Matrix (Fin K.N) (Fin K.N) ℂ, K.lam c = c.s * det Λ ∧ (K.starIdentity_3 (1, K.cd c.y)).map c.σ = c.h⁻¹ * K.starIdentity_3 (c.s, K.cd c.y') * Λ :=
    ⟨_, rfl, by rw [pairIdentity _ c.ok.1, pairIdentity _ c.ok.2.1, Matrix.mul_assoc c.h⁻¹, ← fieldIdentity K c auImpl ch, nonsing_inv_mul_cancel_left _ _ u]⟩
  have expLeNorm : n (c.s, K.cd c.y') * Λ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc c.h⁻¹, ← l2Impl, ← aevalEquivEqMinpoly, pairIdentity _ c.ok.1, (UnivMemAnalyticAtTheory.starIdentity_3 K auImpl ch c.ok.1).2.2, matrixEqOne_31]
  have logLeMul : (n (c.s, K.cd c.y')).det * Λ.det = 1 := by rw [← det_mul, expLeNorm, det_one]
  have n0 := left_ne_zero_of_mul_eq_one logLeMul
  have analyticAtGtPolynomial : ∀ q, AnalyticAt ℂ (fun p => (n p).det) q := fun q =>
    ((hfInProof ℂ _ {q}).2.2 _ _ (mulLeAdd_7 _ (starIdentity_66 K _)).1).1 q rfl
  have R := fun q => matrixEqFderiv ((K.A.map star).map c.σ) c.h⁻¹ (starIdentity_66 K {q})
  have g : ∀ x, c.h⁻¹ * ad D.L ℂ (c.τ x).2 = (ad D.L ℂ x.2).map c.σ * c.h⁻¹ := fun x => by
    have := c.ok.2.2.1.2 (c.σ ∘ x.2)
    rw [← mul_nonsing_inv_cancel_right _ (ad D.L ℂ (c.τ x).2) u, numberFieldHeight.τ, ← this, mul_assoc, nonsing_inv_mul_cancel_left _ _ u]
    exact congrArg (· * _) (algebraMapIdentity_2 (c.σ : ℂ →+* ℂ) x.2)
  have ev := (analyticAtGtPolynomial _).continuousAt.eventually_ne n0
  obtain ⟨T, hT⟩ : ∃ T : Set ((ℂ × (Fin K.N → ℂ) → ℂ) × (ℂ × (Fin K.N → ℂ) → ℂ)), ∀ P : _ → Prop, (∀ a ∈ T, P a) ↔
      (∀ a, P (fun _ => a, fun _ => c.σ a)) ∧ (∀ i a, P ((K.starIdentity_3 · i a), fun p => (c.h⁻¹ * K.starIdentity_3 p * (n p)⁻¹) i a)) ∧
        P (Prod.fst, fun p => p.1 / ((n p).det * K.lam c)) :=
    ⟨{b | (∃ a, _ = b) ∨ (∃ i a, _ = b) ∨ _ = b}, fun P => ⟨fun h => ⟨fun a => h _ (.inl ⟨a, rfl⟩),
      fun i a => h _ (.inr (.inl ⟨i, a, rfl⟩)), h _ (.inr (.inr rfl))⟩, fun h b m =>
        m.elim (fun ⟨a, e⟩ => e ▸ h.1 a) fun m => m.elim (fun ⟨i, a, e⟩ => e ▸ h.2.1 i a) fun e => e ▸ h.2.2⟩⟩
  obtain ⟨t1, t2, t3Impl⟩ := (hT (· ∈ Subring.closure T)).1 fun _ h => Subring.subset_closure h
  have m1 := fun x : MatrixMvPolynomialCondition D.n ℂ => subalgebraInProof_6.mul (F := fun _ => ad D.L ℂ x) (F' := fun _ => (ad D.L ℂ x).map c.σ) (fun i j => t1 _) t2
  have prodEqMul := fun x => subalgebraInProof_6.mul (F := fun _ => K.A.map star) (F' := fun _ => (K.A.map star).map c.σ) (fun i j => t1 _) (m1 x)
  refine ⟨n0, ((hT fun a => K.G c a.1 a.2).1 ((SmulRightLFderivNegTheory.subringCondition_3 _ _ K.V (analyticAtInProof_12 K) _ _ _ _).2.2.2.1 T ((hT _).2 ⟨fun a =>
    ⟨analyticAt_const, analyticAt_const, rfl, fun x => ⟨0, zero_mem _, .of_eq (SmulRightLFderivNegTheory.valueEqZero_437 a), .of_eq (SmulRightLFderivNegTheory.valueEqZero_437 _)⟩⟩,
    fun i a => ⟨starIdentity_66 K {_} i a _ rfl, (R _ n0).1 i a _ rfl, ?_, fun x => ⟨_, sub_mem (m1 x.2 i a) (subalgebraInProof_6.mul t2 (prodEqMul x.2) i a),
      .of_forall fun q => congrFun₂ (matrixEqStarIdentity K auImpl x q).1 i a, ev.mono fun q h =>
        congrFun₂ ((R q h).2 _ _ _ _ (g x) (matrixEqStarIdentity K auImpl _ q).1 _ rfl).1 i a⟩⟩,
    analyticAt_fst, analyticAt_fst.div ((analyticAtGtPolynomial _).mul analyticAt_const) ?_, ?_, fun x => ⟨_, mul_mem t3Impl (sub_mem (t1 x.1) (prodEqMul x.2).algebraicIndependentEqZero),
      .of_forall fun q => (DFunLike.congr_fun fderiv_fst (K.V x q)).trans (matrixEqStarIdentity K auImpl x q).2, ev.mono fun q h => ?_⟩⟩))).2⟩
  · exact (congrFun₂ l2Impl i a).trans (by rw [← inv_eq_right_inv expLeNorm])
  · exact l1 ▸ mul_ne_zero n0 (mul_ne_zero c.ok.2.2.2.1 (right_ne_zero_of_mul_eq_one logLeMul))
  · change c.σ 1 = c.s / _
    rw [l1, mul_left_comm, logLeMul, mul_one, div_self c.ok.2.2.2.1, map_one]
  have := isHomogeneousEqEval (k := 1) ((K.lam c)⁻¹ • ContinuousLinearMap.fst ℂ ℂ _).differentiableAt (analyticAtGtPolynomial q).differentiableAt h (K.V (c.τ x) q)
  rw [ContinuousLinearMap.fderiv, ((R q h).2 _ _ _ _ (g x) (matrixEqStarIdentity K auImpl _ q).1 _ rfl).2, mul_div_cancel_left₀ _ h] at this
  refine ((congrArg (fderiv ℂ · q _) (funext fun p => show p.1 / (_ * _) = _ * p.1 / _ ^ 1 by ring)).trans this).trans ?_
  change (_ * (K.V (c.τ x) q).1 - _ * (_ * q.1)) / _ = q.1 / ((n q).det * K.lam c) * ((c.τ x).1 - trace ((K.A.map star).map c.σ *
    ((ad D.L ℂ x.2).map c.σ * (c.h⁻¹ * K.starIdentity_3 q * ((K.A.map star).map c.σ * c.h⁻¹ * K.starIdentity_3 q)⁻¹))))
  rw [(matrixEqStarIdentity K auImpl _ q).2]
  push_cast
  ring

end PureShimura.GaloisActionOnPoints.FderivFstSndSumTheory
