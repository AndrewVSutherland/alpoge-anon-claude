import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.Solve

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices SplitTorusWeights
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open ChevalleyGroups.Decompositions (subMemSubmodule logBound_4)
open matrixInProof_3 (idealEqFinrank algebraicIndependentEqZero)
open LT.A (valuationSubringArithmeticAction)
open PureShimuraBounds.subalgebraInProof_2 (analyticAtEqSum existsSubgroupNatAbs existsSubgroupIsUnit submoduleEqM_2 detIdentity_27 natAbsNeZero mvPolynomialNeOne subgroupInProof_65 subgroupInProof_64 subgroupInProof_67)
theorem _root_.PureShimuraBounds.subalgebraInProof_2.degreeEqPow (w : SubringCountableCondition) : PureShimuraBounds.subalgebraInProof_2.SubgroupTopCondition_3 (PureShimuraBounds.subalgebraInProof_2.submoduleInProof_12 · 31) SubmoduleCardCondition_2 rfl := fun D C g _ R₀ rootSubalgebra_2 => by
  have hT := analyticAtEqSum rootSubalgebra_2.1
  have valuationSubringInProof_3 := impIsPrime w
  classical
  obtain ⟨-, u, al, -⟩ := g.derivationEqTop
  replace u := (isUnit_iff_isUnit_det _).1 u
  obtain ⟨⟨c, _, hc⟩, c₀, _, h₀⟩ := detIdentity_27 w rootSubalgebra_2.2.2.1.1 (by omega) rootSubalgebra_2.2.2.2
  refine ⟨∑ s, c s + c₀ + 2, by beta_reduce; omega, by omega, ?_⟩
  clear hT rootSubalgebra_2
  refine And.right (a := True) ⟨trivial, fun p _ e eg o => ?_⟩
  subst eg
  obtain ⟨P, hP⟩ : ∃ P : FlipCondition D.n e.W, P.map (mvPowerSeriesDegree e.toLoc) = e.P₀ := by
    choose P hP using fun i j => hc (i, j) p e.toLoc (by
      have := Finset.single_le_sum (fun s _ => Nat.zero_le (c s)) (Finset.mem_univ (i, j)); omega)
    exact ⟨of P, Matrix.ext hP⟩
  obtain ⟨d, hd⟩ := h₀ p e.toLoc (by omega)
  have v : IsUnit P.det := .of_mul_eq_one d (injectiveInProof_88 _ (by
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply, hP]
    exact (congrArg _ hd).trans (mul_inv_cancel₀ u.ne_zero)))
  have hP' := (evalIff_3 v (mvPowerSeriesDegree e.toLoc)).trans (congrArg _ hP)
  have f : P.map e.toRingHomSubtype = P := Matrix.ext fun i j => injectiveInProof_88 _ ((e.hK.1 _).trans
    ((congrArg e.v.σ (congrFun₂ hP i j)).trans ((e.fix.2.2 i j).trans (congrFun₂ hP i j).symm)))
  refine ⟨⟨P, P⁻¹, hP, hP'⟩, fun J x k hJImpl hx => ?_⟩
  choose z hz using fun i => (valuationSubringInProof_3.2 p e.toLoc (by omega)).1 _ k (locSubtypeEq f (fun i => (hx i).1) i)
  obtain ⟨θ, hθ⟩ := totalDegreeEqAeval arrIdentity (g := e.P₀ * diagonal (fun i => if i ∈ J then 1 else 0) * e.P₀⁻¹) fun σ => evalIdentityDistinct u σ.toRingHom (by
    rw [diagonal_map (map_zero _)]
    exact mvPolynomialEqInr.2 fun i j h => by simp [hJImpl σ i j h, apply_ite σ])
  refine ⟨θ *ᵥ fun i => z i, fun i => if i ∈ J then (P⁻¹ *ᵥ fun i => z i) i else 0, ?_, fun i => ?_⟩
  · rw [show comapIdentity (isAdicCompleteIdeal (θ *ᵥ fun i => z i)) = idealEqFinrank θ *ᵥ fun i => z i from funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, mulVec, dotProduct], hθ,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hP']
    refine congrArg _ (funext fun i => ?_)
    rw [mulVec_diagonal, show (fun i => (z i : ℂ)) = mvPowerSeriesDegree e.toLoc ∘ fun i => z i from funext fun i => (map_intCast _ _).symm, ringHomMapMulVecEq]
    by_cases h : i ∈ J <;> simp [h, mvPowerSeriesDegree]
  by_cases h : i ∈ J
  · simp only [if_pos h]
    refine ⟨locSubtypeEq ((evalIff_3 v _).trans (congrArg _ f)) (fun _ => map_intCast _ _) i, fun b => (b h).elim, ?_⟩
    rw [← one_mulVec x, ← nonsing_inv_mul _ v, ← mulVec_mulVec, ← Pi.sub_apply, ← mulVec_sub, mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (dvd_sub_comm.1 (hz j)).mul_left _
  · simp [h, (hx i).2 h]
theorem _root_.PureShimuraBounds.subalgebraInProof_2.idealEqLog (w : SubringCountableCondition) : PureShimuraBounds.subalgebraInProof_2.SubgroupTopCondition_3 (PureShimuraBounds.subalgebraInProof_2.submoduleInProof_12 · 32) PtsTailGtCondition rfl := fun D C g s R₀ rootSubalgebra_2 => by
  have hT := analyticAtEqSum rootSubalgebra_2.1
  have minpolyIdentity := mulNonsingInvIsUnitIffIsUnitDet
  have pp := comapIdentityCastHom arrIdentity
  obtain ⟨c, _ : c ≤ PureShimuraBounds.subalgebraInProof_2.submoduleInProof_12 R₀ 31, c0, ap⟩ := PureShimuraBounds.subalgebraInProof_2.degreeEqPow w D C g s R₀ rootSubalgebra_2
  have m := minpolyIdentity D C g
  obtain ⟨c', _, -, existsIsUnitFactorial⟩ := existsSubgroupIsUnit m.σ rootSubalgebra_2.2.2.1 hT.1
  refine ⟨c + c' + 2, by beta_reduce; omega, by omega, ?_⟩
  clear hT rootSubalgebra_2
  refine And.right (a := True) ⟨trivial, fun p _ e eg o ν z k subringInProof_8 => ?_⟩
  obtain ⟨⟨P, P', hP, hP'⟩, aMembership⟩ := ap p e eg (by omega)
  subst eg
  change AlgebraicNumbersMatrixIntermediate D e.𝔱 e.H₀ e.P₀ at m
  obtain ⟨ρ, sigmaInProof, r⟩ := overSpec m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := isSaturatedComapDistinct w e.toLoc
  have un : ∀ k a b, IsUnit b → (p : e.W) ^ (k + 1) ∣ a - b → IsUnit a := fun k a b x y => h.mvPolynomialIdentity fun t =>
    (h.mem b).1 (by simpa using t.sub ((dvd_pow_self _ k.succ_ne_zero).trans y)) (x.map _)
  obtain ⟨y, d, y1Impl, y2, -, hRLeY⟩ := ChevalleyGroups.StdIsUnitSepData.idealMemAdjoin (H := e.H₀)
    (existsIsUnitFactorial c' le_rfl _ (isUnitFactorial_2 h.hp (by omega) (arithmeticEqMvPolynomial (eqLocusDvdX e.toRingHomSubtype (w.2 p e.toLoc).2.1.1 h.tendstoGtCompletion).1))).1
  obtain ⟨a, x, axImpl, hx⟩ := aMembership {i | e.H₀.wt i = 0} (Subring.subtype _ ∘ y) 1
    (fun σ i j q => not_iff_not.1 ⟨(m.sj σ).countableInProof q, (m.sj σ).valueNeZero_45 q⟩) fun i => ⟨(y i).2, fun b => congrArg Subtype.val (y2 i b)⟩
  choose s hs using m.σ.base.1
  have caImpl : ∀ f : e.W →+* ℂ, f ∘ x ∈ MatrixConditionCondition e.H₀ := fun f i b => (congrArg f ((hx i).2.1 b)).trans (map_zero f)
  have am : ∀ (f : e.W →+* ℂ) i, SplitTorusWeights.coeffGt e.H₀ i (f ∘ x) = f (ad e.H₀.L e.W x i i) := fun f i => congrFun₂ (algebraMapIdentity_2 f x) i i
  have lin : ∀ (f : e.W →+* ℂ) i, f (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) = SplitTorusWeights.coeffGt e.H₀ i (f ∘ x) :=
    fun f i => by
      obtain ⟨t, ht⟩ := oneLeAbsPolynomial m.σ (caImpl f)
      rw [ht, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, ← am, ht, hs]; simp [Pi.single_apply]
  obtain ⟨v, v1, v2, v3⟩ := existsToHomUnitsRange (Set.finite_range _) ρ r e.toRingHomSubtype (mvPowerSeriesDegree e.toLoc) (fun x => ((impIsPrime w).2 p e.toLoc (by omega)).1 x (k + 1))
    (un k) (t := fun k => ad e.H₀.L e.W x (s k) (s k)) (fun k => (congrFun₂ (algebraMapIdentity_2 e.toRingHomSubtype x) _ _).symm.trans (by
      rw [show e.toRingHomSubtype ∘ x = x from funext fun i => (hx i).1])) (fun σ => funext fun k => by
      obtain ⟨j, q⟩ := (m.sj σ).row (s k)
      have := (lin (σ.toRingHom.comp (mvPowerSeriesDegree e.toLoc)) j).trans ((m.sj σ).existsNeZeroInjective (caImpl _) q)
      rw [sigmaInProof σ _ _ q, hs, single_one_vecMul, ← mulVec_mulVec, show e.P₀.map σ *ᵥ (σ.toRingHom.comp (mvPowerSeriesDegree e.toLoc) ∘ x) =
        e.P₀ *ᵥ (mvPowerSeriesDegree e.toLoc ∘ x) from
        (ringHomMapMulVecEq σ.toRingHom e.P₀ (mvPowerSeriesDegree e.toLoc ∘ x)).trans ((congrArg (σ ∘ ·) axImpl.symm).trans (.trans (funext fun i => by
          simp [comapIdentity, isAdicCompleteIdeal]) axImpl)), mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, am] at this
      exact .trans (by simp [mulVec, dotProduct]) this) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ q
      have t : ∀ i, (p : e.W) ^ (0 + 1) ∣ (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) - d i := fun i => by
        have := congrFun₂ (algebraMapIdentity_2 (H := e.H₀) (Subring.subtype _) y) i i
        rw [y1Impl, map_apply, diagonal_apply_eq] at this
        rw [injectiveInProof_88 _ ((lin _ i).trans (am _ i)), show (d i : e.W) = _ from this.symm, ← Matrix.sub_apply, ← L.subIdentity, sumIdentity_18]
        exact Finset.dvd_sum fun c _ => (hx c).2.2.mul_right _
      exact un 0 _ _ ((hRLeY i j q).map (Subring.subtype _)) (by convert (t i).sub (t j) using 1; simp; ring)) ν subringInProof_8
  have toExtInProof_22 : ∀ v, (P * logBound_4 e.H₀ v * P').map (mvPowerSeriesDegree e.toLoc) = e.P₀ * (logBound_4 e.H₀ v).map (mvPowerSeriesDegree e.toLoc) * e.P₀⁻¹ := fun v => by
    rw [Matrix.map_mul, Matrix.map_mul]; exact congrArg₂ (· * _ * ·) hP hP'
  have pi : ∀ x, e.P₀ *ᵥ e.P₀⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  obtain ⟨θ, t1, t2, t3Impl⟩ := pp D p e.w ((P * logBound_4 e.H₀ v * P').map (mvPowerSeriesDegree e.toLoc)) ((P * logBound_4 e.H₀ v⁻¹ * P').map (mvPowerSeriesDegree e.toLoc)) D.y₀
    m.factorialBound.1.1 h.hp (fun x => by
      have : e.P₀⁻¹ * ad D.L ℂ x = ad e.H₀.L ℂ (e.P₀⁻¹ *ᵥ x) * e.P₀⁻¹ := by
        rw [← nonsing_inv_mul_cancel_left _ (ad e.H₀.L ℂ _) u, m.hm, pi, mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
      rw [toExtInProof_22, logBoundIdentity_3, mul_assoc, this, ← mul_assoc, mul_assoc e.P₀, ChevalleyGroups.Decompositions.logBound_51, ← mul_assoc, m.hm]
      simp only [mul_assoc, mulVec_mulVec])
    (by rw [toExtInProof_22, toExtInProof_22, mul_assoc, mul_assoc e.P₀ _ e.P₀⁻¹, nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc, mul_assoc e.P₀,
      ← Matrix.map_mul, ChevalleyGroups.Decompositions.logBoundEqOne, Matrix.map_one _ (map_zero _) (map_one _), mul_one, mul_nonsing_inv _ u])
    (fun σ => by
      rw [toExtInProof_22]
      refine evalIdentityDistinct u σ.toRingHom ?_
      rw [logBound_4, diagonal_map (map_zero _), diagonal_map (map_zero _)]
      exact mvPolynomialEqInr.2 fun i j q => by rw [sigmaInProof σ i j q]; exact v2 σ _)
    (by
      have := (m.aevalIff_3 (e.P₀⁻¹ *ᵥ comapIdentity D.y₀)).1 (by
        rw [pi]; exact L.toCMemIntegralBound.2 fun φ => L.toRMemSubmodule.1 m.factorialBound.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ))
      rw [toExtInProof_22, logBoundIdentity_3, ← mulVec_mulVec, ← mulVec_mulVec]
      refine (congrArg _ (funext fun i => ?_)).trans (pi _)
      rw [logBound_4, mulVec_diagonal]
      by_cases b : e.H₀.wt i = 0
      · rw [b, ChevalleyGroups.Decompositions.oneIdentity_16, Units.val_one, one_mul]
      · rw [this i b, mul_zero])
    fun i j => ⟨(e.ι _).2, (e.ι _).2⟩
  exact ⟨θ, v, t2, t3Impl, by rw [t1, toExtInProof_22, nonsing_inv_mul_cancel_right _ _ u]; rfl, fun k => ChevalleyGroups.Decompositions.singleIdentity_13 v k ▸ v1 _,
    fun x => ⟨(pow_dvd_pow _ k.le_succ).trans (v3 x).1, fun b => (v3 x).2 fun σ => b σ _ (sigmaInProof σ)⟩⟩
theorem _root_.PureShimuraBounds.subalgebraInProof_2.subalgebraSubmodule (w : SubringCountableCondition) : PureShimuraBounds.subalgebraInProof_2.SubgroupTopCondition_3 (PureShimuraBounds.subalgebraInProof_2.submoduleInProof_12 · 33) SubmoduleSystemLogBoundCondition rfl := fun D C g s R₀ rootSubalgebra_2 => by
  have hT := analyticAtEqSum rootSubalgebra_2.1
  have minpolyIdentity := mulNonsingInvIsUnitIffIsUnitDet
  obtain ⟨c, _ : c ≤ PureShimuraBounds.subalgebraInProof_2.submoduleInProof_12 R₀ 32, c0, finrankEqProd⟩ := PureShimuraBounds.subalgebraInProof_2.idealEqLog w D C g s R₀ rootSubalgebra_2
  have m := minpolyIdentity D C g
  obtain ⟨ν₁, _, h₁⟩ := natAbsNeZero rootSubalgebra_2.logHeightLeFinrank_2 hT.1 g.hH.1
  refine ⟨c + ∑ s : Fin g.s.N × Fin g.s.N, 2 ^ (g.H.wt s.1 ⬝ᵥ ν₁ - g.H.wt s.2 ⬝ᵥ ν₁).natAbs + 2, by beta_reduce; omega, by omega, ?_⟩
  clear hT rootSubalgebra_2
  refine And.right (a := True) ⟨trivial, fun p _ e eg o F etaleLam => ?_⟩
  replace finrankEqProd := finrankEqProd p e eg (by omega)
  subst eg
  change AlgebraicNumbersMatrixIntermediate D e.𝔱 e.H₀ e.P₀ at m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := isSaturatedComapDistinct w e.toLoc
  have cm : ∀ {r s t : ℕ} (a : Matrix (Fin r) (Fin s) e.W) (b : Matrix (Fin s) (Fin t) e.W), padicIntDistinct e (a * b) = padicIntDistinct e a * padicIntDistinct e b :=
    fun a b => Matrix.map_mul (f := mvPowerSeriesDegree e.toLoc)
  have q : MatrixStdSurjectiveProjectionData e.H e.H₀ (padicIntDistinct e F * e.P₀) := ⟨e.hH.1, m.σ, fun x => by
    rw [Matrix.mul_assoc, m.hm, ← Matrix.mul_assoc, etaleLam.fr.1.2.1, e.hH.2.1, mulVec_mulVec, Matrix.mul_assoc], fun y => by
      obtain ⟨S, a, -⟩ := etaleLam.sec
      exact ⟨(e.P₀⁻¹ * padicIntDistinct e S) *ᵥ y, by
        rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u, ← cm, a]
        exact (congrArg (· *ᵥ y) (Matrix.map_one _ (map_zero (mvPowerSeriesDegree e.toLoc)) (map_one _))).trans (one_mulVec y)⟩, fun x b => by
      rw [← mulVec_mulVec]
      refine (Submodule.span_le (p := (MatrixConditionCondition e.H).comap (padicIntDistinct e F).mulVecLin)).2 ?_
        (L.submoduleIff_3.2 (L.toCMemIntegralBound.1 ((m.aevalIff_3 x).2 b)) : e.P₀ *ᵥ x ∈ _)
      rintro _ ⟨a, b, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun i => (Complex.ofReal_ratCast (a i)).symm : _ = comapIdentity (isAdicCompleteIdeal a)) (etaleLam.fr.2.2 a b)⟩
  obtain ⟨V, sigmaInProof⟩ := q.sigmaInProof
  have one : ∀ k ν (z : e.Wˣ), e.toRingHomSubtype z = z → ∃ θ v, (∀ k, e.toRingHomSubtype (v k).1 = v k) ∧ PIntegralAutomorphism D p θ ∧ algebraicIndependentEqZero θ D.y₀ = D.y₀ ∧
      padicIntDistinct e F * idealEqFinrank θ = padicIntDistinct e (logBound_4 e.H v * F) ∧ ∀ i, (p : e.W) ^ k ∣ (subMemSubmodule v (e.H.wt i)).1 - (z ^ (e.H.wt i ⬝ᵥ ν)).1 := fun k ν z f => by
    obtain ⟨ν, rfl, -⟩ := q.lift sigmaInProof ν
    obtain ⟨θ, v, a1, a2, a3, a4Impl, ackBound_2⟩ := finrankEqProd ν z k f
    refine ⟨θ, fun k => subMemSubmodule v (V k), fun k => unitsSubalgebraEq a4Impl _, a1, a2, ?_, fun i => by rw [prodZpowProdCommGt, dotProduct_mulVec]; exact (ackBound_2 _).1⟩
    rw [← mul_nonsing_inv_cancel_right _ (idealEqFinrank θ) u, a3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cm]
    rw [show padicIntDistinct e (logBound_4 e.H₀ v) = _ from logBoundIdentity_3 (mvPowerSeriesDegree e.toLoc) v, show padicIntDistinct e (logBound_4 e.H fun k => subMemSubmodule v (V k)) = _ from logBoundIdentity_3 (mvPowerSeriesDegree e.toLoc) _,
      sigmaInProof.logBound_4, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
    simp only [subMemSubmodule, map_prod, map_zpow]
  have tendstoGtAtTop_2 : ∀ v, (∀ k, e.toRingHomSubtype (v k).1 = v k) → logBound_4 e.H v ∈ EvalMeasurableSetCondition e := fun v f => ⟨ChevalleyGroups.Decompositions.coeffIff.2 ⟨v, fun _ => ⟨trivial, trivial⟩, rfl⟩,
    (logBoundIdentity_3 _ v).trans (congrArg _ (funext fun k => Units.ext (f k)))⟩
  refine ⟨fun k t ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := ChevalleyGroups.Decompositions.coeffIff.1 a
    rw [← Finset.univ_prod_mulSingle v]
    refine Finset.prod_induction _ (fun v => ∃ θ, ∃ t' ∈ EvalMeasurableSetCondition e, PIntegralAutomorphism D p θ ∧ algebraicIndependentEqZero θ D.y₀ = D.y₀ ∧ padicIntDistinct e F * idealEqFinrank θ = padicIntDistinct e (t' * F) ∧
      affineHeightIdeal p k t' (logBound_4 e.H v)) (fun v v' ⟨θ, t, a1, ⟨d, a2, a3⟩, a4Impl, ackBound_2, ackBound_3⟩ ⟨θ', t', b1Impl, ⟨d', b2Impl, b3Impl⟩, b4Impl, pointSubmoduleLePow, phiInProof⟩ =>
        ⟨θ * θ', t * t', ⟨mul_mem a1.1 b1Impl.1, by rw [Matrix.map_mul, a1.2, b1Impl.2]⟩, ⟨_, a2.mul_left b2Impl, K.mulApplyOfRealAdd a3 b3Impl⟩,
          by rw [mulIdentity_6, b4Impl, a4Impl], by rw [K.castEqMatrix, ← Matrix.mul_assoc, ackBound_2, cm, Matrix.mul_assoc, pointSubmoduleLePow, ← cm, Matrix.mul_assoc],
          ChevalleyGroups.Decompositions.logBoundIdentity v v' ▸ mulEqLinearMap ackBound_3 phiInProof⟩) ?_ fun r _ => ?_
    · obtain ⟨θ, v, a1, a2, a3, a4Impl, ackBound_2⟩ := one k 0 1 (map_one _)
      exact ⟨θ, _, tendstoGtAtTop_2 v a1, a2, a3, a4Impl, fun i j => by
        rw [logBound_4, logBound_4, diagonal_sub, diagonal_apply]
        exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (by simpa [subMemSubmodule] using ackBound_2 i), fun _ => zero_mem _⟩⟩
    obtain ⟨i, hi⟩ := e.hH.1.base.1 r
    obtain ⟨θ, v', a1, a2, a3, a4Impl, ackBound_2⟩ := one k (Pi.single r 1) (v r) (by
      simpa [logBound_4, hi, ChevalleyGroups.Decompositions.singleIdentity_13] using congrFun₂ b i i)
    exact ⟨θ, _, tendstoGtAtTop_2 v' a1, a2, a3, a4Impl, fun i j => by
      rw [show Pi.mulSingle r (v r) = fun k => v r ^ (Pi.single r 1 : _ → ℤ) k from funext fun k => by
        by_cases g : k = r <;> simp [g], logBound_4, logBound_4, diagonal_sub, diagonal_apply, ChevalleyGroups.Decompositions.powIdentity_27]
      exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (ackBound_2 i), fun _ => zero_mem _⟩⟩
  obtain ⟨z, hz⟩ : IsUnit (2 : e.W) := by simpa using h.int (m := 2) fun z => by have := Int.le_of_dvd two_pos z; omega
  obtain ⟨θ, v, a1, a2, a3, a4Impl, ackBound_2⟩ := one 1 ν₁ z (by rw [hz, map_ofNat])
  refine ⟨θ, fun i => subMemSubmodule v (e.H.wt i), ⟨a2, a3, etaleLam.fr.1, a4Impl.trans (cm _ _), fun i j b => h.mvPolynomialIdentity fun t => (h.mem _).1 ?_
    ((isUnitInProof_56 h hz (sub_dotProduct _ _ ν₁ ▸ h₁ ⟨(i, j), b⟩) ?_).map _), fun i b => by simp [b, ChevalleyGroups.Decompositions.oneIdentity_16],
    fun i => ⟨i, unitsSubalgebraEq a1 _, rfl⟩⟩, fun i => unitsSubalgebraEq a1 _⟩
  · convert t.sub (pow_one (p : e.W) ▸ (ackBound_2 i).sub (ackBound_2 j)) using 1; ring
  · exact (Finset.single_le_sum (f := fun s : Fin e.s.N × Fin e.s.N => 2 ^ (e.H.wt s.1 ⬝ᵥ ν₁ - e.H.wt s.2 ⬝ᵥ ν₁).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))).trans_lt ((Nat.le_add_left _ c).trans_lt ((Nat.le_add_right _ 2).trans_lt o))
end PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
