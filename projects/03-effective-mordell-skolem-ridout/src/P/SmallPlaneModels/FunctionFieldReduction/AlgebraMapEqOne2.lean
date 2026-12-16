module
public import P.SmallPlaneModels.FunctionFieldReduction.MapRingHomEqAevalAeval
public import P.SmallPlaneModels.FunctionFieldReduction.ExistsAlgebraMap2
public import P.SmallPlaneModels.FunctionFieldReduction.TranscendentalTranscendental
public import P.SmallPlaneModels.ChartEquations.DegreeEqNatDegree

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}

theorem aevalAevalEqAlgebraMap_2 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : C) (p : A[X][Y]) :
    aevalAeval x y (p.map (mapRingHom (algebraMap A B))) = aevalAeval x y p := by
  have h : ((aevalAeval x y : B[X][Y] →ₐ[B] C) : B[X][Y] →+* C).comp (mapRingHom (mapRingHom (algebraMap A B))) =
      ((aevalAeval x y : A[X][Y] →ₐ[A] C) : A[X][Y] →+* C) :=
    ringHom_ext (fun a => by simp [aeval_map_algebraMap]) (by simp)
  exact congrArg (fun φ : A[X][Y] →+* C => φ p) h

theorem algebraMapEqAevalAeval {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : B) (p : A[X][Y]) :
    algebraMap B C (aevalAeval x y p) = aevalAeval (algebraMap B C x) (algebraMap B C y) p := by
  have h : (algebraMap B C).comp ((aevalAeval x y : A[X][Y] →ₐ[A] B) : A[X][Y] →+* B) =
      ((aevalAeval (algebraMap B C x) (algebraMap B C y) : A[X][Y] →ₐ[A] C) : A[X][Y] →+* C) :=
    ringHom_ext (fun a => by simp [aeval_algebraMap_apply]) (by simp)
  exact congrArg (fun φ : A[X][Y] →+* C => φ p) h

theorem natDegreeStrictBound_2 {A : Type} [CommRing A] [Nontrivial A] {G : A[X]} (h : G.Monic) :
    (X ^ G.natDegree - G).degree < (G.natDegree : WithBot ℕ) := by
  have h1 : (X ^ G.natDegree : A[X]).degree = G.natDegree := degree_X_pow _
  calc _ < (X ^ G.natDegree : A[X]).degree :=
        degree_sub_lt_left (by rw [h1, degree_eq_natDegree h.ne_zero]) (monic_X_pow _).ne_zero
          (by rw [leadingCoeff_X_pow, h.leadingCoeff])
    _ = _ := h1

theorem mapNatCastMulMemMem {io : Type} [Fintype io] {c : ℕ} {e : io → L} (he : ∀ a, e a ∈ R.W)
    (la : io → Fin (c + 1)) :
    arithmeticInProof_28 e la ∈ R.W ∧ R.existsPresheafStalk (arithmeticInProof_28 e la) = arithmeticInProof_28 (fun a => R.existsPresheafStalk (e a)) la := by
  have hn : ∀ m : ℕ, (m : L) ∈ R.W ∧ R.existsPresheafStalk (m : L) = m := fun m => by
    have h := R.zModIdentity_43 (m : R.W)
    rw [map_natCast] at h
    exact ⟨(m : R.W).2, by simpa using h⟩
  have hmem : ∀ a, ((la a : ℕ) : L) * e a ∈ R.W := fun a => mul_mem (hn _).1 (he a)
  refine ⟨R.W.sum_mem fun a _ => hmem a, ?_⟩
  unfold arithmeticInProof_28
  rw [R.sumIdentity_50 fun a _ => hmem a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [R.huHcardIdentity_2 (hn _).1 (he a), (hn _).2]

variable [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition] {sp : valuationSubringInProof k L → valuationSubringInProof cardFactorial FrameCondition} {A : Dv k L} {s : Fin 3 → L}

theorem MapDomainCondition.aevalAevalInProof_8 (hspImpl : R.MapDomainCondition sp) {f : L} (hf : f ∈ pImpl A) {P : valuationSubringInProof k L}
    (hP : WithZeroExpCondition (A.mapDomain sp) (R.existsPresheafStalk f) (sp P)) : WithZeroExpCondition A f P := by
  have h0 : R.existsPresheafStalk f ≠ 0 := hP.lamNeZero
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact h0 (by simp)
  exact (valuationIdentityIff_6 rEqZero).2 (hspImpl.valuationIdentityIdentity_52 hf h0 ((valuationIdentityIff_6 h0).1 hP))

theorem MapDomainCondition.finrankIdentity_47 (hspImpl : R.MapDomainCondition sp) (hs : ∀ i, s i ∈ pImpl A)
    (hW : ∀ i, s i ∈ R.W) (hc : CommGroupTopologicalSpaceOpenData (A.mapDomain sp) fun i => R.existsPresheafStalk (s i)) :
    CommGroupTopologicalSpaceOpenData A s ∧ arithmeticInProof_10 s ∈ R.W ∧ R.existsPresheafStalk (arithmeticInProof_6 s) = arithmeticInProof_6 (fun i => R.existsPresheafStalk (s i)) ∧
      R.existsPresheafStalk (arithmeticInProof_10 s) = arithmeticInProof_10 (fun i => R.existsPresheafStalk (s i)) ∧
      R.OrthonormalCondition (arithmeticInProof_6 s) fun j : Fin (finrank k⟮arithmeticInProof_6 s⟯ L) => arithmeticInProof_10 s ^ (j : ℕ) := by
  have hc0 := hc.lamNeZero
  have h0 : R.valuationValueGroup (s 0) = 1 := R.isLocalRingIff.1 hc0.1
  obtain ⟨hxW, hxr⟩ := R.mapInvInvOneMem (hW 1) h0
  obtain ⟨hyWImpl, hyr⟩ := R.mapInvInvOneMem (hW 2) h0
  have hArithmeticIdentity_24 : R.existsPresheafStalk (arithmeticInProof_6 s) = arithmeticInProof_6 fun i => R.existsPresheafStalk (s i) := hxr
  have hBlockSizeEqHWdef : arithmeticInProof_6 s ∈ R.W := hxW
  have hyW' : arithmeticInProof_10 s ∈ R.W := hyWImpl
  have hArithmeticIdentity_9 : R.existsPresheafStalk (arithmeticInProof_10 s) = arithmeticInProof_10 fun i => R.existsPresheafStalk (s i) := hyr
  have hNeInProof : ∀ i, R.existsPresheafStalk (s i) ≠ 0 → s i ≠ 0 := fun i h h' => h (by rw [h']; simp)
  have transcendentalAlgebraMap_9 : ∀ P, WithZeroExpCondition A (s 0) P ∨ WithZeroExpCondition A (s 1) P := fun P =>
    (hc.free (sp P)).imp (hspImpl.aevalAevalInProof_8 (hs 0)) (hspImpl.aevalAevalInProof_8 (hs 1))
  have htrImpl : Transcendental cardFactorial (R.existsPresheafStalk (arithmeticInProof_6 s)) := hArithmeticIdentity_24 ▸ hc.transcendental
  have factorialInProof_2 : R.MemTranscendentalTranscendentalData (arithmeticInProof_6 s) := by
    refine ⟨hBlockSizeEqHWdef, htrImpl, ?_⟩
    have h1 := hc.finrankIdentity_3
    have h2 : ((natDegreeBound k (s 1 / s 0))⁻).degree = finrank k⟮arithmeticInProof_6 s⟯ L :=
      degreeEqFinrank (transcendentalInProof htrImpl)
    rw [addIdentity_423 (hs 0) (hs 1) (hNeInProof 0 hc0.1) (hNeInProof 1 hc0.2) transcendentalAlgebraMap_9, map_add, pderivLeTotalDegree, zero_add] at h2
    rw [mapDomainEqDegree_2, ← hArithmeticIdentity_24] at h1
    exact_mod_cast h1.trans h2
  have hfr := factorialInProof_2.finrankGtPow hyW' (by rw [hArithmeticIdentity_24, hArithmeticIdentity_9]; exact hc.intermediateFieldEqTop)
  refine ⟨⟨hs, transcendentalAlgebraMap_9, transcendentalInProof htrImpl, ?_⟩, hyW', hArithmeticIdentity_24, hArithmeticIdentity_9, hfr⟩
  rw [eq_top_iff]
  intro f _
  have hf : f ∈ Submodule.span k⟮arithmeticInProof_6 s⟯ (Set.range fun j : Fin (finrank k⟮arithmeticInProof_6 s⟯ L) =>
      arithmeticInProof_10 s ^ (j : ℕ)) := by
    rw [hfr.submoduleEqTop_6]
    trivial
  have hle : k⟮arithmeticInProof_6 s⟯ ≤ adjoin k {arithmeticInProof_6 s, arithmeticInProof_10 s} :=
    adjoin.mono k _ _ (Set.singleton_subset_iff.2 (by simp))
  refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb) ?_ hf
  · rintro _ ⟨j, rfl⟩
    exact pow_mem (subset_adjoin _ _ (by simp)) _
  · intro c a _ ha
    rw [Algebra.smul_def]
    exact mul_mem (hle c.2) ha

theorem MapDomainCondition.mapRingHomEqAevalAeval_2 [CharZero k] (hspImpl : R.MapDomainCondition sp)
    (hs : ∀ i, s i ∈ pImpl A) (hW : ∀ i, s i ∈ R.W) {MatrixAevalIffCondition : cardFactorial[X][Y]}
    (hc : CoeffConditionNatDegreeMvData (A.mapDomain sp) (fun i => R.existsPresheafStalk (s i)) MatrixAevalIffCondition) :
    ∃ G : R.valuationSubringInProof_11[X][Y], CoeffConditionNatDegreeMvData A s (G.map (mapRingHom (algebraMap R.valuationSubringInProof_11 k))) ∧
      G.map (mapRingHom R.integerInProof_4) = MatrixAevalIffCondition ∧ R.DependentCondition (arithmeticInProof_6 s) ∧
      R.valuationValueGroup (aevalAeval (arithmeticInProof_6 s) (arithmeticInProof_10 s) (derivative G)) = 1 := by
  classical
  obtain ⟨hch, hyWImpl, hxr, hyr, hfr⟩ := hspImpl.finrankIdentity_47 hs hW hc.toCommGroupTopologicalSpaceOpenData
  have hdegImpl : (MatrixAevalIffCondition.natDegree : ℤ) = A.degree := by rw [hc.natDegreeEqDegree, mapDomainEqDegree_2]
  have hpos := hc.finsuppEqAdd.natDegreePos
  obtain ⟨EvalEvalCondition, hG0Impl⟩ := hch.existsTranscendentalCastNatCast (by rw [← hdegImpl, Int.cast_natCast]; exact Nat.cast_ne_zero.2 hpos.ne')
  have hn : EvalEvalCondition.natDegree = finrank k⟮arithmeticInProof_6 s⟯ L := hG0Impl.finsuppEqAdd.natDegree_eq
  have hmonImpl : EvalEvalCondition.Monic := hG0Impl.finsuppEqAdd.monic
  rw [← hn] at hfr
  have hq := natDegreeStrictBound_2 hmonImpl
  have hqW : aevalAeval (arithmeticInProof_6 s) (arithmeticInProof_10 s) (X ^ EvalEvalCondition.natDegree - EvalEvalCondition) ∈ R.W := by
    rw [map_sub, hG0Impl.finsuppEqAdd.aeval_eq_zero, sub_zero, map_pow, aevalAeval_Y]
    exact pow_mem hyWImpl _
  have hqc := (hfr.aevalAevalIffCoeff hq).1 hqW
  have hc0 : ∀ j i, (EvalEvalCondition.coeff j).coeff i ∈ R.valuationSubringInProof_11 := fun j i => by
    have h : EvalEvalCondition = X ^ EvalEvalCondition.natDegree - (X ^ EvalEvalCondition.natDegree - EvalEvalCondition) := by ring
    rw [h, coeff_sub, coeff_sub, coeff_X_pow]
    refine sub_mem ?_ (hqc j i)
    split_ifs
    · rw [coeff_one]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · rw [coeff_zero]
      exact zero_mem _
  obtain ⟨G, hG⟩ := mapRingHomEqA hc0
  have hinj : Function.Injective (mapRingHom (mapRingHom (algebraMap R.valuationSubringInProof_11 k))) :=
    map_injective _ (map_injective _ Subtype.val_injective)
  have monicInProof_33 : G.Monic := monic_of_injective (map_injective _ Subtype.val_injective) (hG ▸ hmonImpl)
  have hRenameIdentity : G.natDegree = EvalEvalCondition.natDegree := by
    rw [← hG, natDegree_map_eq_of_injective (map_injective _ Subtype.val_injective)]
  have logHeightLeFinrank : aevalAeval (arithmeticInProof_6 s) (arithmeticInProof_10 s) G = aevalAeval (arithmeticInProof_6 s) (arithmeticInProof_10 s) EvalEvalCondition := by
    rw [← hG, aevalAevalEqAlgebraMap_2]
  have hxW := hfr.spanEqTop_2.mem
  have hres := R.aevalAevalIdentity_5 hxW hyWImpl G
  have hBaseMembership : G.map (mapRingHom R.integerInProof_4) = MatrixAevalIffCondition := by
    refine eq_of_monic_of_dvd_of_natDegree_le hc.finsuppEqAdd.monic (monicInProof_33.map _) ?_ ?_
    · rw [← hc.finsuppEqAdd.mvPolynomialIffPowerSeries, ← hxr, ← hyr, ← hres.2, logHeightLeFinrank, hG0Impl.finsuppEqAdd.aeval_eq_zero]
      simp
    · rw [monicInProof_33.natDegree_map, hRenameIdentity, hn, hc.finsuppEqAdd.natDegree_eq, ← hxr, hfr.spanEqTop_2.finrank_eq]
  refine ⟨G, hG ▸ hG0Impl, hBaseMembership, hfr.spanEqTop_2.hsOneMem hG0Impl.mvPolynomialInProof_17 (hxr ▸ hc.mvPolynomialInProof_17), ?_⟩
  refine R.isLocalRingIff.1 ?_
  rw [(R.aevalAevalIdentity_5 hxW hyWImpl (derivative G)).2, ← derivative_map, hBaseMembership, hxr, hyr]
  exact hc.finsuppEqAdd.aevalAevalIff.2 hc.mvPolynomialInProof_17

theorem MapDomainCondition.mapRingHomAlgebraMap_2 (hspImpl : R.MapDomainCondition sp) (hW : ∀ i, s i ∈ R.W)
    {G : R.valuationSubringInProof_11[X][Y]} (hG : CoeffConditionNatDegreeMvData A s (G.map (mapRingHom (algebraMap R.valuationSubringInProof_11 k))))
    (hc : CoeffConditionNatDegreeMvData (A.mapDomain sp) (fun i => R.existsPresheafStalk (s i)) (G.map (mapRingHom R.integerInProof_4))) {P : valuationSubringInProof k L}
    (hP : MvPolynomialSubtypeCondition (arithmeticInProof_6 fun i => R.existsPresheafStalk (s i)) (arithmeticInProof_10 fun i => R.existsPresheafStalk (s i))
      (G.map (mapRingHom R.integerInProof_4)) (sp P)) :
    MvPolynomialSubtypeCondition (arithmeticInProof_6 s) (arithmeticInProof_10 s) (G.map (mapRingHom (algebraMap R.valuationSubringInProof_11 k))) P := by
  have hc0 := hc.lamNeZero
  have h0 : R.valuationValueGroup (s 0) = 1 := R.isLocalRingIff.1 hc0.1
  obtain ⟨hxW, hxr⟩ := R.mapInvInvOneMem (hW 1) h0
  obtain ⟨hyWImpl, hyr⟩ := R.mapInvInvOneMem (hW 2) h0
  have hBlockSizeEqHWdef : arithmeticInProof_6 s ∈ R.W := hxW
  have hyW' : arithmeticInProof_10 s ∈ R.W := hyWImpl
  have hArithmeticIdentity_24 : R.existsPresheafStalk (arithmeticInProof_6 s) = arithmeticInProof_6 fun i => R.existsPresheafStalk (s i) := hxr
  have hArithmeticIdentity_9 : R.existsPresheafStalk (arithmeticInProof_10 s) = arithmeticInProof_10 fun i => R.existsPresheafStalk (s i) := hyr
  have hMapRingHomIdentity_5 : (G.map (mapRingHom R.integerInProof_4)).natDegree =
      (G.map (mapRingHom (algebraMap R.valuationSubringInProof_11 k))).natDegree := by
    have h1 := hc.natDegreeEqDegree
    rw [mapDomainEqDegree_2] at h1
    exact_mod_cast h1.trans hG.natDegreeEqDegree.symm
  have hderImpl := R.aevalAevalIdentity_5 hBlockSizeEqHWdef hyW' (derivative G)
  have hres : R.existsPresheafStalk (natDegreeAevalAeval s (G.map (mapRingHom (algebraMap R.valuationSubringInProof_11 k)))) =
      natDegreeAevalAeval (fun i => R.existsPresheafStalk (s i)) (G.map (mapRingHom R.integerInProof_4)) := by
    unfold natDegreeAevalAeval
    rw [derivative_map, aevalAevalEqAlgebraMap_2, R.huHcardIdentity_2 (pow_mem (hW 0) _) hderImpl.1, R.powIdentity_31,
      hderImpl.2, derivative_map, hMapRingHomIdentity_5, hArithmeticIdentity_24, hArithmeticIdentity_9]
  rw [← hG.natDegreeIff]
  rw [← hc.natDegreeIff] at hP
  refine hspImpl.aevalAevalInProof_8 hG.natDegreeMembership ?_
  rw [hres, Finsupp.mapDomain_smul, ← hMapRingHomIdentity_5]
  exact hP

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L]

variable (F) in
theorem MapDomainCondition.algebraMapEqOne_5 [CharZero k] (hspImpl : R.MapDomainCondition sp) {s : Fin 3 → K}
    (hs : ∀ i, algebraMap K L (s i) ∈ pImpl A) (hW : ∀ i, algebraMap K L (s i) ∈ R.W) {MatrixAevalIffCondition : cardFactorial[X][Y]}
    (hc : CoeffConditionNatDegreeMvData (A.mapDomain sp) (fun i => R.existsPresheafStalk (algebraMap K L (s i))) MatrixAevalIffCondition) :
    ∃ G : F[X][Y], CoeffConditionNatDegreeMvData A (fun i => algebraMap K L (s i)) (G.map (mapRingHom (algebraMap F k))) ∧
      (∀ j i, algebraMap F L ((G.coeff j).coeff i) ∈ R.W ∧
        R.cardFactorial_5 (algebraMap F k ((G.coeff j).coeff i)) = (MatrixAevalIffCondition.coeff j).coeff i) ∧
      (R.OrthonormalCondition (algebraMap K L (s 1 / s 0)) fun j : Fin G.natDegree => algebraMap K L (s 2 / s 0) ^ (j : ℕ)) ∧
      algebraMap K L (s 2 / s 0) ∈ R.W ∧ R.DependentCondition (algebraMap K L (s 1 / s 0)) ∧
      R.valuationValueGroup (algebraMap K L (aevalAeval (s 1 / s 0) (s 2 / s 0) (derivative G))) = 1 := by
  obtain ⟨G, hG, hBaseMembership, hprim, hvImpl⟩ := hspImpl.mapRingHomEqAevalAeval_2 hs hW hc
  obtain ⟨-, hyWImpl, -, -, hfr⟩ := hspImpl.finrankIdentity_47 hs hW hc.toCommGroupTopologicalSpaceOpenData
  obtain ⟨matrixInProof_61, hEBound_2⟩ : ∃ matrixInProof_61, G.map (mapRingHom (algebraMap R.valuationSubringInProof_11 k)) = matrixInProof_61 := ⟨_, rfl⟩
  rw [hEBound_2] at hG
  have hx : algebraMap K L (s 1 / s 0) = arithmeticInProof_6 fun i => algebraMap K L (s i) := map_div₀ _ _ _
  have hy : algebraMap K L (s 2 / s 0) = arithmeticInProof_10 fun i => algebraMap K L (s i) := map_div₀ _ _ _
  have hmonImpl : matrixInProof_61.Monic := hG.finsuppEqAdd.monic
  have hplImpl : TranscendentalTranscendentalMonic (algebraMap K L (s 1 / s 0)) (algebraMap K L (s 2 / s 0)) matrixInProof_61 := by
    rw [hx, hy]
    exact hG.finsuppEqAdd
  have hFrMembership : R.OrthonormalCondition (algebraMap K L (s 1 / s 0))
      fun j : Fin matrixInProof_61.natDegree => algebraMap K L (s 2 / s 0) ^ (j : ℕ) := by
    rw [hx, hy, hG.finsuppEqAdd.natDegree_eq]
    exact hfr
  obtain ⟨q₀, hq₀, -⟩ := hFrMembership.mapRingHomEqAevalAeval F (natDegreeStrictBound_2 hmonImpl)
    (f := (s 2 / s 0) ^ matrixInProof_61.natDegree)
    (by rw [map_sub, hplImpl.aeval_eq_zero, sub_zero, map_pow, aevalAeval_Y, map_pow])
  have hG₀ : (X ^ matrixInProof_61.natDegree - q₀).map (mapRingHom (algebraMap F k)) = matrixInProof_61 := by
    rw [Polynomial.map_sub, hq₀, Polynomial.map_pow, map_X, sub_sub_cancel]
  have hdegImpl : (X ^ matrixInProof_61.natDegree - q₀).natDegree = matrixInProof_61.natDegree :=
    (natDegree_map_eq_of_injective (map_injective _ (algebraMap F k).injective) _).symm.trans
      (congrArg natDegree hG₀)
  have hcoefImpl : ∀ j i, algebraMap F k (((X ^ matrixInProof_61.natDegree - q₀).coeff j).coeff i) = ((G.coeff j).coeff i : k) :=
    fun j i => by
      have h := congrArg (fun p : k[X][Y] => (p.coeff j).coeff i) (hG₀.trans hEBound_2.symm)
      simp only [coeff_map, coe_mapRingHom] at h
      exact h
  refine ⟨X ^ matrixInProof_61.natDegree - q₀, hG₀ ▸ hG, fun j i => ⟨?_, ?_⟩, ?_, hy ▸ hyWImpl, hx ▸ hprim, ?_⟩
  · rw [IsScalarTower.algebraMap_apply F k L, hcoefImpl]
    exact ((G.coeff j).coeff i).2
  · rw [hcoefImpl, integerIdentity, ← hBaseMembership]
    simp only [coeff_map, coe_mapRingHom]
  · rw [hdegImpl]
    exact hFrMembership
  · rw [algebraMapEqAevalAeval, hx, hy, ← aevalAevalEqAlgebraMap_2 (B := k), ← derivative_map, hG₀, ← hEBound_2,
      derivative_map, aevalAevalEqAlgebraMap_2]
    exact hvImpl

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
