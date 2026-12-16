module
public import P.SmallPlaneModels.ChartEquations.CoeffConditionSubmoduleCondition
public import P.SmallPlaneModels.ChartEquations.TEqZero

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, submoduleInProof_4 (k o) (K o)] {σ : DepTauCardDepData}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.mvPowerSeries_2 → B[X][Y]}

namespace DepTauCardDepData

omit [∀ o, CharZero (k o)] in
private theorem baseIdentity_9 {R : Type} [CommRing R] (N' : σ.mvPowerSeries_2 → R[X][Y]) (M : Fin 2 → R[X][Y]) {d : ℕ}
    (T : Fin 2 × ArithmeticCarrier_4 d → R) :
    ∑ l : Fin 2 × ArithmeticCarrier_4 d, T l • (σ.irredInProof_2 N' (σ.base l.1) d
        (monomial l.2.1.2.val (monomial l.2.1.1.val 1)) * M l.1) =
      ∑ b, σ.irredInProof_2 N' (σ.base b) d (arithmeticGt_3 fun q => T (b, q)) * M b := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [monomialIdentity_4, irredInProof_2, sumIdentity_179, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_assoc]
  rfl

omit [∀ o, CharZero (k o)] in
private theorem aevalAevalIdentity_29 {F L : Type} [Field F] [Field L] [Algebra F L] {x y : L}
    {G' : σ.Γ → F[X][Y]} {N' : σ.mvPowerSeries_2 → F[X][Y]} (h : σ.MonicMonicNatDegreeEqEtaData x y G' N') (c : σ.Γ) (j : Fin 3) :
    σ.chartSize_3 x y G' N' c j / σ.chartSize_3 x y G' N' c 0 * aevalAeval x y (N' (σ.s c 0)) =
      aevalAeval x y (N' (σ.s c j)) := by
  have h1 := h.aevalAevalNeZero.2.2
  have h2 : aevalAeval x y (N' (σ.s c 0)) ≠ 0 := by
    intro e
    apply h.ne_zero c
    simp only [chartSize_3, chartSize_4, aevalAevalDerivative, e, zero_div]
  simp only [chartSize_3, chartSize_4, aevalAevalDerivative]
  field_simp

omit [∀ o, CharZero (k o)] in
private theorem mapRingHomIff {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {G' : σ.Γ → R[X][Y]}
    {N' : σ.mvPowerSeries_2 → R[X][Y]} {c : σ.Γ} {w : ℕ} {u u' : R[X][Y]} (hT : σ.ModelDerivationCondition G' N' c w u u') :
    σ.ModelDerivationCondition (fun c => (G' c).map (mapRingHom f)) (fun s => (N' s).map (mapRingHom f)) c w
      (u.map (mapRingHom f)) (u'.map (mapRingHom f)) := by
  have := Polynomial.map_dvd (mapRingHom f) hT
  simpa only [ModelDerivationCondition, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, derivative_map,
    mapRingHomIdentity_10, mapRingHomIdentity_3, mapRingHomIdentity_8] using this

omit [∀ o, CharZero (k o)] [∀ o, IsAlgClosed (k o)] in
private theorem mulIdentityPolynomial (hB : EqZeroSolveMatrixMapRingHomData ev) {G' : σ.Γ → B[X][Y]} {N' : σ.mvPowerSeries_2 → B[X][Y]} {c : σ.Γ}
    {w : ℕ} {u u' : B[X][Y]} (hG : (G' σ.chartSize).Monic)
    (h : ∀ o, σ.ModelDerivationCondition (fun c => (G' c).map (mapRingHom (ev o))) (fun s => (N' s).map (mapRingHom (ev o))) c
      w (u.map (mapRingHom (ev o))) (u'.map (mapRingHom (ev o)))) :
    σ.ModelDerivationCondition G' N' c w u u' := by
  refine hB.mulIdentity_10 hG fun o => ?_
  have := h o
  simpa only [ModelDerivationCondition, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, derivative_map,
    mapRingHomIdentity_10, mapRingHomIdentity_3, mapRingHomIdentity_8] using this

omit [∀ o, CharZero (k o)] in
private theorem mapRingHomIdentity_13 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (a : Fin (n + 1) × Fin (n - 1)) : (arithmeticPolynomial R n a).map (mapRingHom f) = arithmeticPolynomial S n a := by
  simp [arithmeticPolynomial]

theorem MapRingHomCondition.valuationSubringEqS (h : σ.MapRingHomCondition ev ξ υ G N) (hB : EqZeroSolveMatrixMapRingHomData ev) :
    ∃ u : Fin 2 → B[X][Y], (∀ j, σ.CoeffConditionSubmoduleCondition ev ξ υ G 40 (u j)) ∧
      G σ.chartSize ∣ N (σ.s (σ.base 1) 0) ^ 19 - (u 0 * N (σ.s σ.chartSize 0) ^ 9 +
        u 1 * (N (σ.s σ.chartSize 0) ^ 8 * derivative (G σ.chartSize) ^ (4 * σ.irredInProof))) := by
  obtain ⟨u, hu, hdvd⟩ := h.fNeSubalgebra hB (J := Fin 2) (w := fun _ => 40) (fun _ => by norm_num)
    (N (σ.s (σ.base 1) 0) ^ 19)
    ![N (σ.s σ.chartSize 0) ^ 9, N (σ.s σ.chartSize 0) ^ 8 * derivative (G σ.chartSize) ^ (4 * σ.irredInProof)]
    fun o => by
      obtain ⟨α, hα, γ, hγ, e⟩ := (h o).valuationSubringEqS
      refine ⟨![α, γ], fun j => by fin_cases j <;> assumption, ?_⟩
      have hy := (h o).chartMonic.aevalAevalNeZero.2.2
      simp only [chartSize_3, chartSize_4, aevalAevalDerivative] at e hy
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.map_pow, Polynomial.map_mul, map_pow, map_mul, derivative_map] at e hy ⊢
      set y := aevalAeval (ξ o) (υ o) ((derivative (G σ.chartSize)).map (mapRingHom (ev o)))
      have e2 : aevalAeval (ξ o) (υ o) ((N (σ.s (σ.base 1) 0)).map (mapRingHom (ev o))) ^ 19 =
          (y ^ (4 * σ.irredInProof)) ^ 19 * (α * (aevalAeval (ξ o) (υ o) ((N (σ.s σ.chartSize 0)).map
            (mapRingHom (ev o))) / y ^ (4 * σ.irredInProof)) ^ 9 + γ * (aevalAeval (ξ o) (υ o)
            ((N (σ.s σ.chartSize 0)).map (mapRingHom (ev o))) / y ^ (4 * σ.irredInProof)) ^ 8) := by
        rw [← e, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hy))]
      rw [e2]
      field_simp
      ring
  refine ⟨u, hu, ?_⟩
  convert hdvd using 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem MapRingHomCondition.coreInProof_6 (h : σ.MapRingHomCondition ev ξ υ G N) (hB : EqZeroSolveMatrixMapRingHomData ev)
    (hN : ∀ s, CoeffCondition_5 (σ.wt s * σ.irredInProof ^ 2) (N s)) (hinf : σ.ChartSizeBaseCondition G N) :
    ∃ x : σ.EqnNumUnitIrredCases → B, Core x ∧ kerEqIdeal x = G ∧ chartSize_2 x = N := by
  classical
  have hmonImpl := fun c => h.orderEqLeadingCoeff hB c
  have hreg : ∀ s, σ.CoeffConditionSubmoduleCondition ev ξ υ G (σ.wt s) (N s) := fun s => ⟨hN s, fun o => (h o).mem s⟩
  choose univSupValuePos_2 univSupValuePos using fun c s => h.univSup_10 hB c (σ.valuePos_27 s) (hreg s)
  let mvPolynomialArrIdentity : ∀ c s, ArithmeticCarrier_4 (σ.wt s * σ.irredInProof ^ 2) → B := fun c s =>
    if c = σ.chartSize then coeffInProof_6 _ (N s) else univSupValuePos_2 c s
  have hArithmeticGtIdentity : ∀ s, arithmeticGt_3 (mvPolynomialArrIdentity σ.chartSize s) = N s := fun s => by
    simp only [mvPolynomialArrIdentity, ↓reduceIte]
    exact arithmeticGtEqU (hN s)
  have hT : ∀ c s, σ.ModelDerivationCondition G N c (σ.wt s) (N s) (arithmeticGt_3 (mvPolynomialArrIdentity c s)) := by
    intro c s
    by_cases hc : c = σ.chartSize
    · rw [hc, hArithmeticGtIdentity]
      exact mulIdentityPolynomial hB (hmonImpl _).1 fun o => ((h o).chartMonic.iffAevalAevalDerivative σ.chartSize _
        ((hN s).map _)).2 ((h o).chartMonic.onePowMulOneEq _ _).symm
    · simp only [mvPolynomialArrIdentity, hc, ↓reduceIte]
      exact univSupValuePos c s
  have hvalImpl : ∀ o c s, σ.chartSize_4 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) (σ.wt s)
      ((N s).map (mapRingHom (ev o))) = σ.etaInProof (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
        (fun s => (N s).map (mapRingHom (ev o))) c (σ.wt s) ((arithmeticGt_3 (mvPolynomialArrIdentity c s)).map (mapRingHom (ev o))) :=
    fun o c s => ((h o).chartMonic.iffAevalAevalDerivative c _ ((coeffConditionArithmeticGt _).map _)).1 (mapRingHomIff _ (hT c s))
  have hunit : ∀ c, ∃ A : ArithmeticCarrier_4 (σ.irredInProof + 8) → B, G c ∣ derivative (G c) ^ (4 * σ.irredInProof + 1) -
      arithmeticGt_3 (mvPolynomialArrIdentity c (σ.s c 0)) * arithmeticGt_3 A := by
    intro c
    refine hB.subDivisibility_5 (hmonImpl c).1 (LinearMap.mulLeft B (arithmeticGt_3 (mvPolynomialArrIdentity c (σ.s c 0))))
      (fun o => LinearMap.mulLeft (k o) ((arithmeticGt_3 (mvPolynomialArrIdentity c (σ.s c 0))).map (mapRingHom (ev o))))
      (fun o q => by simp [Polynomial.map_mul]) fun o => ?_
    have e1 := hvalImpl o c (σ.s c 0)
    have e2 := congrArg (fun w => σ.etaInProof (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) c w ((arithmeticGt_3 (mvPolynomialArrIdentity c (σ.s c 0))).map (mapRingHom (ev o))))
      (σ.hEqInProof_3 c 0)
    have e3Impl := congrArg (fun w => σ.chartSize_4 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) w
      ((N (σ.s c 0)).map (mapRingHom (ev o)))) (σ.hEqInProof_3 c 0)
    obtain ⟨V, hV, hRangeNotMem⟩ := (h o).coeffConditionDvdDerivative c
      (u := (arithmeticGt_3 (mvPolynomialArrIdentity c (σ.s c 0))).map (mapRingHom (ev o))) (by
        simp only [chartSize_3]
        rw [← e3Impl, e1, e2])
    refine ⟨V, hV, ?_⟩
    simpa [Polynomial.map_pow, derivative_map] using hRangeNotMem
  have hirr : ∀ c, ∃ L : Fin (σ.irredInProof + 1) × Fin (σ.irredInProof - 1) → ArithmeticCarrier_4 (4 * σ.irredInProof) → B,
      CoeffCondition_9 L fun a => arithmeticGt (G c) (derivative (G c)) (arithmeticPolynomial B σ.irredInProof a) %ₘ G c := by
    intro c
    obtain ⟨hm, -, hG, hG'⟩ := hmonImpl c
    refine hB.existsHfieldMatrix hm hG'
      (fun a => (hG.arithmeticGt hG.derivPowerSeries (coeffCondition_32 a)).mono ?_) fun o t ht => ?_
    · have := σ.twoLeUnfoldLe
      omega
    · simp only [← mapRingHomIdentity_2, mapRingHomIdentity_13, ← derivative_map] at ht
      exact ((h o).chartImpl c).finsuppEqAdd.tEqZero_4 ((h o).natDegree_eq c) t ht
  have hnz : ∀ c, ∃ L : Unit → ArithmeticCarrier_4 (4 * σ.irredInProof ^ 3) → B,
      CoeffCondition_9 L fun _ => (N (σ.s c 0) * σ.derivativeInProof_3 G N c) %ₘ G σ.chartSize := by
    intro c
    obtain ⟨hm, -, -, hG'⟩ := hmonImpl σ.chartSize
    have h4 : ∀ j, CoeffCondition_5 (4 * σ.irredInProof ^ 2) (N (σ.s c j)) := fun j => by
      have := hN (σ.s c j)
      rwa [σ.hEqInProof_3] at this
    refine hB.existsHfieldMatrix hm hG'
      (fun _ => ((h4 0).mul (CoeffCondition_5.rangeNatDegree_3 (h4 0) (h4 1) (h4 2) (σ.irredInProof - 1)
        (derivative (G c)))).mono ?_) fun o t ht => ?_
    · obtain ⟨m, hm'⟩ : ∃ m, σ.irredInProof = m + 1 := ⟨σ.irredInProof - 1, by have := σ.twoLeUnfoldLe; omega⟩
      rw [hm', Nat.add_sub_cancel]
      exact le_of_eq (by ring)
    · have hp := (h o).chartMonic
      have h0 := hp.aevalAevalNeZero.1.mvPolynomialIffPowerSeries.2 ht
      simp only [Finset.univ_unique, Finset.sum_singleton, map_smul] at h0
      funext a
      rcases smul_eq_zero.1 h0 with h1 | h1
      · exact h1
      · exfalso
        apply ((h o).chartImpl c).valueNeZero_119
        rw [← hp.mulIdentity_175 c]
        simp only [chartSize_4, aevalAevalDerivative, mapRingHomIdentity_3, ← Polynomial.map_mul, h1, zero_div]
  have hcov : ∀ b j, ∃ T : Fin 2 × ArithmeticCarrier_4 (3 * σ.irredInProof + 1) → B,
      G σ.chartSize ∣ N (σ.s (σ.base b) j) ^ (4 * σ.irredInProof + 1) - ∑ b', σ.irredInProof_2 N (σ.base b')
        (3 * σ.irredInProof + 1) (arithmeticGt_3 fun q => T (b', q)) *
          (N (σ.s (σ.base b') 0) * σ.derivativeInProof_3 G N (σ.base b')) := by
    intro b j
    refine (hB.pNeCoeff (κ := Unit) (fun _ => (hmonImpl σ.chartSize).1)
      (c := fun _ => N (σ.s (σ.base b) j) ^ (4 * σ.irredInProof + 1))
      (fun _ (l : Fin 2 × ArithmeticCarrier_4 (3 * σ.irredInProof + 1)) => σ.irredInProof_2 N (σ.base l.1) (3 * σ.irredInProof + 1)
        (monomial l.2.1.2.val (monomial l.2.1.1.val 1)) *
        (N (σ.s (σ.base l.1) 0) * σ.derivativeInProof_3 G N (σ.base l.1))) fun o => ?_).imp fun T hT' => ?_
    · obtain ⟨A, hA, hRangeNotMem⟩ := (h o).coeffConditionDvdBase (σ.base b) j
      refine ⟨fun l => coeffInProof_6 _ (A l.1) l.2, fun _ => ?_⟩
      have e := baseIdentity_9 (d := 3 * σ.irredInProof + 1) (fun s => (N s).map (mapRingHom (ev o)))
        (fun b' => (N (σ.s (σ.base b') 0)).map (mapRingHom (ev o)) *
          σ.derivativeInProof_3 (fun c => (G c).map (mapRingHom (ev o))) (fun s => (N s).map (mapRingHom (ev o))) (σ.base b'))
        fun l => coeffInProof_6 _ (A l.1) l.2
      simp only [arithmeticGtEqU (hA _)] at e
      simp only [Polynomial.map_mul, Polynomial.map_pow, ← mapRingHomIdentity_10, ← mapRingHomIdentity_3, Polynomial.map_monomial,
        coe_mapRingHom, map_one]
      rw [e]
      exact hRangeNotMem
    · have := hT' ()
      rwa [baseIdentity_9 N (fun b' => N (σ.s (σ.base b') 0) * σ.derivativeInProof_3 G N (σ.base b'))] at this
  have hbase : ∀ o, σ.MonicMonicNatDegreeEqEtaData (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) := fun o => (h o).chartMonic
  have hPowEqLtTwoPowSelf : G σ.chartSize ∣ N (σ.s σ.chartSize 1) - C X * N (σ.s σ.chartSize 0) := by
    refine hB.mulIdentity_10 (hmonImpl _).1 fun o => ?_
    apply (hbase o).aevalAevalNeZero.1.mvPolynomialIffPowerSeries.1
    have e := aevalAevalIdentity_29 (hbase o) σ.chartSize 1
    have hx := (hbase o).hChartSizeIdentity
    simp only [toAffinePoint_4, arithmeticInProof_6] at hx
    rw [hx] at e
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, Polynomial.map_C, coe_mapRingHom,
      Polynomial.map_X, aevalAeval_X]
    rw [← e, sub_self]
  have hAlgebraMapEqHb : G σ.chartSize ∣ N (σ.s σ.chartSize 2) - Y * N (σ.s σ.chartSize 0) := by
    refine hB.mulIdentity_10 (hmonImpl _).1 fun o => ?_
    apply (hbase o).aevalAevalNeZero.1.mvPolynomialIffPowerSeries.1
    have e := aevalAevalIdentity_29 (hbase o) σ.chartSize 2
    have hy := (hbase o).hChartSizeIdentity_2
    simp only [toAffinePoint_5, arithmeticInProof_10] at hy
    rw [hy] at e
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, Polynomial.map_X, aevalAeval_Y]
    rw [← e, sub_self]
  have hConeMemRange : ∀ c, G σ.chartSize ∣ σ.irredInProof_2 N c σ.irredInProof (G c) := by
    intro c
    refine hB.mulIdentity_10 (hmonImpl _).1 fun o => ?_
    apply (hbase o).aevalAevalNeZero.1.mvPolynomialIffPowerSeries.1
    rw [← mapRingHomIdentity_10, aevalAevalIdentity_4 (aevalAevalIdentity_29 (hbase o) c 1) (aevalAevalIdentity_29 (hbase o) c 2)
      ((hmonImpl c).2.2.1.map _)]
    have := ((h o).chartImpl c).finsuppEqAdd.aeval_eq_zero
    simp only [arithmeticInProof_6, arithmeticInProof_10] at this
    rw [this, mul_zero]
  choose U hU using hunit
  choose StarIdentityConstantCoeffCondition isIntegralInProof_182 using hirr
  choose addSubgroupInProof hOneLeLog_2 using hnz
  choose inrInl isPreconnectedInProof_12 using hcov
  let x : σ.EqnNumUnitIrredCases → B := fun v => match v with
    | .eqn c q => coeffInProof_6 σ.irredInProof (G c) q
    | .num c s q => mvPolynomialArrIdentity c s q
    | .unit c q => U c q
    | .cover b j b' q => inrInl b j (b', q)
    | .irred c a q => StarIdentityConstantCoeffCondition c a q
    | .nonzero c q => addSubgroupInProof c () q
  have hE : kerEqIdeal x = G :=
    funext fun c => gIdentity_31 (hmonImpl c).2.1 (hmonImpl c).2.2.1
  have hMulIdentityEqSqrt : chartSize_2 x = N := funext hArithmeticGtIdentity
  have hEb : polynomialMvPolynomial_12 x = G σ.chartSize := congrFun hE _
  refine ⟨x, ⟨fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, fun c => ?_, fun c s => ?_, fun b j => ?_, ?_⟩,
    hE, hMulIdentityEqSqrt⟩
  · rw [hE]
    exact isIntegralInProof_182 c
  · rw [hE]
    exact dvd_sub_comm.1 (hU c)
  · rw [hE, hMulIdentityEqSqrt, hEb]
    exact hOneLeLog_2 c
  · rw [hMulIdentityEqSqrt, hEb]
    exact hPowEqLtTwoPowSelf
  · rw [hMulIdentityEqSqrt, hEb]
    exact hAlgebraMapEqHb
  · rw [hE, hMulIdentityEqSqrt, hEb]
    exact hConeMemRange c
  · rw [hE, hMulIdentityEqSqrt]
    exact hT c s
  · rw [hE, hMulIdentityEqSqrt, hEb]
    exact isPreconnectedInProof_12 b j
  · rw [hE, hMulIdentityEqSqrt]
    exact hinf

omit [∀ o, IsAlgClosed (k o)] [∀ o, submoduleInProof_4 (k o) (K o)] [∀ o, CharZero (k o)] in
theorem MapRingHomCondition.existsCharZeroIsAlgClosed_6 {x : σ.EqnNumUnitIrredCases → B} (h : σ.MapRingHomCondition ev ξ υ (kerEqIdeal x) (chartSize_2 x))
    (hB : EqZeroSolveMatrixMapRingHomData ev) {α : Type} [Fintype α] [DecidableEq α] {w d : ℕ} {f : α → σ.mvPowerSeries_2} (hf : ∀ a, σ.wt (f a) = w)
    (hd : w * σ.irredInProof ^ 2 ≤ d)
    (hind : ∀ o, LinearIndependent (k o) fun a => σ.chartSizeMapRingHom ev ξ υ (kerEqIdeal x) o w (chartSize_2 x (f a))) :
    ∃ L : α → ArithmeticCarrier_4 d → B, LinearIndependentAdjoinCondition x f L := by
  obtain ⟨hm, -, -, hd'⟩ := h.orderEqLeadingCoeff hB σ.chartSize
  refine hB.existsHfieldMatrix hm hd' (fun a => (coeffCondition_12 x _ _).mono (by rw [hf a]; exact hd))
    fun o t ht => ?_
  have hp := (h o).chartMonic.aevalAevalNeZero
  have key := (hp.1.subIff_23 hp.2.1 σ.irredInProof w
    (∑ a, t a • (chartSize_2 x (f a)).map (mapRingHom (ev o))) 0).2 (by simpa using ht)
  rw [sumIdentity_87] at key
  funext a
  refine Fintype.linearIndependent_iff.1 (hind o) t ?_ a
  simpa [chartSizeMapRingHom, chartSize_4, aevalAevalDerivative] using key

end DepTauCardDepData

end Arithmetic.CurveReduction
