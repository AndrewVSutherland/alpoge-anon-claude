import P.SiegelThetaBounds.ThetaCharacteristics.MatrixValuation
import P.SiegelThetaBounds.ThetaCharacteristics.SubgroupEquiv

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.hPowIdentity_8
open Matrix SiegelModularVarieties SiegelModularVarieties.hPowIdentity_8 OptimalSubvarieties.ThetaGaloisOrbits
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity EvenAevalIdentityValuationData matrixInProof_49 SubgroupCondition Dv)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma zIdentityMvPolynomialEq {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsAlgebraicValuationCondition O σ) {ω : ℂ} {n : ℕ} (valuationLeOne : O.valuation (n : ℂ) = 1)
    (e : ω ^ n = 1) : σ ω = ω := OfAssociativeAlgebraOfAssociativeTheory.zIdentity_26 h valuationLeOne e
lemma mvPolynomialEqOne_5 {M : ℕ} (M0 : M ≠ 0) : ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ (8 * M ^ 2) = 1 := by
  have := (isPrimitiveRoot (n := 8 * M ^ 2) (by positivity)).pow_eq_one
  rw [← this, ThetaGaloisOrbits.mvPolynomialInProof_7]; push_cast; rfl
lemma subMembership {M L : ℕ} (hM : 64 ∣ M) {O : ValuationSubring ℂ} (v1 : O.valuation (M * L : ℂ) = 1) : ∃ k, k ≠ 0 ∧ M = 4 * k ∧
    O.valuation 2 = 1 ∧ O.valuation (M : ℂ) = 1 ∧ O.valuation (L : ℂ) = 1 := by
  obtain ⟨valuationInProof_88, matrixInProof_152⟩ := powEqOne_3 O.valuation (valuationEqOne_19 _ M) (valuationEqOne_19 _ L) v1
  obtain ⟨k, hk⟩ : ∃ k, M = 4 * k := dvd_trans (by norm_num) hM
  exact ⟨k, by rintro rfl; simp [hk] at valuationInProof_88, hk, (powEqOne_3 O.valuation (by simpa using valuationEqOne_19 O.valuation 2)
    (valuationEqOne_19 _ (2 * k)) (by rw [← valuationInProof_88, hk]; congr 1; push_cast; ring)).1, valuationInProof_88, matrixInProof_152⟩
lemma mvPolynomialIdentity_115 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsAlgebraicValuationCondition O σ) {L : ℕ} (v2 : O.valuation 2 = 1)
    (matrixInProof_152 : O.valuation (L : ℂ) = 1) : σ (ThetaGaloisOrbits.mvPolynomialInProof_7 L) = ThetaGaloisOrbits.mvPolynomialInProof_7 L ∧ σ (matrixInProof_49 (2 * L) 1) = matrixInProof_49 (2 * L) 1 := by
  have k : ∀ L : ℕ, O.valuation (L : ℂ) = 1 → σ (ThetaGaloisOrbits.mvPolynomialInProof_7 L) = ThetaGaloisOrbits.mvPolynomialInProof_7 L := fun L matrixInProof_152 =>
    zIdentityMvPolynomialEq h (by push_cast; rw [show (8 : ℂ) = 2 ^ 3 by norm_num, map_mul, map_pow, map_pow, v2, matrixInProof_152]; simp)
      (mvPolynomialEqOne_5 (by rintro rfl; simp at matrixInProof_152))
  refine ⟨k L matrixInProof_152, ?_⟩
  have := k (2 * L) (by push_cast; rw [map_mul, v2, matrixInProof_152, one_mul])
  simpa only [ThetaGaloisOrbits.mvPolynomialInProof_7, matrixInProof_49, Int.cast_one] using this
lemma mapMulLie {G L : ℕ} {𝔥 lieInProof_140 : Lie G} {u u' : matrixSymplecticGroup G ℤ} (c : CoreCondition L u u') (h : TwoNegPosLieSubalgebraData L 𝔥 lieInProof_140 u) : TwoNegPosLieSubalgebraData L 𝔥 lieInProof_140 u' := by
  simp only [TwoNegPosLieSubalgebraData, coreConditionIffCastRingHom, map_mul] at *
  rwa [← c]
lemma succMapMul {G L : ℕ} {𝔥 : Lie G} {u : matrixSymplecticGroup G ℤ} (h : TwoNegPosLieSubalgebraData L 𝔥 𝔥 u) (n : ℕ) : TwoNegPosLieSubalgebraData L 𝔥 𝔥 (u ^ n) := by
  induction n with
  | zero => exact fun A hA => ⟨A, hA, by simp [coreConditionIffCastRingHom]⟩
  | succ n ih =>
    intro A hA
    obtain ⟨B, hB, e⟩ := h A hA
    obtain ⟨C, hC, e'⟩ := ih B hB
    refine ⟨C, hC, ?_⟩
    simp only [coreConditionIffCastRingHom, map_mul, pow_succ] at *
    rw [mul_assoc, e, ← mul_assoc, e', mul_assoc]
lemma exceptionalInl {M : ℕ} {c₀ : toLexInProof g M} {T : Pt (g + r)} {O : ValuationSubring ℂ} {U : Finset (elimAddCases g r M)} (hU : ExpConditionInlCondition U)
    {x : elimAddCases g r M → ℂ} {χ : ℂ} (e : χ * ∏ c ∈ U, x c = 1) (hχ : χ ∈ O) (hx : ∀ c, x c ∈ O)
    (ex : ∀ c, x c = subringMatrix_9 c₀ T c) : TwoFamGenSymData c₀ T O := by
  classical
  refine ⟨fun c => by have := hx c; rwa [ex] at this, U, hU, fun c hc => ?_⟩
  rw [← Finset.mul_prod_erase U x hc, mul_left_comm] at e
  have := (powEqOne_3 O.valuation ((O.valuation_le_one_iff _).2 (hx c)) ((O.valuation_le_one_iff _).2
    (mul_mem hχ (prod_mem fun c _ => hx c))) (by rw [e, map_one])).1
  rwa [ex] at this

theorem hTRat (sys : MatrixCoreConditionCondition) (uniformPoints_3 : MvPolynomialCondition_4) (act : SubgroupCoreConditionCondition_2) (aevalIff_3 : SubFinrankCondition) : ValuationSubringRelativeInequality_2 := by
  rintro g r M m lw I c₀ ⟨U, c₁⟩ T T' S C X 𝔲 L O σ ⟨hT, hT', n0, -, commuteInProof_58, rat⟩ ⟨vIdentity_3, hAevalEqRingHom, hMetricIdentity_3, -⟩ alg subIsSymm hL v1 hS valuationLtOne_6 hσ
    γ st ⟨k', hk'⟩
  obtain ⟨k, mvPolynomialInProof, hk, v2, valuationInProof_88, matrixInProof_152⟩ := subMembership lw.1 v1
  have hLNonneg := hL.pos
  have G := exceptionalInl vIdentity_3 hAevalEqRingHom (hS _) (fun c => hS _) fun c => (rat c).1
  have G' := exceptionalInl vIdentity_3 hMetricIdentity_3 (hS _) (fun c => hS _) fun c => (rat c).2
  obtain ⟨u, mk, e, he⟩ := uniformPoints_3 g r M lw σ c₀ T hT T' hT' n0 (mvPolynomialIdentity_115 valuationLtOne_6 v2 valuationInProof_88).1 fun c => by
    rw [← (rat c).1, ← (rat c).2, hσ]
  have lieInProof_7 : 0 < 32 * L ^ 2 := by positivity
  obtain ⟨pm, hu⟩ := he L _ lieInProof_7 dvd_rfl
  have evalIff_4 : O.valuation (ThetaGaloisOrbits.mvPolynomialInProof_7 M) = 1 := oneIdentity_27 _ (by rw [hk]; positivity) (mvPolynomialEqOne_5 (by omega))
  have z0 : ThetaGaloisOrbits.mvPolynomialInProof_7 M ≠ 0 := fun c => by simp [c] at evalIff_4
  have := (matrixValuation sys g r M L c₀ lw.1 hL T' hT' (ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ e / ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ k') O γ.1 _ v1 (by simp [evalIff_4]) G'
    ((act g r M lw c₀ γ st.1 fun i j => dvd_trans (by norm_num) (st.2 i j)).2.1 L) (pm (mvPolynomialIdentity_115 valuationLtOne_6 v2 matrixInProof_152).2)
    fun x hx => by
      have h1 := hk' x hx
      have h2 := valuationLtOne_6 _ (isAlgebraicInProof_50 sys hT n0 hk mvPolynomialInProof (fun c => by have := alg (I.u c); rwa [(rat c).1] at this) hLNonneg.ne' x)
        ((O.valuation_le_one_iff _).1 (valuationEqOne_63 sys hT hk mvPolynomialInProof v2 G hLNonneg.ne' x).1)
      have h3 := O.valuation.map_add_lt h2 h1
      rw [hu, commuteInProof_58, sub_add_sub_cancel] at h3
      rwa [Valuation.map_sub_swap, show ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ e / ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ k' * mulNotMemNonunits L c₀ T' (u (32 * L ^ 2) *ᵥ x) -
        mulNotMemNonunits L c₀ T' (γ.1 *ᵥ x) = (ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ e * mulNotMemNonunits L c₀ T' (u (32 * L ^ 2) *ᵥ x) -
          ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ k' * mulNotMemNonunits L c₀ T' (γ.1 *ᵥ x)) / ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ k' by field_simp, map_div₀, map_pow, evalIff_4, one_pow, div_one]).1
  exact mapMulLie (coreConditionIffCastRingHom.2 ((coreConditionIffCastRingHom.1 (mk.zModIdentity L _ lieInProof_7 ⟨32 * L, by ring⟩)).trans (coreConditionIffCastRingHom.1 this).symm))
    ((aevalIff_3 g r σ T T' u 𝔲 mk subIsSymm).2 L hLNonneg)

lemma mulEqPow_63 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsAlgebraicValuationCondition O σ) {l : ℕ} (lp : l.Prime)
    (polynomialMvPolynomial_3 : O.valuation (l : ℂ) = 1) {t U ω : ℂ} {i n D f : ℕ} {q c : ℤ} (t0 : t ≠ 0) (ta : IsAlgebraic ℚ t)
    (isAlgebraicInProof_150 : IsAlgebraic ℚ U) (hω : ω ^ l ^ (f + 1) = 1) (hi : (ω ^ i) ^ l ^ f ≠ 1) (ht : σ t = ω ^ i * t)
    (hU : σ^[n] U = ω ^ q * U) (D0Impl : 0 < D) (hvImpl : O.valuation U ^ D = O.valuation t ^ c) :
    ∃ b s : ℤ, ¬ (l : ℤ) ∣ s ∧ s * (i * n * c - D * q) = D * l ^ (f + 1) * b := by
  have := Fact.mk lp
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd D0Impl.ne' l lp.ne_one
  have valuationLtOne_3 : 0 < l ^ e := pow_pos lp.pos e
  obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t valuationLtOne_3
  have tendstoGtAtTop : ρ ≠ 0 := by rintro rfl; exact t0 (zero_pow valuationLtOne_3.ne')
  obtain ⟨μ, hμ⟩ : ∃ μ, σ ρ = μ * ρ := ⟨σ ρ / ρ, (div_mul_cancel₀ _ tendstoGtAtTop).symm⟩
  have m1 : μ ^ l ^ e = ω ^ i := mul_right_cancel₀ t0 (by rw [← ht, map_pow, hμ, mul_pow])
  have prodEqMul : μ ^ l ^ (e + f + 1) = 1 := by rw [add_assoc, pow_add, pow_mul, m1, pow_right_comm, hω, one_pow]
  have maxLeMaxRightMap : ω ^ l ^ (e + f + 1) = 1 := by rw [add_assoc, pow_add, pow_mul', hω, one_pow]
  have valueNeZero_2 : μ ≠ 0 := by rintro rfl; simp [lp.ne_zero] at prodEqMul
  have matrixInProof_91 : O.valuation ((l ^ (e + f + 1) : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, polynomialMvPolynomial_3, one_pow]
  have v1 : O.valuation (U ^ s / ρ ^ c) = 1 := by
    rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 (zpow_ne_zero _ tendstoGtAtTop)),
      ← pow_left_inj₀ zero_le' zero_le' valuationLtOne_3.ne', map_pow, map_zpow₀, ← pow_mul, mul_comm, hvImpl, map_pow,
      ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
  have al : IsAlgebraic ℚ (U ^ s / ρ ^ c) := mem_algebraicClosure_iff.1 (div_mem
    (mem_algebraicClosure_iff.2 (isAlgebraicInProof_150.pow s)) (zpow_mem (mem_algebraicClosure_iff.2 (ta.of_pow valuationLtOne_3)) c))
  have i1Impl := (OfAssociativeAlgebraOfAssociativeTheory.isAlgebraicLtOne h al ((O.valuation_le_one_iff _).1 v1.le) n).2
  have hm : σ^[n] (U ^ s / ρ ^ c) = σ^[n] U ^ s / σ^[n] ρ ^ c := by
    clear hU i1Impl
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_div₀, map_zpow₀, map_pow]
  rw [hm, hU, OfAssociativeAlgebraOfAssociativeTheory.powIdentity_331 (zIdentityMvPolynomialEq h matrixInProof_91 prodEqMul) hμ, mul_pow, mul_zpow, mul_div_mul_comm, ← sub_one_mul, map_mul, v1,
    mul_one] at i1Impl
  have zp : ∀ (x : ℂ) (N : ℕ) (a : ℤ), x ^ N = 1 → (x ^ a) ^ N = 1 := fun x N a e => by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, e, _root_.one_zpow]
  have i2Impl := oneIdentity_17 O.valuation matrixInProof_91 (by
    rw [div_pow, pow_right_comm, zp _ _ q maxLeMaxRightMap, zp _ _ c (by rw [pow_right_comm, prodEqMul, one_pow]), one_pow, div_one]) i1Impl
  rw [div_eq_one_iff_eq (zpow_ne_zero _ (pow_ne_zero _ valueNeZero_2))] at i2Impl
  have pr : IsPrimitiveRoot μ (l ^ (e + f + 1)) :=
    orderOf_eq_prime_pow (by rwa [pow_add, pow_mul, m1]) prodEqMul ▸ IsPrimitiveRoot.orderOf μ
  obtain ⟨b, hb⟩ := (pr.zpow_eq_one_iff_dvd (i * n * c - (l ^ e * s : ℕ) * q)).1 (by
    rw [zpow_sub₀ valueNeZero_2, div_eq_one_iff_eq (zpow_ne_zero _ valueNeZero_2)]
    calc _ = ((μ ^ n) ^ c) ^ i := by simp only [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      _ = (ω ^ i) ^ (s * q) := by rw [← i2Impl]; simp only [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      _ = _ := by rw [← m1, ← zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring)
  exact ⟨b, s, fun d => hs (Int.natCast_dvd_natCast.1 d), by rw [hb]; push_cast; ring⟩

lemma coreCondition_53 {G l m : ℕ} {h : matrixSymplecticGroup G ℤ} (c : CoreCondition l (h ^ (m * l)) 1) (n : ℕ) : CoreCondition (l ^ n) (h ^ (m * l ^ n)) 1 := by
  have powEqHasAntidiagonal : ∀ (q : ℤ) (X : matrixSymplecticGroup G ℤ) (k : ℕ), ∃ Y : matrixSymplecticGroup G ℤ, (1 + q • X) ^ k = 1 + (k * q) • X + (q * q) • Y :=
    fun q X k => by
      induction k with
      | zero => exact ⟨0, by rw [pow_zero]; module⟩
      | succ k ih =>
        obtain ⟨Y, hY⟩ := ih
        refine ⟨Y + (k : ℤ) • (X * X) + q • (Y * X), ?_⟩
        simp only [pow_succ, hY, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
        module
  rcases n with _ | n
  · exact fun i j => by simp
  induction n with
  | zero => simpa using c
  | succ n ih =>
    obtain ⟨X, hX⟩ := matrixIff.1 ih
    obtain ⟨Y, hY⟩ := powEqHasAntidiagonal ((l ^ (n + 1) : ℕ) : ℤ) X l
    refine matrixIff.2 ⟨X + ((l : ℤ) ^ n) • Y, ?_⟩
    rw [pow_succ l (n + 1), ← mul_assoc, pow_mul, hX, hY]
    module
lemma lowEqPow {L : ℕ} {a : matrixSymplecticGroup (g + r) ℤ} (h : matrixInProof_40 L a) (n : ℕ) : (∀ x, wt (a ^ n *ᵥ x) = wt x) ∧
    (∀ x i, (16 : ℤ) ∣ pp (a ^ n *ᵥ x - x) i) ∧
    ∀ j, ∃ z : LtImpl (g + r), a ^ n *ᵥ low ℤ g j - low ℤ g j = ((32 * L ^ 2 : ℕ) : ℤ) • z := by
  induction n with
  | zero => exact ⟨by simp, by simp, fun j => ⟨0, by simp⟩⟩
  | succ n ih =>
    simp only [pow_succ' a, ← mulVec_mulVec]
    refine ⟨fun x => by rw [inrNatAddEq h, ih.1], fun x i => ?_, fun j => ?_⟩
    · have := dvd_add (subDivisibility_7 h (a ^ n *ᵥ x) i) (ih.2.1 x i)
      rwa [← Pi.add_apply, ← map_add, sub_add_sub_cancel] at this
    · obtain ⟨z, hz⟩ := ih.2.2 j
      obtain ⟨z', hz'⟩ := nDivisibility (powDvdLow h j)
      exact ⟨a *ᵥ z + z', by rw [eq_add_of_sub_eq hz, mulVec_add, mulVec_smul, add_sub_assoc, hz', smul_add]⟩
lemma mapApplyMatrixEq {G : ℕ} (k : ℤ) (A : matrixSymplecticGroup G ℤ) : derivationInProof (k • A) = (k : ℚ) • derivationInProof A := by
  ext i j; simp only [derivationInProof, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
lemma derivationIdentity_9 {G : ℕ} (A B : matrixSymplecticGroup G ℤ) : derivationInProof (A + B) = derivationInProof A + derivationInProof B := by
  ext i j; simp only [derivationInProof, map_apply, Matrix.add_apply, Int.cast_add]
lemma matrixIffAddMul {G L : ℕ} (hLNonneg : L ≠ 0) {𝔥 : Lie G} {N : matrixSymplecticGroup G ℤ} (h : TwoNegPosLieSubalgebraData (L ^ 2) 𝔥 𝔥 (1 + (L : ℤ) • N)) (k : ℤ) :
    LamMatrixCondition L 𝔥 (k • N) := fun A hA => by
  obtain ⟨B, hB, e⟩ := h A hA
  obtain ⟨Z, hZImpl⟩ := matrixIff.1 e
  obtain ⟨C, hC⟩ : ∃ C, C = N * A - B * N - (L : ℤ) • Z := ⟨_, rfl⟩
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm] at hZImpl
  have eB : B = A + (L : ℤ) • C := by rw [hC]; linear_combination (norm := module) (-1 : ℤ) • hZImpl
  have maxInProof_6 : derivationInProof C ∈ 𝔥 := by
    have := 𝔥.smul_mem (L : ℚ)⁻¹ (sub_mem hB hA)
    rwa [eB, derivationIdentity_9, mapApplyMatrixEq, add_sub_cancel_left, Int.cast_natCast, inv_smul_smul₀ (by exact_mod_cast hLNonneg)] at this
  refine ⟨k • C, mapApplyMatrixEq k C ▸ 𝔥.smul_mem _ maxInProof_6, matrixIff.2 ⟨k • (C * N + Z), ?_⟩⟩
  have : B * N = A * N + (L : ℤ) • (C * N) := by rw [← smul_mul_assoc, ← add_mul, ← eB]
  rw [this] at hC
  rw [smul_mul_assoc, mul_smul_comm]
  linear_combination (norm := module) (-k) • hC

theorem valuationBoundEvalIff_2 (sys : MatrixCoreConditionCondition) (uniformPoints_3 : MvPolynomialCondition_4) (aevalIff_3 : SubFinrankCondition) (aut : F.SubfieldCountableCondition) : NumberFieldValuationSubringCondition_5 := by
  rintro g r M lw c₀ T k _ y 𝔲 l n a₁ O z π ⟨hT, valuationBoundEvalIff_3, hy⟩ n0 subIsSymm lp lt v1 hMapNatCastIff hAlgebraMapNeZero_2 hValuationLtOne_5 valuationBound evalIff_4 la
  obtain ⟨κ, padicAlgCl_21, hκ, v2, valuationInProof_88, polynomialMvPolynomial_3⟩ := subMembership lw.1 v1
  have analyticAtInProof := lp.pos
  have rk : ∀ c, subringMatrix_9 c₀ T c ∈ k := fun c => by have := (y (c, (none, c₀))).2; rwa [hy] at this
  have lo : Odd (l ^ n) := (lp.odd_of_ne_two (by omega)).pow
  have matrixInProof_152 : O.valuation ((l ^ n : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, polynomialMvPolynomial_3, one_pow]
  have isRelPrimeBind : ∀ s : ℤ, ¬ (l : ℤ) ∣ s → IsCoprime s ((l ^ n : ℕ) : ℤ) := fun s hs => by
    rw [Nat.cast_pow]; exact ((Nat.prime_iff_prime_int.1 lp).irreducible.coprime_iff_not_dvd.2 hs).symm.pow_right
  have p1 : 0 < l ^ (n + 1) := pow_pos analyticAtInProof _
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π p1
  have t0 : t ≠ 0 := by rintro rfl; exact hAlgebraMapNeZero_2 (zero_pow p1.ne')
  have ta := (isAlgebraicInProof k hMapNatCastIff).of_pow p1
  obtain ⟨q, q0, subIffIdeal⟩ := pNeValuation O (isAlgebraicInProof k hMapNatCastIff) hAlgebraMapNeZero_2 hValuationLtOne_5
  obtain ⟨σ, fx, valuationLtOne_6, ne⟩ := existsMvPolynomialTotalDegree k (invMemNonunitsIff aut) O q0 subIffIdeal (ta.pow (l ^ n)) fun b hb e => by
    rw [pow_succ, pow_mul, map_pow] at hValuationLtOne_5 valuationBound
    have wittVector_6 := (pow_lt_one_iff_of_nonneg zero_le' analyticAtInProof.ne').1 hValuationLtOne_5
    exact (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ t0))) wittVector_6
      lp.one_lt).not_ge (e.symm.le.trans (valuationBound b hb (e.trans_lt wittVector_6)))
  have pr := isPrimitiveRoot p1.ne'
  have : NeZero (l ^ (n + 1)) := ⟨p1.ne'⟩
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ t / t) (by rw [div_pow, ← map_pow, fx _ hMapNatCastIff, div_self hAlgebraMapNeZero_2])
  have hi1 : (ex (1 / (l ^ (n + 1) : ℕ)) ^ i) ^ l ^ n ≠ 1 := fun e => ne (by
    rwa [hi, div_pow, ← map_pow, div_eq_one_iff_eq (pow_ne_zero _ t0)] at e)
  have li : ¬ l ∣ i := by
    rintro ⟨j, rfl⟩
    exact hi1 (by rw [← pow_mul, mul_right_comm, ← pow_succ', pow_mul, pr.pow_eq_one, one_pow])
  have om : ex (1 / (l ^ n : ℕ)) = ex (1 / (l ^ (n + 1) : ℕ)) ^ (l : ℤ) := by
    have : (l : ℂ) ≠ 0 := by exact_mod_cast analyticAtInProof.ne'
    rw [← mulEqPow]; congr 1; push_cast; field_simp; ring
  obtain ⟨u, mk, e, he⟩ := uniformPoints_3 g r M lw σ c₀ T hT T hT n0 (fx _ valuationBoundEvalIff_3) fun c => fx _ (rk c)
  have expBound_6 : ∀ N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∃ m, ¬ l ∣ m ∧ CoreCondition (l ^ n) (u N ^ (m * l ^ n)) 1 := fun N inlInr_2 d => by
    obtain ⟨h', i2Impl⟩ := existsCoreCondition_2 (N := l) fun i j => dvd_trans ⟨32 * l, by push_cast; ring⟩
      (((he l N inlInr_2 d).1 (mvPolynomialIdentity_115 valuationLtOne_6 v2 polynomialMvPolynomial_3).2).2.1 i j)
    rw [coreConditionIffCastRingHom, map_mul, map_one] at i2Impl
    obtain ⟨m, lm, hm⟩ := OfAssociativeAlgebraOfAssociativeTheory.powEqOne_9 lp (by simp; omega) (IsUnit.of_mul_eq_one _ i2Impl)
    exact ⟨m, lm, coreCondition_53 (by rw [coreConditionIffCastRingHom, map_pow, hm, map_one]) n⟩
  have eL : (l : ℤ) ^ (n + 1) = (l ^ n : ℕ) * l := by push_cast; ring
  have ha := fun x => isAlgebraicInProof_50 sys hT n0 hκ padicAlgCl_21 (fun c => isAlgebraicInProof k (rk c)) lo.pos.ne' x
  have tm := fun (U : ℂ) (ν D : ℕ) (q c : ℤ) isAlgebraicInProof_150 => mulEqPow_63 (U := U) (n := ν) (D := D) (q := q) (c := c) valuationLtOne_6 lp polynomialMvPolynomial_3 t0 ta isAlgebraicInProof_150
    pr.pow_eq_one hi1 (by rw [hi, div_mul_cancel₀ _ t0])
  rw [map_pow, ← pow_mul, ← zpow_natCast, Nat.cast_mul, Nat.cast_pow, eL] at evalIff_4
  rw [eL] at tm
  generalize ex (1 / (l ^ (n + 1) : ℕ)) = ω at tm om
  generalize l ^ n = L at lo matrixInProof_152 isRelPrimeBind om expBound_6 ha tm evalIff_4 ⊢
  have hLNonneg := lo.pos
  have hNotDvdMul : (L : ℤ) ≠ 0 := by omega
  have lieInProof_7 : 0 < 32 * L ^ 2 * l ^ 2 := by positivity
  obtain ⟨m, lm, hm⟩ := expBound_6 _ lieInProof_7 ⟨L ^ 2, by ring⟩
  obtain ⟨pm, hu⟩ := he L _ lieInProof_7 (Dvd.intro _ rfl)
  replace pm := pm (mvPolynomialIdentity_115 valuationLtOne_6 v2 matrixInProof_152).2
  have cr := succMapMul (mapMulLie (mk.zModIdentity (L ^ 2) _ lieInProof_7 ⟨32 * l ^ 2, by ring⟩)
    ((aevalIff_3 g r σ T T u 𝔲 mk subIsSymm).2 _ (by positivity))) (m * L)
  generalize u (32 * L ^ 2 * l ^ 2) = h at hm pm hu cr
  obtain ⟨N, hN⟩ := matrixIff.1 hm
  obtain ⟨w1Impl, w2Impl, submoduleExpSym⟩ := lowEqPow pm (m * L)
  obtain ⟨Z, hZImpl⟩ := matrixIff.1 (OfAssociativeAlgebraOfAssociativeTheory.succPowSucc_8 pm.2.1 (m * L))
  have it : ∀ ν x, σ^[ν] (mulNotMemNonunits L c₀ T x ^ (8 * M ^ 2)) = mulNotMemNonunits L c₀ T (h ^ ν *ᵥ x) ^ (8 * M ^ 2) := fun ν x => by
    induction ν with
    | zero => simp
    | succ ν ih =>
      rw [Function.iterate_succ_apply', ih, map_pow, hu, mul_pow, pow_right_comm, mvPolynomialEqOne_5 (by omega), one_pow, one_mul,
        mulVec_mulVec, ← pow_succ']
  have e1 : ∀ x, h ^ (m * L) *ᵥ x = x + (L : ℤ) • N *ᵥ x := fun x => by rw [hN, add_mulVec, one_mulVec, smul_mulVec]
  simp only [e1, add_sub_cancel_left] at w1Impl w2Impl submoduleExpSym
  rw [hN] at cr hZImpl
  refine ⟨(64 * κ ^ 2 : ℤ) • N, (i * m * (8 * M ^ 2) * a₁ : ℕ), isRelPrimeBind _ fun c => ?_, ⟨fun a b => ?_, fun j a => ?_⟩,
    matrixIffAddMul hLNonneg.ne' cr _, fun a η D j ⟨D0Impl, hvImpl⟩ => ?_⟩
  · have valueEqZero_22 : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd (by omega) e; omega
    have argumentInProof_5 : ¬ l ∣ 8 := fun e => valueEqZero_22 (e.trans (Dvd.dvd.trans (by norm_num) lw.1))
    exact lp.not_dvd_mul (lp.not_dvd_mul   (lp.not_dvd_mul li lm)
      (lp.not_dvd_mul argumentInProof_5 fun e => valueEqZero_22 (lp.dvd_of_dvd_pow e))) la (Int.natCast_dvd_natCast.1 c)
  · simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm] at hZImpl
    have : Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N = (L : ℤ) • ((32 : ℤ) • Z - Nᵀ * J (Fin (g + r)) ℤ * N) :=
      smul_right_injective _ hNotDvdMul (by beta_reduce; linear_combination (norm := module) hZImpl)
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, this, smul_comm]
    exact Dvd.intro _ rfl
  · obtain ⟨w, hw⟩ := submoduleExpSym j
    have : N *ᵥ low ℤ g j = (L : ℤ) • (32 : ℤ) • w :=
      smul_right_injective _ hNotDvdMul (by beta_reduce; linear_combination (norm := module) hw)
    rw [smul_mulVec, this, smul_comm]
    exact Dvd.intro _ rfl
  · obtain ⟨x, hx⟩ : ∃ x, x = (4 : ℤ) • a + (2 * L : ℤ) • inrGtEqMatrix η := ⟨_, rfl⟩
    rw [← hx] at hvImpl
    have S := (subringMatrix_6 sys hLNonneg.ne' hT n0).1
    have hCardEqCardUnionLe : IsCoprime (16 : ℤ) L := by
      obtain ⟨k, hk⟩ := lo
      simpa using (show IsCoprime (2 : ℤ) L from ⟨-k, 1, by rw [hk]; push_cast; ring⟩).pow_left (m := 4)
    obtain ⟨w, hw⟩ : ∃ w, pp (N *ᵥ x) = (16 : ℤ) • w := nDivisibility fun i => hCardEqCardUnionLe.dvd_of_dvd_mul_left (by
      have := w2Impl x i
      rwa [map_smul] at this)
    obtain ⟨b, s, hs, e⟩ := tm (mulNotMemNonunits L c₀ T x ^ (8 * M ^ 2)) (m * L) D (l * (4 * κ ^ 2 * aevalIdentity_2 (N *ᵥ x) x))
      (L * l * a₁ * j * (8 * M ^ 2 : ℕ)) ((ha x).pow _) (by
        rw [it, e1, S.centerInvariant x ((2 : ℤ) • w) (by rw [map_smul, hw]; module) (by simpa only [map_add, add_eq_left] using w1Impl x),
          mul_pow, _root_.zpow_mul, ← om, ← matrixEqPow_13 hLNonneg.ne', ← mulEqPow_5 S.pure, aevalIdentityIdentity_9]
        congr 2; rw [hκ]; push_cast; ring) D0Impl (by
        rw [map_pow, pow_right_comm, hvImpl, evalIff_4, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc _ j])
    refine ⟨b + s * (4 * κ ^ 2 * (8 * aevalIdentity_2 (N *ᵥ a) (inrGtEqMatrix η) + 8 * aevalIdentity_2 (N *ᵥ inrGtEqMatrix η) a + 4 * L * aevalIdentity_2 (N *ᵥ inrGtEqMatrix η) (inrGtEqMatrix η))), s,
      isRelPrimeBind s hs, mul_left_cancel₀ (by omega : (l : ℤ) ≠ 0) ?_⟩
    simp only [hx, mulVec_add, mulVec_smul, smul_mulVec, aevalIdentityIdentity_12, aevalIdentityIdentity_10, aevalIdentityIdentity_9, aevalIdentityIdentity_13] at e ⊢
    push_cast at e ⊢
    linear_combination e

end OptimalSubvarieties.hPowIdentity_8
