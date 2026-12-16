import P.SiegelModularVarieties.LieNormalizers.StatementEqProofType
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ArithmeticSubmoduleMatrixCondition finrankBound AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition finSuccEquivIdentity aMembership_5)
variable {g r M m n : ℕ}
open NumberField
open SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition (PbImpl)

theorem submoduleGtSum_8 (wt : kroneckerMapTraceEnd) {k : snocLast} [NumberField k] {ι : Type} [Fintype ι] (P : ι → ValuationSubring ℂ → Prop) (t : ι → ℝ)
    (h : ∀ i, submoduleInProof_3 k (P i) (t i)) : submoduleInProof_3 k (fun O => ∃ i, P i O) (∑ i, t i) :=
  (wt k).1 ι _ P t _ (fun i _ => h i) fun _ _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩
theorem submoduleInProof_114 (wt : kroneckerMapTraceEnd) {k : snocLast} [NumberField k] {P Q R : ValuationSubring ℂ → Prop} {t t' : ℝ} (h : submoduleInProof_3 k P t)
    (h' : submoduleInProof_3 k Q t') (e : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → R O → P O ∨ Q O) : submoduleInProof_3 k R (t + t') := by
  have := (wt k).1 Bool Finset.univ (fun b => cond b P Q) (fun b => cond b t t') R (by rintro (_ | _) -; exacts [h', h])
    fun O a b => (e O a b).elim (fun x => ⟨true, Finset.mem_univ _, x⟩) fun x => ⟨false, Finset.mem_univ _, x⟩
  rwa [Fintype.sum_bool] at this
def R2Impl {k : snocLast} (u : elimAddCases g r M → k) (normedFieldEqNorm : Ox r → ℕ) (C N₀ : ℕ) (c₁ : toLexInProof g M) (a : elimAddCases g r M → ℕ) (O : ValuationSubring ℂ) :
    Prop := O.valuation (M : ℂ) = 1 ∧ u (none, c₁) ≠ 0 ∧ 0 < a (none, c₁) ∧
  (∃ b : LtImpl g, ∀ c, SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubringCondition b c → u (none, c) = 0 ∨ 0 < a (none, c)) ∧
  (∀ c, u c ≠ 0 → C * |(a c : ℚ) - N₀ * a (none, c₁) * normedFieldEqNorm c.1| ≤ N₀) ∧ ∃ π : k, π ≠ 0 ∧ O.valuation (π : ℂ) < 1 ∧
    (∀ x : k, O.valuation (x : ℂ) < 1 → O.valuation (x : ℂ) ≤ O.valuation (π : ℂ)) ∧
    ∀ c, u c ≠ 0 → O.valuation ((u c * u (none, c₁) ^ (N₀ * normedFieldEqNorm c.1) : k) : ℂ) = O.valuation (π : ℂ) ^ a c
theorem addGt_55 (M0 : 0 < M) {T : Pt (g + r)} {k : snocLast} [NumberField k] {y : elimAddCases g r M × elimAddCases g r M → k} (hy : MvPolynomialAevalCondition M T k y)
    {U : Finset (toLexInProof g M)} (hU : CardSubalgebraCondition U) (off : ∀ c ∈ U, OptimalSubvarieties.co M T (none, c) ≠ 0) {normedFieldEqNorm : Ox r → ℕ} (n0 : normedFieldEqNorm none = 0)
    (n1 : ∀ o, normedFieldEqNorm o ≤ r ∧ (o ≠ none → 0 < normedFieldEqNorm o)) (C : ℕ) {A : ℕ} (A0Impl : 0 < A) {O : ValuationSubring ℂ} {p : ℕ}
    (pp : p.Prime) (vp : O.valuation (p : ℂ) < 1) (valuationInProof_88 : O.valuation (M : ℂ) = 1) (supportLeLog : ¬ ValuationCondition_3 M T O)
    (smImpl : ∀ i, y i ≠ 0 → ∀ π : k, O.valuation (π : ℂ) < 1 → O.valuation (π : ℂ) ^ A < O.valuation (y i : ℂ)) :
    ∃ (c₀ c₁ : toLexInProof g M) (a : elimAddCases g r M → Fin (A + (C + 1) * A * A * r)),
      R2Impl (fun c => y (c, none, c₀)) normedFieldEqNorm C ((C + 1) * A) c₁ (fun c => a c) O := by
  haveI : Nonempty (toLexInProof g M) := ⟨fun _ => ⟨0, M0⟩⟩
  obtain ⟨c₀, valuationBound⟩ := Finite.exists_max fun c => O.valuation (OptimalSubvarieties.co M T (none, c))
  obtain ⟨b₀, hb₀⟩ := not_forall.1 supportLeLog
  obtain ⟨c₁, q1Impl, q2Impl⟩ := hU.2 b₀
  have d0 : 0 < O.valuation (OptimalSubvarieties.co M T (none, c₀)) := (zero_lt_iff.2 ((map_ne_zero _).2 (off c₁ q1Impl))).trans_le (valuationBound c₁)
  have v : ∀ x, O.valuation (y (x, none, c₀) : ℂ) = O.valuation (OptimalSubvarieties.co M T x) / O.valuation (OptimalSubvarieties.co M T (none, c₀)) :=
    fun x => by rw [hy.2.2, rtImpl, map_div₀]
  have lieLeNorm : ∀ x, y ((none, c₀), x) = (y (x, none, c₀))⁻¹ := fun x => Subtype.ext (by
    rw [IntermediateField.coe_inv, hy.2.2, hy.2.2, rtImpl, rtImpl, inv_div])
  have z0 : y ((none, c₁), none, c₀) ≠ 0 := fun e => by
    have := v (none, c₁)
    rw [e, ZeroMemClass.coe_zero, map_zero] at this
    exact div_ne_zero ((map_ne_zero _).2 (off c₁ q1Impl)) d0.ne' this.symm
  obtain ⟨π, hAlgebraMapNeZero_2, isUnitInProof_122, hToVal, ord⟩ := valuationIdentity_111 (k := k) pp vp
  have g0Impl : 0 < O.valuation (π : ℂ) := zero_lt_iff.2 ((map_ne_zero _).2 fun e => hAlgebraMapNeZero_2 (Subtype.ext e))
  have : ∀ x : elimAddCases g r M, ∃ b : ℤ, -(A : ℤ) < b ∧ b < A ∧ (x.1 = none → 0 ≤ b) ∧ (y (x, none, c₀) ≠ 0 →
      O.valuation (y (x, none, c₀) : ℂ) = O.valuation (π : ℂ) ^ b ∧ (x.1 = none → SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubringCondition b₀ x.2 → 0 < b)) := fun x => by
    by_cases x0 : y (x, none, c₀) = 0
    · exact ⟨0, by omega, by omega, fun _ => le_rfl, fun h => (h x0).elim⟩
    obtain ⟨b, e⟩ := ord _ x0
    have a1 := smImpl _ x0 π isUnitInProof_122
    have a2 := smImpl ((none, c₀), x) (by rw [lieLeNorm]; exact inv_ne_zero x0) π isUnitInProof_122
    rw [lieLeNorm, IntermediateField.coe_inv, map_inv₀, e, ← _root_.zpow_neg, ← _root_.zpow_natCast,
      zpow_lt_zpow_iff_right_of_lt_one₀ g0Impl isUnitInProof_122] at a2
    rw [e, ← _root_.zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ g0Impl isUnitInProof_122] at a1
    obtain ⟨o, c⟩ := x
    refine ⟨b, by omega, a1, ?_, fun _ => ⟨e, ?_⟩⟩
    · rintro rfl
      rw [← zpow_le_one_iff_right_of_lt_one₀ g0Impl isUnitInProof_122, ← e, v]
      exact div_le_one_of_le₀ (valuationBound c) zero_le
    · rintro rfl cl
      rw [← zpow_lt_one_iff_right_of_lt_one₀ g0Impl isUnitInProof_122, ← e, v, div_lt_one₀ d0]
      exact not_le.1 fun h => hb₀ ⟨c, cl, fun c' => (valuationBound c').trans h⟩
  choose b b1Impl b2Impl b3Impl b4Impl using this
  obtain ⟨β, hβ⟩ := Int.eq_ofNat_of_zero_le (b3Impl (none, c₁) rfl)
  have hValuePos_27 : 0 < β := by have := (b4Impl _ z0).2 rfl q2Impl; omega
  have hOrd : β ≤ A := by have := b2Impl (none, c₁); omega
  have : ∀ x : elimAddCases g r M, ∃ a : Fin (A + (C + 1) * A * A * r), ((a : ℕ) : ℤ) = b x + ((C + 1) * A * β * normedFieldEqNorm x.1 : ℕ) := fun x => by
    have k1Impl : (C + 1) * A * β * normedFieldEqNorm x.1 ≤ (C + 1) * A * A * r := Nat.mul_le_mul (Nat.mul_le_mul_left _ hOrd) (n1 _).1
    have k2Impl : 0 ≤ b x ∨ A ≤ (C + 1) * A * β * normedFieldEqNorm x.1 := by
      by_cases h : x.1 = none
      · exact .inl (b3Impl x h)
      · exact .inr (((Nat.le_mul_of_pos_left A C.succ_pos).trans (Nat.le_mul_of_pos_right _ hValuePos_27)).trans
          (Nat.le_mul_of_pos_right _ ((n1 _).2 h)))
    have := b1Impl x
    have := b2Impl x
    generalize (C + 1) * A * β * normedFieldEqNorm x.1 = s at *
    exact ⟨⟨(b x + s).toNat, by omega⟩, by simp only; omega⟩
  choose a ha using this
  have analyticAtGtPolynomial : ∀ c, ((a (none, c) : ℕ) : ℤ) = b (none, c) := fun c => by rw [ha, n0]; simp
  have a1 : (a (none, c₁) : ℕ) = β := by have := analyticAtGtPolynomial c₁; omega
  refine ⟨c₀, c₁, a, valuationInProof_88, z0, hValuePos_27.trans_eq a1.symm, ⟨b₀, fun c cl => or_iff_not_imp_left.2 fun h => ?_⟩, fun x _ => ?_, π, hAlgebraMapNeZero_2, isUnitInProof_122, hToVal,
    fun x h => ?_⟩
  · have := (b4Impl _ h).2 rfl cl
    have := analyticAtGtPolynomial c
    simp only; omega
  · have e : ((a x : ℕ) : ℚ) = b x + ((C + 1) * A : ℕ) * β * normedFieldEqNorm x.1 := by exact_mod_cast ha x
    have f : |(b x : ℚ)| ≤ A := by exact_mod_cast (abs_lt.2 ⟨b1Impl x, b2Impl x⟩).le
    simp only [a1, e, add_sub_cancel_right]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℚ) C), Nat.cast_nonneg (α := ℚ) A]
  · simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow]
    rw [(b4Impl _ h).1, (b4Impl _ z0).1, hβ, ← _root_.zpow_natCast _ (a x : ℕ), ha, zpow_add₀ g0Impl.ne', _root_.zpow_natCast,
      _root_.zpow_natCast, ← pow_mul]
    congr 2; ring

set_option maxHeartbeats 600000 in
theorem mPosValuePos (SubringSubtypeCondition : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (hM : MBImpl) : OddCondition_2 := by
  intro hC h2 wt b1Impl _ g M lw r
  classical
  have M0 := mPos lw
  obtain ⟨m, I, hI⟩ := existsEquivFinElim g r M
  obtain ⟨C, c, hC⟩ := hC g r M m lw
  obtain ⟨normedFieldEqNorm, n0, n1⟩ := valuePos_100 r
  obtain ⟨c', 𝒯, valuationLtOne, hT⟩ := lw.2.1 g (.inl rfl)
  have submoduleInProof_8 := hM g r M c' 𝒯 valuationLtOne
  obtain ⟨q₀, hq₀⟩ : ∃ q, Fintype.card (toLexInProof g M) = q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (elimAddCases g r M) = q := ⟨_, rfl⟩
  have pAImpl := (PbImpl.const 2).mul PbImpl.idImpl
  have filterIdentity := (PbImpl.const (C + 1)).mul pAImpl
  have pE := pAImpl.add ((filterIdentity.mul pAImpl).mul (PbImpl.const r))
  have existsIsUnitFactorial_2 := (PbImpl.const q₀).mul ((PbImpl.const q₀).mul (pE.pow q))
  have pW := (((PbImpl.const 2).mul pE).add (PbImpl.const 1)).mul ((PbImpl.const 1).add (filterIdentity.mul (PbImpl.const r)))
  have pPImpl := ((pAImpl.mul (existsIsUnitFactorial_2.mul ((PbImpl.const m).mul pW))).add pE).add (PbImpl.const 2)
  obtain ⟨e, he⟩ := (PbImpl.const (M + 1)).add ((existsIsUnitFactorial_2.add (PbImpl.const 1)).mul (pPImpl.pow c))
  refine ⟨2 * e, fun A A2 T k _ y hy => or_iff_not_imp_right.2 fun nd => ?_⟩
  obtain ⟨a, a2, a1, top⟩ := powBoundInProof_337 A2
  replace top := top e _ (he a a2)
  obtain ⟨⟨U₀, u1, primrecGtUnpair⟩, wittVector⟩ := submoduleInProof_8.off T hy.1
  have evalEqFderiv := fun O p => addGt_55 (A := 2 * a) (O := O) (p := p) M0 hy ((hT _).1 u1) (Finset.prod_ne_zero_iff.1 primrecGtUnpair) n0
    (fun o => (n1 o).2) C (by omega)
  beta_reduce at top
  generalize 2 * a + (C + 1) * (2 * a) * (2 * a) * r = E at top evalEqFderiv
  generalize (C + 1) * (2 * a) = N₀ at top evalEqFderiv
  obtain ⟨n, hn⟩ : ∃ n, q₀ * (q₀ * E ^ q) = n := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, (2 * E + 1) * (1 + N₀ * r) = W := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * W)) + E + 2 = P := ⟨_, rfl⟩
  rw [hn, hW, hP] at top
  push_cast at top
  have finsuppStrictBound : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have w1Impl : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have w2Impl : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  obtain ⟨B, hC⟩ := hC P (by omega)
  have h00Impl := valueNonneg_2 y
  obtain ⟨H, hb, hH⟩ := addBound_150 y
  have z1Impl : ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ (8 * M ^ 2) = 1 := SiegelModularVarieties.GaloisOrbitLemmas.R.subringIdentityEqOne M0
  have hMulEqLeTrans : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ (c₀ c₁ : toLexInProof g M) (o : elimAddCases g r M → ℕ), (∀ x, o x ≤ E) →
      submoduleInProof_3 k (R2Impl (fun x => y (x, none, c₀)) normedFieldEqNorm C N₀ c₁ o) ((m * W : ℕ) * (ht y + 1) / P + P ^ c) := by
    intro c₀ c₁ o isBigOInProof
    by_cases ex : ∃ O, R2Impl (fun x => y (x, none, c₀)) normedFieldEqNorm C N₀ c₁ o O
    swap
    · exact submoduleInProof_279 (by positivity) (not_exists.1 ex)
    obtain ⟨-, -, z0, starIdentitySubEqAddNeg, ⟨b, hb₀⟩, cl, -⟩ := ex
    obtain ⟨z, hz⟩ : ∃ z, y ((none, c₁), none, c₀) = z := ⟨_, rfl⟩
    simp only [hz] at z0
    have matrixInProof_49 : (z : ℂ) ≠ 0 := fun e => z0 (Subtype.ext e)
    have d : OptimalSubvarieties.co M T (none, c₀) ≠ 0 := fun e => matrixInProof_49 (by rw [← hz, hy.2.2, rtImpl, e, div_zero])
    have hS : (log z * N₀ / (Real.pi * Complex.I)) • (1 : Pt r) ∈ submoduleMatrix_6 ℂ (subInProof_28 r) := Submodule.smul_mem _ _
      (Submodule.subset_span ⟨1, Submodule.subset_span isSymm_one, Matrix.map_one _ Rat.cast_zero Rat.cast_one⟩)
    have sh := distBoundEqMul l b1Impl M submoduleSpanInduction_2 hy.1 hS
    have w₁ := (((l.extInProof_3 g r).2.2 T hy.1).2.2.2.2.2 _ submoduleSpanInduction_2).2.2.2.ge ⟨_, hS, rfl⟩
    generalize T + distBound_6 g _ = T₁ at sh w₁
    replace sh : ∀ x, OptimalSubvarieties.co M T₁ x = OptimalSubvarieties.co M T x * z ^ (N₀ * normedFieldEqNorm x.1) := fun x => by
      have e : mvPolynomialGt 1 x.1 = normedFieldEqNorm x.1 := by
        have := congrArg (Rat.cast : ℚ → ℂ) (n1 x.1).1
        rw [mvPolynomialGt, one_mulVec]
        simpa [dotProduct] using this.symm
      have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [sh, mulIdentity_196, e, SiegelModularVarieties.ex]
      nth_rewrite 2 [← exp_log matrixInProof_49]
      rw [← exp_nat_mul]
      congr 2; push_cast; field_simp
    have d₁ : OptimalSubvarieties.co M T₁ (none, c₀) = OptimalSubvarieties.co M T (none, c₀) := by rw [sh, n0]; simp
    have p₁ : MvPolynomialAevalCondition M T₁ k fun i => y i * z ^ (N₀ * normedFieldEqNorm i.1.1) / z ^ (N₀ * normedFieldEqNorm i.2.1) := ⟨w₁.1, hy.2.1, fun i => by
      rw [rtImpl, sh, sh, ← div_mul_div_comm, ← mul_div_assoc]
      simp [hy.2.2, rtImpl]⟩
    obtain ⟨u, hu⟩ : ∃ u : elimAddCases g r M → k, ∀ x, y (x, none, c₀) * z ^ (N₀ * normedFieldEqNorm x.1) = u x := ⟨_, fun _ => rfl⟩
    have valuationEqOne_12 : u (none, c₁) = z := by rw [← hu, hz, n0]; simp
    have u0 : ∀ x, u x = 0 ↔ y (x, none, c₀) = 0 := fun x => by rw [← hu, mul_eq_zero, or_iff_left (pow_ne_zero _ z0)]
    have submoduleInProof_54 : ∀ x, OptimalSubvarieties.co M T x ≠ 0 → u x ≠ 0 := fun x h e => div_ne_zero h d
      ((hy.2.2 (x, none, c₀)).symm.trans (by rw [(u0 x).1 e]; rfl))
    have euImpl : ∀ x, (u x : ℂ) = F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T₁ x := fun x => by
      rw [F.totalDegreeEqAeval, d₁, sh, mul_div_right_comm, ← hu]
      simp [hy.2.2, rtImpl]
    have bu : ∀ x, CoeffWeightedHomogeneousComponent H (u x) (1 + N₀ * r) := fun x => hu x ▸ ((hb _).mul ((hz ▸ hb _ : CoeffWeightedHomogeneousComponent H z 1).pow _)).mono
      (by rw [mul_one]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (n1 _).2.1) 1)
    have rootsInProof_2 : ∀ x, CoeffWeightedHomogeneousComponent H (u x) W := fun x => (bu x).mono (hW ▸ Nat.le_mul_of_pos_left _ (by omega))
    have hSpanLeGrpOver : ∀ x, CoeffWeightedHomogeneousComponent H (u x ^ o (none, c₁) / z ^ o x) W := fun x =>
      (((bu x).pow _).evalLePow ((valuationEqOne_12 ▸ bu _ : CoeffWeightedHomogeneousComponent H z _).pow _)).mono (by
        rw [← add_mul, ← hW]; exact Nat.mul_le_mul_right _ (by have := isBigOInProof x; have := isBigOInProof (none, c₁); omega))
    obtain ⟨ξ, yz, hOrd_3, -, -, hLogBound_4, hOrd_7, hOrd_5, hOrd_8, hallImpl⟩ := hI k z ⟨_, hy.2.1⟩ 0 0 u u
      (fun x => u x ^ o (none, c₁) / z ^ o x) fun x => (u x ^ o (none, c₁) / z ^ o x)⁻¹
    have hat : RelativeInequalityAt I c₀ T₁ T₁ fun i => ξ i := ⟨w₁.1, w₁.1, d₁ ▸ d, d₁ ▸ d, by simp only [hOrd_3],
      fun x => ⟨by simp only [hLogBound_4, euImpl], by simp only [hOrd_7, euImpl]⟩⟩
    have his : Is I C P ξ (.inr (Finset.univ.filter fun x => u x = 0, o, c₁)) := by
      refine ⟨by simpa [valuationEqOne_12] using z0, starIdentitySubEqAddNeg, fun x => (isBigOInProof x).trans (by omega), by rw [yz, hLogBound_4, valuationEqOne_12], fun x => by rw [hLogBound_4, hOrd_7],
        fun x h => by simpa [hLogBound_4] using h, fun x h => ⟨by rw [hLogBound_4, yz, hOrd_5, mul_div_cancel₀ _ (pow_ne_zero _ z0)], ?_⟩,
        ⟨Finset.univ.filter fun x => ¬ u x = 0, ⟨⟨U₀, (hT _).1 u1, fun x h => Finset.mem_filter.2
          ⟨Finset.mem_univ _, submoduleInProof_54 _ (Finset.prod_ne_zero_iff.1 primrecGtUnpair x h)⟩⟩, fun o => (wittVector o).imp fun x h =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, submoduleInProof_54 _ h⟩⟩, (Finset.disjoint_filter_filter_not _ _ _).symm⟩,
        ⟨b, fun x h => (hb₀ x h).imp_left fun e => Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩⟩, N₀,
        fun x h => (n1 x.1).1 ▸ cl x fun e => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩)⟩
      rw [hOrd_5, hOrd_8]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using h)) (pow_ne_zero _ z0))
    have b0Impl := (rootsInProof_2 (none, c₁)).aDistinct (y := 0) Height.logHeight₁_zero W
    refine prodLeProdPowLePowLeftLe ((hC I c₀ _ T₁ T₁ (subInProof_28 r) k ξ hat his (by rwa [yz]) submoduleSpanInduction_2 rfl).resolve_left
      fun o => nd (arithmeticActionLieIdentity SubringSubtypeCondition l hy.1 w₁ o (by linarith))) ?_ (add_le_add_left (div_le_div_of_nonneg_right
        (hH m W ξ (hallImpl (CoeffWeightedHomogeneousComponent H · W) (valuationEqOne_12 ▸ rootsInProof_2 _) (b0Impl.aDistinct (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.heightEqZero hMulEqLeTrans (Subtype.ext z1Impl)) _) b0Impl b0Impl rootsInProof_2 rootsInProof_2 hSpanLeGrpOver
          fun x => (hSpanLeGrpOver x).fderivIdentity)) (Nat.cast_nonneg _)) _)
    rintro O ⟨valuationInProof_88, -, -, -, -, π, hAlgebraMapNeZero_2, isUnitInProof_122, valuationBound, ord⟩
    simp only [hz, hu, ne_eq, ← u0] at ord
    have g0Impl : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun e => hAlgebraMapNeZero_2 (Subtype.ext e)
    have aevalMembership : O.valuation (z : ℂ) = O.valuation (π : ℂ) ^ o (none, c₁) := valuationEqOne_12 ▸ ord _ (valuationEqOne_12 ▸ z0)
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => by
      by_cases e : u x = 0
      · rw [e]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, ord x e]; exact pow_le_one' isUnitInProof_122.le _
    have un : ∀ x, u x ^ o (none, c₁) / z ^ o x = 0 ∨ O.valuation ((u x ^ o (none, c₁) / z ^ o x : k) : ℂ) = 1 := fun x => by
      by_cases e : u x = 0
      · left; rw [e, zero_pow starIdentitySubEqAddNeg.ne', zero_div]
      · right
        simp only [IntermediateField.coe_div, SubmonoidClass.coe_pow, map_div₀, map_pow]
        rw [ord x e, aevalMembership, ← pow_mul, ← pow_mul, mul_comm]
        exact div_self (pow_ne_zero _ g0Impl)
    refine ⟨hallImpl (fun x => (x : ℂ) ∈ O) (valuationEqOne_12 ▸ mem _) ((O.valuation_le_one_iff _).1 (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.valuationEqOne_18 O hMulEqLeTrans z1Impl).le)
      (zero_mem O) (zero_mem O) mem mem (fun x => ?_) fun x => ?_, by rw [yz, aevalMembership]; exact pow_lt_one' isUnitInProof_122 starIdentitySubEqAddNeg.ne',
      fun O' e p j pp PpImpl _ vp => ?_⟩
    · rcases un x with e | e
      · rw [e]; exact zero_mem O
      · exact (O.valuation_le_one_iff _).1 e.le
    · rcases un x with e | e
      · rw [e, _root_.inv_zero]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, e, _root_.inv_one]
    have s := statement_eq_proof_type e
    obtain ⟨N, s', k1Impl, k2Impl, k3, k4⟩ := h2 g r M lw c₀ T₁ k _ (subInProof_28 r) p j (o (none, c₁)) O' z π p₁ (d₁ ▸ d) submoduleSpanInduction_2 pp (by omega)
      (by rw [map_mul, valuationEqOne_49 e valuationInProof_88, vp, one_mul]) π.2 (fun e => hAlgebraMapNeZero_2 (Subtype.ext e)) ((s.lt_one_iff_lt_one (x := π)).1 isUnitInProof_122)
      (fun x hx h => (s ⟨x, hx⟩ π).1 (valuationBound ⟨x, hx⟩ ((s.lt_one_iff_lt_one (x := ⟨x, hx⟩)).2 h)))
      (by simpa using (s.eq_iff (r := z) (s := π ^ o (none, c₁))).1 (by simpa using aevalMembership))
      fun h => by have := Nat.le_of_dvd starIdentitySubEqAddNeg h; have := isBigOInProof (none, c₁); omega
    rw [yz]
    exact ⟨N, s', k1Impl, k2Impl, k3, fun a η D i _ => k4 a η D i⟩
  have f1 := submoduleGtSum_8 wt (fun i O => y i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y i : ℂ) ≤ O.valuation (π : ℂ) ^ (2 * a))
    (fun i => Height.logHeight₁ (y i) / Module.finrank ℚ k / (2 * a : ℕ)) (k := k) fun i => by
      by_cases y0Impl : y i = 0
      · exact submoduleInProof_279 (div_nonneg (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          fun O h => h.1 y0Impl
      · exact prodLeProdPowLePowLeftLe ((wt k).2.2.1 (y i) (2 * a) y0Impl (by omega)) (fun O h => h.2) le_rfl
  have f2 := submoduleGtSum_8 wt _ _ fun c₀ => submoduleGtSum_8 wt _ _ fun c₁ => submoduleGtSum_8 wt _ _ fun o : elimAddCases g r M → Fin E =>
    cls c₀ c₁ (fun x => o x) fun x => (o x).2.le
  rw [← Finset.sum_div, ← Finset.sum_div, ← ht] at f1
  rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, hq₀, Fintype.card_fun,
    Fintype.card_fin, hq, smul_smul, smul_smul, mul_assoc q₀, hn, nsmul_eq_mul] at f2
  refine prodLeProdPowLePowLeftLe (submoduleInProof_114 wt ((wt k).2.1 M M0) (submoduleInProof_114 wt f1 f2 fun _ _ h => h) fun O ⟨p, pp, vp⟩ h => ?_) (fun _ h => h) ?_
  · refine ((O.valuation_le_one_iff _).2 (natCast_mem O M)).lt_or_eq.imp_right fun v => or_iff_not_imp_left.2 fun hn => ?_
    exact evalEqFderiv O p pp vp v h fun i y0Impl π isUnitInProof_122 => not_le.1 fun le => hn ⟨i, y0Impl, π, isUnitInProof_122, le⟩
  · have := addBound_191 (n := n) (w := m * W) (P := P) h00Impl A2 a1 (by omega)
    have := Real.log_le_self w2Impl
    have : ht y / (2 * a : ℕ) ≤ ht y / A / 2 := by
      rw [div_div]; exact div_le_div_of_nonneg_left h00Impl (by positivity) (by push_cast; linarith)
    linarith
end OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
