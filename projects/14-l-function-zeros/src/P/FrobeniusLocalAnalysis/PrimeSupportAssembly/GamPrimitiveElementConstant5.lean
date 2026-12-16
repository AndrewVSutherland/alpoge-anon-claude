module
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.FlatBlock
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.UnivEqSum
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsLittleOConstIdAtTopIPosTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gamLeSubalgebra_2 : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c : ℕ) (B : ℝ)
    (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ p : R.supp,
      (R.L' p).intermediateFieldAlgebraicClosure * (R.L' p).g.η + (⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).localResolutionData_2 + 2 * (R.L' p).g.η) ≤
        8 * subalgebraInProof.x ^ (-27 : ℝ) := by
  intro β₀ A a K₀ Q cH
  have hlo : (fun x : ℝ => (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have logHeightLeFinrank : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧
      (3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| +
        |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))|) * Real.log x + 3 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2)] with x hx hx2
    refine ⟨hx2, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp logHeightLeFinrank
  refine ⟨x₀, ?_⟩
  intro gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c B subalgebraInProof R hx
  obtain ⟨hxe, hxl⟩ := hx₀ _ hx
  have hx3 : 3 ≤ subalgebraInProof.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ subalgebraInProof.x := by linarith
  have hxpos : 0 < subalgebraInProof.x := by linarith
  have hLogIdentity_8 : 2 ≤ Real.log subalgebraInProof.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have ha := R.hANonneg
  have hCLeH : (1 : ℝ) ≤ cH := by exact_mod_cast R.hOneLeCH
  set PosLinMonLinData : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with hValueNonneg_47
  set SizedSubringUnivDescPochhammerClass : ℝ := 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) with hDz
  have hLogEqMulNonneg_4 : 0 ≤ |SizedSubringUnivDescPochhammerClass| * Real.log subalgebraInProof.x := mul_nonneg (abs_nonneg _) (by linarith)
  have hLogEqMulNonneg_15 : 0 ≤ |PosLinMonLinData| * Real.log subalgebraInProof.x := mul_nonneg (abs_nonneg _) (by linarith)
  have hLogEqBy_50 : 3 * (|PosLinMonLinData| * Real.log subalgebraInProof.x) + |SizedSubringUnivDescPochhammerClass| * Real.log subalgebraInProof.x + 3 ≤ subalgebraInProof.x := by
    have e : (3 * |PosLinMonLinData| + |SizedSubringUnivDescPochhammerClass|) * Real.log subalgebraInProof.x = 3 * (|PosLinMonLinData| * Real.log subalgebraInProof.x) + |SizedSubringUnivDescPochhammerClass| * Real.log subalgebraInProof.x := by ring
    linarith
  intro p
  have hSubalgebraIdentity_16 : (R.L' p).N₁ = ⌈subalgebraInProof.x ^ (2 * (a + 30))⌉₊ := R.hSubalgebraIdentity p.1 p.2
  have hLogIdentity_101 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * subalgebraInProof.x ^ (a + 30)⌉₊ := R.hLogIdentity_2 p.1 p.2
  have realInProof_63 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).cellInProof
  have hKeq : (R.L' p).g.K = (R.L' p).N₁ * (R.L' p).intermediateFieldAlgebraicClosure := (R.L' p).valuationIdentityIdentity_5
  have hexpImpl : Real.exp ((R.L' p).g.K * (R.L' p).g.η) ≤ R.Z := (R.L' p).expBound_4
  have hMulNonnegIdentity_5 : (R.L' p).localResolutionData_2 = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
  have hSubmoduleIdentity_10 : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).hLe_11
  have hHxpos : (1 : ℝ) ≤ (R.L' p).m₁ := by exact_mod_cast (R.L' p).hOneBound_2
  set n1 : ℝ := ((R.L' p).N₁ : ℝ) with hn1
  set m1 : ℝ := ((R.L' p).m₁ : ℝ) with hm1
  set mvPolynomialIff : ℝ := ((R.L' p).intermediateFieldAlgebraicClosure : ℝ) with hkp
  set η : ℝ := (R.L' p).g.η with antidiagonalTupleInProof_5
  set t : ℝ := subalgebraInProof.x ^ (a + 30) with ht
  have hLogIdentity_97 : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have hValuePos_37 : 0 < η := by
    have h0 : 0 < n1 * m1 * η := realInProof_63 ▸ hLogIdentity_97
    exact pos_of_mul_pos_right h0 (by positivity)
  have hLogEqLeCeil : Real.log ((p.1.1.P : ℕ) : ℝ) * t ≤ m1 := by rw [hm1, hLogIdentity_101]; exact Nat.le_ceil _
  have hMulEqBy_42 : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hLogEqLeCeil (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log ((p.1.1.P : ℕ) : ℝ) * t) = n1 * η * t * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : n1 * η * m1 = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by rw [← realInProof_63]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h hLogIdentity_97
  have hSubalgebraEqBy_6 : subalgebraInProof.x ^ (60 : ℕ) ≤ n1 := by
    have h1 : subalgebraInProof.x ^ ((60 : ℕ) : ℝ) ≤ subalgebraInProof.x ^ (2 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hn1, hSubalgebraIdentity_16]
    exact h1.trans (Nat.le_ceil _)
  have expInProof_150 : mvPolynomialIff * η * n1 ≤ Real.log R.Z := by
    have hK : ((R.L' p).g.K : ℝ) = n1 * mvPolynomialIff := by rw [hKeq]; push_cast; rfl
    have h := Real.log_le_log (Real.exp_pos _) hexpImpl
    rw [Real.log_exp, hK] at h
    linarith
  have hAlgebraMapEqBy_3 : 0 < R.Z := by linarith [R.hZBound]
  have hCardEqBy_3 : Real.log R.Z ≤ |SizedSubringUnivDescPochhammerClass| * Real.log subalgebraInProof.x := by
    have h := Real.log_le_log hAlgebraMapEqBy_3 R.sBound_2
    rw [Real.log_rpow hxpos] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have hSubalgebraIdentity_17 : (0 : ℝ) < subalgebraInProof.x ^ (27 : ℕ) := by positivity
  have hHxpos_2 : 0 < n1 := by linarith
  have hpowImpl : subalgebraInProof.x * subalgebraInProof.x ^ (27 : ℕ) ≤ subalgebraInProof.x ^ (60 : ℕ) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
  have hA : mvPolynomialIff * η * subalgebraInProof.x ^ (27 : ℕ) ≤ 1 := by
    have h1 : mvPolynomialIff * η * n1 ≤ subalgebraInProof.x := by linarith
    have h2 : mvPolynomialIff * η * n1 * subalgebraInProof.x ^ (27 : ℕ) ≤ 1 * n1 := by
      linarith [mul_le_mul_of_nonneg_right h1 hSubalgebraIdentity_17.le]
    have h3 : mvPolynomialIff * η * subalgebraInProof.x ^ (27 : ℕ) * n1 ≤ 1 * n1 := by linarith [h2]
    exact le_of_mul_le_mul_right h3 hHxpos_2
  have hu1 : 1 ≤ subalgebraInProof.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have hJImpl : (⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℝ) ≤ 2 * subalgebraInProof.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ subalgebraInProof.x ^ (a + 3))
    linarith
  have hut : subalgebraInProof.x ^ (a + 3) * subalgebraInProof.x ^ (27 : ℕ) = t := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_add hxpos]; congr 1; push_cast; ring
  have hlen : (R.L' p).localResolutionData_2 + 2 * η ≤ 2 * (n1 * η) := by
    rw [hMulNonnegIdentity_5]
    have e : (n1 - 1) * η = n1 * η - η := by ring
    have := le_mul_of_one_le_left hValuePos_37.le (by linarith : (1 : ℝ) ≤ n1)
    linarith
  have hB : (⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).localResolutionData_2 + 2 * η) * subalgebraInProof.x ^ (27 : ℕ) ≤ 4 := by
    have hAlgebraMapNeZero : 0 ≤ (R.L' p).localResolutionData_2 + 2 * η := by
      rw [hMulNonnegIdentity_5]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ n1 - 1) hValuePos_37.le
      linarith
    calc (⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).localResolutionData_2 + 2 * η) * subalgebraInProof.x ^ (27 : ℕ)
        ≤ (2 * subalgebraInProof.x ^ (a + 3)) * (2 * (n1 * η)) * subalgebraInProof.x ^ (27 : ℕ) := by gcongr
      _ = 4 * (n1 * η * (subalgebraInProof.x ^ (a + 3) * subalgebraInProof.x ^ (27 : ℕ))) := by ring
      _ = 4 * (n1 * η * t) := by rw [hut]
      _ ≤ 4 := by linarith
  have hrhs : 8 * subalgebraInProof.x ^ (-27 : ℝ) = 8 / subalgebraInProof.x ^ (27 : ℕ) := by
    rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; push_cast; ring
  rw [hrhs, le_div_iff₀ hSubalgebraIdentity_17]
  have e : (mvPolynomialIff * η + (⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).localResolutionData_2 + 2 * η)) * subalgebraInProof.x ^ (27 : ℕ) =
      mvPolynomialIff * η * subalgebraInProof.x ^ (27 : ℕ) + (⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).localResolutionData_2 + 2 * η) * subalgebraInProof.x ^ (27 : ℕ) := by ring
  rw [e]
  linarith


set_option maxHeartbeats 800000 in
theorem gamPrimitiveElementConstant_2 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ p : R.supp, ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
      haveI := subalgebraInProof.neZeroInProof
      dist (R.submoduleZMod_17 X)
          (boxSum Finset.univ fun k => R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k)) ^ 2 ≤
        (subalgebraInProof.I : ℝ) * subalgebraInProof.x ^ (-25 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  obtain ⟨aevalSubalgebraCoe, hB⟩ := gamLeSubalgebra_2 (L := L) β₀ A a K₀ Q cH
  refine ⟨max cF 8, fun gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B => ?_⟩
  have hcF : cF ≤ gamPrimitiveElementConstant_8 := le_trans (le_max_left _ _) hc
  have hPowEqOne_4 : 8 ≤ gamPrimitiveElementConstant_8 := le_trans (le_max_right _ _) hc
  obtain ⟨algebraMapIdentity_13, hxF⟩ := hF gamPrimitiveElementConstant_8 hcF gam_2 primitiveElementConstantImpl c B
  refine ⟨max (max algebraMapIdentity_13 aevalSubalgebraCoe) (100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1)), fun subalgebraInProof R hx p X Xb hJU => ?_⟩
  have hSubalgebraEqLeTrans_6 : algebraMapIdentity_13 ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hSubalgebraEqLeTrans_13 : aevalSubalgebraCoe ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hLeTransIdentity_6 : 100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  have hd1Impl : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by
    have : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    exact_mod_cast this
  have hSubalgebraEqLeTrans_7 : 100 ≤ subalgebraInProof.x := by nlinarith
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hx1 : 1 ≤ subalgebraInProof.x := by linarith
  haveI := subalgebraInProof.neZeroInProof
  obtain ⟨hFlatEqBy, hCoeffInProof_12, -, initInProof_2, hSubalgebra_7, -, -, -, -, -, hCardIdentity_6, -⟩ := hxF subalgebraInProof R hSubalgebraEqLeTrans_6
  have hX1 := hB gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c B subalgebraInProof R hSubalgebraEqLeTrans_13 p
  set E : LocalResolutionData L := R.L' p with hE
  have epInProof_3 : E.SubringLamCondition gamPrimitiveElementConstant_8 := R.hZBound_2 p.1 p.2
  set f : R.cardCharZero → LocalResolutionData.MvPolynomialSubringCondition L := fun k => E.flat subalgebraInProof.a₀ (R.S k) with eNNReal_17
  have hSumMemRange_6 : ∀ (b : Fin subalgebraInProof.I) τ u, ∑ i ∈ Finset.range (E.intermediateFieldAlgebraicClosure + 1), ∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b},
      R.S k.1 (E.frameInProof ^ i * τ) (u + i * Real.log E.P) ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) / 2 := by
    intro b τ u
    have := hCoeffInProof_12 p b τ u
    simpa only [SInfNonnegSumSubtypeTheory.univEqSum_2 R.subalgebraInProof_18 b] using this
  have hMvPolynomialNonneg : (0 : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 / 2 := by positivity
  have hfleImpl : ∀ k τ j, f k τ j ≤ subalgebraInProof.mvPolynomialInProof_5 := fun k τ j => by
    have h1 : (f k τ j : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 / 2 :=
      SInfNonnegSumSubtypeTheory.flatLeM_2 (hFlatEqBy p (R.subalgebraInProof_18 k)) hMvPolynomialNonneg (hSumMemRange_6 (R.subalgebraInProof_18 k)) ⟨k, rfl⟩ τ j
    have h2 : (f k τ j : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 := by linarith [show (0 : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 from Nat.cast_nonneg _]
    exact_mod_cast h2
  have ha := R.hANonneg
  have hZ1 : (1 : ℝ) ≤ R.Z := by linarith [R.hZBound]
  have hPowEqOneLePow_2 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.one_lt.le
  have hSubalgebraEqBy_7 : subalgebraInProof.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ hPowEqOneLePow_2
    have h3 : 0 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [R.hCardLeZ]
  have hxZImpl : subalgebraInProof.x ^ (120 : ℕ) ≤ R.Z := by
    refine le_trans ?_ hSubalgebraEqBy_7
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hnx : (subalgebraInProof.sc.n : ℝ) ≤ 2 * subalgebraInProof.x := by
    have hn := subalgebraInProof.isDedekindDomainNeIsIntegral.n_eq
    have hce := Nat.ceil_lt_add_one hx0.le
    rw [hn]
    linarith
  have hZ0 : 0 < R.Z := by linarith
  have hcR : 8 ≤ R.matrixInProof_11 := le_trans hPowEqOne_4 epInProof_3.1
  have hU : IsUniformLocal (fun o (k : R.cardCharZero) => X k o) :=
    ExportDependsOnTheory.submoduleSubmoduleHA (E := fun o (k : R.cardCharZero) => X k o) (E' := fun o (b : Fin subalgebraInProof.I) => Xb b o) hJU
  have hUkImpl : ∀ k, IsUniformLocal (X k) := fun k => (iffCardSubmoduleIndep.mp hU).1 k
  have isPreconnectedInProof_12 : ∀ k, lamInProof subalgebraInProof.w R.sc' R.matrixInProof_11 R.B' subalgebraInProof.mvPolynomialInProof_5 (E.idealInclusion (f k)) := fun k =>
    ⟨(initInProof_2 k).1, (initInProof_2 k).2.1, E.g, E.logBound, E.hMulLeB, LocalResolutionData.IsGaloisNeZeroTheory_2.subringIdealInclusion E (fun τ j => hfleImpl k τ j)⟩
  set hLogBound_4 : R.cardCharZero → subalgebraInProof.w.W.M.F := fun k => R.ℛ.fractionRingAlgebraMap (logInProof_24 subalgebraInProof.a₀ (R.S k)) subalgebraInProof.q (X k) with hyuImpl
  set pointSubmodule_2 : R.cardCharZero → subalgebraInProof.w.W.M.F := fun k => R.ℛ.fractionRingAlgebraMap (E.idealInclusion (f k)) subalgebraInProof.q (X k) with hyc
  have hSubmoduleZModEqSpan : R.submoduleZMod_17 X = boxSum Finset.univ hLogBound_4 := rfl
  show dist (R.submoduleZMod_17 X) (boxSum Finset.univ pointSubmodule_2) ^ 2 ≤ (subalgebraInProof.I : ℝ) * subalgebraInProof.x ^ (-25 : ℝ)
  have hDistLeLam : dist (R.submoduleZMod_17 X) (boxSum Finset.univ pointSubmodule_2) ^ 2 = ∑ k, dist (hLogBound_4 k) (pointSubmodule_2 k) ^ 2 := by
    rw [hSubmoduleZModEqSpan]
    exact QuantitativeNeZeroSubmoduleDepthData.distIdentity_92 (w := subalgebraInProof.w) hU hLogBound_4 pointSubmodule_2
      (fun k => R.ℛ.topInProof_2 (X k) (initInProof_2 k) hSubalgebra_7 (hUkImpl k)) (fun k => R.ℛ.topInProof_2 (X k) (isPreconnectedInProof_12 k) hSubalgebra_7 (hUkImpl k))
      (fun k => R.ℛ.fix (X k) (initInProof_2 k) hSubalgebra_7 (hUkImpl k)) (fun k => R.ℛ.fix (X k) (isPreconnectedInProof_12 k) hSubalgebra_7 (hUkImpl k))
  have hk : ∀ k, dist (hLogBound_4 k) (pointSubmodule_2 k) ^ 2 ≤
      rangeIoi_12 subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k)) (E.idealInclusion (f k)) + R.sc'.e * R.sc'.T ^ 2 :=
    fun k => R.ℛ.onePointLeCard (by omega) (by omega) (initInProof_2 k) (isPreconnectedInProof_12 k) hSubalgebra_7 (hUkImpl k)
  have hAddBound_18 : ∀ b : Fin subalgebraInProof.I, ∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b},
      rangeIoi_12 subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k.1)) (E.idealInclusion (f k.1)) ≤
        Fintype.card (L ≃ₐ[ℚ] L) * subalgebraInProof.sc.n * (8 * subalgebraInProof.x ^ (-27 : ℝ)) := by
    intro b
    refine le_trans (LocalResolutionData.logLeCard_6 (hFlatEqBy p b) subalgebraInProof.mvPolynomialInProof_5) ?_
    exact mul_le_mul_of_nonneg_left hX1 (by positivity)
  have hsum2 : ∑ k, rangeIoi_12 subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k)) (E.idealInclusion (f k)) ≤
      subalgebraInProof.I * (Fintype.card (L ≃ₐ[ℚ] L) * subalgebraInProof.sc.n * (8 * subalgebraInProof.x ^ (-27 : ℝ))) := by
    rw [← Fintype.sum_fiberwise R.subalgebraInProof_18 (fun k => rangeIoi_12 subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k)) (E.idealInclusion (f k)))]
    calc _ ≤ ∑ _b : Fin subalgebraInProof.I, (Fintype.card (L ≃ₐ[ℚ] L) * subalgebraInProof.sc.n * (8 * subalgebraInProof.x ^ (-27 : ℝ)) : ℝ) :=
          Finset.sum_le_sum fun b _ => hAddBound_18 b
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have coefficientNormInProof : (1 : ℝ) ≤ R.sc'.T := le_trans (by norm_num) R.sc'.tEqLeSelfPowLe
  have hT0Impl : 0 < R.sc'.T := by linarith
  have hEBound : R.sc'.e * R.sc'.T ^ 2 ≤ (R.Z ^ 2)⁻¹ := by
    have he : R.sc'.e ≤ (R.sc'.T ^ R.matrixInProof_11)⁻¹ := E.logBound.1.1.1
    have hderivPowAt : R.sc'.T ^ 8 ≤ R.sc'.T ^ R.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof hcR
    have hZT : R.Z ^ 8 ≤ R.sc'.T := le_trans (pow_le_pow_right₀ hZ1 hPowEqOne_4) epInProof_3.2.1
    calc R.sc'.e * R.sc'.T ^ 2 ≤ (R.sc'.T ^ 8)⁻¹ * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos hT0Impl 8) hderivPowAt)) (sq_nonneg _)
      _ = (R.sc'.T ^ 6)⁻¹ := by
          rw [show R.sc'.T ^ 8 = R.sc'.T ^ 6 * R.sc'.T ^ 2 by ring, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 hT0Impl.ne'), mul_one]
      _ ≤ (R.sc'.T)⁻¹ := inv_anti₀ hT0Impl (le_self_pow₀ coefficientNormInProof (by norm_num))
      _ ≤ (R.Z ^ 8)⁻¹ := inv_anti₀ (pow_pos hZ0 8) hZT
      _ ≤ (R.Z ^ 2)⁻¹ := inv_anti₀ (pow_pos hZ0 2) (pow_le_pow_right₀ hZ1 (by norm_num))
  have hCardEqBy_95 : (Fintype.card R.cardCharZero : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z⁻¹ := by
    calc (Fintype.card R.cardCharZero : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z * (R.Z ^ 2)⁻¹ :=
          mul_le_mul hCardIdentity_6 hEBound (mul_nonneg R.sc'.valuePos.le (sq_nonneg _)) hZ0.le
      _ = R.Z⁻¹ := by rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hZ0.ne', one_mul]
  have hs1 : ∑ k, dist (hLogBound_4 k) (pointSubmodule_2 k) ^ 2 ≤ ∑ k, rangeIoi_12 subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k)) (E.idealInclusion (f k)) +
      Fintype.card R.cardCharZero * (R.sc'.e * R.sc'.T ^ 2) := by
    calc _ ≤ ∑ k, (rangeIoi_12 subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k)) (E.idealInclusion (f k)) + R.sc'.e * R.sc'.T ^ 2) :=
          Finset.sum_le_sum fun k _ => hk k
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have memComplSingletonIff_3 : subalgebraInProof.x ^ (-27 : ℝ) = (subalgebraInProof.x ^ 27)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have memComplSingletonIff_5 : subalgebraInProof.x ^ (-25 : ℝ) = (subalgebraInProof.x ^ 25)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  set u : ℝ := (subalgebraInProof.x ^ 25)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hx2 : (0 : ℝ) < subalgebraInProof.x ^ 2 := by positivity
  have hSubalgebraIdentity_77 : (subalgebraInProof.x ^ 27)⁻¹ = u * (subalgebraInProof.x ^ 2)⁻¹ := by
    rw [hu, show subalgebraInProof.x ^ 27 = subalgebraInProof.x ^ 25 * subalgebraInProof.x ^ 2 by ring, mul_inv]
  have hdx : 100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ subalgebraInProof.x := by linarith
  have hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * subalgebraInProof.sc.n * 8 ≤ (16 / 100) * subalgebraInProof.x ^ 2 := by
    have hd0Impl : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hnx hd0Impl
    have h2 := mul_le_mul_of_nonneg_right hdx hx0.le
    nlinarith
  have hB1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * subalgebraInProof.sc.n * (8 * subalgebraInProof.x ^ (-27 : ℝ)) ≤ (16 / 100) * u := by
    rw [memComplSingletonIff_3, hSubalgebraIdentity_77]
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * subalgebraInProof.sc.n * (8 * (u * (subalgebraInProof.x ^ 2)⁻¹)) =
          ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * subalgebraInProof.sc.n * 8) * (subalgebraInProof.x ^ 2)⁻¹ * u := by ring
      _ ≤ ((16 / 100) * subalgebraInProof.x ^ 2) * (subalgebraInProof.x ^ 2)⁻¹ * u := by gcongr
      _ = (16 / 100) * u := by field_simp
  have hZu : R.Z⁻¹ ≤ u / 100 := by
    have h1 : 100 * subalgebraInProof.x ^ 25 ≤ R.Z := by
      have h2 : 100 * subalgebraInProof.x ^ 25 ≤ subalgebraInProof.x * subalgebraInProof.x ^ 25 := mul_le_mul_of_nonneg_right hSubalgebraEqLeTrans_7 (by positivity)
      have h3 : subalgebraInProof.x * subalgebraInProof.x ^ 25 ≤ subalgebraInProof.x ^ (120 : ℕ) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by norm_num)
      linarith
    calc R.Z⁻¹ ≤ (100 * subalgebraInProof.x ^ 25)⁻¹ := inv_anti₀ (by positivity) h1
      _ = u / 100 := by rw [hu, mul_inv]; ring
  have hI1 : (1 : ℝ) ≤ subalgebraInProof.I := by exact_mod_cast R.I_pos
  have hI0 : (0 : ℝ) ≤ subalgebraInProof.I := by linarith
  have hmainImpl : (subalgebraInProof.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * subalgebraInProof.sc.n * (8 * subalgebraInProof.x ^ (-27 : ℝ))) ≤
      subalgebraInProof.I * ((16 / 100) * u) := mul_le_mul_of_nonneg_left hB1 hI0
  rw [hDistLeLam, memComplSingletonIff_5]
  have hSupportMonomialIdentity : u / 100 ≤ subalgebraInProof.I * u / 100 := by
    have := mul_le_mul_of_nonneg_right hI1 hu0.le
    linarith
  nlinarith [hs1, hsum2, hCardEqBy_95, hmainImpl, hZu, hSupportMonomialIdentity]

end ArtinLSeries.IsLittleOConstIdAtTopIPosTheory

end
