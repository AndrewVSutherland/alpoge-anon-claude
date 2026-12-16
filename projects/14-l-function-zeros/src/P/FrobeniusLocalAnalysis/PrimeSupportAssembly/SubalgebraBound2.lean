module
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsLittleOConstIdAtTopIPosTheory_2.IsLittleOConstIdAtTopIPosTheory_3

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


theorem gamLeSubalgebra : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c : ℕ) (B : ℝ)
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


theorem sqrtBound_3 {x G A0Impl I P colIdentity r n : ℝ} (hx : 1 ≤ x) (hG0Impl : 0 ≤ G) (hG : 320 * G ≤ x) (hA0Impl : 0 ≤ A0Impl)
    (hI : 1 ≤ I) (hP0 : 0 < P) (hP : P ≤ 2 * I * x) (hColIdentityNonneg : 0 ≤ colIdentity) (hbrImpl : colIdentity ≤ 10 * x ^ (-27 : ℝ))
    (hr0 : 0 ≤ r) (hr : r ≤ 2 * x ^ 2) (hn0Impl : 0 ≤ n) (hn : n ≤ 2 * x) :
    G * (r * n * A0Impl * colIdentity) ≤ I * A0Impl * x ^ (-8 : ℝ) / (4 * P) := by
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < x ^ (-27 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h8Impl : x ^ (-8 : ℝ) = x ^ (-27 : ℝ) * x ^ 19 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
  have hx2 : 0 ≤ 2 * x ^ 2 := by positivity
  have h1 : r * n ≤ (2 * x ^ 2) * (2 * x) := mul_le_mul hr hn hn0Impl hx2
  have h2 : r * n * A0Impl ≤ (2 * x ^ 2) * (2 * x) * A0Impl := mul_le_mul_of_nonneg_right h1 hA0Impl
  have h3 : r * n * A0Impl * colIdentity ≤ (2 * x ^ 2) * (2 * x) * A0Impl * (10 * x ^ (-27 : ℝ)) :=
    mul_le_mul h2 hbrImpl hColIdentityNonneg (mul_nonneg (mul_nonneg hx2 (by linarith)) hA0Impl)
  have h4 : G * (r * n * A0Impl * colIdentity) ≤ G * ((2 * x ^ 2) * (2 * x) * A0Impl * (10 * x ^ (-27 : ℝ))) :=
    mul_le_mul_of_nonneg_left h3 hG0Impl
  have hI0 : 0 < I := by linarith
  have hnum : 0 ≤ I * A0Impl * x ^ (-8 : ℝ) := by
    rw [h8Impl]; exact mul_nonneg (mul_nonneg hI0.le hA0Impl) (mul_nonneg hu0.le (pow_nonneg hx0.le _))
  have h5 : I * A0Impl * x ^ (-8 : ℝ) / (8 * I * x) ≤ I * A0Impl * x ^ (-8 : ℝ) / (4 * P) :=
    div_le_div_of_nonneg_left hnum (by linarith) (by linarith)
  have h6Impl : I * A0Impl * x ^ (-8 : ℝ) / (8 * I * x) = A0Impl * x ^ (-27 : ℝ) * x ^ 18 / 8 := by
    rw [h8Impl]
    field_simp
  have h7 : 320 * G * x ^ 3 ≤ x ^ 18 := by
    have realInProof_118 : x ≤ x ^ 15 := le_self_pow₀ hx (by norm_num)
    calc 320 * G * x ^ 3 ≤ x * x ^ 3 := mul_le_mul_of_nonneg_right hG (by positivity)
      _ ≤ x ^ 15 * x ^ 3 := mul_le_mul_of_nonneg_right realInProof_118 (by positivity)
      _ = x ^ 18 := by ring
  have hYMembership : 0 ≤ A0Impl * x ^ (-27 : ℝ) := mul_nonneg hA0Impl hu0.le
  have h9Impl := mul_le_mul_of_nonneg_left h7 hYMembership
  have h10Impl : G * ((2 * x ^ 2) * (2 * x) * A0Impl * (10 * x ^ (-27 : ℝ))) ≤ A0Impl * x ^ (-27 : ℝ) * x ^ 18 / 8 := by
    nlinarith [h9Impl]
  linarith

end ArtinLSeries.IsLittleOConstIdAtTopIPosTheory_2.IsLittleOConstIdAtTopIPosTheory_3

namespace ArtinLSeries.IsLittleOConstIdAtTopIPosTheory_2

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem subalgebraBound :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ p ∈ R.suppInProof_2,
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((R.r' : ℝ) * subalgebraInProof.sc.n * subalgebraInProof.a₀ *
          (2 * ((R.L' p).N₁ * (R.L' p).g.η) * Real.log subalgebraInProof.x + (⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).localResolutionData_2 +
            (R.L' p).intermediateFieldAlgebraicClosure * (R.L' p).g.η)) ≤
        subalgebraInProof.I * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-8 : ℝ) / (4 * (Fintype.card R.cardCharZero : ℝ)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨x₁, hx₁⟩ := IsLittleOConstIdAtTopIPosTheory_3.gamLeSubalgebra (L := L) β₀ A a K₀ Q cH
  refine ⟨0, fun gamPrimitiveElementConstant_8 _ gam_2 primitiveElementConstantImpl c B => ?_⟩
  have hlo : (fun x : ℝ => 3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log x + 3 * Real.log 2)
      =o[Filter.atTop] id :=
    (Real.isLittleO_log_id_atTop.const_mul_left _).add (Asymptotics.isLittleO_const_id_atTop _)
  have logHeightLeFinrank : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 2 ≤ x ∧ 320 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ x ∧
      3 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log x + 3 * Real.log 2 ≤ x := by
    filter_upwards [hlo.bound one_pos, Filter.eventually_ge_atTop (Real.exp 2),
      Filter.eventually_ge_atTop (320 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ))] with x hx hx2 hSubalgebraEqLeTrans
    refine ⟨hx2, hSubalgebraEqLeTrans, ?_⟩
    have hx0 : 0 ≤ x := (Real.exp_pos 2).le.trans hx2
    simp only [Real.norm_eq_abs, id, one_mul, abs_of_nonneg hx0] at hx
    exact (le_abs_self _).trans hx
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp logHeightLeFinrank
  refine ⟨max x₁ x₂, ?_⟩
  intro subalgebraInProof R hx p hp
  obtain ⟨hxe, hSubalgebraEqLeTrans, hxl⟩ := hx₂ _ (le_trans (le_max_right _ _) hx)
  have hb := hx₁ gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c B subalgebraInProof R (le_trans (le_max_left _ _) hx) p
  have hx3 : 3 ≤ subalgebraInProof.x := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx1 : 1 ≤ subalgebraInProof.x := by linarith
  have hxpos : 0 < subalgebraInProof.x := by linarith
  have hLogIdentity_160 : 2 ≤ Real.log subalgebraInProof.x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hxe
  have hLogEqLogLeSubOneOfPos_10 : Real.log subalgebraInProof.x ≤ subalgebraInProof.x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have ha := R.hANonneg
  have hCLeH : (1 : ℝ) ≤ cH := by exact_mod_cast R.hOneLeCH
  have hPQ : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2
  have hLogIdentity_101 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * subalgebraInProof.x ^ (a + 30)⌉₊ := R.hLogIdentity_2 p.1 p.2
  have realInProof_63 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((p.1.1.P : ℕ) : ℝ) :=
    (R.L' p).cellInProof
  have hSubmoduleIdentity_10 : (2 : ℝ) ≤ (R.L' p).N₁ := by exact_mod_cast (R.L' p).hLe_11
  have hLogIdentity_97 : 0 < Real.log ((p.1.1.P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast p.1.1.P.2.one_lt)
  have hValuePos_37 : 0 < (R.L' p).g.η := (R.L' p).g.hValuePos_2
  have hMulEqBy_42 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * subalgebraInProof.x ^ (a + 30) ≤ 1 := by
    have hLogEqLeCeil : Real.log ((p.1.1.P : ℕ) : ℝ) * subalgebraInProof.x ^ (a + 30) ≤ (R.L' p).m₁ := by
      rw [hLogIdentity_101]; exact Nat.le_ceil _
    have h := mul_le_mul_of_nonneg_left hLogEqLeCeil
      (by positivity : (0 : ℝ) ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η)
    have e1 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((p.1.1.P : ℕ) : ℝ) * subalgebraInProof.x ^ (a + 30)) =
        ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * subalgebraInProof.x ^ (a + 30) * Real.log ((p.1.1.P : ℕ) : ℝ) := by ring
    have e2 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (R.L' p).m₁ = 1 * Real.log ((p.1.1.P : ℕ) : ℝ) := by
      rw [← realInProof_63]; ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_right h hLogIdentity_97
  have hlam : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log subalgebraInProof.x ≤ subalgebraInProof.x ^ (-27 : ℝ) := by
    have hSubalgebraIdentity_17 : (0 : ℝ) < subalgebraInProof.x ^ (27 : ℕ) := by positivity
    have pointsInProof_14 : subalgebraInProof.x ^ (28 : ℕ) ≤ subalgebraInProof.x ^ (a + 30) := by
      have h1 : subalgebraInProof.x ^ ((28 : ℕ) : ℝ) ≤ subalgebraInProof.x ^ (a + 30) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
      rwa [Real.rpow_natCast] at h1
    have hCardEqBy_17 : (0 : ℝ) ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η := by positivity
    have hk : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log subalgebraInProof.x * subalgebraInProof.x ^ (27 : ℕ) ≤ 1 := by
      have e : subalgebraInProof.x * subalgebraInProof.x ^ (27 : ℕ) = subalgebraInProof.x ^ (28 : ℕ) := by ring
      calc ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log subalgebraInProof.x * subalgebraInProof.x ^ (27 : ℕ)
          ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * subalgebraInProof.x * subalgebraInProof.x ^ (27 : ℕ) := by gcongr
        _ = ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * subalgebraInProof.x ^ (28 : ℕ) := by rw [mul_assoc _ subalgebraInProof.x, e]
        _ ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * subalgebraInProof.x ^ (a + 30) := mul_le_mul_of_nonneg_left pointsInProof_14 hCardEqBy_17
        _ ≤ 1 := hMulEqBy_42
    have hMapOfNatIdentity_2 : subalgebraInProof.x ^ (-27 : ℝ) = (subalgebraInProof.x ^ (27 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hxpos.le, ← Real.rpow_natCast]; norm_num
    rw [hMapOfNatIdentity_2, ← one_div, le_div_iff₀ hSubalgebraIdentity_17]
    exact hk
  have hJ0Impl : (0 : ℝ) ≤ (⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℝ) := Nat.cast_nonneg _
  have hlen0 : 0 ≤ (R.L' p).localResolutionData_2 := by
    have e : (R.L' p).localResolutionData_2 = (((R.L' p).N₁ : ℝ) - 1) * (R.L' p).g.η := rfl
    rw [e]; exact mul_nonneg (by linarith) hValuePos_37.le
  have hColIdentityNonneg : 0 ≤ 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log subalgebraInProof.x +
      (⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).localResolutionData_2 + ((R.L' p).intermediateFieldAlgebraicClosure : ℝ) * (R.L' p).g.η := by
    have h1 : 0 ≤ 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log subalgebraInProof.x := by positivity
    have h2 : 0 ≤ (⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).localResolutionData_2 := mul_nonneg hJ0Impl hlen0
    have h3 : 0 ≤ ((R.L' p).intermediateFieldAlgebraicClosure : ℝ) * (R.L' p).g.η := by positivity
    linarith
  have hbrImpl : 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log subalgebraInProof.x +
      (⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).localResolutionData_2 + ((R.L' p).intermediateFieldAlgebraicClosure : ℝ) * (R.L' p).g.η ≤
      10 * subalgebraInProof.x ^ (-27 : ℝ) := by
    have hSubEqMapSubLe : 0 ≤ (⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℝ) * (2 * (R.L' p).g.η) := mul_nonneg hJ0Impl (by linarith)
    have e : 2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) * Real.log subalgebraInProof.x =
        2 * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Real.log subalgebraInProof.x) := by ring
    have e2 : (⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℝ) * ((R.L' p).localResolutionData_2 + 2 * (R.L' p).g.η) =
        (⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℝ) * (R.L' p).localResolutionData_2 + (⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℝ) * (2 * (R.L' p).g.η) := by ring
    rw [e2] at hb
    rw [e]
    linarith
  have coefficientNormInProof : (1 : ℝ) ≤ subalgebraInProof.sc.T := by linarith [subalgebraInProof.sc.tEqLeSelfPowLe]
  have hh1Impl : 1 ≤ subalgebraInProof.h := le_trans (one_le_pow₀ coefficientNormInProof) subalgebraInProof.isDedekindDomainNeIsIntegral.hPowLeH
  have hA0Impl : 0 ≤ subalgebraInProof.a₀ := by unfold QuantitativeNeZeroStartScData.a₀; positivity
  have hr : (R.r' : ℝ) ≤ 2 * subalgebraInProof.x ^ 2 := by
    have hhT : 1 ≤ subalgebraInProof.h * subalgebraInProof.sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
    have hOneLeLo : 1 ≤ subalgebraInProof.sc.lo := le_trans (one_le_pow₀ hhT) subalgebraInProof.isDedekindDomainNeIsIntegral.mulBoundInProof_2
    have hq0Impl : (1 : ℝ) ≤ (R.q₀ : ℝ) := by exact_mod_cast R.primeInProof_2.one_lt.le
    have hPowEqOneLePow_5 : (5 : ℝ) ≤ Q := by exact_mod_cast R.hQBound_2
    have hPowEqRpowPosOfPos_3 : (Q : ℝ) ^ R.r' ≤ subalgebraInProof.q := by
      have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq0Impl) (one_le_pow₀ hOneLeLo)
      have h2 : (Q : ℝ) ^ R.r' ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3) :=
        le_mul_of_one_le_right (by positivity) h1
      rw [← mul_assoc] at h2
      exact h2.trans R.hSubalgebraBound_3
    have hLogLePow_12 : 1 ≤ Real.log Q := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hQPos : (0 : ℝ) < Q := by linarith
    have h3 := Real.log_le_log (by positivity) hPowEqRpowPosOfPos_3
    rw [Real.log_pow] at h3
    have h4 : (R.r' : ℝ) ≤ R.r' * Real.log Q := le_mul_of_one_le_right (Nat.cast_nonneg _) hLogLePow_12
    linarith [subalgebraInProof.logBound_14]
  have hn : (subalgebraInProof.sc.n : ℝ) ≤ 2 * subalgebraInProof.x := by
    rw [subalgebraInProof.isDedekindDomainNeIsIntegral.n_eq]
    have := Nat.ceil_lt_add_one hxpos.le
    linarith
  have hcard : Fintype.card R.cardCharZero = subalgebraInProof.N + subalgebraInProof.I * R.evalIdentity_12 := by
    simp [SubalgebraGamPrimitiveElementData.cardCharZero, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hNle : (subalgebraInProof.N : ℝ) ≤ subalgebraInProof.I * subalgebraInProof.x := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin subalgebraInProof.N)))
      (t := (Finset.univ : Finset (Fin subalgebraInProof.I))) (f := subalgebraInProof.detEqFromCols) (fun _ _ => Finset.mem_univ _)
    have e : (subalgebraInProof.N : ℝ) = ((Finset.univ : Finset (Fin subalgebraInProof.N)).card : ℝ) := by simp
    rw [e, h]
    push_cast
    calc ∑ b : Fin subalgebraInProof.I, ((Finset.univ.filter fun ν => subalgebraInProof.detEqFromCols ν = b).card : ℝ)
        ≤ ∑ _b : Fin subalgebraInProof.I, subalgebraInProof.x := Finset.sum_le_sum fun b _ => subalgebraInProof.hUnivLeX b
      _ = subalgebraInProof.I * subalgebraInProof.x := by simp
  have hSubalgebraEqLtOfLtOfLe : 0 < subalgebraInProof.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) subalgebraInProof.hPowBound_8
  have hOneBound_23 : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.hValuePos_9
  have hValuationBoundEqUnfold : 0 < R.valuationBound_2 := by unfold SubalgebraGamPrimitiveElementData.valuationBound_2; exact div_pos hSubalgebraEqLtOfLtOfLe (by linarith)
  have hYInProof : R.valuationBound_2 ≤ 1 / 10 := by
    unfold SubalgebraGamPrimitiveElementData.valuationBound_2
    have := div_le_self hSubalgebraEqLtOfLtOfLe.le hOneBound_23
    linarith [subalgebraInProof.hLe_3]
  have hE1 : (1 : ℝ) ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by nlinarith
  have hPowEqLeTrans_60 := R.hSubalgebraBound_2
  have hqleImpl := R.hSubalgebraBound
  have hxE : 0 < subalgebraInProof.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := Real.rpow_pos_of_pos hxpos _
  have hIndepIdentity_3 : 2 ≤ R.shiftLastCoord := by
    unfold SubalgebraGamPrimitiveElementData.shiftLastCoord
    have h := Real.log_le_log hxE hPowEqLeTrans_60
    rw [Real.log_rpow hxpos] at h
    nlinarith
  have hShiftLastCoordEqBy_2 : R.shiftLastCoord ≤ Real.log 2 + |(a + 12) * (cH : ℝ) + 10 * (a + 8)| * Real.log subalgebraInProof.x := by
    unfold SubalgebraGamPrimitiveElementData.shiftLastCoord
    have hNormEqNormPosIff : (0 : ℝ) < R.q₀ := by exact_mod_cast R.primeInProof_2.pos
    have h := Real.log_le_log hNormEqNormPosIff hqleImpl
    rw [Real.log_mul (by norm_num) hxE.ne', Real.log_rpow hxpos] at h
    have := mul_le_mul_of_nonneg_right (le_abs_self ((a + 12) * (cH : ℝ) + 10 * (a + 8))) (by linarith : (0 : ℝ) ≤ Real.log subalgebraInProof.x)
    linarith
  have hpc : (R.evalIdentity_12 : ℝ) ≤ 3 * R.shiftLastCoord := by
    unfold SubalgebraGamPrimitiveElementData.evalIdentity_12
    exact logLeMul_3 hValuationBoundEqUnfold hYInProof hIndepIdentity_3
  have hEvalIdentityEqUnfold : 1 ≤ R.evalIdentity_12 := by unfold SubalgebraGamPrimitiveElementData.evalIdentity_12 logInProof_54; omega
  have hI1 : (1 : ℝ) ≤ subalgebraInProof.I := by exact_mod_cast R.I_pos
  have hP0 : (0 : ℝ) < (Fintype.card R.cardCharZero : ℝ) := by
    rw [hcard]
    have : 1 ≤ subalgebraInProof.I * R.evalIdentity_12 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := R.I_pos; omega) (by omega))
    exact_mod_cast (by omega : 0 < subalgebraInProof.N + subalgebraInProof.I * R.evalIdentity_12)
  have hP : (Fintype.card R.cardCharZero : ℝ) ≤ 2 * subalgebraInProof.I * subalgebraInProof.x := by
    rw [hcard]
    push_cast
    have h3 : 3 * R.shiftLastCoord ≤ subalgebraInProof.x := by linarith
    have : (subalgebraInProof.I : ℝ) * R.evalIdentity_12 ≤ subalgebraInProof.I * subalgebraInProof.x := mul_le_mul_of_nonneg_left (hpc.trans h3) (Nat.cast_nonneg _)
    linarith
  exact IsLittleOConstIdAtTopIPosTheory_3.sqrtBound_3 hx1 (Nat.cast_nonneg _) hSubalgebraEqLeTrans hA0Impl hI1 hP0 hP hColIdentityNonneg hbrImpl (Nat.cast_nonneg _) hr
    (Nat.cast_nonneg _) hn

end ArtinLSeries.IsLittleOConstIdAtTopIPosTheory_2

end
