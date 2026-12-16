module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsLittleOConstIdAtTopIsLittleOLogTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem normLeEval : ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ x₀ : ℝ, ∀ (gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c : ℕ) (B : ℝ)
    (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ →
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
  have hByIdentity_640 : 1 ≤ PosLinMonLinData := by
    have : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
    linarith
  have hLogEqMulNonneg_4 : 0 ≤ |SizedSubringUnivDescPochhammerClass| * Real.log subalgebraInProof.x := mul_nonneg (abs_nonneg _) (by linarith)
  have hLogEqMulNonneg_15 : 0 ≤ |PosLinMonLinData| * Real.log subalgebraInProof.x := mul_nonneg (abs_nonneg _) (by linarith)
  have hLogEqBy_50 : 3 * (|PosLinMonLinData| * Real.log subalgebraInProof.x) + |SizedSubringUnivDescPochhammerClass| * Real.log subalgebraInProof.x + 3 ≤ subalgebraInProof.x := by
    have e : (3 * |PosLinMonLinData| + |SizedSubringUnivDescPochhammerClass|) * Real.log subalgebraInProof.x = 3 * (|PosLinMonLinData| * Real.log subalgebraInProof.x) + |SizedSubringUnivDescPochhammerClass| * Real.log subalgebraInProof.x := by ring
    linarith
  have hSubalgebraEqBy_2 : subalgebraInProof.x ≤ R.q₀ := by
    have h1 : subalgebraInProof.x ^ (1 : ℝ) ≤ subalgebraInProof.x ^ PosLinMonLinData := Real.rpow_le_rpow_of_exponent_le hx1 hByIdentity_640
    rw [Real.rpow_one] at h1
    exact h1.trans R.hSubalgebraBound_2
  have hPosOfNeZeroIdentity_3 : (0 : ℝ) < R.q₀ := by linarith
  have logInProof_150 : 2 ≤ Real.log R.q₀ := hLogIdentity_8.trans (Real.log_le_log hxpos hSubalgebraEqBy_2)
  intro p hP
  have hSubalgebraIdentity_16 : (R.L' p).N₁ = ⌈subalgebraInProof.x ^ (2 * (a + 30))⌉₊ := R.hSubalgebraIdentity p.1 p.2
  have hLogIdentity_101 : (R.L' p).m₁ = ⌈Real.log (p.1.1.P : ℕ) * subalgebraInProof.x ^ (a + 30)⌉₊ := R.hLogIdentity_2 p.1 p.2
  rw [hP] at hLogIdentity_101
  have realInProof_63 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log R.q₀ := by
    rw [← hP]; exact (R.L' p).cellInProof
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
  have hLogIdentity_97 : 0 < Real.log R.q₀ := by linarith
  have hValuePos_37 : 0 < η := by
    have h0 : 0 < n1 * m1 * η := realInProof_63 ▸ hLogIdentity_97
    exact pos_of_mul_pos_right h0 (by positivity)
  have hLogEqLeCeil : Real.log R.q₀ * t ≤ m1 := by rw [hm1, hLogIdentity_101]; exact Nat.le_ceil _
  have hMulEqBy_42 : n1 * η * t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hLogEqLeCeil (by positivity : (0 : ℝ) ≤ n1 * η)
    have e1 : n1 * η * (Real.log R.q₀ * t) = n1 * η * t * Real.log R.q₀ := by ring
    have e2 : n1 * η * m1 = 1 * Real.log R.q₀ := by rw [← realInProof_63]; ring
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

end ArtinLSeries.IsLittleOConstIdAtTopIsLittleOLogTheory
