import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

private theorem houseLeExp {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    house (x : F) ≤ Real.exp (varLocalHeight x) := by
  unfold varLocalHeight
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem matrixConditionGt_3 {A : SubmoduleMaskElimMaskData} {C : Type} (ω : C → A.idealMvPowerSeries) (h : ∃ b, ω b = 1)
    (P : A.PrImpl) : MatrixCondition_2 P (fun _ : Unit => ω) := by
  obtain ⟨b, hb⟩ := h
  unfold MatrixCondition_2 OrthonormalCondition
  rw [linearIndependent_unique_iff]
  intro h0
  have h1 := congr_fun h0 b
  simp [hb] at h1

private theorem aevalIdentityLeMax {a ℓ k r x z J H T Y f h : ℝ}
    (ha : a * Real.exp (ℓ * k) ≤ Real.exp T * h + Real.exp H) (hh : h ≤ Real.exp (Y + f))
    (hY : Y = J - z - f - T - (4 * r + 3) * x) (cardFinset : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) =
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add, hY]
    ring_nf
  have e2 : Real.exp H * Real.exp (z + 2 * x) ≤ Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have e3Impl : 2 * Real.exp (J - (4 * r + 1) * x) ≤ Real.exp (J - 4 * x * k) := by
    have h2 : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h3 : Real.exp (J - (4 * r + 1) * x) * Real.exp x ≤ Real.exp (J - 4 * x * k) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (J - (4 * r + 1) * x)]
  have e4 : Real.exp (J - (ℓ + 4 * x) * k) = Real.exp (J - 4 * x * k) * Real.exp (-(ℓ * k)) := by
    rw [← Real.exp_add]
    ring_nf
  have e5 : a * Real.exp (z + 2 * x) =
      a * Real.exp (ℓ * k) * Real.exp (z + 2 * x) * Real.exp (-(ℓ * k)) := by
    rw [mul_assoc a, mul_assoc a, mul_comm (Real.exp (ℓ * k)), mul_assoc, ← Real.exp_add]
    simp
  have hT := Real.exp_pos T
  have hz := Real.exp_pos (z + 2 * x)
  rw [e5, e4]
  gcongr
  calc a * Real.exp (ℓ * k) * Real.exp (z + 2 * x)
      ≤ (Real.exp T * h + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ (Real.exp T * Real.exp (Y + f) + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ Real.exp (J - 4 * x * k) := by nlinarith

private theorem elimGt_35 (cardFinset_4 : NumberFieldExpCondition_2) (cardFinset_2 : BaseCardCondition) {A : SubmoduleMaskElimMaskData} {n : ℕ}
    (L : LiftData A n) (hU : L.FieldIdentitySubmatrixCondition) {H T : ℝ} (G : NumberFieldRLeIndicatorIdentityData A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.idealMvPowerSeries) (z D : ℝ)
    (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (hbig : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 4 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (hJImpl : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (realInProof_118 : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (hDU : 4 * D ≤ L.U * L.J)
    (h0 : L.CosSinDistCondition (Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseInProof G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.CosSinDistCondition (Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseInProof G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (D - k * (L.J - 5 * L.x))
      (c + 7 * k) := by
  have hByIdentity_244 : varLocalHeight (1 : A.idealMvPowerSeries) ≤ L.J := by
    have h1 := (cardFinset_4 (1 : A.idealMvPowerSeries) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  have hcardS : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have isCMCondition_4 : 0 ≤ L.J - 5 * L.x := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    simpa using h0
  | succ k succInProof_15 =>
    intro hk
    have hValueEqZero_15 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    have hLogEqBy_96 : 0 ≤ D - k * (L.J - 5 * L.x) := by
      have h1 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ j by linarith) isCMCondition_4
      linarith
    have hValueEqZero_19 : D - k * (L.J - 5 * L.x) ≤ D := by
      have h1 : 0 ≤ (k : ℝ) * (L.J - 5 * L.x) := mul_nonneg (by positivity) isCMCondition_4
      linarith
    have h := cardFinset_2 L hU hbase (Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseInProof G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (.inl ()) 1 (L.J - 5 * L.x)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [hcardS]; omega, hbig, by rintro (_ | _) <;> simp <;> omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg hLogEqBy_96]; linarith, by omega⟩
      (by rw [hcardS]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero hByIdentity_244 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (succInProof_15 (by omega))
    · have hupd : Function.update (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1)
          (.inl ()) (Sum.elim (fun _ : Unit => j - k) (fun _ : Unit => j + 1) (.inl ()) - 1) =
          Sum.elim (fun _ : Unit => j - (k + 1)) fun _ : Unit => j + 1 := by
        funext β
        rcases β with ⟨⟩ | ⟨⟩
        · simp [Function.update]
          omega
        · simp [Function.update]
      rw [hupd] at h
      convert h using 1
      push_cast
      ring
    · by_cases hl : l = .inl ∅
      · subst hl
        have h1 : |(N : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (L.J - 5 * L.x) *
            Real.exp (5 * L.x) := by gcongr
        rw [← Real.exp_add, sub_add_cancel] at h1
        simpa [submoduleIdentity] using h1
      · simp [hl, Real.exp_nonneg]
    · rcases β with ⟨⟩ | ⟨⟩ <;>
        simp [natDegreeIdentity, inlInr_4, Pi.single_apply, phaseInProof]

private theorem addGt_178 (cardFinset_3 : MatrixConditionCondition_2) {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n)
    (hU : L.FieldIdentitySubmatrixCondition) {H T : ℝ} (G : NumberFieldRLeIndicatorIdentityData A.F n (L.U ^ 13) H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.idealMvPowerSeries) (z D : ℝ) (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C ≤ L.N)
    (hbig : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 2 * n ≤ L.U)
    (h0 : L.CosSinDistCondition (Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseInProof G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - j) fun _ : Unit => j + 1) D c) :
    L.CosSinDistCondition (fun _ : C => z) (fun _ : Unit => ω) (fun _ => j + 1) D (c + 1) := by
  have hcardS : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have mulLeAdd := ((cardFinset_3 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := Unit) Sum.inr Sum.inr_injective (by
    rintro (⟨⟩ | ⟨⟩) h
    · simp
    · exact absurd ⟨(), rfl⟩ h)
  exact ((cardFinset_3 L hU _ _ _ _ _).2 mulLeAdd).2.2.2.2.1 (𝒜' := C) Sum.inr
    (fun _ : Unit => ω) Sum.inr_injective
    (by intro α v; simp [natDegreeIdentity, Fintype.sum_sum_type, inlInr_4])
    hbig (by rw [hcardS]; omega) (by intro; simp; omega) (by simp; omega)

private theorem powBoundInProof_652 {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n) (hU : L.FieldIdentitySubmatrixCondition) :
    (100 : ℝ) ≤ L.U ∧ (1 : ℝ) ≤ n ∧ 10 * (n : ℝ) ≤ L.U ∧ (L.U : ℝ) ≤ L.x ∧
      100 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J ∧ (L.U : ℝ) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
  have hSigma : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithmeticAllDegreesFormLe.1
  have hUx : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have h1 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 36 := by
    have h2 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 21 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : (L.U : ℝ) ^ 36 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 21 := by ring
    rw [h3]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ L.U by linarith) 15]
  have h4 := mul_le_mul_of_nonneg_right h1 hx0
  have h5 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := mul_nonneg (by positivity) (by linarith [hU.size.2.2.1])
  have h6Impl : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  refine ⟨hSigma, by exact_mod_cast hU.arithmeticAllDegreesFormLe.2.1, by exact_mod_cast hU.arithmeticAllDegreesFormLe.2.2, hUx, ?_, ?_⟩
  · nlinarith [hU.size.1]
  · have h7 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right h7 hx0

theorem hcardPowBound : CardConditionHeightTransferCondition := by
  intro cardFinset_4 argumentInProof_35 cardFinset_5 matrixCondition_92 cardFinset_2 argumentInProof_25 cardFinset_3 A n L hU H T G c₀ hScEqBy C _ _ ω z honeImpl
    hω hcard hxz hzJ
  obtain ⟨hSigma, hn1, hnU, hUx, hJx, hPowEqBy_27⟩ := powBoundInProof_652 L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hxU : L.x ≤ (L.U : ℝ) * L.x := by nlinarith
  have hJ0Impl : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have hFLNePolynomial : 0 ≤ logFinrank_2 A.F := (cardFinset_4 (1 : A.idealMvPowerSeries) 1).2.2.2.2.2.2.2.1
  have hSizeIdentity : 4 * H ≤ L.J := hScEqBy.size.1
  have hT0Impl : 0 ≤ T := hScEqBy.size.2.1
  have hMap_7 : 4 * ((n : ℝ) ^ 5 * logInProof_4 A.F + logFinrank_2 A.F + 2 * T) ≤ L.J :=
    hScEqBy.size.2.2.1
  have hdSImpl : 0 ≤ (n : ℝ) ^ 5 * logInProof_4 A.F := mul_nonneg (by positivity) hScEqBy.size.2.2.2
  have hn0Impl : 0 < n := hU.arithmeticAllDegreesFormLe.2.1
  have hr : 100 * (G.r + 1) ≤ L.U := by
    have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow (by omega) _
    have h2 : (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h3 := hScEqBy.count.2
    nlinarith
  have hrx : 100 * (((G.r : ℝ) + 1) * L.x) ≤ L.U * L.x := by
    have h1 : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
    nlinarith
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * (G.r + 1) ^ n = M := ⟨_, rfl⟩
  have hMaxEqMaxLe : n ≤ M := by
    rw [← hM, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hMU : 100 * (n * M) ≤ L.U := by
    rw [← hM]
    linarith [hScEqBy.count.2]
  have hAddEqAddComm : 30 * n * (c₀ + 1) * (G.r + 1) ^ n = 30 * M := by rw [← hM]; ring
  have e12Impl : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM]; ring
  have hcardS : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have cardInProof_137 : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have maxNonnegative_9 : ∀ I : Finset (Fin G.r), L.x ≤ submoduleIdentity L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (cardInProof_137 I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (cardInProof_137 I) hx0
    unfold submoduleIdentity
    nlinarith
  have hbig : ∀ l : Finset (Fin G.r) ⊕ C,
      L.x ≤ Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) (fun _ : C => z) l := by
    rintro (I | b)
    exacts [maxNonnegative_9 I, hxz]
  have hByIdentity_244 : varLocalHeight (1 : A.idealMvPowerSeries) ≤ L.J := by
    have h1 := (cardFinset_4 (1 : A.idealMvPowerSeries) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  rw [hAddEqAddComm]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := (cardFinset_3 L hU (fun _ : C => z) (fun _ : Unit => ω) 0 0 0).1
      (matrixConditionGt_3 ω honeImpl)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have hjR : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hY := ih (by omega)
    rw [show j * (30 * M) = 30 * (j * M) by ring] at hY
    rw [show (j + 1) * (30 * M) = 30 * (j * M) + 30 * M by ring]
    have hX := argumentInProof_25 L hU G c₀ hScEqBy (j + 1) hj
    rw [e12Impl] at hX
    have hJLeM : j * M + M ≤ n * M := by
      have := Nat.mul_le_mul_right M hj
      linarith [Nat.succ_mul j M]
    set E := (n : ℝ) ^ 5 * logInProof_4 A.F + logFinrank_2 A.F + 2 * T with hE
    set logFinrank_13 := L.J - z - logFinrank_2 A.F - T - (4 * (G.r : ℝ) + 3) * L.x with hGerm
    have hAddEqMulNonneg_2 : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := by positivity
    have hPowIdentity_223 : L.U ^ 15 * L.x ≤ logFinrank_13 := by linarith
    have hMulIdentity_127 : logFinrank_13 ≤ 2 * L.J := by linarith
    have cardFinset : H + z + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by linarith
    have hZInProof := cardFinset_5 L hU (submoduleIdentity L.J (G.ℓ + 4 * L.x)) (fun _ : C => z)
      (fun _ : Unit => phaseInProof G.s ∅) (fun _ : Unit => ω) (fun _ : Unit => ()) (fun _ : Unit => ())
      logFinrank_13 (by simp only [Fintype.card_finset, Fintype.card_fin]; omega) (by
        intro N hN b
        obtain ⟨c, hc, hwt⟩ := G.lift ((N : A.idealMvPowerSeries) * ω b)
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : varLocalHeight ((N : A.idealMvPowerSeries) * ω b) ≤ logFinrank_13 + logFinrank_2 A.F := by
            have h1 := (cardFinset_4 (N : A.idealMvPowerSeries) (ω b)).2.2.1
            have h2 := (cardFinset_4 (1 : A.idealMvPowerSeries) 1).2.2.2.2.2.2.1 N logFinrank_13 (by linarith [hPowIdentity_223]) hN
            linarith [hω b]
          exact aevalIdentityLeMax (hwt I) ((houseLeExp _).trans (Real.exp_le_exp.mpr hlh)) hGerm cardFinset
            (by linarith) (cardInProof_137 I)
        · have h1 : natDegreeIdentity (fun _ : Unit => phaseInProof G.s ∅) α c = (N : A.idealMvPowerSeries) * ω b := by
            rw [← hc]
            exact Finset.sum_congr rfl fun l _ => mul_comm _ _
          rw [h1]
          simp)
    have realInProof_56 := mul_le_mul_of_nonneg_right hnU hJ0Impl
    have hMulLeMulOfNonnegRightIdentity_32 := mul_le_mul_of_nonneg_right hn1 hJ0Impl
    have hLogEqBy_288 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logInProof_4 A.F + T) := by
      positivity
    have hDX : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logInProof_4 A.F + T) ≤
        n * L.J + L.J / 4 := by
      push_cast
      linarith [mul_le_mul_of_nonneg_right hjR hJ0Impl]
    have hEIdentity_2 : z + E ≤ L.J / 2 := by linarith
    have hAddEqMulNonneg_10 : 0 ≤ (j : ℝ) * (z + E) := mul_nonneg (by positivity) (by linarith)
    have hPowEqLtTwoPowSelf_2 : (j : ℝ) * (z + E) ≤ n * (L.J / 2) :=
      mul_le_mul (by linarith) hEIdentity_2 (by linarith) (by linarith)
    have hDs : 4 * (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logInProof_4 A.F + T) +
        (j : ℝ) * (z + E)) ≤ L.U * L.J := by
      linarith
    have hsum : L.CosSinDistCondition (Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
        (inlInr_4 (fun _ : Unit => phaseInProof G.s ∅) fun _ : Unit => ω)
        (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
        (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logInProof_4 A.F + T) + (j : ℝ) * (z + E))
        (12 * M + 30 * (j * M) + 2) := by
      refine ((cardFinset_3 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨?_, hbig, ?_, ?_, ?_⟩
      · rw [hcardS]
        omega
      · refine ((argumentInProof_35 L.S (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
          (by rintro (_ | _) <;> simp <;> omega)).2.1).trans ?_
        have h1 : (∑ α, (Sum.elim (fun _ : Unit => j + 1) (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
          simp [Fintype.sum_sum_type]
          omega
        exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hc : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) ≤ 3 / 10 * L.U := by
          have h2 : ((10 * (12 * M + 30 * (j * M) + 1) : ℕ) : ℝ) ≤ ((3 * L.U : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 10 * (12 * M + 30 * (j * M) + 1) ≤ 3 * L.U)
          push_cast at h2 ⊢
          linarith
        have hInfinitePlaceIdentity_2 : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) * L.logInProof ≤
            3 / 10 * ((L.S.lam : ℝ) ^ 2 * L.J) := by
          unfold LiftData.logInProof
          calc _ ≤ 3 / 10 * L.U * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ
          (add_nonneg hLogEqBy_288 hAddEqMulNonneg_10)
        have hk' := mul_le_mul_of_nonneg_left hDs (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have extInProof := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hΛ
        unfold LiftData.top
        linarith
      · omega
    have hLogNonneg_4 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logInProof_4 A.F + T) +
        (j : ℝ) * (z + E) := add_nonneg hLogEqBy_288 hAddEqMulNonneg_10
    have hSphereMembership := matrixCondition_92 L hU (Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseInProof G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) (.inl ()) (.inr ()) logFinrank_13
      (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logInProof_4 A.F + T) + (j : ℝ) * (z + E))
      (12 * M + 30 * (j * M) + 2) ⟨by rw [hcardS]; omega, hbig,
      by rintro (_ | _) <;> simp <;> omega, by simp [Fintype.sum_sum_type]; omega,
      by rw [abs_of_nonneg hLogNonneg_4]; exact hDs, by omega⟩ rfl hZInProof hPowIdentity_223 hMulIdentity_127 hsum
    have hswap : (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) ∘
        Equiv.swap (Sum.inl ()) (Sum.inr ()) = Sum.elim (fun _ : Unit => j) fun _ => j + 1 := by
      funext β
      rcases β with ⟨⟩ | ⟨⟩ <;> simp
    rw [hswap] at hSphereMembership
    have hDj : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logInProof_4 A.F + T) +
        (j : ℝ) * (z + E) - logFinrank_13 - j * (L.J - 5 * L.x) =
        ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x := by
      rw [hGerm, hE]
      push_cast
      ring
    have hAddIdentity_304 : 0 ≤ ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) hx0)
    have hlowImpl := elimGt_35 cardFinset_4 cardFinset_2 L hU G hScEqBy.base.1 ω z _ _ j (by omega) hbig hj
      (by omega) (by omega) (by linarith) hx0 (by linarith) (by rw [hDj]; exact hAddIdentity_304)
      (by linarith) hSphereMembership j le_rfl
    have hvar := addGt_178 cardFinset_3 L hU G ω z _ _ j (by omega) hbig hj (by omega) hlowImpl
    have hsub := ((cardFinset_3 L hU _ _ _ _ _).2 hvar).2.1
    refine ((cardFinset_3 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ (by omega)
    have hPowBound_74 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
        have : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
        linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    push_cast at hDj ⊢
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
