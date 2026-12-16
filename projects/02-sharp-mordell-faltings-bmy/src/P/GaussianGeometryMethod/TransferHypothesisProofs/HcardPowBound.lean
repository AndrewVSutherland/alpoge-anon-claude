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
    (hY : Y + z + f + T + (4 * r + 3) * x ≤ J) (cardFinset : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) ≤
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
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

private theorem univLePow_2 (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact univLePow_2 r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem cardLePow_22 (m r : ℕ) : Fintype.card (CardCarrier_2 m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (CardCarrier_2 m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := univLePow_2 r m

section Flag
variable {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H T : ℝ}
  (Φ : NumberFieldMatrixUnitHouseData s m ℓ H T)

private theorem sumLePow_27 : ∑ I : NumberFieldFinrankCondition_17 Φ, cardFlag Φ I ≤ m * (r + 1) ^ m := by
  calc ∑ I : NumberFieldFinrankCondition_17 Φ, cardFlag Φ I ≤ ∑ _I : NumberFieldFinrankCondition_17 Φ, m :=
        Finset.sum_le_sum fun I _ => Nat.sub_le _ _
    _ = Fintype.card (NumberFieldFinrankCondition_17 Φ) * m := by simp
    _ ≤ (r + 1) ^ m * m :=
        Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (cardLePow_22 m r))
    _ = m * (r + 1) ^ m := mul_comm _ _

private theorem valueNonneg_373 (z : Finset (Fin r) → ℝ) (hz : ∀ I, 0 ≤ z I) :
    0 ≤ cardFlagFlag Φ z :=
  Finset.sum_nonneg fun I _ => mul_nonneg (Nat.cast_nonneg _) (hz _)

private theorem powBoundInProof_1428 (z : Finset (Fin r) → ℝ) {b : ℝ} (hb : 0 ≤ b) (hz : ∀ I, z I ≤ b) :
    cardFlagFlag Φ z ≤ ((m * (r + 1) ^ m : ℕ) : ℝ) * b := by
  calc cardFlagFlag Φ z ≤ ∑ I : NumberFieldFinrankCondition_17 Φ, (cardFlag Φ I : ℝ) * b :=
        Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hz _) (Nat.cast_nonneg _)
    _ = ((∑ I : NumberFieldFinrankCondition_17 Φ, cardFlag Φ I : ℕ) : ℝ) * b := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast sumLePow_27 Φ) hb

private theorem matrixEqZero_172 (I : NumberFieldFinrankCondition_17 Φ) : matrixInProof_292 Φ I ∅ = 0 := by
  unfold matrixInProof_292
  refine Finset.sum_eq_zero fun I' _ => ?_
  have h1 : ¬ I'.1 ⊆ ∅ := by
    intro h
    have h2 := I'.2.1
    rw [Finset.subset_empty.mp h] at h2
    simp at h2
  simp [phaseInProof, h1]

private theorem matrixEqPhase (I : NumberFieldFinrankCondition_17 Φ) (c : Finset (Fin r) → ℤ) :
    ∑ J, matrixInProof_292 Φ I J * (c J : 𝓞 F) = phaseInProof_6 s Φ.g I.1 c := by
  unfold matrixInProof_292 phaseInProof_6
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J _ => ?_
  ring

private theorem elimIdentity_127 (j : ℕ) :
    (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag Φ)) fun _ : Unit => j) ∘
      Equiv.swap (Sum.inl (Sum.inl ()) : (Unit ⊕ NumberFieldFinrankCondition_17 Φ) ⊕ Unit) (Sum.inr ()) =
      Sum.elim (Sum.elim (fun _ : Unit => j) (cardFlag Φ)) fun _ : Unit => j + 1 := by
  funext β
  rcases β with (⟨⟩ | I) | ⟨⟩
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Sum.elim_inl, Sum.elim_inr]
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    rfl
  · simp only [Function.comp_apply, Equiv.swap_apply_right, Sum.elim_inl, Sum.elim_inr]

end Flag

private theorem elimGt_35 (cardFinset_4 : NumberFieldExpCondition_2) (cardFinset_2 : BaseCardCondition) {A : SubmoduleMaskElimMaskData} {n : ℕ}
    (L : LiftData A n) (hU : L.FieldIdentitySubmatrixCondition) {H T : ℝ} (G : NumberFieldRLeIndicatorIdentityData A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {m : ℕ} (Φ : NumberFieldMatrixUnitHouseData G.s m G.ℓ H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.idealMvPowerSeries) (z : C → ℝ) (D : ℝ) (c j : ℕ)
    (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (hbig : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) z l)
    (hordImpl : ∀ I, cardFlag Φ I ≤ n) (hj : j + 1 ≤ n)
    (hsum : j + ∑ I, cardFlag Φ I + (j + 1) + 2 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (hJImpl : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (realInProof_118 : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (hDU : 4 * D ≤ L.U * L.J)
    (h0 : L.CosSinDistCondition (Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) z)
      (inlInr_4 (Sum.elim (fun _ : Unit => phaseInProof G.s ∅) (matrixInProof_292 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j) (cardFlag Φ)) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.CosSinDistCondition (Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) z)
      (inlInr_4 (Sum.elim (fun _ : Unit => phaseInProof G.s ∅) (matrixInProof_292 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - k) (cardFlag Φ)) fun _ : Unit => j + 1)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k) := by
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
    have h := cardFinset_2 L hU hbase (Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) z)
      (inlInr_4 (Sum.elim (fun _ : Unit => phaseInProof G.s ∅) (matrixInProof_292 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - k) (cardFlag Φ)) fun _ : Unit => j + 1)
      (.inl (.inl ())) 1 (L.J - 5 * L.x) (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [hcardS]; omega, hbig, by
        rintro ((⟨⟩ | I) | ⟨⟩)
        · simp only [Sum.elim_inl]
          omega
        · simp only [Sum.elim_inl, Sum.elim_inr]
          exact hordImpl I
        · simp only [Sum.elim_inr]
          omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg hLogEqBy_96]; linarith, by omega⟩
      (by rw [hcardS]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero hByIdentity_244 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (succInProof_15 (by omega))
    · have hupd : Function.update
          (Sum.elim (Sum.elim (fun _ : Unit => j - k) (cardFlag Φ)) fun _ : Unit => j + 1)
          (.inl (.inl ()))
          ((Sum.elim (Sum.elim (fun _ : Unit => j - k) (cardFlag Φ)) fun _ : Unit => j + 1)
            (.inl (.inl ())) - 1) =
          Sum.elim (Sum.elim (fun _ : Unit => j - (k + 1)) (cardFlag Φ)) fun _ : Unit => j + 1
              := by
        funext β
        rcases β with (⟨⟩ | I) | ⟨⟩
        · simp [Function.update] <;> omega
        · simp [Function.update]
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
    · rcases β with (⟨⟩ | I) | ⟨⟩
      · simp [natDegreeIdentity, inlInr_4, Pi.single_apply, phaseInProof]
      · simp [natDegreeIdentity, inlInr_4, Pi.single_apply, matrixEqZero_172]
      · simp [natDegreeIdentity, inlInr_4, Pi.single_apply]

private theorem elimGt_43 (cardFinset_3 : MatrixConditionCondition_2) {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n)
    (hU : L.FieldIdentitySubmatrixCondition) {H T : ℝ} (G : NumberFieldRLeIndicatorIdentityData A.F n (L.U ^ 13) H T) {m : ℕ}
    (Φ : NumberFieldMatrixUnitHouseData G.s m G.ℓ H T) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.idealMvPowerSeries) (z : C → ℝ)
    (D : ℝ) (c j : ℕ)
    (h0 : L.CosSinDistCondition (Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) z)
      (inlInr_4 (Sum.elim (fun _ : Unit => phaseInProof G.s ∅) (matrixInProof_292 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - j) (cardFlag Φ)) fun _ : Unit => j + 1) D c) :
    L.CosSinDistCondition (Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) z) (inlInr_4 (matrixInProof_292 Φ) fun _ : Unit => ω)
      (Sum.elim (cardFlag Φ) fun _ : Unit => j + 1) D c := by
  have h := ((cardFinset_3 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := NumberFieldFinrankCondition_17 Φ ⊕ Unit)
    (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) ?_ ?_
  · convert h using 1
    · funext β l
      rcases β with I | ⟨⟩ <;> rcases l with J | b <;> rfl
    · funext β
      rcases β with I | ⟨⟩ <;> rfl
  · intro a b hab
    rcases a with I | ⟨⟩ <;> rcases b with I' | ⟨⟩ <;> simp_all
  · rintro ((⟨⟩ | I) | ⟨⟩) h
    · simp
    · exact absurd ⟨Sum.inl I, rfl⟩ h
    · exact absurd ⟨Sum.inr (), rfl⟩ h

private theorem mulLeC_5 {a b c : ℝ} (h1 : a ≤ c / 25) (h2 : 0 ≤ b) (h3 : 0 ≤ c) :
    4 * (a - b) ≤ c := by
  linarith

private theorem mulLeC_6 {a c : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ c / 25) (h3 : 0 ≤ c) : 4 * |a| ≤ c :=
    by
  rw [abs_of_nonneg h0]
  linarith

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

set_option maxHeartbeats 1000000 in
theorem hcardPowBound : CardConditionHeightTransferCondition := by
  intro hFlatEqBy cardFinset_4 argumentInProof_35 cardFinset_5 matrixCondition_92 cardFinset_2 argumentInProof_25 flagInProof_4 cardFinset_3 A n L hU H T G c₀ hScEqBy C _ _
    ω z z₀ honeImpl hω hxz hcard hzJ
  obtain ⟨hSigma, hn1, hnU, hUx, hJx, hPowEqBy_27⟩ := powBoundInProof_652 L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hx1 : 1 ≤ L.x := by linarith
  have hPowEqMulNonneg_19 : 0 ≤ (L.U : ℝ) ^ 15 * L.x := mul_nonneg (by positivity) hx0
  have realInProof_118 : L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hx0
    linarith
  have hJ0Impl : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have hSizeIdentity : 4 * H ≤ L.J := hScEqBy.size.1
  have hT0Impl : 0 ≤ T := hScEqBy.size.2.1
  have hderivPowAt : 8 * T ≤ L.J := hScEqBy.size.2.2
  have hn0Impl : 0 < n := hU.arithmeticAllDegreesFormLe.2.1
  have hFlag_2 : ∀ b, 0 ≤ varLocalHeight (ω b) := fun b => (cardFinset_4 (ω b) 1).1.trans (cardFinset_4 (ω b) 1).2.1
  obtain ⟨b₀, hb₀⟩ := honeImpl
  have hz₀ : L.x ≤ z₀ := by linarith [(hxz b₀).1, (hxz b₀).2, hFlag_2 b₀]
  obtain ⟨P, hP⟩ : ∃ P, (G.r + 1) ^ n = P := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * P = M := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_pow _ _ (by omega)
  have hMulEqBy_253 : n * P ≤ M := by
    rw [← hM, mul_right_comm]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hMulEqLeMulOfPosRight_2 : n ≤ n * P := Nat.le_mul_of_pos_right n hP1
  have hMulEqLeMulOfPosLeft_6 : P ≤ n * P := Nat.le_mul_of_pos_left P hn0Impl
  have hMulEqLeMulOfPosLeft_5 : M ≤ n * M := Nat.le_mul_of_pos_left M hn0Impl
  have hMU : 100 * (n * M) ≤ L.U := by
    calc 100 * (n * M) = 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := by rw [← hM, ← hP]; ring
      _ ≤ L.U := hScEqBy.count.2
  have asIdealInProof_4 : G.r + 1 ≤ P := by
    rw [← hP]
    exact Nat.le_self_pow (by omega) _
  have hPowIdentity_73 : 35 * n * (c₀ + 1) * (G.r + 1) ^ n = 35 * M := by rw [← hM, ← hP]; ring
  have e12Impl : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM, ← hP]; ring
  have subNeZero : 10 * n * (G.r + 1) ^ n = 10 * (n * P) := by rw [← hP]; ring
  have hSubmoduleZModIdentity_2 : 40 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n = 40 * (n * M) := by rw [← hM, ← hP]; ring
  have hMulIdentity_535 : 100 * ((n * P : ℕ) : ℝ) ≤ L.U := by exact_mod_cast (by omega : 100 * (n * P) ≤ L.U)
  have hResIdentity_5 : (n : ℝ) ≤ ((n * P : ℕ) : ℝ) := by exact_mod_cast hMulEqLeMulOfPosRight_2
  have hrx : (4 * (G.r : ℝ) + 3) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
    have h1 : 4 * (G.r : ℝ) + 3 ≤ L.U := by exact_mod_cast (by omega : 4 * G.r + 3 ≤ L.U)
    have h2 := mul_le_mul_of_nonneg_right h1 hx0
    linarith
  have hAddEqMulNonneg_2 : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := mul_nonneg (by positivity) hx0
  have hDivLeIffIdentity : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast (by omega : 100 * (G.r + 1) ≤ L.U)
  have hcardS : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  have cardInProof_137 : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have maxNonnegative_9 : ∀ I : Finset (Fin G.r), L.x ≤ submoduleIdentity L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (cardInProof_137 I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (cardInProof_137 I) hx0
    unfold submoduleIdentity
    nlinarith
  have hSubmoduleIdentityEqBy : ∀ I : Finset (Fin G.r), submoduleIdentity L.J (G.ℓ + 4 * L.x) I ≤ L.J := by
    intro I
    have a1 : 0 ≤ (G.ℓ + 4 * L.x) * I.card := mul_nonneg (by linarith) (by positivity)
    unfold submoduleIdentity
    linarith
  have hbig : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) z l := by
    rintro (I | b)
    exacts [maxNonnegative_9 I, (hxz b).1]
  have hLtInProof_16 : ∀ b, (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) + z b + varLocalHeight (ω b) + T + (4 * (G.r : ℝ)
      + 3) * L.x ≤ L.J := by
    intro b
    linarith [(hxz b).2]
  have cardFinset : ∀ b, H + z b + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by
    intro b
    linarith [(hxz b).2, hFlag_2 b]
  have hPowIdentity_223 : (L.U : ℝ) ^ 15 * L.x ≤ (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) := by linarith
  have hMulIdentity_127 : (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) ≤ 2 * L.J := by linarith
  rw [hPowIdentity_73]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := (cardFinset_3 L hU z (fun _ : Unit => ω) 0 0 0).1 (matrixConditionGt_3 ω ⟨b₀, hb₀⟩)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have hj' : j < n := hj
    have hjR : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hY := ih (by omega)
    have hX := argumentInProof_25 L hU G c₀ hScEqBy j hj'
    rw [e12Impl] at hX
    have hAddEqBy_212 : j * (35 * M) + 35 * M ≤ 35 * (n * M) := by
      calc j * (35 * M) + 35 * M = (j + 1) * (35 * M) := by ring
        _ ≤ n * (35 * M) := Nat.mul_le_mul_right _ hj
        _ = 35 * (n * M) := by ring
    have hUO : ∑ I : NumberFieldFinrankCondition_17 (G.flag j hj'), cardFlag (G.flag j hj') I ≤ n * P := by
      refine (sumLePow_27 (G.flag j hj')).trans ?_
      rw [← hP]
      exact Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    have hFlagEqSubLe : ∀ I, cardFlag (G.flag j hj') I ≤ n := fun I => (Nat.sub_le _ _).trans hj
    have hFlagEqValueNonneg : 0 ≤ cardFlagFlag (G.flag j hj') (submoduleIdentity L.J (G.ℓ + 4 * L.x)) := valueNonneg_373
        _ _ fun I => hx0.trans (maxNonnegative_9 I)
    have hFlagLeMul : cardFlagFlag (G.flag j hj') (submoduleIdentity L.J (G.ℓ + 4 * L.x)) ≤ ((n * P : ℕ) : ℝ) * L.J
        := by
      refine (powBoundInProof_1428 _ _ hJ0Impl hSubmoduleIdentityEqBy).trans (mul_le_mul_of_nonneg_right ?_ hJ0Impl)
      rw [← hP]
      exact_mod_cast Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    have hFlagNonneg : 0 ≤ (((j : ℝ) + 1) * L.J + cardFlagFlag (G.flag j hj') (submoduleIdentity L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T)) :=
      add_nonneg (add_nonneg (mul_nonneg (by linarith) hJ0Impl) hFlagEqValueNonneg) (mul_nonneg hj0 (by linarith))
    have hD2Impl : (((j : ℝ) + 1) * L.J + cardFlagFlag (G.flag j hj') (submoduleIdentity L.J (G.ℓ + 4 * L.x)) + (j
        : ℝ) * (z₀ + T)) ≤ L.U * L.J / 25 := by
      have a1 := mul_le_mul_of_nonneg_right hjR hJ0Impl
      have a2 : (j : ℝ) * (z₀ + T) ≤ n * L.J := by
        have h1 := mul_le_mul_of_nonneg_left (show z₀ + T ≤ L.J by linarith) hj0
        have h2 := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by linarith) hJ0Impl
        linarith
      have a3 := mul_le_mul_of_nonneg_right hResIdentity_5 hJ0Impl
      have a4Impl := mul_le_mul_of_nonneg_right hMulIdentity_535 hJ0Impl
      linarith
    have hsum : L.CosSinDistCondition (Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) z) (inlInr_4 (Sum.elim (fun _ :
        Unit => phaseInProof G.s ∅) (matrixInProof_292 (G.flag j hj'))) fun _ : Unit => ω)
        (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag (G.flag j hj'))) fun _ : Unit => j)
        (((j : ℝ) + 1) * L.J + cardFlagFlag (G.flag j hj') (submoduleIdentity L.J (G.ℓ + 4 * L.x)) + (j : ℝ) *
            (z₀ + T)) (12 * M + j * (35 * M) + 2) := by
      refine ((cardFinset_3 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨by rw [hcardS]; omega, hbig, ?_, ?_, by omega⟩
      · refine ((argumentInProof_35 L.S (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag (G.flag j hj')))
          fun _ : Unit => j) ?_).2.1).trans ?_
        · rintro ((⟨⟩ | I) | ⟨⟩)
          · simp only [Sum.elim_inl]
            omega
          · simp only [Sum.elim_inl, Sum.elim_inr]
            exact hFlagEqSubLe I
          · simp only [Sum.elim_inr]
            omega
        · have h1 : (∑ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag (G.flag j hj')))
              (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
            simp [Fintype.sum_sum_type]
            omega
          exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hcR : ((12 * M + j * (35 * M) + 1 : ℕ) : ℝ) ≤ L.U := by
          exact_mod_cast (by omega : 12 * M + j * (35 * M) + 1 ≤ L.U)
        have hInfinitePlaceIdentity_2 : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + j * (35 * M) + 1 : ℕ) : ℝ) * L.logInProof ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
          unfold LiftData.logInProof
          calc _ ≤ (L.U : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hcR (div_nonneg hΛ hInfinitePlaceIdentity_2.le)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ hFlagNonneg
        have hk' := mul_le_mul_of_nonneg_left hD2Impl (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have extInProof := mul_le_mul_of_nonneg_right hSigma hΛ
        unfold LiftData.top
        linarith
    have hAddBound_21 : ((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ n * L.J := by
      have a1 := mul_le_mul hjR (show z₀ + T ≤ L.J / 2 by linarith) (by linarith) (by linarith)
      have a2 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ L.J / 2 := by
        have h1 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
          have : 100 * ((G.r : ℝ) + 1) ≤ L.U := hDivLeIffIdentity
          linarith
        have := mul_le_mul_of_nonneg_right h1 hx0
        linarith
      have a3 := mul_le_mul_of_nonneg_right hn1 hJ0Impl
      linarith
    have hAddIdentity_271 : 12 * M + j * (35 * M) + 2 + 1 + 7 * j ≤ 40 * (n * M) := by omega
    have hAddBound_47 : 12 * M + j * (35 * M) + 2 + 1 + 7 * j + 10 * (n * P) + 1 ≤
        j * (35 * M) + 35 * M := by omega
    have hDBound_2 : (((j : ℝ) + 1) * L.J + cardFlagFlag (G.flag j hj') (submoduleIdentity L.J (G.ℓ + 4 * L.x)) + (j
        : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) - j * (L.J - 5 * L.x) =
        cardFlagFlag (G.flag j hj') (submoduleIdentity L.J (G.ℓ + 4 * L.x)) + (((j : ℝ) + 1) * (z₀ + T) + (4 *
            (G.r : ℝ) + 3 + 5 * j) * L.x) := by ring
    have hE0 : 0 ≤ ((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by positivity) hx0)
    have hs1 : j + ∑ I, cardFlag (G.flag j hj') I + (j + 1) + 2 * n ≤ L.U := by omega
    have hs2Impl : 12 * M + j * (35 * M) + 2 + 1 + 7 * j + 10 ≤ L.U := by omega
    have hAlgOfSizeIdentity_5 : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J := by linarith
    have hLogIdentity_31 : 0 ≤ (((j : ℝ) + 1) * L.J + cardFlagFlag (G.flag j hj') (submoduleIdentity L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) - j * (L.J - 5 * L.x)
        := by
      rw [hDBound_2]
      exact add_nonneg hFlagEqValueNonneg hE0
    have hFlagHj : 4 * ((((j : ℝ) + 1) * L.J + cardFlagFlag (G.flag j hj') (submoduleIdentity L.J (G.ℓ + 4 *
        L.x)) + (j : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x)) ≤ L.U * L.J :=
      mulLeC_5 hD2Impl (hPowEqMulNonneg_19.trans hPowIdentity_223) (mul_nonneg (by positivity) hJ0Impl)
    have hR1 : Fintype.card (Finset (Fin G.r) ⊕ C) + 1 ≤ L.N := by rw [hcardS]; omega
    have hR3 : ∑ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag (G.flag j hj')))
        (fun _ : Unit => j) α) + n ≤ L.U := by
      simp [Fintype.sum_sum_type]
      omega
    have matroidInProof_2 : 4 * |(((j : ℝ) + 1) * L.J + cardFlagFlag (G.flag j hj') (submoduleIdentity L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T))| ≤ L.U * L.J :=
      mulLeC_6 hFlagNonneg hD2Impl (mul_nonneg (by positivity) hJ0Impl)
    have ofComplexInProof_7 : 12 * M + j * (35 * M) + 2 - 5 + 10 ≤ L.U := by omega
    have hElimGtFlag : ∀ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag (G.flag j hj')))
        (fun _ : Unit => j) α) ≤ n := by
      rintro ((⟨⟩ | I) | ⟨⟩)
      · simp only [Sum.elim_inl]
        omega
      · simp only [Sum.elim_inl, Sum.elim_inr]
        exact hFlagEqSubLe I
      · simp only [Sum.elim_inr]
        omega
    have hCardEqBy_53 : Fintype.card (Finset (Fin G.r)) + Fintype.card C ≤ L.N := by
      simp only [Fintype.card_finset, Fintype.card_fin]
      omega
    have hZInProof := cardFinset_5 L hU (submoduleIdentity L.J (G.ℓ + 4 * L.x)) z (Sum.elim (fun _ : Unit => phaseInProof G.s
        ∅) (matrixInProof_292 (G.flag j hj')))
      (fun _ : Unit => ω) (fun _ : Unit => (Sum.inl () : Unit ⊕ NumberFieldFinrankCondition_17 (G.flag j hj'))) (fun _ :
          Unit => ())
      (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) hCardEqBy_53 (by
        intro N hN b
        have hfl : RedBaseCondition (j + 1) ((N : A.idealMvPowerSeries) * ω b) :=
          (hFlatEqBy A.idealMvPowerSeries n).2.2 (j + 1) _ hj ((hFlatEqBy A.idealMvPowerSeries n).2.1 _ _ ((hFlatEqBy A.idealMvPowerSeries n).1 N) (hω b)).2.2
        obtain ⟨c, hvalImpl, hupImpl, hwt⟩ := (G.flag j hj').flat _ hfl
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : varLocalHeight ((N : A.idealMvPowerSeries) * ω b) ≤ (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) + varLocalHeight (ω b)
            := by
            have h1 := (cardFinset_4 (N : A.idealMvPowerSeries) (ω b)).2.2.1
            have h2 := (cardFinset_4 (1 : A.idealMvPowerSeries) 1).2.2.2.2.2.2.1 N _ (hPowEqMulNonneg_19.trans hPowIdentity_223) hN
            exact h1.trans (add_le_add h2 le_rfl)
          exact aevalIdentityLeMax (hwt I) ((houseLeExp _).trans (Real.exp_le_exp.mpr hlh)) (hLtInProof_16 b)
            (cardFinset b) hx1 (cardInProof_137 I)
        · rcases α with ⟨⟩ | I
          · have h1 : natDegreeIdentity (Sum.elim (fun _ : Unit => phaseInProof G.s ∅) (matrixInProof_292 (G.flag j hj')))
              (.inl ()) c =
                (N : A.idealMvPowerSeries) * ω b := by
              rw [← hvalImpl]
              exact Finset.sum_congr rfl fun l _ => mul_comm _ _
            rw [h1]
            simp
          · have h1 : natDegreeIdentity (Sum.elim (fun _ : Unit => phaseInProof G.s ∅) (matrixInProof_292 (G.flag j hj')))
              (.inr I) c = 0 := by
              rw [← hupImpl I.1 I.2]
              exact matrixEqPhase _ I c
            rw [h1]
            simp)
    have subringIdentity_58 : (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag (G.flag j hj'))) fun _ :
        Unit => j) (Sum.inr ()) + 1 = (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag
        (G.flag j hj'))) fun _ : Unit => j) (Sum.inl (Sum.inl ())) := rfl
    have hElimSubmoduleIdentity : L.MatrixAlgCondition (Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) z) (inlInr_4 (Sum.elim (fun _ :
        Unit => phaseInProof G.s ∅) (matrixInProof_292 (G.flag j hj'))) fun _ : Unit => ω)
        (fun _ : Unit => (Sum.inl (Sum.inl ()) : (Unit ⊕ NumberFieldFinrankCondition_17 (G.flag j hj')) ⊕ Unit))
        (fun _ : Unit => (Sum.inr () : (Unit ⊕ NumberFieldFinrankCondition_17 (G.flag j hj')) ⊕ Unit))
        (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) := hZInProof
    have hSphereMembership := matrixCondition_92 L hU (Sum.elim (submoduleIdentity L.J (G.ℓ + 4 * L.x)) z) (inlInr_4 (Sum.elim (fun _
        : Unit => phaseInProof G.s ∅) (matrixInProof_292 (G.flag j hj'))) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardFlag (G.flag j hj'))) fun _ : Unit => j)
      (.inl (.inl ())) (.inr ()) (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) (((j : ℝ) + 1) * L.J +
          cardFlagFlag (G.flag j hj') (submoduleIdentity L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) (12 * M +
          j * (35 * M) + 2)
      ⟨hR1, hbig, hElimGtFlag, hR3, matroidInProof_2, ofComplexInProof_7⟩
      subringIdentity_58 hElimSubmoduleIdentity hPowIdentity_223 hMulIdentity_127 hsum
    rw [elimIdentity_127 (G.flag j hj') j] at hSphereMembership
    have hlowImpl := elimGt_35 cardFinset_4 cardFinset_2 L hU G hScEqBy.base.1 (G.flag j hj') ω z ((((j : ℝ) + 1) *
        L.J + cardFlagFlag (G.flag j hj') (submoduleIdentity L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) - (L.J
        - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x)) ((12 * M + j * (35 * M) + 2) + 1) j
      hcard hbig hFlagEqSubLe hj hs1 hs2Impl hAlgOfSizeIdentity_5 hx0 realInProof_118 hLogIdentity_31 hFlagHj hSphereMembership j le_rfl
    have hdrop := elimGt_43 cardFinset_3 L hU G (G.flag j hj') ω z _ _ j hlowImpl
    have hHjIdentity := flagInProof_4 L hU G c₀ hScEqBy j hj' ω z (j + 1) (12 * M + j * (35 * M) + 2 + 1 + 7 * j)
      (((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x) hcard (fun b => (hxz b).1) hj
      (by rw [abs_of_nonneg hE0]; exact hAddBound_21) (by rw [hSubmoduleZModIdentity_2]; exact hAddIdentity_271) (by
        convert hdrop using 2
        rw [hDBound_2]
        ring)
    clear hdrop hlowImpl hSphereMembership hsum hZInProof hElimSubmoduleIdentity hX hY
    rw [subNeZero] at hHjIdentity
    have hPowBound_74 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    have hsub := ((cardFinset_3 L hU _ _ _ _ _).2 hHjIdentity).2.1
    refine ((cardFinset_3 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ ?_
    · push_cast
      linarith
    · rw [show (j + 1) * (35 * M) = j * (35 * M) + 35 * M by ring]
      exact hAddBound_47

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
