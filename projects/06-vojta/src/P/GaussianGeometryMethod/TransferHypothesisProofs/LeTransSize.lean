import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework NumberField

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n}

private theorem lamNonneg_4 (hN : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.κ₁ ∧ L.κ₁ ≤ (L.S.lam : ℝ) ^ 2 / 2 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.1
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hk := hN.lam.2.2
  have h1 : (L.S.lam : ℝ) ^ 2 / L.U ≤ (L.S.lam : ℝ) ^ 2 / 100 :=
    div_le_div_of_nonneg_left hl (by norm_num) hU
  unfold LiftData.κ₁
  exact ⟨add_nonneg L.S.hValueNonneg_3 (by positivity), by linarith⟩

private theorem topNonneg (hN : L.FieldIdentitySubmatrixCondition) :
    0 ≤ L.h ∧ n * L.κ₁ * (3 * L.x + 1) ≤ L.h ∧ 2 * (n * L.κ₁ * (2 * L.J) + L.h) ≤ L.top := by
  obtain ⟨hk0Impl, hk1Impl⟩ := lamNonneg_4 hN
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.1
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.2.2
  have hx : (L.U : ℝ) ≤ L.x := hN.size.2.2.2
  have hH : 1 ≤ L.H := hN.size.2.2.1
  have extInProof : (1 : ℝ) ≤ L.U := by linarith
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hNormLeExp : (0 : ℝ) < (L.U : ℝ) ^ 3 := by positivity
  have hxJ : (L.U : ℝ) ^ 4 * L.x ≤ L.J :=
    calc (L.U : ℝ) ^ 4 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
          mul_le_mul (pow_le_pow_right₀ extInProof (by norm_num)) (by linarith) (by linarith)
            (by positivity)
      _ ≤ L.J := hN.size.1
  have hJImpl : 0 ≤ L.J := le_trans (mul_nonneg (by positivity) (by linarith)) hxJ
  have hx0 : 0 ≤ L.x := by linarith
  have listHeightLog : 0 ≤ L.h := by
    unfold LiftData.h
    exact div_nonneg (mul_nonneg hl hJImpl) (by positivity)
  refine ⟨listHeightLog, ?_, ?_⟩
  · unfold LiftData.h
    rw [le_div_iff₀ hNormLeExp]
    calc n * L.κ₁ * (3 * L.x + 1) * (L.U : ℝ) ^ 3
        ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (4 * L.x) * (L.U : ℝ) ^ 3 := by
          gcongr <;> linarith
      _ = (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) / 5 := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) :=
          div_le_self (mul_nonneg hl (mul_nonneg (by positivity) hx0)) (by norm_num)
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_left hxJ hl
  · have hh1Impl : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      unfold LiftData.h
      exact div_le_self (by positivity) (one_le_pow₀ extInProof)
    have h2 : n * L.κ₁ * (2 * L.J) ≤ L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 :=
      calc n * L.κ₁ * (2 * L.J) ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (2 * L.J) := by
            gcongr
            linarith
        _ = L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 := by ring
    have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * (4 / 5 * L.U - 2) :=
      mul_nonneg (mul_nonneg hl hJImpl) (by linarith)
    unfold LiftData.top
    nlinarith

private theorem oneLeFinInf {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ LiftData.finInf z ∧ Real.log (LiftData.finInf z) ≤ z / 2 ∧
      z / 2 ≤ Real.log (LiftData.finInf z) + 1 ∧ 0 ≤ Real.log (LiftData.finInf z) ∧
      (LiftData.finInf z : ℝ) ≤ Real.exp (z / 2) := by
  have hy : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hu : 1 ≤ LiftData.finInf z := Nat.le_floor (by simpa using hy)
  have hu' : (1 : ℝ) ≤ LiftData.finInf z := by exact_mod_cast hu
  have hle : (LiftData.finInf z : ℝ) ≤ Real.exp (z / 2) := Nat.floor_le (Real.exp_pos _).le
  have hlt : Real.exp (z / 2) < LiftData.finInf z + 1 := Nat.lt_floor_add_one _
  refine ⟨hu, ?_, ?_, Real.log_nonneg hu', hle⟩
  · calc Real.log (LiftData.finInf z) ≤ Real.log (Real.exp (z / 2)) :=
          Real.log_le_log (by linarith) hle
      _ = z / 2 := Real.log_exp _
  · have h2 : Real.exp (z / 2) ≤ 2 * LiftData.finInf z := by linarith
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity)] at h3
    linarith [Real.log_two_lt_d9]

private theorem unfoldLinearIndependentUniqueIffGt (P : A.PrImpl) : MatrixCondition_2 P (fun _ _ : Unit => (1 : A.idealMvPowerSeries)) := by
  unfold MatrixCondition_2 OrthonormalCondition
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem logInProof_31 (hN : L.FieldIdentitySubmatrixCondition) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ]
    (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (hbig : ∀ α, L.x ≤ z α) (ha : ∀ q, a q ≤ 1) (hσ : Fintype.card σ ≤ 2) (hD : 2 * D ≤ L.top)
    (hc : c ≤ L.U) : L.SubringLamCondition z a D c := by
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.2.2
  have hσ' : (Fintype.card σ : ℝ) ≤ 2 := by exact_mod_cast hσ
  refine ⟨hcard, hbig, ?_, hD, hc⟩
  calc ∑ q, (a q : ℝ) ≤ ∑ _q : σ × Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun q _ => by exact_mod_cast ha q
    _ = Fintype.card σ * n := by simp [Fintype.card_prod]
    _ ≤ 2 * n := by gcongr
    _ ≤ L.U := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem oneBound_200 {j : Fin n} (q : Bool × Fin n) : arithmeticAllDegreesForm_4 j q ≤ 1 := by
  unfold arithmeticAllDegreesForm_4
  split_ifs <;> simp

private theorem addLeTop_2 {κ x z l h N top J j : ℝ} (hk : 0 ≤ κ) (hj : 0 ≤ j) (hAddLeN : j + 1 ≤ N)
    (hx : 0 ≤ x) (hl₁ : l ≤ z / 2) (hl₂ : z / 2 ≤ l + 1) (hz : 0 ≤ z) (hzJ : z ≤ 2 * J)
    (hh : N * κ * (3 * x + 1) ≤ h) (htop : 2 * (N * κ * (2 * J) + h) ≤ top) :
    (j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l ≤ (j + 1) * κ * z + h ∧
      2 * ((j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l) ≤ top := by
  have ht : -j ≤ (1 - j) * (z / 2 - l) := by
    nlinarith [mul_nonneg hj (show 0 ≤ 1 - (z / 2 - l) by linarith)]
  have h4 : κ * ((j + 1) * (3 * x + 1)) ≤ N * κ * (3 * x + 1) := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hAddLeN (by linarith : (0 : ℝ) ≤ 3 * x + 1)) hk
    linarith
  have h5 := mul_le_mul_of_nonneg_left (show -j - 3 * x * (j + 1) ≤
    (1 - j) * (z / 2 - l) - 3 * x * (j + 1) by linarith) hk
  have h6Impl : (j + 1) * κ * z ≤ N * κ * (2 * J) := by
    have := mul_le_mul hAddLeN hzJ hz (by linarith)
    nlinarith
  constructor <;> nlinarith

private theorem liftGtCond (cardFinset_3 : BaseLiftCondition) (hclosedInProof : BoundedDegreeCondition) (hN : L.FieldIdentitySubmatrixCondition) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] (realInProof_2 hLeSupOfLeLeftIdentity : 𝒜 → ℝ) (w : 𝒜 → A.idealMvPowerSeries) (j : Fin n) (D D' : ℝ) (c c' : ℕ)
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (hok : L.SubringLamCondition (Sum.elim realInProof_2 hLeSupOfLeLeftIdentity) (inlInr_5 (Pi.single ((), j) 1)
      fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then 1 else 0) (D + D') (c + c'))
    (hX : L.Lift realInProof_2 (fun _ : Unit => w) (Pi.single ((), j) 1) D c)
    (hY : L.Lift hLeSupOfLeLeftIdentity (fun _ : Unit => w) (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) D' c') :
    L.Lift (Sum.elim realInProof_2 hLeSupOfLeLeftIdentity) (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (arithmeticAllDegreesForm_4 j)
      (D + D') (c + c' + 1) := by
  have hS := hclosedInProof L hN realInProof_2 hLeSupOfLeLeftIdentity (fun _ : Unit => w) (fun _ : Unit => w) _ _ D D' c c' hD hD' hok hX hY
  have h1 := (((cardFinset_3 L hN).2 (Sum.elim realInProof_2 hLeSupOfLeLeftIdentity) _).2 _ _ _ hS).2.1
    (fun b : Bool => cond b (Sum.inr ()) (Sum.inl ()))
    (by intro a b h; cases a <;> cases b <;> simp_all)
    (by rintro ⟨(⟨⟩ | ⟨⟩), k⟩ h; exacts [(h ⟨false, rfl⟩).elim, (h ⟨true, rfl⟩).elim])
  convert h1 using 1
  · funext b l
    cases b <;> cases l <;> rfl
  · funext ⟨b, k⟩
    cases b <;> simp [inlInr_5, arithmeticAllDegreesForm_4, Pi.single_apply]

private theorem liftGtElim (cardFinset_3 : BaseLiftCondition) (cardCondition_66 : CardCondition_9) (hN : L.FieldIdentitySubmatrixCondition)
    {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (realInProof_2 hLeSupOfLeLeftIdentity : 𝒜 → ℝ) (w : 𝒜 → A.idealMvPowerSeries) (i₀ : 𝒜)
    (hw : w i₀ = 1) (j : Fin n) (u : ℕ) (D : ℝ) (c : ℕ) (hok : L.SubringLamCondition (Sum.elim realInProof_2 hLeSupOfLeLeftIdentity)
      (fun q : (Unit ⊕ Unit) × Fin n =>
        arithmeticAllDegreesForm_4 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2)) D c)
    (hX : (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (realInProof_2 i₀))
    (hY : Real.exp (3 * L.x) ≤ Real.exp (hLeSupOfLeLeftIdentity i₀))
    (h : L.Lift (Sum.elim realInProof_2 hLeSupOfLeLeftIdentity)
      (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => (u : A.idealMvPowerSeries) * w l)) (arithmeticAllDegreesForm_4 j) D c) :
    L.Lift (Sum.elim realInProof_2 hLeSupOfLeLeftIdentity) (fun _ : Unit => Sum.elim w fun l => (u : A.idealMvPowerSeries) * w l)
      (fun q => arithmeticAllDegreesForm_4 j (false, q.2)) D (c + 1) := by
  have h1 := (((cardFinset_3 L hN).2 (Sum.elim realInProof_2 hLeSupOfLeLeftIdentity) _).2 _ _ _ h).2.1
    (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)
    (by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all)
    (by rintro ⟨b, k⟩ h; cases b; exacts [(h ⟨.inl (), rfl⟩).elim, (h ⟨.inr (), rfl⟩).elim])
  have e1 : ((fun b => cond b (Sum.elim (0 : 𝒜 → A.idealMvPowerSeries) w) (Sum.elim w fun l => (u : A.idealMvPowerSeries) * w l)) ∘
      (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)) =
      Sum.elim (fun _ : Unit => Sum.elim w fun l => (u : A.idealMvPowerSeries) * w l)
        (fun _ : Unit => Sum.elim (0 : 𝒜 → A.idealMvPowerSeries) w) := by
    funext q
    rcases q with ⟨⟩ | ⟨⟩ <;> rfl
  rw [e1] at h1
  have hdetImpl : (Matrix.of fun β β' : Unit => natDegreeIdentity (fun _ : Unit => Sum.elim (0 : 𝒜 → A.idealMvPowerSeries) w) β
      (Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))).det = 1 := by
    rw [Matrix.det_unique]
    simp [natDegreeIdentity, Fintype.sum_sum_type, Pi.single_apply, hw]
  refine cardCondition_66 L hN (Sum.elim realInProof_2 hLeSupOfLeLeftIdentity) (fun _ : Unit => Sum.elim w fun l => (u : A.idealMvPowerSeries) * w l)
    (fun _ : Unit => Sum.elim 0 w) (fun q : (Unit ⊕ Unit) × Fin n =>
      arithmeticAllDegreesForm_4 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2))
    (fun _ => Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))
    D c hok ?_ ?_ (by rw [hdetImpl]; exact one_ne_zero) ?_ ?_ h1
  · simpa using le_trans (by norm_num) hN.arithmeticAllDegreesFormLe.1
  · intro α β
    simp [natDegreeIdentity, Fintype.sum_sum_type, Pi.single_apply, hw]
  · rw [hdetImpl]
    simp only [normFinrank, intLogHeight, map_one, Int.cast_one, abs_one, max_self, Real.log_one, zero_div]
    positivity
  · rintro - (l | l) <;> by_cases hl : l = i₀
    · subst hl
      simpa using hX
    · simp [hl, (Real.exp_pos _).le]
    · subst hl
      simpa using hY
    · simp [hl, (Real.exp_pos _).le]

theorem leTransSize : CardConditionCondition_9 := by
  intro cardFinset_3 hclosedInProof coreInProof_99 cardCondition_66 lamInProof_120 A n L hN z j c c' hN2 hz hzJ hcc hX hY
  have hx : (100 : ℝ) ≤ L.x := le_trans (by exact_mod_cast hN.arithmeticAllDegreesFormLe.1) hN.size.2.2.2
  have hz0Impl : 0 ≤ z := by linarith
  obtain ⟨hu1, hLam_19, hLam_26, hValueNonneg_92, maxInProof_112⟩ := oneLeFinInf hz0Impl
  generalize LiftData.finInf z = u at hY hu1 hLam_19 hLam_26 hValueNonneg_92 maxInProof_112
  obtain ⟨hk0Impl, -⟩ := lamNonneg_4 hN
  obtain ⟨listHeightLog, hh1Impl, hh2Impl⟩ := topNonneg hN
  have hcard : Fintype.card (Unit ⊕ Unit) ≤ L.N := by simpa using hN2
  have hjn : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  obtain ⟨hmainImpl, htop⟩ := addLeTop_2 hk0Impl hj0 hjn (by linarith) hLam_19 hLam_26 hz0Impl hzJ hh1Impl hh2Impl
  have hD0 : 0 ≤ (((j : ℕ) : ℝ) + 1) * L.κ₁ * (z / 2 + 3 * L.x) := by positivity
  have hValueNonneg_52 : 0 ≤ ((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u) :=
    mul_nonneg (mul_nonneg hj0 hk0Impl) (by linarith)
  have hlk : 0 ≤ L.κ₁ * Real.log u := mul_nonneg hk0Impl hValueNonneg_92
  have logInProof_161 : L.Lift (fun _ : Unit => z - Real.log u) (fun _ _ : Unit => (1 : A.idealMvPowerSeries))
      (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) (((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u))
      c' := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · have h0 := ((cardFinset_3 L hN).2 (fun _ : Unit => z - Real.log u)
        (fun _ _ : Unit => (1 : A.idealMvPowerSeries))).1 unfoldLinearIndependentUniqueIffGt
      have ha : (fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then (1 : ℝ≥0) else 0) = 0 := by
        funext q
        simp [hj]
      rw [ha]
      refine (((cardFinset_3 L hN).2 _ _).2 0 0 0 h0).1 _ c' ?_ (Nat.zero_le _)
      simp only [hj]
      push_cast
      nlinarith
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) + 1 = j := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
      have h1 := hY i hi
      convert h1 using 1
      · funext ⟨_, k⟩
        rw [← hi]
        simp [Pi.single_apply, Fin.ext_iff]
      · rw [← hi]
        push_cast
        ring
  have hbig : ∀ α, L.x ≤ Sum.elim (fun _ : Unit => z / 2 + 3 * L.x)
      (fun _ : Unit => z - Real.log u) α := by
    rintro (_ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> linarith
  have hB := liftGtCond cardFinset_3 hclosedInProof hN _ _ (fun _ : Unit => (1 : A.idealMvPowerSeries)) j _ _ c c' hD0 hValueNonneg_52
    (logInProof_31 hN _ _ _ _ hcard hbig (by
      rintro ⟨(_ | _), k⟩ <;> simp only [inlInr_5, Pi.single_apply] <;> split_ifs <;> simp)
      (by simp) (by linarith) (by omega)) hX logInProof_161
  have depInProof_133 := coreInProof_99 L hN _ _ (fun _ : Unit => (1 : A.idealMvPowerSeries)) j u _ (c + c' + 1)
    (logInProof_31 hN _ _ _ _ hcard hbig oneBound_200 (by simp) (by linarith) (by omega))
    (fun _ => by linarith) (by omega) (by linarith) hB
  have isLtInProof_6 := liftGtElim cardFinset_3 cardCondition_66 hN _ _ (fun _ : Unit => (1 : A.idealMvPowerSeries)) () rfl j u _
    (c + c' + 1 + 1) (logInProof_31 hN _ _ _ _ hcard hbig (fun q => oneBound_200 _) (by simp)
      (by linarith) (by omega))
    (calc (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (z / 2) * Real.exp (3 * L.x) := by gcongr
      _ = Real.exp (z / 2 + 3 * L.x) := (Real.exp_add _ _).symm)
    (Real.exp_le_exp.2 (by linarith)) depInProof_133
  have hAsIdealIff := lamInProof_120 L hN (fun _ : Unit => z) _ (fun _ : Unit => (1 : A.idealMvPowerSeries)) _ u _
    (c + c' + 1 + 1 + 1)
    (logInProof_31 hN _ _ _ _ hcard hbig (fun q => oneBound_200 _) (by simp) (by linarith) (by omega))
    (by omega) (fun _ => ⟨by linarith, by linarith⟩) isLtInProof_6
  have hfin := (((cardFinset_3 L hN).2 _ _).2 _ _ _ hAsIdealIff).1 (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
    (by push_cast; linarith) (by omega)
  convert hfin using 1
  funext ⟨_, k⟩
  simp [arithmeticAllDegreesForm_4, Pi.single_apply]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
