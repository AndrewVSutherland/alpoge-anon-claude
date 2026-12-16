import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n)

private theorem valueNonneg_247 (hU : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2

private theorem valueNonneg_113 (hU : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.J := by
  have hx := valueNonneg_247 L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem mulBoundInProof_145 (hU : L.FieldIdentitySubmatrixCondition) : 3 * L.x ≤ L.J := by
  have hx := valueNonneg_247 L hU
  have hH := hU.size.2.2.1
  have hmarkedImpl : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithmeticAllDegreesFormLe.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem valueNonneg_225 (hU : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold LiftData.κ₁
  linarith

private theorem logNonneg_7 (hU : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.logInProof := by
  have := valueNonneg_113 L hU
  unfold LiftData.logInProof
  positivity

private theorem monotoneLift (hB : BaseLiftCondition) (hU : L.FieldIdentitySubmatrixCondition) {z : ℝ} {a : Unit × Fin n → NNReal}
    {D D' : ℝ} {c c' : ℕ} (hD : D ≤ D') (hc : c ≤ c')
    (h : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.idealMvPowerSeries)) a D c) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.idealMvPowerSeries)) a D' c' := by
  have hh : 0 ≤ L.h := by
    have := valueNonneg_113 L hU
    unfold LiftData.h
    positivity
  have hcast : (c : ℝ) * L.h ≤ (c' : ℝ) * L.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh
  exact (((hB L hU).2 _ _).2 _ _ _ h).1 D' c' (by linarith) hc

private theorem unfoldLinearIndependentUniqueIffGt (P : A.PrImpl) : MatrixCondition_2 P fun _ _ : Unit => (1 : A.idealMvPowerSeries) := by
  unfold MatrixCondition_2 OrthonormalCondition
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem addLeMul_10 (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') :
    K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega

private theorem powBoundInProof_35 (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring

private theorem finsuppLeCard (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring

private theorem cardMembershipGtSingle (hB : BaseLiftCondition) (hD : LiftSingleCondition) (hU : L.FieldIdentitySubmatrixCondition) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z →
    z ≤ 2 * L.J → (∀ z' ∈ LiftData.cardMembership L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.idealMvPowerSeries)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := valueNonneg_247 L hU
  have hκ := valueNonneg_225 L hU
  induction p with
  | zero =>
    intro _ z j hz _ coreInProof_95
    have hz' : 10 * L.x ≤ z := by simpa using hz
    have hmem : z ∈ LiftData.cardMembership L.x 0 z := by simp [LiftData.cardMembership]
    have hb := (hB L hU).1 z (by linarith) (coreInProof_95 z hmem) j
    rw [show 6 * (0 + 1) ^ ((j : ℕ) + 1) - 5 = 1 by simp]
    exact monotoneLift L hB hU (mul_nonneg (mul_nonneg (by positivity) hκ) (by linarith)) le_rfl hb
  | succ p ih =>
    intro hp z j hz hzJ coreInProof_95
    have hp' : 6 * n * (p + 1) ^ n ≤ L.U :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hp
    have hValuationEqBy_5 := mulBoundInProof_145 L hU
    have hpowImpl : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have hq : 10 * L.x ≤ 2 ^ p * (10 * L.x) := le_mul_of_one_le_left (by linarith) hpowImpl
    have hz2 : 2 ^ p * (10 * L.x) ≤ z / 2 := by rw [pow_succ] at hz; linarith
    have hm : ((LiftData.finInf z : ℕ) : ℝ) ≤ Real.exp (z / 2) :=
      Nat.floor_le (Real.exp_pos _).le
    have differentiableOnEqExp : Real.log (LiftData.finInf z) ≤ z / 2 := by
      rcases Nat.eq_zero_or_pos (LiftData.finInf z) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log (LiftData.finInf z) ≤ Real.log (Real.exp (z / 2)) :=
            Real.log_le_log (by exact_mod_cast h) hm
          _ = z / 2 := Real.log_exp _
    have hLogNonneg : 0 ≤ Real.log (LiftData.finInf z) := Real.log_natCast_nonneg _
    have ih₁ := ih hp' (z / 2 + 3 * L.x) j (by linarith) (by linarith) fun z' hz' =>
      coreInProof_95 z' (by simp only [LiftData.cardMembership, Finset.mem_union]; exact Or.inl hz')
    have ih₂ : ∀ i : Fin n, (i : ℕ) + 1 = j →
        L.Lift (fun _ : Unit => z - Real.log (LiftData.finInf z)) (fun _ _ : Unit => (1 : A.idealMvPowerSeries))
          (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (LiftData.finInf z)))
          (6 * (p + 1) ^ (j : ℕ) - 5) := by
      intro i hi
      have := ih hp' (z - Real.log (LiftData.finInf z)) i (by linarith) (by linarith)
        fun z' hz' =>
          coreInProof_95 z' (by simp only [LiftData.cardMembership, Finset.mem_union]; exact Or.inr hz')
      rwa [hi] at this
    have hstepImpl := addLeMul_10 6 _ _ _ (by omega)
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) (powBoundInProof_35 p j)
    have hUc := le_trans (finsuppLeCard (p + 1) j) hp
    have hd := hD L hU z j _ _ hN (by linarith) hzJ (le_trans hstepImpl hUc) ih₁ ih₂
    exact monotoneLift L hB hU le_rfl hstepImpl hd

private theorem arithmeticAllDegreesForm_65 : cardIffValuationIdentity (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [cardIffValuationIdentity]

private theorem singleSingleApply (k : ℕ) (hk : k < n) :
    cardIffValuationIdentity (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [cardIffValuationIdentity, Pi.single_apply, Fin.ext_iff]

theorem valueNonnegLeTrans : CardConditionHeightTransferCondition_3 := by
  intro hB hD A n L hU p z hN hp hz hzJ coreInProof_95 j hj
  have hx := valueNonneg_247 L hU
  have hJImpl := valueNonneg_113 L hU
  have hz0Impl : 0 ≤ z := le_trans (by positivity) hz
  have hPowLeJ_5 := logNonneg_7 L hU
  unfold LiftData.CosSinDistCondition
  rcases Nat.eq_zero_or_pos j with rfl | hjposImpl
  · rw [arithmeticAllDegreesForm_65]
    have h0 := ((hB L hU).2 (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.idealMvPowerSeries))).1
      fun P => unfoldLinearIndependentUniqueIffGt P
    refine monotoneLift L hB hU ?_ (Nat.zero_le _) h0
    push_cast
    have : (0 : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.logInProof := by positivity
    push_cast at this
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [singleSingleApply k hk]
    have h := cardMembershipGtSingle L hB hD hU hN p hp z ⟨k, hk⟩ hz hzJ coreInProof_95
    refine monotoneLift L hB hU ?_ (finsuppLeCard p ⟨k, hk⟩) h
    have hknImpl : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have shortInProof_3 : 2 * n ≤ 6 * n * (p + 1) ^ n :=
      calc 2 * n ≤ 6 * n * 1 := by omega
        _ ≤ 6 * n * (p + 1) ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hC : (2 * n : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast shortInProof_3
    have key : ((k : ℝ) + 1) * z ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J :=
      calc ((k : ℝ) + 1) * z ≤ n * (2 * L.J) := mul_le_mul hknImpl hzJ hz0Impl (Nat.cast_nonneg _)
        _ = (2 * n) * L.J := by ring
        _ ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hC hJImpl
    have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
    have keyImpl := mul_le_mul_of_nonneg_right key hl
    have e1 : (((⟨k, hk⟩ : Fin n) : ℕ) + 1 : ℝ) * L.κ₁ * z =
        L.S.κ * (((k + 1 : ℕ) : ℝ) * z) + ((k : ℝ) + 1) * z * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold LiftData.κ₁
      push_cast
      ring
    have e2 : ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.logInProof =
        ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold LiftData.logInProof
      ring
    rw [e1, e2]
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
