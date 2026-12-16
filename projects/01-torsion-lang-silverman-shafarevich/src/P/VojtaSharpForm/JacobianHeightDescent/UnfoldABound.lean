module
public import P.VojtaSharpForm.JacobianHeightDescent.GermDerivation

@[expose] public section

namespace Arithmetic.V.SharpForm

private theorem addLeLog_23 (a : ℕ) : a + 3 ≤ 2 ^ (Nat.log 2 a + 3) := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  have h1 : 1 ≤ 2 ^ Nat.log 2 a := Nat.one_le_two_pow
  rw [pow_succ] at h
  rw [pow_add]
  omega

private theorem logBound_503 (r a : ℕ) :
    Nat.log 2 (up r a) + 3 ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2 + 1) := by
  have hu : up r a ≤ 2 ^ ((Nat.log 2 a + 3) * (40 * (r + 1) ^ 2)) := by
    unfold up
    calc (a + 3) ^ (40 * (r + 1) ^ 2) ≤ (2 ^ (Nat.log 2 a + 3)) ^ (40 * (r + 1) ^ 2) :=
          Nat.pow_le_pow_left (addLeLog_23 a) _
      _ = 2 ^ ((Nat.log 2 a + 3) * (40 * (r + 1) ^ 2)) := (pow_mul 2 _ _).symm
  have hl : Nat.log 2 (up r a) ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2) := by
    calc Nat.log 2 (up r a) ≤ Nat.log 2 (2 ^ ((Nat.log 2 a + 3) * (40 * (r + 1) ^ 2))) :=
          Nat.log_mono_right hu
      _ = _ := Nat.log_pow (by norm_num) _
  rw [Nat.mul_succ]
  omega

private theorem logBound_605 (r a : ℕ) :
    Nat.log 2 (up r (up r a)) + 3 ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2 + 1) ^ 2 := by
  calc Nat.log 2 (up r (up r a)) + 3 ≤ (Nat.log 2 (up r a) + 3) * (40 * (r + 1) ^ 2 + 1) :=
        logBound_503 r _
    _ ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2 + 1) * (40 * (r + 1) ^ 2 + 1) :=
        Nat.mul_le_mul_right _ (logBound_503 r a)
    _ = _ := by ring

private theorem dimLePow_2 (r b M : ℕ) (hM : 1 ≤ M) (hb : Nat.log 2 b + 3 ≤ M) :
    dimInProof (logInProof_15 r b ^ 4) 13 ≤ 2 ^ (32 ^ (r + 8) * M) := by
  have hS : logInProof_15 r b ≤ 2 ^ (32 ^ (r + 3) * M) := by
    unfold logInProof_15
    apply Nat.pow_le_pow_right (by norm_num)
    calc 32 ^ (r + 2) * (Nat.log 2 b + 6) ≤ 32 ^ (r + 2) * (32 * M) := Nat.mul_le_mul_left _ (by omega)
      _ = 32 ^ (r + 3) * M := by ring
  set E := 32 ^ (r + 3) * M * 4 with hE
  have mvPolynomialInProof_11 : logInProof_15 r b ^ 4 ≤ 2 ^ E := by
    calc logInProof_15 r b ^ 4 ≤ (2 ^ (32 ^ (r + 3) * M)) ^ 4 := Nat.pow_le_pow_left hS 4
      _ = 2 ^ E := by rw [← pow_mul]
  have hE1 : 1 ≤ E := Nat.mul_pos (by positivity) (by positivity)
  have hPowEqOneLeTwoPow : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have hc : 1000 * (logInProof_15 r b ^ 4 + 1) ≤ 2 ^ (E + 11) := by
    rw [pow_add]
    omega
  have he : (E + 11) * 13 ≤ 32 ^ (r + 8) * M := by
    have : 32 ^ (r + 8) * M = 8388608 * E := by rw [hE]; ring
    omega
  calc dimInProof (logInProof_15 r b ^ 4) 13 ≤ (2 ^ (E + 11)) ^ 13 := Nat.pow_le_pow_left hc 13
    _ = 2 ^ ((E + 11) * 13) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) he

private theorem coeffLeCard (r : ℕ) :
    (32 ^ (r + 8) + (100 * (r + 1)) ^ (10 * (r + 1))) * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6) ≤
      (100 * (r + 1 + 1)) ^ (10 * (r + 1 + 1)) := by
  set T := (100 * (r + 1)) ^ (10 * (r + 1)) with hT
  have h1 : 32 ^ (r + 8) ≤ T :=
    calc 32 ^ (r + 8) ≤ 32 ^ (10 * (r + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ T := Nat.pow_le_pow_left (by omega) _
  have h3 : T ≤ (100 * (r + 2)) ^ (10 * (r + 1)) := Nat.pow_le_pow_left (by omega) _
  have h4 : 2 * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6) ≤ (100 * (r + 2)) ^ 10 := by
    have hk : 40 * (r + 1) ^ 2 + 1 ≤ 41 * (r + 2) ^ 2 := by
      have h12 : (r + 1) ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : 1 ≤ (r + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    have hs : 1 ≤ r + 2 := by omega
    calc 2 * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6) ≤ 2 * (41 * (r + 2) ^ 2) ^ 2 * (3 * (r + 2)) := by
          gcongr
          omega
      _ = (41 ^ 2 * 6) * (r + 2) ^ 5 := by ring
      _ ≤ 100 ^ 10 * (r + 2) ^ 10 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hs (by norm_num))
      _ = (100 * (r + 2)) ^ 10 := by ring
  calc (32 ^ (r + 8) + T) * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6)
      ≤ (T + T) * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6) := by gcongr
    _ = T * (2 * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6)) := by ring
    _ ≤ (100 * (r + 2)) ^ (10 * (r + 1)) * (100 * (r + 2)) ^ 10 := Nat.mul_le_mul h3 h4
    _ = (100 * (r + 1 + 1)) ^ (10 * (r + 1 + 1)) := by rw [← pow_add]; ring_nf

private theorem finInfLeLog (r a : ℕ) :
    finInf r a ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * (Nat.log 2 a + 3)) := by
  induction r generalizing a with
  | zero => simpa [finInf] using Nat.one_le_two_pow
  | succ r ih =>
    set b := up r (up r a)
    set ℓ := Nat.log 2 a + 3 with hℓ
    set M := ℓ * (40 * (r + 1) ^ 2 + 1) ^ 2 with hM
    have hb : Nat.log 2 b + 3 ≤ M := logBound_605 r a
    have hM1 : 1 ≤ M := Nat.mul_pos (by omega) (by positivity)
    have hC := dimLePow_2 r b M hM1 hb
    have hm : finInf r b ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * M) :=
      (ih b).trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_left _ hb))
    have hx : (32 ^ (r + 8) * M + (100 * (r + 1)) ^ (10 * (r + 1)) * M) * (2 * r + 6) ≤
        (100 * (r + 1 + 1)) ^ (10 * (r + 1 + 1)) * ℓ := by
      calc (32 ^ (r + 8) * M + (100 * (r + 1)) ^ (10 * (r + 1)) * M) * (2 * r + 6)
          = ((32 ^ (r + 8) + (100 * (r + 1)) ^ (10 * (r + 1))) * (40 * (r + 1) ^ 2 + 1) ^ 2 *
              (2 * r + 6)) * ℓ := by rw [hM]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (coeffLeCard r)
    show (dimInProof (logInProof_15 r b ^ 4) 13 * finInf r b) ^ (2 * r + 6) ≤ _
    calc (dimInProof (logInProof_15 r b ^ 4) 13 * finInf r b) ^ (2 * r + 6)
        ≤ (2 ^ (32 ^ (r + 8) * M) * 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * M)) ^ (2 * r + 6) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hC hm) _
      _ = 2 ^ ((32 ^ (r + 8) * M + (100 * (r + 1)) ^ (10 * (r + 1)) * M) * (2 * r + 6)) := by
          rw [← pow_add, ← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hx

private theorem unfoldPowLePowLeftLe {r r' a a' : ℕ} (hr : r ≤ r') (ha : a ≤ a') : up r a ≤ up r' a' := by
  unfold up
  calc (a + 3) ^ (40 * (r + 1) ^ 2) ≤ (a' + 3) ^ (40 * (r + 1) ^ 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a' + 3) ^ (40 * (r' + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by gcongr)

private theorem logBound_480 {r r' a a' : ℕ} (hr : r ≤ r') (ha : a ≤ a') :
    logInProof_15 r a ≤ logInProof_15 r' a' := by
  unfold logInProof_15
  have hl : Nat.log 2 a ≤ Nat.log 2 a' := Nat.log_mono_right ha
  apply Nat.pow_le_pow_right (by norm_num)
  gcongr

private theorem aBound (r a : ℕ) : a ≤ logInProof_15 r a := by
  unfold logInProof_15
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  refine h.le.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  calc Nat.log 2 a + 1 ≤ Nat.log 2 a + 6 := by omega
    _ ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) := Nat.le_mul_of_pos_left _ (by positivity)

private theorem finInfPos (r a : ℕ) : 0 < finInf r a := by
  induction r generalizing a with
  | zero => simp [finInf]
  | succ r ih =>
    show 0 < (dimInProof (logInProof_15 r (up r (up r a)) ^ 4) 13 * finInf r (up r (up r a))) ^ (2 * r + 6)
    have hc : 0 < dimInProof (logInProof_15 r (up r (up r a)) ^ 4) 13 := by unfold dimInProof; positivity
    exact pow_pos (Nat.mul_pos hc (ih _)) _

private theorem finInfBound_2 (r : ℕ) {a a' : ℕ} (ha : a ≤ a') : finInf r a ≤ finInf r a' := by
  induction r generalizing a a' with
  | zero => simp [finInf]
  | succ r ih =>
    have hb : up r (up r a) ≤ up r (up r a') := unfoldPowLePowLeftLe le_rfl (unfoldPowLePowLeftLe le_rfl ha)
    show (dimInProof (logInProof_15 r (up r (up r a)) ^ 4) 13 * finInf r (up r (up r a))) ^ (2 * r + 6) ≤
      (dimInProof (logInProof_15 r (up r (up r a')) ^ 4) 13 * finInf r (up r (up r a'))) ^ (2 * r + 6)
    have hc : dimInProof (logInProof_15 r (up r (up r a)) ^ 4) 13 ≤ dimInProof (logInProof_15 r (up r (up r a')) ^ 4) 13 := by
      unfold dimInProof
      have := logBound_480 (le_refl r) hb
      gcongr
    exact Nat.pow_le_pow_left (Nat.mul_le_mul hc (ih hb)) _

private theorem xLePow_3 (r a : ℕ) : a ≤ up r a := by
  unfold up
  calc a ≤ a + 3 := by omega
    _ ≤ (a + 3) ^ (40 * (r + 1) ^ 2) := Nat.le_self_pow (by positivity) _

private theorem finInfBound (r a : ℕ) : finInf r a ≤ finInf (r + 1) a := by
  show finInf r a ≤ (dimInProof (logInProof_15 r (up r (up r a)) ^ 4) 13 * finInf r (up r (up r a))) ^ (2 * r + 6)
  have hc : 0 < dimInProof (logInProof_15 r (up r (up r a)) ^ 4) 13 := by unfold dimInProof; positivity
  calc finInf r a ≤ finInf r (up r (up r a)) :=
        finInfBound_2 r ((xLePow_3 r a).trans (xLePow_3 r _))
    _ ≤ dimInProof (logInProof_15 r (up r (up r a)) ^ 4) 13 * finInf r (up r (up r a)) := Nat.le_mul_of_pos_left _ hc
    _ ≤ _ := Nat.le_self_pow (by omega) _

theorem unfoldABound : LogFinInfCondition := by
  unfold LogFinInfCondition
  refine ⟨fun r r' a a' hr ha => ⟨xLePow_3 r a, unfoldPowLePowLeftLe hr ha, aBound r a, logBound_480 hr ha,
    finInfPos r a, (finInfBound_2 r ha).trans ?_⟩, finInfLeLog⟩
  exact Nat.le_induction le_rfl (fun n _ h => h.trans (finInfBound n a')) r' hr

end Arithmetic.V.SharpForm
