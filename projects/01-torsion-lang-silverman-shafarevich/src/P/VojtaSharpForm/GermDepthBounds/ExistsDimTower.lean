import P.VojtaSharpForm.GermDepthBounds.NumberFieldLogHeightCondition

namespace Arithmetic.V.SharpForm.ErrCondition_2
open AbcStatement (tower)

private theorem sLePow (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

private theorem clogLeExp {N : ℕ+} {n S W : ℕ} (hN : (N : ℕ) ≤ 2 ^ n) (hS : S ≤ W) :
    (logInProof N S : ℕ) ≤ 2 ^ (W * (n + W * 2 ^ W)) := by
  have h1 : (2 ^ S).factorial ≤ 2 ^ (W * 2 ^ W) :=
    calc (2 ^ S).factorial ≤ (2 ^ S) ^ 2 ^ S := Nat.factorial_le_pow _
      _ = 2 ^ (S * 2 ^ S) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul hS (Nat.pow_le_pow_right two_pos hS))
  have h2 : (logInProof N S : ℕ) = (N * (2 ^ S).factorial) ^ S := by
    rw [logInProof, PNat.pow_coe, PNat.mul_coe]
    rfl
  rw [h2, mul_comm W, pow_mul, pow_add]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul hN h1) _).trans (Nat.pow_le_pow_right (by positivity) hS)

private theorem logBound_7 {x n : ℕ} (hx : 0 < x) (h : x ≤ 2 ^ n) : Real.log x ≤ n := by
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  calc Real.log x ≤ Real.log (2 ^ n) := Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)
    _ = n * Real.log 2 := Real.log_pow _ _
    _ ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) h2

private theorem logLePow_80 {n S S' W y : ℕ} (hn : n ≤ W) (hS : S ≤ W) (hS' : S' ≤ W) (hW : 1 ≤ W) (hy : 4 * W + 4 ≤ y) :
    2 * Real.log ((logInProof 1 S ^ n * logInProof (logInProof 1 S) S' : ℕ+) : ℕ) + (1 + 2 * Real.log (logInProof (logInProof 1 S) S : ℕ)) ≤
      (2 ^ y : ℕ) := by
  have h1 := clogLeExp (N := 1) (n := 0) le_rfl hS
  have h2 := clogLeExp h1 hS
  have h3 := clogLeExp h1 hS'
  generalize logInProof (logInProof 1 S) S' = N₃ at h3
  generalize logInProof (logInProof 1 S) S = N₂ at h2
  generalize logInProof 1 S = N₁ at h1
  have hvImpl := sLePow W
  have hy' : (2 ^ W) ^ 4 * 16 ≤ 2 ^ y := by
    rw [← pow_mul, show 16 = 2 ^ 4 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  generalize 2 ^ W = v at h1 h2 h3 hvImpl hy'
  have hv1 : 1 ≤ v := hW.trans hvImpl
  have e1 : W * (0 + W * v) ≤ v ^ 3 := by
    calc W * (0 + W * v) ≤ v * (0 + v * v) := by gcongr
      _ = v ^ 3 := by ring
  have e2 : W * (W * (0 + W * v) + W * v) ≤ 2 * v ^ 4 := by
    calc _ ≤ v * (v ^ 3 + v * v) := by gcongr
      _ = v ^ 4 + v ^ 3 := by ring
      _ ≤ _ := by have := Nat.pow_le_pow_right hv1 (show 3 ≤ 4 by norm_num); omega
  have h4 : ((N₁ ^ n * N₃ : ℕ+) : ℕ) ≤ 2 ^ (3 * v ^ 4) := by
    rw [PNat.mul_coe, PNat.pow_coe, show 3 * v ^ 4 = v ^ 3 * v + 2 * v ^ 4 by ring, pow_add, pow_mul]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (h1.trans (Nat.pow_le_pow_right two_pos e1)) _).trans
      (Nat.pow_le_pow_right (by positivity) (hn.trans hvImpl))) (h3.trans (Nat.pow_le_pow_right two_pos e2))
  have l1 := logBound_7 (N₁ ^ n * N₃).pos h4
  have l2Impl := logBound_7 N₂.pos (h2.trans (Nat.pow_le_pow_right two_pos e2))
  have expLeNorm : 2 * (3 * v ^ 4) + (1 + 2 * (2 * v ^ 4)) ≤ 2 ^ y := by
    have := Nat.one_le_pow 4 v hv1
    omega
  generalize 3 * v ^ 4 = p at l1 expLeNorm
  generalize 2 * v ^ 4 = p' at l2Impl expLeNorm
  generalize 2 ^ y = Y at expLeNorm
  have logLeMul : (2 * p + (1 + 2 * p') : ℝ) ≤ Y := by exact_mod_cast expLeNorm
  linarith

private theorem dimBound_44 (g : ℕ) : 4 * dimInProof (g + 1) 4 ≤ dimInProof g 5 := by
  have : dimInProof (g + 1) 4 ≤ (2 * (1000 * (g + 1))) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  rw [mul_pow] at this
  rw [dimIdentity_5 g 4, dimInProof, dimInProof] at *
  nlinarith [Nat.zero_le ((1000 * (g + 1)) ^ 4 * g)]

private theorem factorialBound_2 {g a : ℕ} (ha : a = g + 1 + ((g + 2) ^ (2 * g + 3)) ^ g) : 4 * dimInProof a 5 ≤ 2 ^ dimInProof g 3 := by
  have h1 : ((g + 2) ^ (2 * g + 3)) ^ g ≤ 2 ^ ((g + 2) * (2 * g + 3) * g) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (sLePow _) _) _
  have h2 : 1000 * (a + 1) ≤ 2 ^ ((g + 2) * (2 * g + 3) * g + (g + 2) + 11) := by
    have b1Impl := sLePow (g + 2)
    have b2Impl : 1 ≤ 2 ^ ((g + 2) * (2 * g + 3) * g) := Nat.one_le_two_pow
    rw [pow_add, pow_add, ha]
    generalize ((g + 2) ^ (2 * g + 3)) ^ g = M at h1
    generalize 2 ^ ((g + 2) * (2 * g + 3) * g) = u at h1 b2Impl
    generalize 2 ^ (g + 2) = v at b1Impl
    nlinarith [Nat.mul_le_mul b2Impl b1Impl, Nat.mul_le_mul h1 (show 1 ≤ v by omega)]
  have h3 : 2 + ((g + 2) * (2 * g + 3) * g + (g + 2) + 11) * 5 ≤ dimInProof g 3 := by
    rw [dimInProof, mul_pow]
    nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos h3)
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 5)

private theorem finsuppLeCard {g q s c : ℕ} (h : q + s ≤ g) (hc : (g + 2) * (2 * g + 5) ≤ c) :
    (q + 1) * (s + s + size c * (g + 2) ^ (2 * g + 3)) ≤ size (c + 2) := by
  have h1 : (g + 2) ^ (2 * g + 5) ≤ size c :=
    (Nat.pow_le_pow_left (sLePow _) _).trans ((pow_mul _ _ _).ge.trans
      (Nat.pow_le_pow_right two_pos (hc.trans (sLePow c))))
  have h2 : size (c + 2) = size c ^ 4 := by rw [size, size, ← pow_mul, pow_add, show 2 ^ 2 = 4 by norm_num]
  have h3 : (g + 2) ^ (2 * g + 3) ≤ size c := (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
  have h4 : (g + 2) ^ 2 ≤ size c := (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
  rw [h2]
  generalize (g + 2) ^ (2 * g + 3) = M at h3
  generalize size c = S at h3 h4
  have h5 : 2 * (g + 2) ≤ S := by nlinarith
  calc (q + 1) * (s + s + S * M) ≤ S * (S + S * S) := Nat.mul_le_mul (by omega) (by gcongr; omega)
    _ = S ^ 2 * (1 + S) := by ring
    _ ≤ S ^ 2 * S ^ 2 := Nat.mul_le_mul le_rfl (by nlinarith)
    _ = S ^ 4 := by ring

theorem existsDimTower {g j x : ℕ} (hx : j + 1 ≤ (g + 1) * 2 ^ x) :
    ∃ a L N, NumberFieldLogHeightCondition g j (2 ^ dimInProof g 5 + x) (tower 3 (dimInProof g 3)) (tower 4 (dimInProof g 4)) a L N := by
  obtain ⟨a, ha⟩ : ∃ a, a = g + 1 + ((g + 2) ^ (2 * g + 3)) ^ g := ⟨_, rfl⟩
  have hga : g + 1 ≤ a := ha ▸ Nat.le_add_right _ _
  have hl := factorialBound_2 ha
  have c1 := dimBound_44 g
  have c2 := aLtDim (a := a) (show 0 < 5 by norm_num)
  have c3Impl : dimInProof (g + 1) 5 ≤ dimInProof a 5 := dimBound_10 5 hga
  have ofNatCond : dimInProof (g + 1) 4 ≤ dimInProof (g + 1) 5 := dimBound_2 _ (by norm_num)
  have ofNatCond_2 : dimInProof (g + 1) 3 ≤ dimInProof (g + 1) 4 := dimBound_2 _ (by norm_num)
  have dvdRflAlg : dimInProof (g + 1) 2 ≤ dimInProof (g + 1) 3 := dimBound_2 _ (by norm_num)
  have dvdRflMk := aLtDim (a := g + 1) (show 0 < 2 by norm_num)
  have htFinrankBound : dimInProof a 3 ≤ dimInProof a 5 := dimBound_2 _ (by norm_num)
  have mkHu : dimInProof g 2 ≤ dimInProof (g + 1) 2 := dimBound_10 2 (Nat.le_succ g)
  have valuePosOneNeZero : 2 * dimInProof g 3 ≤ dimInProof g 4 := dimBound_6 g 3
  have arithmeticConstantTuple_3 := aLtDim (a := g) (show 0 < 3 by norm_num)
  have hAddCommIdentity : (g + 2) * (2 * g + 5) ≤ dimInProof g 2 := by
    rw [dimInProof, mul_pow]
    nlinarith [Nat.zero_le (g ^ 2)]
  have t3Impl : ∀ c, tower 3 c = size (2 ^ c) := fun _ => rfl
  have univPiFinset : ∀ c, tower 4 c = 2 ^ size (2 ^ c) := fun _ => rfl
  have hβ : size (dimInProof g 5) ≤ 2 ^ (2 ^ dimInProof g 5 + x) := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have hsq : ∀ c, size (c + 1) = size c * size c := fun c => by rw [size, size, ← pow_add, pow_succ, mul_two]
  have ltTransPolynomialIdentityLt : 2 ^ dimInProof g 3 + 1 ≤ 2 ^ dimInProof g 4 := Nat.pow_lt_pow_right one_lt_two (show dimInProof g 3 < dimInProof g 4 by omega)
  rw [t3Impl, univPiFinset]
  generalize 2 ^ dimInProof g 3 = p at hl ltTransPolynomialIdentityLt
  generalize 2 ^ dimInProof g 4 = p' at ltTransPolynomialIdentityLt
  refine ⟨a, _, _, rfl, hga, rfl, sizeBound_2 (by omega), fun q s h => ?_, ?_, fun s n y hs hn hy => ?_, ?_, fun n hn => ?_⟩
  · exact (finsuppLeCard h hAddCommIdentity).trans ((sizeBound_2 (by omega)).trans hβ)
  · exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_add_right _ _)
  · have hM : g + 2 ≤ (g + 2) ^ (2 * g + 3) := Nat.le_self_pow (by omega) _
    generalize (g + 2) ^ (2 * g + 3) = M at ha hy hM
    have b1Impl := (Nat.pow_le_pow_left hy n).trans (Nat.pow_le_pow_right (by omega) hn)
    have b2Impl := (Nat.pow_le_pow_left (show s ≤ M by omega) n).trans (Nat.pow_le_pow_right (by omega) hn)
    omega
  · have b1Impl : g + 1 ≤ size (g + 1 + dimInProof (g + 1) 3) := (Nat.le_add_right _ _).trans (sizeBound_3 _)
    have b2Impl : size (g + 1 + dimInProof (g + 1) 3 + 1) ≤ size (dimInProof g 5) := sizeBound_2 (by omega)
    rw [hsq] at b2Impl
    rw [pow_add]
    change _ ≤ size (dimInProof g 5) * 2 ^ x
    generalize size (g + 1 + dimInProof (g + 1) 3) = S at b1Impl b2Impl
    calc (j + 1) * S ≤ S * 2 ^ x * S := Nat.mul_le_mul_right _ (hx.trans (Nat.mul_le_mul_right _ b1Impl))
      _ = S * S * 2 ^ x := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ b2Impl
  · have b1Impl := sizeBound_3 p
    have b2Impl : size (p + 1) ≤ size p' := sizeBound_2 ltTransPolynomialIdentityLt
    rw [hsq] at b2Impl
    exact logLePow_80 (W := size p) (by omega) (sizeBound_2 (by omega)) (sizeBound_2 (by omega)) (by omega)
      (by nlinarith [show 5 ≤ size p by omega])

end Arithmetic.V.SharpForm.ErrCondition_2
