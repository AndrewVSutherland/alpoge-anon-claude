import P.NumberFieldAbc.FixedDegreeInequality.Index2
import P.NumberFieldAbc.FixedDegreeInequality.WittVectorHJ
import P.NumberFieldAbc.FixedDegreeInequality.MulLeMax

namespace Arithmetic.FixedDegree.CardConditionLenConditionCondition_3.NumberFieldLogHeightCondition

def TowerConstantsImpl (z x : ℕ) : Prop := x + 2 ≤ 2 ^ 2 ^ z

theorem powIdentity_321 (z : ℕ) : 2 ^ 2 ^ z * 2 ^ 2 ^ z = 2 ^ 2 ^ (z + 1) := by
  rw [pow_succ 2 z, mul_two, pow_add]

theorem TowerConstantsImpl.mono {z z' x : ℕ} (h : TowerConstantsImpl z x) (hz : z ≤ z') : TowerConstantsImpl z' x :=
  h.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hz))

theorem TowerConstantsImpl.lamInProof_2 {z x y : ℕ} (h : TowerConstantsImpl z x) (hy : y ≤ x) : TowerConstantsImpl z y :=
  (Nat.add_le_add_right hy 2).trans h

theorem TowerConstantsImpl.add {z a b : ℕ} (ha : TowerConstantsImpl z a) (hb : TowerConstantsImpl z b) : TowerConstantsImpl (z + 1) (a + b) := by
  unfold TowerConstantsImpl at *
  calc a + b + 2 ≤ (a + 2) * (b + 2) := by nlinarith
    _ ≤ 2 ^ 2 ^ z * 2 ^ 2 ^ z := Nat.mul_le_mul ha hb
    _ = 2 ^ 2 ^ (z + 1) := powIdentity_321          z

theorem TowerConstantsImpl.mul {z a b : ℕ} (ha : TowerConstantsImpl z a) (hb : TowerConstantsImpl z b) : TowerConstantsImpl (z + 1) (a * b) := by
  unfold TowerConstantsImpl at *
  calc a * b + 2 ≤ (a + 2) * (b + 2) := by nlinarith
    _ ≤ 2 ^ 2 ^ z * 2 ^ 2 ^ z := Nat.mul_le_mul ha hb
    _ = 2 ^ 2 ^ (z + 1) := powIdentity_321          z

theorem TowerConstantsImpl.pow {z a e w : ℕ} (ha : TowerConstantsImpl z a) (he : e + 2 ≤ 2 ^ w) : TowerConstantsImpl (z + w) (a ^ e) := by
  unfold TowerConstantsImpl at *
  have h1 : a ^ e ≤ (a + 2) ^ e := Nat.pow_le_pow_left (by omega) e
  have h2 : 1 ≤ (a + 2) ^ e := Nat.one_le_pow _ _ (by omega)
  have h3 : 4 ≤ (a + 2) ^ 2 := by nlinarith
  calc a ^ e + 2 ≤ (a + 2) ^ e * 4 := by omega
    _ ≤ (a + 2) ^ e * (a + 2) ^ 2 := Nat.mul_le_mul_left _ h3
    _ = (a + 2) ^ (e + 2) := (pow_add _ _ _).symm
    _ ≤ (2 ^ 2 ^ z) ^ (e + 2) := Nat.pow_le_pow_left ha _
    _ ≤ (2 ^ 2 ^ z) ^ 2 ^ w := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (z + w) := by rw [← pow_mul, ← pow_add]

theorem TowerConstantsImpl.towerConstants_10 {z a X : ℕ} (ha : a ≤ 2 ^ X) (hX : 1 ≤ X) (hz : X + 1 ≤ 2 ^ z) :
    TowerConstantsImpl z a := by
  unfold TowerConstantsImpl
  have h2 : 2 ≤ 2 ^ X := by simpa using Nat.pow_le_pow_right two_pos hX
  calc a + 2 ≤ 2 ^ X + 2 ^ X := by omega
    _ = 2 ^ (X + 1) := by rw [pow_succ, mul_two]
    _ ≤ 2 ^ 2 ^ z := Nat.pow_le_pow_right two_pos hz

theorem addLeLog_4 (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

theorem powStrictBound_23 {n : ℕ} (hn : 20 ≤ n) : 4 * n ^ 3 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 20 * n ^ 2 ≤ n ^ 3 := by rw [pow_succ n 2]; nlinarith
    have h2 : 20 * n ≤ n ^ 2 := by nlinarith
    calc 4 * (n + 1) ^ 3 ≤ 2 * (4 * n ^ 3) := by nlinarith
      _ < 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

theorem factorialLePow_11 {s K : ℕ} (hs : s ≤ K) :
    2 ^ s * (s + 2).factorial ≤ 2 ^ (K + (K + 1) * (K + 2)) := by
  rw [pow_add]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hs) ?_
  calc (s + 2).factorial ≤ (K + 2).factorial := Nat.factorial_le (by omega)
    _ ≤ (K + 2) ^ (K + 2) := Nat.factorial_le_pow _
    _ ≤ (2 ^ (K + 1)) ^ (K + 2) := Nat.pow_le_pow_left (addLeLog_4 _) _
    _ = 2 ^ ((K + 1) * (K + 2)) := (pow_mul _ _ _).symm

theorem factorialBound_27 {s : ℕ} (hs : 0 < s) : 12 ≤ 2 ^ s * (s + 2).factorial := by
  have h1 : 2 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right two_pos hs
  have h2 : Nat.factorial 3 ≤ (s + 2).factorial := Nat.factorial_le (by omega)
  have h3 : Nat.factorial 3 = 6 := rfl
  nlinarith

theorem indicatorIdentityBound_2 {K k L s r submoduleSubfield_4 l : ℕ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r) (hK : s + r ≤ K)
    (hyA : submoduleSubfield_4 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * submoduleSubfield_4) :
    12 ≤ 2 ^ s * (s + 2).factorial ∧ 2 ≤ K ∧ 40 * (K + 1) ^ 2 ≤ submoduleSubfield_4 ∧ 80 * (K + 1) ^ 4 * submoduleSubfield_4 ≤ l ∧
      K * (10 * K + 15 + submoduleSubfield_4) + 1 ≤ l ∧ submoduleSubfield_4 + 4 ≤ l ∧ K * K ≤ l ∧ 20 ≤ l := by
  have hFactorialBoundIdentity := factorialBound_27 hs
  have hSubmoduleSubfieldIdentity_5 : 40 * (K + 1) ^ 2 ≤ submoduleSubfield_4 := by omega
  have extInProof_14 : K + 1 ≤ (K + 1) ^ 4 := by
    calc K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
  have hSubmoduleSubfieldEqBy_2 : 80 * (K + 1) ^ 4 * submoduleSubfield_4 ≤ l := by
    rw [hl]
    calc 80 * (K + 1) ^ 4 * submoduleSubfield_4 = 80 * 1 * (K + 1) ^ 4 * 1 * submoduleSubfield_4 := by ring
      _ ≤ 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * submoduleSubfield_4 := by    gcongr; all_goals omega
  clear hl
  have hIsIntegralIdentity : 10 * K + 15 ≤ submoduleSubfield_4 := by nlinarith
  have h1 : K * (10 * K + 15 + submoduleSubfield_4) ≤ K * (2 * submoduleSubfield_4) := Nat.mul_le_mul_left _ (by omega)
  have h2 : K * (2 * submoduleSubfield_4) + 1 ≤ 80 * (K + 1) ^ 4 * submoduleSubfield_4 := by nlinarith
  have h3 : submoduleSubfield_4 ≤ (K + 1) ^ 4 * submoduleSubfield_4 := Nat.le_mul_of_pos_left _ (by positivity)
  have h4 : K * K ≤ submoduleSubfield_4 := by nlinarith
  refine ⟨hFactorialBoundIdentity, by omega, hSubmoduleSubfieldIdentity_5, hSubmoduleSubfieldEqBy_2, by omega, by linarith, by linarith, by linarith⟩

theorem powBoundInProof_769 (l : ℕ) : (l + 1) ^ 2 ≤ 2 ^ (2 * l) :=
  calc (l + 1) ^ 2 ≤ (2 ^ l) ^ 2 := Nat.pow_le_pow_left (addLeLog_4 l) 2
    _ = 2 ^ (2 * l) := by rw [← pow_mul, mul_comm]

theorem addLePow_61 {K l W : ℕ} (hKLeL : K ≤ l) (h10Impl : 10 * K + 10 ≤ l)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10)) :
    W + 2 ≤ 2 ^ (3 * l + 1) := by
  have h1 : K * (l + 10 * K + 10) + 2 ≤ 2 * (l + 1) ^ 2 := by nlinarith
  have hp : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have h2 : W + 2 ≤ 2 ^ l * (K * (l + 10 * K + 10) + 2) := by
    have e : W = 2 ^ l * (K * (l + 10 * K + 10)) := by rw [hW]; ring
    generalize K * (l + 10 * K + 10) = X at e ⊢
    generalize 2 ^ l = P at e hp ⊢
    subst e
    nlinarith only [hp]
  calc W + 2 ≤ 2 ^ l * (K * (l + 10 * K + 10) + 2) := h2
    _ ≤ 2 ^ l * (2 * 2 ^ (2 * l)) := Nat.mul_le_mul_left _
        (h1.trans (by have := powBoundInProof_769 l; omega))
    _ = 2 ^ (3 * l + 1) := by ring

theorem powLeW {K l W : ℕ} (hK : 1 ≤ K) (hW : W = K * 2 ^ l * (l + 10 * K + 10)) :
    2 ^ l * l ≤ W := by
  rw [hW]
  calc 2 ^ l * l = 1 * 2 ^ l * l := by ring
    _ ≤ K * 2 ^ l * (l + 10 * K + 10) := by gcongr; all_goals omega

theorem powLeSubmoduleSubfield {K k L s submoduleSubfield_4 l : ℕ} (hKStrictBound : k ≤ 2 ^ L) (hsK : s ≤ K) (hK : 2 ≤ K)
    (hF : 12 ≤ 2 ^ s * (s + 2).factorial)
    (hyA : submoduleSubfield_4 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * submoduleSubfield_4) :
    (K + 1) * (3 * l + 2 ^ L + 10 * K + 30) ≤ 2 ^ submoduleSubfield_4 := by
  generalize hF' : 2 ^ s * (s + 2).factorial = F at hF hl
  have hIntermediateFieldIdentity_3 : F ≤ 2 ^ (K + (K + 1) * (K + 2)) := hF' ▸ factorialLePow_11 hsK
  generalize hP : 2 ^ L = P at hKStrictBound
  have hL1Impl : L + 1 ≤ P := hP ▸ addLeLog_4 L
  have hsq : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hSubmoduleSubfieldIdentity_3 : submoduleSubfield_4 ≤ 42 * (K + 1) ^ 2 * P := by rw [hyA]; nlinarith
  have hlb : l ≤ 3360 * ((K + 1) ^ 6 * F) * (P * P) := by
    rw [hl]
    calc 80 * k * (K + 1) ^ 4 * F * submoduleSubfield_4 ≤
          80 * P * (K + 1) ^ 4 * F * (42 * (K + 1) ^ 2 * P) := by gcongr
      _ = 3360 * ((K + 1) ^ 6 * F) * (P * P) := by ring
  have h6Impl : K + 1 ≤ (K + 1) ^ 6 := by
    calc K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  generalize hG : (K + 1) ^ 6 * F = G at hlb
  have hG1Impl : 41 * (K + 1) + 1 ≤ 41 * G := by rw [← hG]; nlinarith
  have hP1 : 1 ≤ P := by omega
  have hA : P ≤ P * P := Nat.le_mul_of_pos_right _ hP1
  have hA1 : 1 ≤ P * P := by nlinarith
  have hsum : 3 * l + P + 10 * K + 30 ≤ 10121 * G * (P * P) := by nlinarith
  have hpowImpl : 10121 * (K + 1) ^ 7 * F ≤ 2 ^ (40 * (K + 1) ^ 2) := by
    have h1 : (K + 1) ^ 7 ≤ 2 ^ (7 * K) := by
      rw [pow_mul']; exact Nat.pow_le_pow_left (addLeLog_4 K) 7
    calc 10121 * (K + 1) ^ 7 * F ≤ 2 ^ 14 * 2 ^ (7 * K) * 2 ^ (K + (K + 1) * (K + 2)) := by
          gcongr; norm_num
      _ = 2 ^ (14 + 7 * K + (K + (K + 1) * (K + 2))) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (40 * (K + 1) ^ 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  calc (K + 1) * (3 * l + P + 10 * K + 30) ≤ (K + 1) * (10121 * G * (P * P)) :=
        Nat.mul_le_mul_left _ hsum
    _ = 10121 * (K + 1) ^ 7 * F * (P * P) := by rw [← hG]; ring
    _ ≤ 2 ^ (40 * (K + 1) ^ 2) * (P * P) := Nat.mul_le_mul_right _ hpowImpl
    _ = 2 ^ submoduleSubfield_4 := by rw [hyA, ← hP, ← pow_add, ← pow_add]; ring_nf

theorem addLtCard {K k L s r submoduleSubfield_4 l D W T submoduleZMod_12 : ℕ} (hk : 0 < k) (hKStrictBound : k ≤ 2 ^ L) (hs : 0 < s)
    (hr : 0 < r)
    (hK : s + r ≤ K) (hyA : submoduleSubfield_4 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * submoduleSubfield_4) (hD : D = l + 10 * K + 10)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10)) (hT : T = l + K * (10 * K + 15 + submoduleSubfield_4) + 1)
    (hyP : submoduleZMod_12 = K * (K * (10 * K + 15 + submoduleSubfield_4) + submoduleSubfield_4 + 5) + 3) :
    1 ≤ K ∧ submoduleSubfield_4 + 4 ≤ l ∧ D + 1 ≤ T ∧ T ≤ W ∧ (K + 1) ^ K ≤ W ∧ r * T + 3 ≤ r * (l - submoduleSubfield_4 - 4) + submoduleZMod_12 ∧
      20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (submoduleZMod_12 + 12 * (K + 1))) ≤ T ∧
      2 * (s + r) ^ 2 * (D + 1) < 2 ^ l ∧ (K + 1) * (3 * l + 2 ^ L + 10 * K + 30) ≤ 2 ^ submoduleSubfield_4 := by
  obtain ⟨hFactorialBoundIdentity, hK2, hSubmoduleSubfieldIdentity_5, hSubmoduleSubfieldEqBy_2, hIsIntegralIdentity_5, hy4Impl, hKInclusion, hLogEqLogNonneg_6⟩ := indicatorIdentityBound_2 (L := L) hk hs hr hK hyA hl
  have hKLeL : K ≤ l := by nlinarith only [hKInclusion, hK2]
  have hp2 : 2 ≤ 2 ^ l := by simpa using Nat.pow_le_pow_right two_pos (show 1 ≤ l by omega)
  have hWl := powLeW (by omega) hW
  refine ⟨by omega, hy4Impl, ?_, ?_, ?_, ?_, ?_, ?_,
    powLeSubmoduleSubfield hKStrictBound (by omega) hK2 hFactorialBoundIdentity hyA hl⟩
  · rw [hD, hT]; nlinarith only [hK2, Nat.zero_le (K * submoduleSubfield_4), Nat.zero_le (K * K)]
  · calc T ≤ 2 * l := by rw [hT]; linarith only [hIsIntegralIdentity_5]
      _ ≤ 2 ^ l * l := Nat.mul_le_mul_right _ hp2
      _ ≤ W := hWl
  · calc (K + 1) ^ K ≤ (2 ^ K) ^ K := Nat.pow_le_pow_left (addLeLog_4 K) K
      _ = 2 ^ (K * K) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ l := Nat.pow_le_pow_right two_pos hKInclusion
      _ ≤ 2 ^ l * l := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ W := hWl
  · obtain ⟨l', hl'⟩ : ∃ l', l = l' + (submoduleSubfield_4 + 4) := ⟨l - (submoduleSubfield_4 + 4), by omega⟩
    have hθ : l - submoduleSubfield_4 - 4 = l' := by omega
    have hNormLeK : r ≤ K := by omega
    have := Nat.mul_le_mul_right (K * (10 * K + 15 + submoduleSubfield_4) + submoduleSubfield_4 + 5) hNormLeK
    rw [hT, hθ, hyP, hl']
    nlinarith only [this]
  · have h1 : submoduleZMod_12 + 12 * (K + 1) ≤ 4 * (K + 1) ^ 2 * submoduleSubfield_4 := by rw [hyP]; nlinarith
    calc 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (submoduleZMod_12   + 12 * (K + 1)))
        ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial *           (4 * (K + 1) ^ 2 * submoduleSubfield_4)) := by gcongr
      _ = l := by rw [hl]; ring
      _ ≤ T := by omega
  · calc 2 * (s + r) ^ 2 * (D + 1) ≤ 2 * l ^ 2 * (2 * l) := by
          have h10Impl : 10 * K + 15 ≤ l := by
            nlinarith only [hIsIntegralIdentity_5, hK2, Nat.zero_le (K * K), Nat.zero_le (K * submoduleSubfield_4)]
          gcongr
          · omega
          · omega
      _ = 4 * l ^ 3 := by ring
      _ < 2 ^ l := powStrictBound_23 hLogEqLogNonneg_6

theorem TowerConstantsImpl.add_memInProof {z z' a b : ℕ} (ha : TowerConstantsImpl z a) (hb : TowerConstantsImpl z' b) (hz : z' ≤ z) :
    TowerConstantsImpl (z + 1) (a + b) :=
  ha.add (hb.mono hz)

theorem addLePow_69 {X a z : ℕ} (h : X + 1 ≤ 2 ^ a) (ha : a ≤ z) : X + 1 ≤ 2 ^ z :=
  h.trans (Nat.pow_le_pow_right two_pos ha)

theorem addLePow_117 {a b x y : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) (ha2Impl : 2 ≤ a)
    (hb2 : 2 ≤ b) :
    a + b ≤ 2 ^ (x + y) := by
  rw [pow_add]
  nlinarith

theorem addLePow_56 {K l D W Y : ℕ} (hK : 1 ≤ K) (frameInProof_25 : D + 5 ≤ 2 ^ l)
    (hW2Impl : W + 2 ≤ 2 ^ (3 * l + 1))
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1)) :
    Y + 2 ≤ 2 ^ (12 * K * l + 7 * K + 9) := by
  have hK1 : K + 1 ≤ 2 ^ K := addLeLog_4 K
  have hK2 : K + 2 ≤ 2 ^ (K + 1) := by rw [pow_succ]; omega
  have hE1 : (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    have h1 : 2 ^ l + 1 ≤ 2 ^ (l + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := l); omega
    have h2 : (K + 1) * (D + 2) ≤ 2 ^ (K + l) := by
      rw [pow_add]; exact Nat.mul_le_mul hK1 (by omega)
    calc (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) ≤
          2 ^ (l + 1) * (2 ^ 4 * (2 ^ (K + l)) ^ 3) := by
          gcongr; norm_num
      _ = 2 ^ (4 * l + 3 * K + 5) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (12 * K * l + 7 * K + 7) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have hE2Impl : ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) ≤
      2 ^ (12 * K * l + 7 * K + 7) := by
    have h1 : (W + 2) ^ (4 * K) + 1 ≤ 2 ^ ((3 * l + 1) * (4 * K) + 1) := by
      have : (W + 2) ^ (4 * K) ≤ 2 ^ ((3 * l + 1) * (4 * K)) :=
        calc (W + 2) ^ (4 * K) ≤ (2 ^ (3 * l + 1)) ^ (4 * K) := Nat.pow_le_pow_left hW2Impl _
          _ = 2 ^ ((3 * l + 1) * (4 * K)) := (pow_mul _ _ _).symm
      have h' := Nat.one_le_two_pow (n := (3 * l + 1) * (4 * K))
      rw [pow_succ]; omega
    have h2 : (K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2) ≤ 2 ^ (3 * K + 6) := by
      have h3 : (K + 2) ^ 3 ≤ 2 ^ (3 * K + 3) := by
        rw [show 3 * K + 3 = (K + 1) * 3 by ring, pow_mul]; exact Nat.pow_le_pow_left hK2 3
      have h4 : (K + 2) * (5 * (K + 1) ^ 2) ≤ 5 * (K + 2) ^ 3 := by nlinarith
      calc (K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2) ≤ 2 ^ 3 * 2 ^ (3 * K + 3) := by omega
        _ = 2 ^ (3 * K + 6) := by rw [← pow_add]; ring_nf
    calc ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2))
        ≤ 2 ^ ((3 * l + 1) * (4 * K) + 1) * 2 ^ (3 * K + 6) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (12 * K * l + 7 * K + 7) := by rw [← pow_add]; ring_nf
  have hMap_3 : K * (K + 1) ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    calc K * (K + 1) ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul (by omega) hK1
      _ = 2 ^ (2 * K) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (12 * K * l + 7 * K + 7) := Nat.pow_le_pow_right two_pos (by omega)
  have hE : 2 ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    simpa using Nat.pow_le_pow_right two_pos (show 1 ≤ 12 * K * l + 7 * K + 7 by omega)
  calc Y + 2 ≤ 4 * 2 ^ (12 * K * l + 7 * K + 7) := by omega
    _ = 2 ^ (12 * K * l + 7 * K + 9) := by
      rw [show 12 * K * l + 7 * K + 9 = (12 * K * l + 7 * K + 7) + 2 from (by ring),
        pow_add 2 (12 * K * l + 7 * K + 7) 2]
      ring

theorem powLeFactorial_4 {K k L s submoduleSubfield_4 l : ℕ} (hk : 0 < k) (hyA : submoduleSubfield_4 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * submoduleSubfield_4) :
    163 * l + L + 826 + (12 * K * l + 7 * K + 9) * 10 ^ 20 ≤ factorialInProof_16 K k L s := by
  unfold factorialInProof_16
  have hF : 1 ≤ 2 ^ s * (s + 2).factorial := Nat.one_le_iff_ne_zero.mpr (by positivity)
  generalize 2 ^ s * (s + 2).factorial = F at hl hF ⊢
  have h6Impl : 1 ≤ (K + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hQ : L + 1 ≤ k * (K + 1) ^ 6 * F * (L + 1) :=
    calc L + 1 = 1 * 1 * 1 * (L + 1) := by ring
      _ ≤ k * (K + 1) ^ 6 * F * (L + 1) := by gcongr; omega
  have hSubmoduleSubfieldIdentity_3 : submoduleSubfield_4 ≤ 42 * (K + 1) ^ 2 * (L + 1) := by
    rw [hyA]; nlinarith only [h2, Nat.mul_le_mul_right L h2]
  have logInProof_156 : l ≤ 3360 * (k * (K + 1) ^ 6 * F * (L + 1)) := by
    rw [hl]
    calc 80 * k * (K + 1) ^ 4 * F * submoduleSubfield_4 ≤
          80 * k * (K + 1) ^ 4 * F * (42 * (K + 1) ^ 2 * (L + 1)) := by gcongr
      _ = 3360 * (k * (K + 1) ^ 6 * F * (L + 1)) := by ring
  have hR : 10 ^ 25 * k * (K + 1) ^ 7 * F * (L + 1) =
      10 ^ 25 * ((K + 1) * (k * (K + 1) ^ 6 * F * (L + 1))) := by
    ring
  rw [hR]
  generalize k * (K + 1) ^ 6 * F * (L + 1) = Q at hQ logInProof_156 ⊢
  have hKLeL : K * l ≤ 3360 * ((K + 1) * Q) :=
    calc K * l ≤ (K + 1) * (3360 * Q) := Nat.mul_le_mul (by omega) logInProof_156
      _ = 3360 * ((K + 1) * Q) := by ring
  have hQR : Q ≤ (K + 1) * Q := Nat.le_mul_of_pos_left _ (by omega)
  have hMulDistinct_2 : K + 1 ≤ (K + 1) * Q := Nat.le_mul_of_pos_right _ (by omega)
  generalize (K + 1) * Q = R at hKLeL hQR hMulDistinct_2 ⊢
  nlinarith only [hKLeL, hQR, hMulDistinct_2, hQ, logInProof_156]

theorem TowerConstantsImpl.mulLeMax {z z' a b : ℕ} (ha : TowerConstantsImpl z a) (hb : TowerConstantsImpl z' b) (hz : z' ≤ z) :
    TowerConstantsImpl (z + 1) (a * b) :=
  ha.mul (hb.mono hz)

theorem powBoundInProof_908 (l : ℕ) : 32 * (l + 1) ^ 2 ≤ 2 ^ (2 * l + 5) := by
  rw [pow_add]; have := powBoundInProof_769 l; norm_num; omega

theorem towerImpl {K k L s r submoduleSubfield_4 l D W subalgebraInProof_8 G2 mvPolynomialInl maxInProof_7 Y equivFinInProof : ℕ} (hk : 0 < k) (hKStrictBound : k ≤ 2 ^ L) (hs : 0 < s)
    (hr : 0 < r)
    (hK : s + r ≤ K) (hyA : submoduleSubfield_4 = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * submoduleSubfield_4) (hD : D = l + 10 * K + 10)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10))
    (monicInProof_33 : subalgebraInProof_8 ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2))
    (hG2Impl : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2))
    (hSubmoduleSubfieldIdentity_2 : mvPolynomialInl = s + r + D + W + (l + K * (10 * K + 15 + submoduleSubfield_4) + 1) + subalgebraInProof_8 + G2 +
        (W + 2) ^ (4 * K) + 2 ^ 2 ^ L)
    (hMaxEqAdd : maxInProof_7 = (mvPolynomialInl + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (constantHImpl : equivFinInProof = (maxInProof_7 + 2) ^ 100 + Y) :
    (equivFinInProof + 2) ^ (Y + 2) ^ 10 ^ 20 ≤ 2 ^ 2 ^ factorialInProof_16 K k L s ∧ (Y + 2) ^ 10 ^ 20 ≤
             2 ^ factorialInProof_16 K k L s := by
  obtain ⟨-, hK2, -, -, hIsIntegralIdentity_5, -, hKInclusion, hLogEqLogNonneg_6⟩ := indicatorIdentityBound_2 (L := L) hk hs hr hK hyA hl
  have hKLeL : K ≤ l := by nlinarith only [hKInclusion, hK2]
  have h10Impl : 10 * K + 15 ≤ l := by nlinarith
                                         only [hIsIntegralIdentity_5, hK2, Nat.zero_le (K * K), Nat.zero_le (K * submoduleSubfield_4)]
  have hW2Impl := addLePow_61 hKLeL (by omega) hW
  have hWl := powLeW (by omega) hW
  have isUnitInProof_123 : 2 * l ≤ 2 ^ l := by
    have := powStrictBound_23 hLogEqLogNonneg_6
    have : l ≤ l ^ 3 := by
      calc l = l ^ 1 := (pow_one l).symm
        _ ≤ l ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hp2 : 2 ≤ 2 ^ l := by omega
  have frameInProof_25 : D + 5 ≤ 2 ^ l := by omega
  have hMvPolynomialPrimeCompl : 2 * l ≤ W := by
    have : 2 * l ≤ 2 ^ l * l := Nat.mul_le_mul_right l hp2
    omega
  obtain ⟨z, hz⟩ : ∃ z, z = 163 * l + L + 800 := ⟨_, rfl⟩
  have hz1Impl : ∀ a, a ≤ z → a + 1 ≤ 2 ^ z :=
      fun a ha => (Nat.succ_le_succ ha).trans (addLeLog_4 z)
  have rangeIdentity_4 : TowerConstantsImpl z W := TowerConstantsImpl.towerConstants_10 (X := 3 * l + 1) (by omega) (by omega) (hz1Impl _ (by omega))
  have forAllDataIntegralBound : ∀ a, a ≤ W → TowerConstantsImpl z a := fun a ha => rangeIdentity_4.lamInProof_2 ha
  have t2 : TowerConstantsImpl z 2 := TowerConstantsImpl.towerConstants_10 (X := 1) (by norm_num) le_rfl (hz1Impl 1 (by omega))
  have hTowerConstantsEqBy_4 : TowerConstantsImpl z subalgebraInProof_8 := by
    have hb : 2 ^ l + 2 + (D + 1) + 2 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
    have he : (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) ≤ 2 ^ (162 * (l + 1)) := by
      have : 2 ^ l + 2 + 11 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
      calc (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) ≤ (2 ^ (l + 1)) ^ (2 * 9 ^ 2) :=
            Nat.pow_le_pow_left this _
        _ = 2 ^ (162 * (l + 1)) := by rw [← pow_mul]; ring_nf
    have hSubalgebraIdentity_12 : subalgebraInProof_8 ≤ 2 ^ ((l + 1) * 2 ^ (162 * (l + 1))) :=
      calc subalgebraInProof_8 ≤ (2 ^ (l + 1)) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) :=
            monicInProof_33.trans (Nat.pow_le_pow_left hb _)
        _ ≤ (2 ^ (l + 1)) ^ 2 ^ (162 * (l + 1)) := Nat.pow_le_pow_right (by positivity) he
        _ = 2 ^ ((l + 1) * 2 ^ (162 * (l + 1))) := (pow_mul _ _ _).symm
    have hHahnSeriesIdentity : 1 ≤ 2 ^ (162 * (l + 1)) := Nat.one_le_two_pow
    have hl2Impl : l + 2 ≤ 2 ^ (l + 1) := addLeLog_4 (l + 1)
    refine TowerConstantsImpl.towerConstants_10 hSubalgebraIdentity_12 (Nat.mul_pos (by omega) hHahnSeriesIdentity)
        (addLePow_69 (a := 163 * (l + 1)) ?_ (by omega))
    have e : 2 ^ (163 * (l + 1)) = 2 ^ (l + 1) * 2 ^ (162 * (l + 1)) := by rw [← pow_add]; ring_nf
    rw [e]
    generalize 2 ^ (162 * (l + 1)) = V at hHahnSeriesIdentity ⊢
    calc (l + 1) * V + 1 ≤ (l + 2) * V := by nlinarith only [hHahnSeriesIdentity]
      _ ≤ 2 ^ (l + 1) * V := Nat.mul_le_mul_right _ hl2Impl
  have hTowerConstantsEqBy : TowerConstantsImpl z G2 := by
    have hPowEqPowLePowRight_3 : 2 ≤ 2 ^ 2 ^ L := by simpa using Nat.pow_le_pow_right two_pos
                                                       (Nat.one_le_two_pow (n := L))
    have hb : 0 + (W + 2 ^ 2 ^ L) + 2 ≤ 2 ^ (3 * l + 1 + 2 ^ L) := by
      have := addLePow_117 (a := W + 2) (b := 2 ^ 2 ^ L) hW2Impl le_rfl (by omega) hPowEqPowLePowRight_3
      omega
    obtain ⟨c, hc⟩ : ∃ c, c = 648 := ⟨_, rfl⟩
    have he : (0 + 11) ^ (2 * 9 ^ 2) ≤ 2 ^ c :=
      calc (0 + 11) ^ (2 * 9 ^ 2) ≤ 16 ^ (2 * 9 ^ 2) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ c := by
          rw [hc, show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul]; exact congrArg (fun e => 2 ^ e)
              (by norm_num)
    have hFinrankEqBy_3 : G2 ≤ 2 ^ ((3 * l + 1 + 2 ^ L) * 2 ^ c) :=
      calc G2 ≤ (2 ^ (3 * l + 1 + 2 ^ L)) ^ (0 + 11) ^ (2 * 9 ^ 2) :=
            hG2Impl.trans (Nat.pow_le_pow_left hb _)
        _ ≤ (2 ^ (3 * l + 1 + 2 ^ L)) ^ 2 ^ c := Nat.pow_le_pow_right (by positivity) he
        _ = 2 ^ ((3 * l + 1 + 2 ^ L) * 2 ^ c) := (pow_mul _ _ _).symm
    refine TowerConstantsImpl.towerConstants_10 hFinrankEqBy_3 (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
      (addLePow_69 (a := 3 * l + L + 3 + c) ?_ (by omega))
    have h1 : 3 * l + 2 ≤ 2 ^ (3 * l + L + 2) :=
      (addLeLog_4 (3 * l + 1)).trans (Nat.pow_le_pow_right two_pos (by omega))
    have h2 : 2 ^ L ≤ 2 ^ (3 * l + L + 2) := Nat.pow_le_pow_right two_pos (by omega)
    have h3 : 3 * l + 2 + 2 ^ L ≤ 2 ^ (3 * l + L + 3) := by rw [pow_succ]; omega
    have h4 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    rw [pow_add]
    generalize (2 : ℕ) ^ c = V at h4 ⊢
    calc (3 * l + 1 + 2 ^ L) * V + 1 ≤ (3 * l + 2 + 2 ^ L) * V := by nlinarith only [h4]
      _ ≤ 2 ^ (3 * l + L + 3) * V := Nat.mul_le_mul_right _ h3
  have hTowerConstantsEqBy_2 : TowerConstantsImpl z ((W + 2) ^ (4 * K)) := by
    have hb : (W + 2) ^ (4 * K) ≤ 2 ^ ((3 * l + 1) * (4 * K)) :=
      calc (W + 2) ^ (4 * K) ≤ (2 ^ (3 * l + 1)) ^ (4 * K) := Nat.pow_le_pow_left hW2Impl _
        _ = 2 ^ ((3 * l + 1) * (4 * K)) := (pow_mul _ _ _).symm
    refine TowerConstantsImpl.towerConstants_10 hb (Nat.mul_pos (by omega) (by omega))
        (addLePow_69 (a := 2 * l + 5) ?_ (by omega))
    have h1 : (3 * l + 1) * (4 * K) ≤ (3 * l + 1) * (4 * l) := Nat.mul_le_mul_left _ (by omega)
    have h2 := powBoundInProof_908 l
    nlinarith only [h1, h2]
  have hTowerConstantsIdentity : TowerConstantsImpl z (2 ^ 2 ^ L) :=
    TowerConstantsImpl.towerConstants_10 le_rfl Nat.one_le_two_pow (addLePow_69 (a := L + 1)
      (by rw [pow_succ]; have := Nat.one_le_two_pow (n := L); omega) (by omega))
  have tX : TowerConstantsImpl (z + 8) mvPolynomialInl := by
    rw [hSubmoduleSubfieldIdentity_2]
    have := (((((((forAllDataIntegralBound s (by omega)).add_memInProof (forAllDataIntegralBound r (by omega)) le_rfl).add_memInProof (forAllDataIntegralBound D (by omega))
        (by omega)).add_memInProof
      rangeIdentity_4 (by omega)).add_memInProof (forAllDataIntegralBound (l + K * (10 * K + 15 + submoduleSubfield_4) + 1) (by omega)) (by omega)).add_memInProof hTowerConstantsEqBy_4
               (by omega)).add_memInProof hTowerConstantsEqBy (by omega)).add_memInProof hTowerConstantsEqBy_2
      (by omega)
    exact (this.add_memInProof hTowerConstantsIdentity (by omega)).mono (by omega)
  have hTowerConstantsEqAddMem : TowerConstantsImpl (z + 9) (mvPolynomialInl + 2) := tX.add_memInProof t2 (by omega)
  have hTowerConstantsIdentity_3 : TowerConstantsImpl (z + 9 + 5) ((mvPolynomialInl + 2) ^ 20) := hTowerConstantsEqAddMem.pow (by norm_num)
  have t10 : TowerConstantsImpl z 10 := TowerConstantsImpl.towerConstants_10 (X := 4) (by norm_num) (by norm_num) (hz1Impl 4 (by omega))
  have hTowerConstantsEqBy_3 : TowerConstantsImpl z (2 ^ 2 ^ L + 1) := by
    refine TowerConstantsImpl.towerConstants_10 (X := 2 ^ L + 1) ?_ (by omega)
        (addLePow_69 (a := L + 2) ?_ (by omega))
    · rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 ^ L); omega
    · rw [pow_add]; have := Nat.one_le_two_pow (n := L); omega
  have tendstoGtCoeff : TowerConstantsImpl z (2 ^ l) := TowerConstantsImpl.towerConstants_10 le_rfl (by omega) (hz1Impl l (by omega))
  have tB : TowerConstantsImpl (z + 3) (10 * (K + 1) * (2 ^ 2 ^ L + 1) * W) :=
    ((t10.mul (forAllDataIntegralBound _ (by omega))).mulLeMax hTowerConstantsEqBy_3 (by omega)).mulLeMax rangeIdentity_4 (by omega)
  have submoduleMembership_4 : TowerConstantsImpl (z + 17) maxInProof_7 := by
    rw [hMaxEqAdd]
    exact (((hTowerConstantsIdentity_3.add_memInProof tB (by omega)).add_memInProof tendstoGtCoeff (by omega)).add_memInProof tendstoGtCoeff (by omega)).mono (by omega)
  have hTowerConstantsEqSubmodule : TowerConstantsImpl (z + 18 + 7) ((maxInProof_7 + 2) ^ 100) := (submoduleMembership_4.add_memInProof t2 (by omega)).pow (by norm_num)
  have hYbEqLam : Y + 2 ≤ 2 ^ (12 * K * l + 7 * K + 9) := addLePow_56 (by omega) frameInProof_25 hW2Impl hY
  have algebraMapTrace : TowerConstantsImpl z Y := by
    refine TowerConstantsImpl.towerConstants_10 (X := 12 * K * l + 7 * K + 9) (by omega) (by omega)
      (addLePow_69 (a := 2 * l + 5) ?_ (by omega))
    have h1 : 12 * K * l ≤ 12 * l * l := by nlinarith only [hKLeL]
    have h2 := powBoundInProof_908 l
    nlinarith only [h1, h2, hKLeL]
  have tFImpl : TowerConstantsImpl (z + 26) equivFinInProof := by
    rw [constantHImpl]; exact (hTowerConstantsEqSubmodule.add_memInProof algebraMapTrace (by omega)).mono (by omega)
  have hA : (Y + 2) ^ 10 ^ 20 ≤ 2 ^ ((12 * K * l + 7 * K + 9) * 10 ^ 20) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hYbEqLam _
  have hM := powLeFactorial_4 hk hyA hl
  have hzMImpl : z + 26 + (12 * K * l + 7 * K + 9) * 10 ^ 20 ≤ factorialInProof_16 K k L s := by rw [hz]; linarith
  refine ⟨?_, hA.trans (Nat.pow_le_pow_right two_pos (by linarith))⟩
  calc (equivFinInProof + 2) ^ (Y + 2) ^ 10 ^ 20 ≤ (2 ^ 2 ^ (z + 26)) ^ (Y + 2) ^ 10 ^ 20 :=
        Nat.pow_le_pow_left tFImpl _
    _ ≤ (2 ^ 2 ^ (z + 26)) ^ 2 ^ ((12 * K * l + 7 * K + 9) * 10 ^ 20) :=
      Nat.pow_le_pow_right (by positivity) hA
    _ = 2 ^ 2 ^ (z + 26 + (12 * K * l + 7 * K + 9) * 10 ^ 20) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ factorialInProof_16 K k L s := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hzMImpl)

end Arithmetic.FixedDegree.CardConditionLenConditionCondition_3.NumberFieldLogHeightCondition
