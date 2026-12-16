import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition3
import P.BombieriLangHeights.ExplicitTowerBounds.PowLeTower

noncomputable section
namespace Arithmetic.ErrSizeTheory
open AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm Arithmetic.TowerFactorials.PowLtPowRightAddRightCommTheory

namespace TowerSizeCondition

variable {P a b u v k g x : ℕ}

theorem addLePow_172 (hP : 2 ≤ P) (ha : a ≤ P ^ u) (hb : b ≤ P ^ v) (hu : 1 ≤ u) (hvImpl : 1 ≤ v) :
    a + b ≤ P ^ (u + v) := by
  have h1 : 2 ≤ P ^ u := hP.trans (Nat.le_self_pow (by omega) P)
  have h2 : 2 ≤ P ^ v := hP.trans (Nat.le_self_pow (by omega) P)
  rw [pow_add]
  nlinarith

theorem mulLePow_30 (ha : a ≤ P ^ u) (hb : b ≤ P ^ v) : a * b ≤ P ^ (u + v) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem powBoundInProof_154 (ha : a ≤ P ^ u) (k : ℕ) : a ^ k ≤ P ^ (u * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left ha k

theorem aLeTower_2 (hP : 2 ≤ P) {h y : ℕ} (ha : a ≤ tower h y) : a ≤ P ^ tower h y :=
  ha.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hP _))

theorem powLeTower_2 (hP : 2 ≤ P) {h y : ℕ} (ha : a ≤ tower h y) : 2 ^ a ≤ P ^ tower h y :=
  (Nat.pow_le_pow_right (by norm_num) ha).trans (Nat.pow_le_pow_left hP _)

theorem oneLeTower (h y : ℕ) : 1 ≤ tower (h + 1) y := by
  change 1 ≤ 2 ^ tower h y
  exact Nat.one_le_two_pow

theorem addLeTower_3 (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ tower (h + 1) y)
    (hb : b ≤ P ^ tower (h + 1) y') (hyz : y + 1 ≤ z) (hYDistinct : y' + 1 ≤ z) : a + b ≤ P ^ tower (h + 1) z :=
  (addLePow_172 hP ha hb (oneLeTower h y) (oneLeTower h y')).trans
    (Nat.pow_le_pow_right (by omega) (addLeTower le_rfl le_rfl hyz hYDistinct))

theorem mulLeTower_2 (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ tower (h + 1) y)
    (hb : b ≤ P ^ tower (h + 1) y') (hyz : y + 1 ≤ z) (hYDistinct : y' + 1 ≤ z) : a * b ≤ P ^ tower (h + 1) z :=
  (mulLePow_30 ha hb).trans (Nat.pow_le_pow_right (by omega) (addLeTower le_rfl le_rfl hyz hYDistinct))

theorem powLeTower_7 (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ tower (h + 2) y) (hk : k ≤ tower (h + 2) y')
    (hyz : y + 1 ≤ z) (hYDistinct : y' + 1 ≤ z) : a ^ k ≤ P ^ tower (h + 2) z :=
  (powBoundInProof_154 ha k).trans (Nat.pow_le_pow_right (by omega)
    ((Nat.mul_le_mul_left _ hk).trans (mulLeTower le_rfl le_rfl hyz hYDistinct)))

theorem towerBoundInProof_6 (h a b : ℕ) : tower (h + 1) a + tower (h + 1) b ≤ tower (h + 1) (a + b + 1) :=
  addLeTower le_rfl le_rfl (by omega) (by omega)

theorem logLeE {p e : ℕ} (h : p ≤ 2 ^ e) : Nat.log 2 p ≤ e :=
  (Nat.log_mono_right h).trans_eq (Nat.log_pow (by norm_num) e)

theorem logEqFactorial (N : ℕ+) (S : ℕ) : ((logInProof N S : ℕ+) : ℕ) = ((N : ℕ) * (2 ^ S).factorial) ^ S := by
  simp only [logInProof, PNat.pow_coe, PNat.mul_coe]
  try rfl

theorem clogLeExp {N : ℕ+} {e : ℕ} (hN : (N : ℕ) ≤ 2 ^ e) (S : ℕ) :
    ((logInProof N S : ℕ+) : ℕ) ≤ 2 ^ ((e + S * 2 ^ S) * S) := by
  rw [logEqFactorial, pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul hN (Nat.factorial_le_pow _)) S

theorem powBoundInProof_1596 {A B C D : ℕ+} {a b c d : ℕ} (n : ℕ) (hA : (A : ℕ) ≤ 2 ^ a) (hB : (B : ℕ) ≤ 2 ^ b)
    (hC : (C : ℕ) ≤ 2 ^ c) (hD : (D : ℕ) ≤ 2 ^ d) : ((A * (B ^ n * C) * D : ℕ+) : ℕ) ≤ 2 ^ (a + (b * n + c) + d) := by
  simp only [PNat.mul_coe, PNat.pow_coe]
  rw [pow_add, pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.mul_le_mul (Nat.pow_le_pow_left hB n) hC)) hD

theorem xEqPow_3 (hX : existsLogCard g + dimInProof (g + 1) 2 = x) : x = (10 ^ 10 + 10 ^ 6) * (g + 2) ^ 2 := by
  rw [← hX, existsLogCard, dimInProof]
  ring

theorem sqrtBound_6 (hX : existsLogCard g + dimInProof (g + 1) 2 = x) :
    10 ^ 6 ≤ x ∧ g + 1 ≤ x ∧ ∀ a, g ≤ a → x + 3 * a + 100 ≤ 10 ^ 11 * (a + 1) ^ 2 := by
  have e := xEqPow_3 hX
  have hp : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  refine ⟨by rw [e]; nlinarith, by rw [e]; nlinarith, fun a ha => ?_⟩
  have h1 : (g + 2) ^ 2 ≤ 4 * (a + 1) ^ 2 := by nlinarith
  have h2 : 3 * a + 100 ≤ 100 * (a + 1) ^ 2 := by nlinarith
  rw [e]
  generalize (g + 2) ^ 2 = p at h1 ⊢
  generalize (a + 1) ^ 2 = s at h1 h2 ⊢
  linarith

theorem cardBound_18 (hX : existsLogCard g + dimInProof (g + 1) 2 = x) :
    10 ^ 15 ≤ tower 2 x ∧ (0 + 11) ^ (2 * 9) ≤ tower 2 x := by
  have h := (sqrtBound_6 hX).1
  have hMDivisibility : 2 ^ 64 ≤ tower 1 x := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 64 ≤ x by omega)
  exact ⟨aLeTower (h := 1) ((by norm_num : 10 ^ 15 ≤ 2 ^ 64).trans hMDivisibility) (by norm_num) le_rfl,
    aLeTower (h := 1) ((by norm_num : (0 + 11) ^ (2 * 9) ≤ 2 ^ 64).trans hMDivisibility) (by norm_num) le_rfl⟩

theorem dimLeTower (hX : existsLogCard g + dimInProof (g + 1) 2 = x) : g + 1 + dimInProof (g + 1) 5 ≤ tower 1 x := by
  have e := xEqPow_3 hX
  have hm : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h1 : 1000 * (g + 2) ≤ 2 ^ (10 + (g + 2)) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by norm_num) hm.le
  have h5 : (1000 * (g + 2)) ^ 5 ≤ 2 ^ ((10 + (g + 2)) * 5) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1 5
  have hg : g + 1 ≤ (1000 * (g + 2)) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have hsum : g + 1 + (1000 * (g + 2)) ^ 5 ≤ 2 ^ ((10 + (g + 2)) * 5 + 1) := by
    have e2 : 2 ^ ((10 + (g + 2)) * 5 + 1) = 2 ^ ((10 + (g + 2)) * 5) * 2 := pow_succ _ _
    omega
  have hx : (10 + (g + 2)) * 5 + 1 ≤ x := by rw [e]; nlinarith
  change g + 1 + (1000 * (g + 1 + 1)) ^ 5 ≤ 2 ^ x
  exact hsum.trans (Nat.pow_le_pow_right (by norm_num) hx)

theorem sizeLeTower_2 (hX : existsLogCard g + dimInProof (g + 1) 2 = x) : size (g + 1 + dimInProof (g + 1) 5) ≤ tower 3 x :=
  (towerBoundInProof 2 (dimLeTower hX)).trans_eq (towerIdentity_4 1 x 2)

theorem sizeDimEqTower (hX : existsLogCard g + dimInProof (g + 1) 2 = x) : sizeDim_2 g = tower 2 x := by
  rw [sizeDim_2, hX]
  rfl

theorem rankLeAdjoin (hX : existsLogCard g + dimInProof (g + 1) 2 = x) : uNeFinrank g ≤ tower 3 (x + 1) := by
  rw [uNeFinrank, sizeDimEqTower hX]
  exact powLeTower (addLeTower_2 le_rfl le_rfl)

theorem sizeLeTower_4 (hX : existsLogCard g + dimInProof (g + 1) 2 = x) (hk : k ≤ 5) :
    size (uNeFinrank g + dimInProof (uNeFinrank g) k) ≤ tower 5 (x + 7) := by
  have hR := rankLeAdjoin hX
  have h6Impl := (sqrtBound_6 hX).1
  generalize uNeFinrank g = R at hR ⊢
  rw [dimInProof]
  have hR1 : R + 1 ≤ tower 3 (x + 2) := addLeTower_2 hR le_rfl
  have hPowEqLeTrans_2 : 1000 ≤ tower 3 x := nLeTower (by omega)
  have hm : 1000 * (R + 1) ≤ tower 3 (x + 3) := mulLeTower hPowEqLeTrans_2 hR1 (by omega) (by omega)
  have hm2Impl := mulLeTower hm hm (by omega : x + 3 + 1 ≤ x + 4) (by omega)
  have hltInProof_2 := mulLeTower hm2Impl hm2Impl (by omega : x + 4 + 1 ≤ x + 5) (by omega)
  have hDvdIdentity : (1000 * (R + 1)) ^ 5 ≤ tower 3 (x + 6) := by
    calc (1000 * (R + 1)) ^ 5 = 1000 * (R + 1) * (1000 * (R + 1)) * (1000 * (R + 1) * (1000 * (R + 1))) *
          (1000 * (R + 1)) := by ring
      _ ≤ tower 3 (x + 6) := mulLeTower hltInProof_2 hm (by omega) (by omega)
  have hmkImpl : (1000 * (R + 1)) ^ k ≤ tower 3 (x + 6) := (Nat.pow_le_pow_right (by omega) hk).trans hDvdIdentity
  have hs : R + (1000 * (R + 1)) ^ k ≤ tower 3 (x + 7) := addLeTower hR hmkImpl (by omega) (by omega)
  exact (towerBoundInProof 2 hs).trans_eq (towerIdentity_4 3 (x + 7) 2)

theorem logSizeLeTower (hX : existsLogCard g + dimInProof (g + 1) 2 = x) : ((logSize_2 g : ℕ+) : ℕ) ≤ 2 ^ tower 4 (x + 2) := by
  rw [logSize_2]
  refine (clogLeExp (e := 0) (by simp) _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have hS := sizeLeTower_2 hX
  generalize size (g + 1 + dimInProof (g + 1) 5) = S at hS ⊢
  have mvPolynomialInProof_11 : S ≤ tower 4 x := aLeTower hS (by norm_num) le_rfl
  have h2 : 2 ^ S ≤ tower 4 x := powLeTower hS
  rw [Nat.zero_add]
  exact mulLeTower (mulLeTower (z := x + 1) mvPolynomialInProof_11 h2 (by omega) (by omega)) mvPolynomialInProof_11 (by omega) (by omega)

theorem powLeTower_8 {e S y : ℕ} (he : e ≤ tower 6 y) (hS : S ≤ tower 5 y) : (e + S * 2 ^ S) * S ≤ tower 6 (y + 3) := by
  have hPowBound_77 : S ≤ tower 6 y := aLeTower hS (by norm_num) le_rfl
  have h2 : 2 ^ S ≤ tower 6 y := powLeTower hS
  have h3 : S * 2 ^ S ≤ tower 6 (y + 1) := mulLeTower hPowBound_77 h2 (by omega) (by omega)
  have h4 : e + S * 2 ^ S ≤ tower 6 (y + 2) := addLeTower he h3 (by omega) (by omega)
  exact mulLeTower h4 hPowBound_77 (by omega) (by omega)

theorem logLeTower_2 (hX : existsLogCard g + dimInProof (g + 1) 2 = x) : Nat.log 2 (logLogSize g : ℕ) ≤ tower 6 (x + 13) := by
  have hC := logSizeLeTower hX
  have hg := (sqrtBound_6 hX).2.1
  have mvPolynomialInProof_11 := sizeLeTower_4 hX (k := 4) (by norm_num)
  have frameInProof_12 := sizeLeTower_4 hX (k := 5) (by norm_num)
  have hS0 : size (g + 1 + dimInProof (g + 1) 5) ≤ tower 5 (x + 7) :=
    aLeTower (sizeLeTower_2 hX) (by norm_num) (by omega)
  have toAffineInProof_5 : tower 4 (x + 2) ≤ tower 6 (x + 7) := aLeTower le_rfl (by norm_num) (by omega)
  apply logLeE
  rw [logLogSize]
  refine (powBoundInProof_1596 (g + 1) (clogLeExp hC _) hC (clogLeExp hC _) (clogLeExp hC _)).trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  have e4 := powLeTower_8 toAffineInProof_5 mvPolynomialInProof_11
  have e5 := powLeTower_8 toAffineInProof_5 frameInProof_12
  have e0 := powLeTower_8 toAffineInProof_5 hS0
  have hExpSymNonneg : tower 4 (x + 2) * (g + 1) ≤ tower 6 (x + 8) :=
    mulLeTower toAffineInProof_5 (nLeTower (y := x) (by omega)) (by omega) (by omega)
  exact addLeTower (addLeTower (z := x + 12) e4 (addLeTower (z := x + 11) hExpSymNonneg e5 (by omega) (by omega))
    (by omega) (by omega)) e0 (by omega) (by omega)

theorem logBound_5 (hX : existsLogCard g + dimInProof (g + 1) 2 = x) :
    size (uNeFinrank g + dimInProof (uNeFinrank g) 3) + 2 * Nat.log 2 (logLogSize g : ℕ) + 4 ≤ tower 6 (x + 16) := by
  have h6Impl := (sqrtBound_6 hX).1
  have h1 : size (uNeFinrank g + dimInProof (uNeFinrank g) 3) ≤ tower 6 (x + 7) :=
    aLeTower (sizeLeTower_4 hX (k := 3) (by norm_num)) (by norm_num) le_rfl
  have h2 : 2 * Nat.log 2 (logLogSize g : ℕ) ≤ tower 6 (x + 14) :=
    mulLeTower (nLeTower (y := x) (by omega)) (logLeTower_2 hX) (by omega) (by omega)
  have h3 := addLeTower h1 h2 (by omega : x + 7 + 1 ≤ x + 15) (by omega)
  exact addLeTower h3 (nLeTower (by omega) : 4 ≤ tower 6 x) (by omega) (by omega)

theorem powLeTower_10 (hX : existsLogCard g + dimInProof (g + 1) 2 = x) (n : ℕ) :
    2 ^ (sizeDimLog g n + 1) ≤ (n + 2) ^ tower 2 (x + 1) := by
  have h2 : 2 ≤ n + 2 := by omega
  have hl : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hl2Impl : 2 ^ (Nat.log 2 (n + 1) + 1 + 1) ≤ (n + 2) ^ 2 := by
    rw [pow_succ, pow_succ]
    nlinarith
  have hx : 2 ≤ x := by have := (sqrtBound_6 hX).1; omega
  rw [sizeDimLog, sizeDimEqTower hX, Nat.add_assoc, pow_add]
  refine (Nat.mul_le_mul (powLeTower_2 h2 le_rfl) hl2Impl).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (addLeTower (h := 1) le_rfl (nLeTower hx) le_rfl le_rfl)

theorem factorialLeTower (hF : GrowthSteps.MonotoneConditionCondition) (hX : existsLogCard g + dimInProof (g + 1) 2 = x) (n : ℕ) :
    10 ^ 15 * (factorialInProof_31 (GrowthSteps.arithmeticInProof 0)^[9] g (sizeDimLog g n) + 1) ^ 5 ≤ (n + 2) ^ tower 2 (x + 10) := by
  obtain ⟨h6Impl, hg, -⟩ := sqrtBound_6 hX
  obtain ⟨depInProof_131, hE⟩ := cardBound_18 hX
  have hP : 2 ≤ n + 2 := by omega
  have hβ : 2 ^ sizeDimLog g n ≤ (n + 2) ^ tower 2 (x + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)).trans (powLeTower_10 hX n)
  have hG := (hF 0).2.1 9 (2 ^ sizeDimLog g n)
  rw [factorialInProof_31]
  generalize 2 ^ sizeDimLog g n = B at hβ hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  generalize (GrowthSteps.arithmeticInProof 0)^[9] B = F at hG ⊢
  have hT : ∀ {c : ℕ}, c ≤ x → c ≤ (n + 2) ^ tower 2 x := fun h => aLeTower_2 hP (nLeTower h)
  have h1 : 0 + B + 2 ≤ (n + 2) ^ tower 2 (x + 2) := by
    rw [Nat.zero_add]
    exact addLeTower_3 (h := 1) hP hβ (hT (by omega)) (by omega) (by omega)
  have h2 : F ≤ (n + 2) ^ tower 2 (x + 3) := hG.trans (powLeTower_7 (h := 0) hP h1 hE (by omega) (by omega))
  have h3 : B * F ≤ (n + 2) ^ tower 2 (x + 4) := mulLeTower_2 (h := 1) hP hβ h2 (by omega) (by omega)
  have h4 : 1 + B * F ≤ (n + 2) ^ tower 2 (x + 5) :=
    addLeTower_3 (h := 1) hP (hT (by omega)) h3 (by omega) (by omega)
  have h5 : B * (1 + B * F) ≤ (n + 2) ^ tower 2 (x + 6) := mulLeTower_2 (h := 1) hP hβ h4 (by omega) (by omega)
  have hMulLeOne_2 : g + B * (1 + B * F) ≤ (n + 2) ^ tower 2 (x + 7) :=
    addLeTower_3 (h := 1) hP (hT (by omega)) h5 (by omega) (by omega)
  have h7 : g + B * (1 + B * F) + 1 ≤ (n + 2) ^ tower 2 (x + 8) :=
    addLeTower_3 (h := 1) hP hMulLeOne_2 (hT (by omega)) (by omega) (by omega)
  have h8Impl : (g + B * (1 + B * F) + 1) ^ 5 ≤ (n + 2) ^ tower 2 (x + 9) :=
    powLeTower_7 (h := 0) hP h7 (nLeTower (by omega) : 5 ≤ tower 2 x) (by omega) (by omega)
  exact mulLeTower_2 (h := 1) hP (aLeTower_2 hP depInProof_131) h8Impl (by omega) (by omega)

theorem cardLeAnalyticAt {a y : ℕ} (h : 3 * a + 20 ≤ y) : 10 ^ 4 * (a + 1) ^ 3 ≤ tower 1 y := by
  have h1 : a + 1 ≤ 2 ^ (a + 1) := Nat.lt_two_pow_self.le
  change 10 ^ 4 * (a + 1) ^ 3 ≤ 2 ^ y
  calc 10 ^ 4 * (a + 1) ^ 3 ≤ 2 ^ 14 * (2 ^ (a + 1)) ^ 3 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1 3)
    _ = 2 ^ (14 + (a + 1) * 3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)

end TowerSizeCondition

open TowerSizeCondition in
theorem dimTower : ErrSizeTheory.TowerSizeCondition := by
  intro hF g n d c
  obtain ⟨x, hX⟩ : ∃ x, existsLogCard g + dimInProof (g + 1) 2 = x := ⟨_, rfl⟩
  have hc : c ≤ tower 6 (x + 16) := logBound_5 hX
  have hP : 2 ≤ n + 2 := by omega
  obtain ⟨h6Impl, -, hAddLeFoldl⟩ := sqrtBound_6 hX
  have honeImpl : 1 ≤ (n + 2) ^ tower 2 x := aLeTower_2 hP (oneLeTower 1 x)
  refine ⟨?_, ?_, ?_⟩
  · have hA := factorialLeTower hF hX n
    have hr := hAddLeFoldl g le_rfl
    rw [towerFactorial_2, towerInProof_7]
    generalize 10 ^ 15 * (factorialInProof_31 (GrowthSteps.arithmeticInProof 0)^[9] g (sizeDimLog g n) + 1) ^ 5 = A at hA ⊢
    have hB : tower 3 (x + 16) ≤ (n + 2) ^ tower 2 (x + 16) := powLeTower_2 hP le_rfl
    have hc3 : c ≤ tower 3 (tower 3 (x + 16)) := hc.trans_eq (towerIdentity_4 3 (x + 16) 3).symm
    have hs : A + tower 3 (x + 16) + 1 ≤ (n + 2) ^ tower 2 (x + 18) :=
      addLeTower_3 (h := 1) hP (addLeTower_3 (h := 1) (z := x + 17) hP hA hB (by omega) (by omega)) honeImpl
        (by omega) (by omega)
    have hx : x + 18 ≤ 10 ^ 11 * (g + 1) ^ 2 := by linarith
    calc tower 3 A + c ≤ tower 3 A + tower 3 (tower 3 (x + 16)) := Nat.add_le_add_left hc3 _
      _ ≤ tower 3 (A + tower 3 (x + 16) + 1) := towerBoundInProof_6 2 _ _
      _ ≤ _ := towerBoundInProof 3 (hs.trans (Nat.pow_le_pow_right (by omega) (towerBoundInProof 2 hx)))
  · have hr := hAddLeFoldl (g + d) (by omega)
    obtain ⟨y, hY⟩ : ∃ y, x + 3 * (g + d) + 20 = y := ⟨_, rfl⟩
    have hu : 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) ≤ tower 2 y := powLeTower (cardLeAnalyticAt (by omega))
    have hβ : 2 ^ (sizeDimLog g n + 1) ≤ (n + 2) ^ tower 2 (y + 1) :=
      (powLeTower_10 hX n).trans (Nat.pow_le_pow_right (by omega) (towerBoundInProof 2 (by omega)))
    have hdc : (d + 1) * c ≤ tower 6 (y + 17) :=
      mulLeTower (nLeTower (y := y) (by omega)) (hc.trans (towerBoundInProof 6 (show x + 16 ≤ y + 16 by omega)))
        (by omega) (by omega)
    have hB : tower 3 (y + 17) ≤ (n + 2) ^ tower 2 (y + 17) := powLeTower_2 hP le_rfl
    have hone' : 1 ≤ (n + 2) ^ tower 2 y := aLeTower_2 hP (oneLeTower 1 y)
    have hy : y + 19 ≤ 10 ^ 11 * (g + d + 1) ^ 2 := by linarith
    rw [towerInProof, towerInProof_7]
    generalize 10 ^ 4 * (g + d + 1) ^ 3 = u at hu ⊢
    generalize sizeDimLog g n = β at hβ ⊢
    have hq : 2 ^ (2 ^ u * (β + 1)) ≤ (n + 2) ^ tower 2 (y + 2) := by
      rw [Nat.mul_comm (2 ^ u), pow_mul]
      exact powLeTower_7 (h := 0) hP hβ hu (by omega) (by omega)
    have hs : 2 ^ (2 ^ u * (β + 1)) + tower 3 (y + 17) + 1 ≤ (n + 2) ^ tower 2 (y + 19) :=
      addLeTower_3 (h := 1) hP (addLeTower_3 (h := 1) (z := y + 18) hP hq hB (by omega) (by omega)) hone'
        (by omega) (by omega)
    have e : tower 4 (2 ^ u * (β + 1)) = tower 3 (2 ^ (2 ^ u * (β + 1))) := (towerIdentity_4 1 _ 3).symm
    calc tower 4 (2 ^ u * (β + 1)) + (d + 1) * c
        ≤ tower 3 (2 ^ (2 ^ u * (β + 1))) + tower 3 (tower 3 (y + 17)) :=
          Nat.add_le_add e.le (hdc.trans_eq (towerIdentity_4 3 (y + 17) 3).symm)
      _ ≤ tower 3 (2 ^ (2 ^ u * (β + 1)) + tower 3 (y + 17) + 1) := towerBoundInProof_6 2 _ _
      _ ≤ _ := towerBoundInProof 3 (hs.trans (Nat.pow_le_pow_right (by omega) (towerBoundInProof 2 hy)))
  · rw [towerInProof_7, towerInProof_4]
    obtain ⟨s, hs⟩ : ∃ s, (g + d + 1) ^ 2 = s := ⟨_, rfl⟩
    have hs1 : g + 1 ≤ s := by
      rw [← hs]
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    rw [hs]
    have hY : g + 1 ≤ tower 2 (10 ^ 11 * s) := nLeTower (by linarith)
    have hm : (g + 1) * tower 2 (10 ^ 11 * s) ≤ tower 2 (10 ^ 11 * s + 1) :=
      mulLeTower (h := 0) hY le_rfl le_rfl le_rfl
    have hZImpl : 10 ^ 11 * s + 1 ≤ 10 ^ 12 * s := by linarith
    have hg2 : g + 2 ≤ 2 ^ (g + 1) := Nat.lt_two_pow_self
    have h3 : (g + 2) ^ tower 2 (10 ^ 11 * s) ≤ tower 3 (10 ^ 12 * s) := by
      change _ ≤ 2 ^ tower 2 (10 ^ 12 * s)
      calc (g + 2) ^ tower 2 (10 ^ 11 * s) ≤ (2 ^ (g + 1)) ^ tower 2 (10 ^ 11 * s) := Nat.pow_le_pow_left hg2 _
        _ = 2 ^ ((g + 1) * tower 2 (10 ^ 11 * s)) := (pow_mul 2 (g + 1) _).symm
        _ ≤ 2 ^ tower 2 (10 ^ 12 * s) := Nat.pow_le_pow_right (by norm_num) (hm.trans (towerBoundInProof 2 hZImpl))
    exact (towerBoundInProof 3 h3).trans_eq (towerIdentity_4 3 _ 3)

end Arithmetic.ErrSizeTheory
