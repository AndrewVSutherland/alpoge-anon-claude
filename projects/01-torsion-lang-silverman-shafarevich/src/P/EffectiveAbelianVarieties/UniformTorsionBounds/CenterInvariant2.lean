import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint
import P.SiegelModularVarieties.UniformOptimalBounds.AckAckLeAck

set_option autoImplicit false
namespace TorsionPoints.P.PrimrecPrimrecRelCondition_2
open SiegelOptimalBounds

theorem ackIdentity_8 (k : ℕ) : ack 5 (ack 6 k) = ack 6 (k + 1) := (ack_succ_succ 5 k).symm

theorem containsSpecialLinearAck_2 : ContainsSpecialLinearImpl (ack 5 1) := by
  have e0 : ack 4 0 = 13 := by rw [show ack 4 0 = ack 3 1 from ack_succ_zero 3, ack_three] <;> norm_num
  have e1 : ack 4 1 = 65533 := by
    rw [show ack 4 1 = ack 3 (ack 4 0) from ack_succ_succ 3 0, e0, ack_three] <;> norm_num
  have e2 : ack 5 1 = ack 4 (ack 4 1) := by
    rw [show ack 5 1 = ack 4 (ack 5 0) from ack_succ_succ 4 0, show ack 5 0 = ack 4 1 from ack_succ_zero 4]
  have h := add_lt_ack 4 (ack 4 1)
  unfold ContainsSpecialLinearImpl; rw [e2]; omega

theorem centerInvariant {n a : ℕ} (hn : ContainsSpecialLinearImpl n) (h : Le 99 n a) : a ≤ ack 5 (ack 5 n) := by
  have h2 : n + 99 ≤ ack 5 n := by
    have := ack_le_ack (show 2 ≤ 5 by norm_num) (le_refl n)
    rw [ack_two] at this; unfold ContainsSpecialLinearImpl at hn; omega
  exact (h hn).trans ((ackBound_27 99 n).trans (ack_le_ack (by norm_num) h2))

theorem finitePlaceEqFinrank {z a : ℕ} (hz : ContainsSpecialLinearImpl z) (h : Le 99 z a) : a ≤ ack 5 (z.factorial + 999) :=
  (h hz).trans ((ackBound_27 99 z).trans (ack_le_ack (by norm_num) (by have := Nat.self_le_factorial z; omega)))

theorem unfoldMaxLe {a b c R X Y : ℕ} (hR : ContainsSpecialLinearImpl R) (hac : a < c) (hbc : b < c) (hX : X ≤ finrankEqSubmodule b R Y) :
    finrankEqSubmodule a R X ≤ finrankEqSubmodule c R Y := by
  unfold finrankEqSubmodule at *
  have hA : E a R ≤ E (max a b) R := monotoneNatOfLeSuccXBoundLe (le_max_left a b) R
  have hB : E b R ≤ E (max a b) R := monotoneNatOfLeSuccXBoundLe (le_max_right a b) R
  have hM : ContainsSpecialLinearImpl (E (max a b) R) := hR.E _
  have h4 : iteratedTower (E (max a b) R) (E (max a b) R) ≤ E c R := by
    rw [← addIdentity_47]; exact monotoneNatOfLeSuccXBoundLe (Nat.succ_le_of_lt (max_lt hac hbc)) R
  generalize E (max a b) R = M at hA hB hM h4
  have hZImpl : 2 ≤ Y + 2 := by omega
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM
  have h1 : X + 2 ≤ (Y + 2) ^ M + 2 := by
    have := Nat.pow_le_pow_right (show 0 < Y + 2 by omega) hB
    omega
  have t : 2 ≤ (Y + 2) ^ M := hZImpl.trans ((pow_one (Y + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) hM1))
  have h2 : (Y + 2) ^ M + 2 ≤ (Y + 2) ^ (M + 1) := by
    rw [pow_succ]; nlinarith [Nat.mul_le_mul_left ((Y + 2) ^ M) hZImpl]
  have h3 : (M + 1) * M ≤ iteratedTower M M := by
    have : Le 2 M ((M + 1) * M) := Le.mul (Le.add (Le.subInProof_2 le_rfl) Le.ackBound) (Le.subInProof_2 le_rfl)
    exact (this hM).trans (monotoneNatOfLeSuccAddBoundLe (le_trans (by norm_num) hM) M)
  calc (X + 2) ^ E a R ≤ ((Y + 2) ^ (M + 1)) ^ E a R := Nat.pow_le_pow_left (h1.trans h2) _
    _ ≤ ((Y + 2) ^ (M + 1)) ^ M := Nat.pow_le_pow_right (by positivity) hA
    _ = (Y + 2) ^ ((M + 1) * M) := (pow_mul _ _ _).symm
    _ ≤ (Y + 2) ^ E c R := Nat.pow_le_pow_right (by omega) (h3.trans h4)

theorem lieSubalgebraLeCard (a R X : ℕ) (hR : ContainsSpecialLinearImpl R) : X ≤ finrankEqSubmodule a R X ∧ finrankEqSubmodule a (E 1 R) X = finrankEqSubmodule (a + 1) R X ∧
    ∀ n ≤ R, 4 ^ (n * n) * X ≤ finrankEqSubmodule 1 R X ∧ X ^ n ≤ finrankEqSubmodule 1 R X ∧
      (E 1 R * X * (E 1 R * X)) ^ 2 ≤ finrankEqSubmodule 2 R X := by
  have hX : 1 ≤ X + 2 := by omega
  refine ⟨?_, by unfold finrankEqSubmodule; rw [addIdentity_3], fun n hn => ⟨?_, ?_, ?_⟩⟩
  · unfold finrankEqSubmodule
    have h0 : 1 ≤ E a R := le_trans (le_trans (by norm_num) hR) (rBound a R)
    calc X ≤ X + 2 := Nat.le_add_right X 2
      _ = (X + 2) ^ 1 := (pow_one _).symm
      _ ≤ (X + 2) ^ E a R := Nat.pow_le_pow_right hX h0
  · unfold finrankEqSubmodule
    have h4 : 4 ≤ (X + 2) ^ 2 := by nlinarith
    have hl : 2 * (n * n) + 1 ≤ E 1 R := integralBoundEqMin hR (by
      repeat' first | exact Le.subInProof_2 hn | (apply Le.mvPolynomialOfNat; decide) | apply Le.add | apply Le.mul)
    calc 4 ^ (n * n) * X ≤ (X + 2) ^ (2 * (n * n)) * (X + 2) ^ 1 := by
          rw [pow_mul (X + 2) 2 (n * n), pow_one]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left h4 _) (Nat.le_add_right X 2)
      _ = (X + 2) ^ (2 * (n * n) + 1) := (pow_add _ _ _).symm
      _ ≤ (X + 2) ^ E 1 R := Nat.pow_le_pow_right hX hl
  · unfold finrankEqSubmodule
    exact (Nat.pow_le_pow_left (Nat.le_add_right X 2) n).trans
      (Nat.pow_le_pow_right hX (hn.trans (rBound 1 R)))
  · unfold finrankEqSubmodule
    have hF : E 1 R * X ≤ (X + 2) ^ (E 1 R + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
        (Nat.le_add_right X 2)
    have hl : (E 1 R + 1 + (E 1 R + 1)) * 2 ≤ E 2 R := polynomialIdentity_2 (k := 1) hR (by
      repeat' first | exact Le.subInProof_2 le_rfl | (apply Le.mvPolynomialOfNat; decide) | apply Le.add | apply Le.mul)
    calc (E 1 R * X * (E 1 R * X)) ^ 2 ≤ ((X + 2) ^ (E 1 R + 1) * (X + 2) ^ (E 1 R + 1)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hF hF) 2
      _ = (X + 2) ^ ((E 1 R + 1 + (E 1 R + 1)) * 2) := by rw [← pow_add, ← pow_mul]
      _ ≤ (X + 2) ^ E 2 R := Nat.pow_le_pow_right hX hl

theorem ackFactorial (H : ℕ) : Sc H (ack 5 ((ack 5 (H + 99)).factorial + 999)) := by
  have hz : ContainsSpecialLinearImpl (ack 5 (H + 99)) := containsSpecialLinearAck_2.mono (ack_mono_right 5 (by omega))
  have hh : ∀ h', h' ≤ H → h' ≤ ack 5 (H + 99) := fun h' h => by
    have := lt_ack_right 5 (H + 99); omega
  refine ⟨hz.mono ((Nat.self_le_factorial _).trans ((Nat.le_add_right _ 999).trans (lt_ack_right 5 _).le)),
    fun h' hh' => ⟨?_, ?_, ?_⟩⟩
  · show ack 5 ((ack 5 (h' + 99)).factorial + 999) ≤ _
    exact ack_mono_right 5 (Nat.add_le_add_right (Nat.factorial_le (ack_mono_right 5 (by omega))) 999)
  · have h1 := hh h' hh'
    refine finitePlaceEqFinrank hz ?_
    unfold SiegelModularVarieties.N.polynomialIdentity
    repeat' first | exact Le.subInProof_2 h1 | (apply Le.mvPolynomialOfNat; decide) | apply Le.add | apply Le.mul | apply Le.pow
  · exact finitePlaceEqFinrank hz (Le.mul Le.ackBound (Le.subInProof_2 (hh h' hh')))

theorem ackBound_44 (g : ℕ) :
    E 99 (ack 5 ((ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 999)) ≤ ack 6 (g + 9) := by
  have hG : ContainsSpecialLinearImpl (ack 6 g) := containsSpecialLinearAck_2.mono (by rw [← ack_succ_zero 5]; exact ack_mono_right 6 (Nat.zero_le g))
  have hg : g ≤ ack 6 g := (lt_ack_right 6 g).le
  have s1 : 32 * (g + 1) ^ 2 + 99 ≤ ack 6 (g + 1 + 1) := by
    rw [← ackIdentity_8, ← ackIdentity_8]
    refine centerInvariant hG ?_
    repeat' first | exact Le.subInProof_2 hg | (apply Le.mvPolynomialOfNat; decide) | apply Le.add | apply Le.mul | apply Le.pow
  have s2 : ack 5 (32 * (g + 1) ^ 2 + 99) ≤ ack 6 (g + 1 + 1 + 1) :=
    (ack_mono_right 5 s1).trans (ackIdentity_8 _).le
  have hz : ContainsSpecialLinearImpl (ack 5 (32 * (g + 1) ^ 2 + 99)) := containsSpecialLinearAck_2.mono (ack_mono_right 5 (by omega))
  have s3Impl : (ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 1197 ≤ ack 6 (g + 1 + 1 + 1 + 1 + 1) := by
    rw [← ackIdentity_8, ← ackIdentity_8]
    exact centerInvariant (hz.mono s2) (Le.add (Le.primrecGtFactorial (Le.subInProof_2 s2)) Le.ackBound)
  calc E 99 _ ≤ ack 5 ((ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 999 + 2 * 99) := ackBound_12 le_rfl 99
    _ ≤ ack 5 (ack 6 (g + 1 + 1 + 1 + 1 + 1)) := ack_mono_right 5 (by omega)
    _ = ack 6 (g + 1 + 1 + 1 + 1 + 1 + 1) := ackIdentity_8 _
    _ ≤ ack 6 (g + 9) := ack_mono_right 6 (by omega)

theorem boundBound_2 (g : ℕ) : ∃ R, Sc (32 * (g + 1) ^ 2) R ∧ ∀ d, 0 < d → finrankEqSubmodule 99 R d ≤ bound g d := by
  refine ⟨_, ackFactorial _, fun d hd => ?_⟩
  unfold finrankEqSubmodule bound
  have hA : ContainsSpecialLinearImpl (ack 6 (g + 9)) := containsSpecialLinearAck_2.mono (by rw [← ack_succ_zero 5]; exact ack_mono_right 6 (Nat.zero_le _))
  have hd2Impl : d + 2 ≤ ack 6 (g + 9) * d := by unfold ContainsSpecialLinearImpl at hA; nlinarith
  exact (Nat.pow_le_pow_left hd2Impl _).trans (Nat.pow_le_pow_right (Nat.mul_pos (ack_pos 6 _) hd) (ackBound_44 g))

end TorsionPoints.P.PrimrecPrimrecRelCondition_2

theorem TorsionPoints.P.ackBound : TorsionPoints.PrimrecPrimrecRelCondition_2 :=
  ⟨fun _ _ _ _ _ _ hR hac hbc hX => TorsionPoints.P.PrimrecPrimrecRelCondition_2.unfoldMaxLe hR hac hbc hX,
    fun a R X hR => TorsionPoints.P.PrimrecPrimrecRelCondition_2.lieSubalgebraLeCard a R X hR, TorsionPoints.P.PrimrecPrimrecRelCondition_2.boundBound_2⟩
