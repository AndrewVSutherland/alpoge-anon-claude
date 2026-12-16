import P.AbcPolynomialMethod.NumberFieldAbcTriples.ValuationIdentityShiftCondition

namespace ExplicitBounds.CurveHeights
open Arithmetic
open _root_.ExplicitBounds.CurvesImpl

private theorem powBoundInProof_691 {a N d u : ℕ} (ha : a ≤ u) (hN : N ≤ u) (hd : d ≤ u)
    (hu : 1 ≤ u) :
    factorialBlockSize a N d ≤ 15 ^ 40 * u ^ 40 := by
  have P : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h => Nat.pow_le_pow_right (by omega) h
  have O : ∀ k : ℕ, 1 ≤ u ^ k := fun k => Nat.one_le_pow _ _ (by omega)
  have L : ∀ k : ℕ, k ≠ 0 → u ≤ u ^ k := fun k hk => Nat.le_self_pow hk u
  have hAN : a * N ≤ u ^ 2 := by rw [sq]; exact Nat.mul_le_mul ha hN
  have hu2 : u ≤ u ^ 2 := L 2 (by norm_num)
  have hR : CurvesImpl.factorialInProof_14 a N d ≤ 24 * u ^ 4 :=
    calc CurvesImpl.factorialInProof_14 a N d = 2 * (N + 1) ^ 2 * (a * N + N + 1) := rfl
      _ ≤ 2 * (2 * u) ^ 2 * (3 * u ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          (by linarith [O 2])
      _ = 24 * u ^ 4 := by ring
  have hQ : N * (a * (N - 1)) ≤ u ^ 3 :=
    calc N * (a * (N - 1)) ≤ u * (u * u) := Nat.mul_le_mul hN (Nat.mul_le_mul ha (by omega))
      _ = u ^ 3 := by ring
  have submoduleFrame_2 : CurvesImpl.arithmeticInProof_77 a N d ≤ 2 * u ^ 3 :=
    calc CurvesImpl.arithmeticInProof_77 a N d = d + N * (a * (N - 1)) := rfl
      _ ≤ 2 * u ^ 3 := by linarith [L 3 (by norm_num)]
  have hMLeZ : CurvesImpl.arithmeticInProof_73 a N d ≤ 15 * u ^ 5 :=
    calc CurvesImpl.arithmeticInProof_73 a N d = (a * N + 2) * (CurvesImpl.arithmeticInProof_77 a N d + d + 2) := rfl
      _ ≤ (3 * u ^ 2) * (5 * u ^ 3) :=
        Nat.mul_le_mul (by linarith [O 2]) (by linarith [L 3 (by norm_num), O 3])
      _ = 15 * u ^ 5 := by ring
  have hMC : CurvesImpl.arithmeticInProof_33 CurvesImpl.factorialInProof_14 a N d ≤ 426 * u ^ 9 :=
    calc CurvesImpl.arithmeticInProof_33 CurvesImpl.factorialInProof_14 a N d
        = CurvesImpl.factorialInProof_14 a N d * (1 + N + CurvesImpl.arithmeticInProof_73 a N d) + 1 +
            CurvesImpl.arithmeticInProof_77 a N d + CurvesImpl.arithmeticInProof_73 a N d := rfl
      _ ≤ 24 * u ^ 4 * (17 * u ^ 5) + u ^ 9 + 2 * u ^ 9 + 15 * u ^ 9 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul hR (by linarith [O 5, L 5 (by norm_num)])) (O 9))
          (by linarith [P 3 9 (by norm_num)])) (by linarith [P 5 9 (by norm_num)])
      _ = 426 * u ^ 9 := by ring
  have hIP : CurvesImpl.arithmeticInProof_37 a N d ≤ 6400 * u ^ 6 :=
    calc CurvesImpl.arithmeticInProof_37 a N d = 100 * (a * N + d + 2) ^ 3 := rfl
      _ ≤ 100 * (4 * u ^ 2) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by linarith [O 2]) _)
      _ = 6400 * u ^ 6 := by ring
  have hcomapImpl : CurvesImpl.arithmeticInProof_44 (CurvesImpl.arithmeticInProof_33 CurvesImpl.factorialInProof_14)
      CurvesImpl.arithmeticInProof_37 a N d ≤ 2733226 * u ^ 15 :=
    calc CurvesImpl.arithmeticInProof_44 (CurvesImpl.arithmeticInProof_33 CurvesImpl.factorialInProof_14)
          CurvesImpl.arithmeticInProof_37 a N d
        = CurvesImpl.arithmeticInProof_33 CurvesImpl.factorialInProof_14 a N d +
          CurvesImpl.arithmeticInProof_37 a N d *
            (CurvesImpl.arithmeticInProof_33 CurvesImpl.factorialInProof_14 a N d + 1) := rfl
      _ ≤ 426 * u ^ 15 + 6400 * u ^ 6 * (427 * u ^ 9) :=
        Nat.add_le_add (by linarith [P 9 15 (by norm_num)]) (Nat.mul_le_mul hIP (by linarith [O 9]))
      _ = 2733226 * u ^ 15 := by ring
  have extInProof_4 : CurvesImpl.arithmeticInProof_74 a N ≤ 2 * u ^ 3 :=
    calc CurvesImpl.arithmeticInProof_74 a N = N * (a * N - 1) + N * (a * (N - 1)) := rfl
      _ ≤ u * u ^ 2 + u ^ 3 := Nat.add_le_add (Nat.mul_le_mul hN (le_trans (Nat.sub_le _ _) hAN)) hQ
      _ = 2 * u ^ 3 := by ring
  have hRA : CurvesImpl.factorialInProof_14 a N d * (a * N + N + a + 6) ≤ 216 * u ^ 6 :=
    calc CurvesImpl.factorialInProof_14 a N d * (a * N + N + a + 6) ≤ 24 * u ^ 4 * (9 * u ^ 2) :=
        Nat.mul_le_mul hR (by linarith [O 2])
      _ = 216 * u ^ 6 := by ring
  have inclInProof_2 : CurvesImpl.arithmeticInProof_38 CurvesImpl.factorialInProof_14 a N d ≤ 1338 * u ^ 10 :=
    calc CurvesImpl.arithmeticInProof_38 CurvesImpl.factorialInProof_14 a N d
        = d * (2 * CurvesImpl.arithmeticInProof_74 a N + 2) *
          (CurvesImpl.factorialInProof_14 a N d * (a * N + N + a + 6) +
            2 * CurvesImpl.arithmeticInProof_74 a N + 3) := rfl
      _ ≤ u * (6 * u ^ 3) * (223 * u ^ 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul hd (by linarith [O 3]))
          (by linarith [P 3 6 (by norm_num), O 6])
      _ = 1338 * u ^ 10 := by ring
  have injectiveAlgebraMap_27 : explicitBounds_52 a N ≤ 11 * u ^ 3 :=
    calc explicitBounds_52 a N = (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1) := rfl
      _ ≤ u * (2 * u ^ 2) + (3 * u) * (3 * u ^ 2) :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) (by linarith [O 2]))
          (Nat.mul_le_mul (by omega) (by linarith [O 2]))
      _ = 11 * u ^ 3 := by ring
  have hSC : explicitBounds_58 a N ≤ 4 * u ^ 3 :=
    calc explicitBounds_58 a N = (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1) := rfl
      _ ≤ u * (2 * u ^ 2) + u * (2 * u ^ 2) :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) (by linarith [O 2]))
          (Nat.mul_le_mul (by omega) (by linarith [O 2]))
      _ = 4 * u ^ 3 := by ring
  have hIS : CurvesImpl.arithmeticInProof_36 a N ≤ 65536 * u ^ 14 :=
    calc CurvesImpl.arithmeticInProof_36 a N = 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 := rfl
      _ ≤ 64 * (2 * u) ^ 6 * (2 * u ^ 2) ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left (by linarith [O 2]) _)
      _ = 65536 * u ^ 14 := by ring
  have coefficientNormInProof : (3 * N + 1) * (3 * a * N + 1) ≤ 16 * u ^ 3 :=
    calc (3 * N + 1) * (3 * a * N + 1) ≤ (4 * u) * (4 * u ^ 2) :=
        Nat.mul_le_mul (by omega) (by linarith [O 2])
      _ = 16 * u ^ 3 := by ring
  have hT2Impl : (2 * N + 1) * (2 * a * N + 1) ≤ 9 * u ^ 3 :=
    calc (2 * N + 1) * (2 * a * N + 1) ≤ (3 * u) * (3 * u ^ 2) :=
        Nat.mul_le_mul (by omega) (by linarith [O 2])
      _ = 9 * u ^ 3 := by ring
  have hCIImpl : CurvesImpl.arithmeticInProof_31 a N d ≤ 2622458 * u ^ 18 :=
    calc CurvesImpl.arithmeticInProof_31 a N d
        = d * ((3 * N + 1) * (3 * a * N + 1) + explicitBounds_52 a N) *
            (CurvesImpl.arithmeticInProof_36 a N + (3 * N + 1) * (3 * a * N + 1) + explicitBounds_52 a N + 3) +
          d * ((2 * N + 1) * (2 * a * N + 1) + explicitBounds_58 a N) *
            (CurvesImpl.arithmeticInProof_36 a N + (2 * N + 1) * (2 * a * N + 1) +
              explicitBounds_58 a N + 3) := rfl
      _ ≤ u * (27 * u ^ 3) * (65566 * u ^ 14) + u * (13 * u ^ 3) * (65552 * u ^ 14) :=
        Nat.add_le_add
          (Nat.mul_le_mul (Nat.mul_le_mul hd (by linarith))
            (by linarith [P 3 14 (by norm_num), O 14]))
          (Nat.mul_le_mul (Nat.mul_le_mul hd (by linarith))
            (by linarith [P 3 14 (by norm_num), O 14]))
      _ = 2622458 * u ^ 18 := by ring
  have hC3 : CurvesImpl.arithmeticInProof_26 (CurvesImpl.arithmeticInProof_38 CurvesImpl.factorialInProof_14) CurvesImpl.arithmeticInProof_31 a N d ≤
      2623796 * u ^ 18 :=
    calc CurvesImpl.arithmeticInProof_26 (CurvesImpl.arithmeticInProof_38 CurvesImpl.factorialInProof_14) CurvesImpl.arithmeticInProof_31 a N d
        = CurvesImpl.arithmeticInProof_38 CurvesImpl.factorialInProof_14 a N d + CurvesImpl.arithmeticInProof_31 a N d := rfl
      _ ≤ 2623796 * u ^ 18 := by linarith [P 10 18 (by norm_num)]
  have commuteInProof_56 : CurvesImpl.factorialInProof_14 a N d * (N + 1) ≤ 48 * u ^ 5 :=
    calc CurvesImpl.factorialInProof_14 a N d * (N + 1) ≤ 24 * u ^ 4 * (2 * u) :=
        Nat.mul_le_mul hR (by omega)
      _ = 48 * u ^ 5 := by ring
  have submoduleMatrix_28 : CurvesImpl.arithmeticAbelianHeights_9 CurvesImpl.factorialInProof_14 a N d ≤ 101 * u ^ 6 :=
    calc CurvesImpl.arithmeticAbelianHeights_9 CurvesImpl.factorialInProof_14 a N d
        = d * (1 + 4 * (N * (a * (N - 1))) + 2 * (CurvesImpl.factorialInProof_14 a N d * (N + 1))) := rfl
      _ ≤ u * (101 * u ^ 5) :=
        Nat.mul_le_mul hd (by linarith [P 3 5 (by norm_num), O 5])
      _ = 101 * u ^ 6 := by ring
  have inlInr : CurvesImpl.explicitBoundsCurves a N ≤ 26 * u ^ 5 :=
    calc CurvesImpl.explicitBoundsCurves a N = 8 * a * N ^ 2 * (a * N + 2) + 2 * a * (N - 1) := rfl
      _ ≤ 8 * u * u ^ 2 * (3 * u ^ 2) + 2 * u * u :=
        Nat.add_le_add
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.pow_le_pow_left hN _))
            (by linarith [O 2]))
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (by omega))
      _ ≤ 26 * u ^ 5 := by linarith [P 2 5 (by norm_num)]
  calc factorialBlockSize a N d
      = (CurvesImpl.arithmeticInProof_44 (CurvesImpl.arithmeticInProof_33 CurvesImpl.factorialInProof_14)
          CurvesImpl.arithmeticInProof_37 a N d + 1) *
          (CurvesImpl.arithmeticInProof_26 (CurvesImpl.arithmeticInProof_38 CurvesImpl.factorialInProof_14) CurvesImpl.arithmeticInProof_31 a N d +
            CurvesImpl.arithmeticAbelianHeights_9 CurvesImpl.factorialInProof_14 a N d + 1) *
          (4 * CurvesImpl.explicitBoundsCurves a N + 4) := rfl
    _ ≤ 2733227 * u ^ 15 * (2623898 * u ^ 18) * (108 * u ^ 5) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by linarith [O 15])
          (by linarith [P 6 18 (by norm_num), O 18]))
        (by linarith [O 5])
    _ = 2733227 * 2623898 * 108 * u ^ 38 := by ring
    _ ≤ 15 ^ 40 * u ^ 40 := Nat.mul_le_mul (by norm_num) (P 38 40 (by norm_num))

theorem haMulLeMul : ValuationIdentityShiftCondition := by
  intro a N d ha hN hd
  have ha' : a ≤ a * N * d :=
    calc a = a * 1 * 1 := by ring
      _ ≤ a * N * d := Nat.mul_le_mul (Nat.mul_le_mul_left a (by omega)) hd
  have hN' : N ≤ a * N * d :=
    calc N = 1 * N * 1 := by ring
      _ ≤ a * N * d := Nat.mul_le_mul (Nat.mul_le_mul_right N ha) hd
  have hd' : d ≤ a * N * d :=
    calc d = 1 * 1 * d := by ring
      _ ≤ a * N * d := Nat.mul_le_mul_right d (Nat.mul_le_mul ha (by omega))
  calc factorialBlockSize a N d ≤ 15 ^ 40 * (a * N * d) ^ 40 := powBoundInProof_691 ha' hN' hd' (by omega)
    _ = (15 * a * N * d) ^ 40 := by ring

end ExplicitBounds.CurveHeights
