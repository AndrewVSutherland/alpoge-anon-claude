import P.NumberFieldHouses.IntegralPointsAllDegrees.DistLeMatrix
import P.NumberFieldHouses.IntegralPointsAllDegrees.PolynomialNatDegree
import P.NumberFieldHouses.IntegralPointsAllDegrees.Range
import P.NumberFieldHouses.PlaneModels.ExplicitConstantsForm

namespace Arithmetic.IntegralPoints.AllDegrees
open AllDegreesForm PlaneModel
open D (primeWittVector_2 algebraMapNeZero submoduleInProof_26)

theorem factorialBound_31 {a N s : ℕ} (hs : a + N + 2 = s) (h : 16 ≤ s) : primeWittVector_2 a N ≤ s ^ 8 ∧ polynomialNatDegree a N + 1 ≤ s ^ 15 ∧
    arithmeticAbelianHeights_9 a N + 1 ≤ s ^ 10 ∧ arithmeticInProof_26 a N + factorialInProof_76 a N + 1 ≤ s ^ 25 := by
  have ha : a ≤ s := by omega
  have hN : N + 1 ≤ s := by omega
  have hN' : N ≤ s := by omega
  have up : ∀ {i j : ℕ}, i ≤ j → s ^ i ≤ s ^ j := Nat.pow_le_pow_right (by omega)
  have one : ∀ i j, i + 1 = j → 16 * s ^ i ≤ s ^ j := fun i j e => by
    rw [← e, pow_succ']; exact Nat.mul_le_mul_right _ h
  have p0 : ∀ i, 1 ≤ s ^ i := fun i => Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : primeWittVector_2 a N ≤ 8 * s * s ^ 2 * (s * s + 2) + 2 * s * s + 100 * s ^ 2 * s ^ 4 + 5 := by
      unfold primeWittVector_2 algebraMapNeZero submoduleInProof_26
      gcongr
      omega
    have e : 8 * s * s ^ 2 * (s * s + 2) + 2 * s * s + 100 * s ^ 2 * s ^ 4 + 5 =
      8 * s ^ 5 + 16 * s ^ 3 + 2 * s ^ 2 + 100 * s ^ 6 + 5 := by ring
    have := @up 5 6 (by omega); have := @up 3 6 (by omega); have := @up 2 6 (by omega)
    have := one 6 7 rfl; have := one 7 8 rfl; have := p0 6
    omega
  · have h1 : polynomialNatDegree a N ≤ (2 * s ^ 2 * (s * s + s) + 1) * (64 * s ^ 8) := by
      unfold polynomialNatDegree factorialInProof_39
      rw [hs, add_assoc (a * N)]
      gcongr
    have e : (2 * s ^ 2 * (s * s + s) + 1) * (64 * s ^ 8) = 128 * s ^ 12 + 128 * s ^ 11 + 64 * s ^ 8 := by ring
    have := @up 11 12 (by omega); have := @up 8 12 (by omega)
    have := one 12 13 rfl; have := one 13 14 rfl; have := one 14 15 rfl; have := p0 12
    omega
  · unfold arithmeticAbelianHeights_9
    rw [hs]
    have := one 8 9 rfl; have := one 9 10 rfl; have := p0 8
    omega
  · unfold arithmeticInProof_26 arithmeticVariants_9 factorialInProof_8 factorialInProof_76
    rw [hs]
    have := @up 16 24 (by omega); have := one 24 25 rfl; have := p0 24
    omega

theorem sqrtLeExp {δ N B g : ℕ} (hδ : 2 ≤ δ) (hN : N ≤ δ) (hB : B ≤ primeWittVector_2 (28 * δ ^ 9) N ^ g) :
    rangeInProof_3 polynomialNatDegree arithmeticAbelianHeights_9 arithmeticInProof_26 factorialInProof_76 (fun _ => B) (28 * δ ^ 9) N ≤ δ ^ (14 * (59 + 8 * g)) := by
  have h9Impl : 2 ^ 8 * δ ≤ δ ^ 9 := by rw [pow_succ δ 8]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hδ 8)
  have depCondition_6 : 2 ^ 5 * δ ^ 9 ≤ δ ^ 14 := by
    rw [show δ ^ 14 = δ ^ 5 * δ ^ 9 by ring]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hδ 5)
  obtain ⟨s, hs⟩ : ∃ s, 28 * δ ^ 9 + N + 2 = s := ⟨_, rfl⟩
  have expInProof_148 : 16 ≤ s := by omega
  obtain ⟨c1, c2, c3Impl, ofNatCond⟩ := factorialBound_31 hs expInProof_148
  have ofNatCond_2 : B + 1 ≤ 2 * (s ^ 8) ^ g := by
    have := hB.trans (Nat.pow_le_pow_left c1 g)
    have : 1 ≤ (s ^ 8) ^ g := Nat.one_le_pow _ _ (by positivity)
    omega
  calc _ ≤ 8 * s ^ 8 * s ^ 15 * s ^ 10 * s ^ 25 * (2 * (s ^ 8) ^ g) := by unfold rangeInProof_3; gcongr
    _ = 16 * s ^ (58 + 8 * g) := by ring
    _ ≤ s * s ^ (58 + 8 * g) := Nat.mul_le_mul_right _ expInProof_148
    _ = s ^ (59 + 8 * g) := by ring
    _ ≤ (δ ^ 14) ^ (59 + 8 * g) := Nat.pow_le_pow_left (by omega) _
    _ = _ := (pow_mul _ _ _).symm

theorem powLeLog_10 {x H T D t h C : ℝ} {e e' : ℕ} (hx : 2 ≤ x) (hH : 0 ≤ H) (hT : 1 ≤ T) (hC₀ : 0 ≤ C) (hC : C ≤ x ^ e)
    (he : e + 434 ≤ e') (hD : D ≤ (x + 2) ^ 210 * (H + T)) (ht : t ≤ C * (D + T))
    (hh : h ≤ (x + 2) ^ 6 * (H + 1 + t)) : h ≤ x ^ e' * (H + T) := by
  have h1 : 1 ≤ x := by linarith
  have h2 : x + 2 ≤ x ^ 2 := by nlinarith
  have a1 := pow_le_pow_left₀ (by linarith) h2 210
  have a2 := pow_le_pow_left₀ (by linarith) h2 6
  have a3 : 1 ≤ (x ^ 2) ^ 210 := one_le_pow₀ (one_le_pow₀ h1)
  have a4Impl : 1 ≤ x ^ e := one_le_pow₀ h1
  have ackBound_2 : x ^ (e + 434) = x ^ 2 * ((x ^ 2) ^ 6 * (x ^ e * (x ^ 2) ^ 210)) := by ring
  have ackBound_3 : 0 ≤ (x + 2) ^ 6 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 he) (by linarith))
  rw [ackBound_2]
  generalize (x ^ 2) ^ 210 = c at *
  generalize (x + 2) ^ 210 = c' at *
  generalize (x ^ 2) ^ 6 = a at *
  generalize (x + 2) ^ 6 = a' at *
  generalize x ^ e = y at *
  have b0Impl : H + T ≤ c * (H + T) := le_mul_of_one_le_left (by linarith) a3
  have b1Impl : D + T ≤ 2 * (c * (H + T)) := by linarith [mul_le_mul_of_nonneg_right a1 (show 0 ≤ H + T by linarith)]
  have b2Impl : t ≤ y * (2 * (c * (H + T))) :=
    ht.trans ((mul_le_mul_of_nonneg_left b1Impl hC₀).trans (mul_le_mul_of_nonneg_right hC (by linarith)))
  have b3Impl : c * (H + T) ≤ y * (c * (H + T)) := le_mul_of_one_le_left (by linarith) a4Impl
  have b4Impl : h ≤ a * (3 * (y * (c * (H + T)))) :=
    hh.trans ((mul_le_mul_of_nonneg_left (by linarith) ackBound_3).trans (mul_le_mul_of_nonneg_right a2 (by linarith)))
  have pointSubmoduleLePow := mul_le_mul_of_nonneg_right (show 3 ≤ x ^ 2 by linarith)
    (show 0 ≤ a * (y * (c * (H + T))) from mul_nonneg (by linarith) (by linarith))
  linarith

theorem logBound_6 {g g' : ℕ} (h : 14 + g = g') : 14 * (59 + 8 * 2 ^ g) + 434 ≤ 2 ^ g' := by
  have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  rw [← h, pow_add]
  omega

theorem mordell_2 (hC : NumberFieldMvPolynomialCondition_16) : Mordell := by
  intro δ K _ _ i G H hdegImpl hAddBound_17 hH P hP j
  obtain ⟨N, hN, G', α, β, lam, hdata, hDenLeH, hpts⟩ := planeModelValue supportCoeff_15 hoverSubmodule
    (unfoldHderivLift valuationSubringAlgebraicNumbers abelianSetting_2 (hRPolynomial abelianSetting_2) hoverSubmodule aevalDistinct_3) valueAlgebraMap
    polynomialMvPolynomial_5 finiteDimensionalAlgebraicNumbers δ K i G H hdegImpl hAddBound_17 hH
  obtain ⟨B, hB, hcalc⟩ := hC _ (D.leAddLeftLe (28 * δ ^ 9) N)
  have hδ : 2 ≤ δ := hdata.N2.trans hN
  have hx : (2 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hH0 : 0 ≤ H := (D.PairFilterLogUpdateCommData.abcStatementNonneg_3 _).trans (hH 0)
  have hT := oneBound_11.trans (fieldTermBound K)
  have hfe : ((δ : ℝ) + 2) ^ 210 * (H + cfInProof_2 K) ≤ ((δ : ℝ) + 2) ^ 210 * (H + fieldTerm K) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (fieldTermBound K))
      (pow_nonneg (add_nonneg (Nat.cast_nonneg δ) zero_le_two) _)
  have hb := (Nat.cast_le (α := ℝ)).2 (sqrtLeExp hδ hN hB)
  have he : 14 * (59 + 8 * 2 ^ 406) + 434 ≤ 2 ^ 420 := logBound_6 rfl
  clear hB
  generalize 14 * (59 + 8 * 2 ^ 406) = e at hb he
  generalize 2 ^ 420 = e' at he ⊢
  rw [Nat.cast_pow] at hb
  rcases hpts P hP j with h | ⟨s, t, hst, h⟩
  · exact powLeLog_10 (C := 1) (t := AbcStatement.ht (P j)) hx hH0 hT zero_le_one (one_le_pow₀ (by linarith)) he (h.trans hfe)
      (by linarith) (le_trans (by linarith) (le_mul_of_one_le_left
        (by linarith [D.PairFilterLogUpdateCommData.abcStatementNonneg_3 (P j)]) (one_le_pow₀ (by linarith))))
  · exact powLeLog_10 hx hH0 hT (Nat.cast_nonneg _) hb he (hDenLeH.trans hfe)
      (distLeMatrix_13 lamFinrank existsNontrivialNotNontrivialIff lamCondition_6 factorialInProof_125 D.submoduleMono_2 (hcalc K) hdata hst) h

end Arithmetic.IntegralPoints.AllDegrees
