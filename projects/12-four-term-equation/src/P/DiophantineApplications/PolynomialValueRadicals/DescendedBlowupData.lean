module
public import P.DiophantineApplications.PolynomialValueRadicals.Corollaries9
public import P.DiophantineApplications.PolynomialValueRadicals.Factorial
public import P.DiophantineApplications.PolynomialValueRadicals.Corollaries11
public import P.DiophantineApplications.PolynomialValueRadicals.Corollaries
public import P.DiophantineApplications.PolynomialValueRadicals.CNePolynomial
public import P.DiophantineApplications.PolynomialValueRadicals.NegNeZeroOneNeZero

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def descendedBlowupData (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (corollariesInProof_95 s.1, corollariesInProof_100 s.1 s.2.1, s.1 * (s.2.2 + 1))

def maxDescendedBlowupData_2 : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => corollariesInProof_91 s.1 s.2.1 s.2.2
  | k + 1, s => max (corollariesInProof_91 s.1 s.2.1 s.2.2) (maxDescendedBlowupData_2 k (descendedBlowupData s))

def maxDescendedBlowupData : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => corollariesInProof_36 s.1 s.2.1 s.2.2
  | k + 1, s => max (corollariesInProof_36 s.1 s.2.1 s.2.2)
      (maxDescendedBlowupData k (descendedBlowupData s) + corollariesInProof_102 (corollariesInProof_95 s.1) (corollariesInProof_100 s.1 s.2.1) +
        factorialInProof_8 (corollariesInProof_95 s.1) (corollariesInProof_100 s.1 s.2.1 + s.2.1))

private theorem oneDivLeOneDivOfLe {f : ℚ[X]} (hf : f.Separable) (h0 : aevalNcard f = 0)
    {s : ℕ × ℕ × ℕ} (hs : PolynomialCondition_2 f s.1 s.2.1) (D : ℕ) (hD : corollariesInProof_91 s.1 s.2.1 s.2.2 ≤ D)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : LogarithmicRadicalCondition_2 F (1 / ((D : ℝ) + 1)) B) :
    AevalNatDegreeCondition F f (1 / ((s.2.2 : ℝ) + 1)) (B + corollariesInProof_36 s.1 s.2.1 s.2.2) := by
  obtain ⟨c, l, hc, rfl, hle, hl⟩ := cNePolynomial_3 hf h0 hs
  refine polynomialMembership_7 hc hle hl hs s.2.2 F B (logarithmicRadicalMulNegOfPosOfNeg (by positivity) ?_ hB)
  have : (corollariesInProof_91 s.1 s.2.1 s.2.2 : ℝ) ≤ D := by exact_mod_cast hD
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem leZeroLeRfl (k : ℕ) (s : ℕ × ℕ × ℕ) (f : ℚ[X]) (hf : f.Separable)
    (hk : aevalNcard f ≤ k) (hs : PolynomialCondition_2 f s.1 s.2.1) (F : Type) [Field F] [NumberField F] (B : ℝ)
    (hB : LogarithmicRadicalCondition_2 F (1 / ((maxDescendedBlowupData_2 k s : ℝ) + 1)) B) :
    AevalNatDegreeCondition F f (1 / ((s.2.2 : ℝ) + 1)) (B + maxDescendedBlowupData k s) := by
  induction k generalizing s f with
  | zero => exact oneDivLeOneDivOfLe hf (Nat.le_zero.mp hk) hs _ le_rfl F B hB
  | succ k ih =>
    obtain ⟨e, H, n⟩ := s
    simp only at hs hB ⊢
    have hAlgebraMapEqPolynomial_2 : corollariesInProof_36 e H n ≤ maxDescendedBlowupData (k + 1) (e, H, n) := le_max_left _ _
    have hDescendedBlowupData : maxDescendedBlowupData k (descendedBlowupData (e, H, n)) + corollariesInProof_102 (corollariesInProof_95 e) (corollariesInProof_100 e H) +
        factorialInProof_8 (corollariesInProof_95 e) (corollariesInProof_100 e H + H) ≤ maxDescendedBlowupData (k + 1) (e, H, n) := le_max_right _ _
    have hAddEqLeMaxLeft_2 : corollariesInProof_91 e H n ≤ maxDescendedBlowupData_2 (k + 1) (e, H, n) := le_max_left _ _
    have hDescendedBlowupDataEqLeMaxRight : maxDescendedBlowupData_2 k (descendedBlowupData (e, H, n)) ≤ maxDescendedBlowupData_2 (k + 1) (e, H, n) := le_max_right _ _
    rcases Nat.eq_zero_or_pos (aevalNcard f) with h0 | hpos
    · refine corollariesInProof_318 ?_ (oneDivLeOneDivOfLe (s := (e, H, n)) hf h0 hs _ hAddEqLeMaxLeft_2 F B hB)
      have : (corollariesInProof_36 e H n : ℝ) ≤ maxDescendedBlowupData (k + 1) (e, H, n) := by exact_mod_cast hAlgebraMapEqPolynomial_2
      simp only at this ⊢
      linarith
    obtain ⟨p, g, G, hp1, hpf, hg, hlt, hcomp, hG0Impl, hN, hfG, hps, hgs, hMvPolynomialEqZero⟩ := natDegreeEqDerivative hf hpos hs
    have hH : 1 ≤ H := by obtain ⟨m, hm0, hCastRingHomNeMapZero, -⟩ := hs; omega
    have expInProof_149 : 1 ≤ corollariesInProof_100 e H := hH.trans (hBoundInProof e H)
    have hfe : f.natDegree ≤ e := by
      obtain ⟨m, hm0, -, mulRightInProof, -⟩ := hs
      rwa [natDegree_C_mul (by exact_mod_cast hm0.ne')] at mulRightInProof
    have hd : p.natDegree ≤ e := (natDegree_le_of_dvd hpf hf.ne_zero).trans hfe
    have hBg : LogarithmicRadicalCondition_2 F (1 / ((maxDescendedBlowupData_2 k (descendedBlowupData (e, H, n)) : ℝ) + 1)) B := by
      refine logarithmicRadicalMulNegOfPosOfNeg (by positivity) (one_div_le_one_div_of_le (by positivity) ?_) hB
      have : (maxDescendedBlowupData_2 k (descendedBlowupData (e, H, n)) : ℝ) ≤ maxDescendedBlowupData_2 (k + 1) (e, H, n) := by
        exact_mod_cast hDescendedBlowupDataEqLeMaxRight
      linarith
    have hlg := ih (descendedBlowupData (e, H, n)) g hg (by omega) (hgs.polynomialCondition expInProof_149) hBg
    have hε : 1 / (((descendedBlowupData (e, H, n)).2.2 : ℝ) + 1) ≤ (1 / ((n : ℝ) + 1)) / p.natDegree := by
      have hd' : (p.natDegree : ℝ) ≤ e := by exact_mod_cast hd
      have hd1Impl : (1 : ℝ) ≤ p.natDegree := by exact_mod_cast hp1
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
      simp only [descendedBlowupData]
      push_cast
      nlinarith
    have hSubMemPow : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hLogIdentity_396 : -log 2 ≤ B := negNeZeroOneNeZero F _ B (by positivity) hB
    have hPowLeG_3 := expSym_23 hp1 hcomp hG0Impl hN hps hgs hMvPolynomialEqZero (by positivity) (Nat.cast_nonneg _) F B hLogIdentity_396
      (mulLeMulOfNonnegRightValueNonneg hε hlg)
    have hGLeMul_2 : PolynomialCondition_2 G (corollariesInProof_95 e) (corollariesInProof_100 e H + H) := (hMvPolynomialEqZero.polynomialCondition expInProof_149).mono le_rfl (by omega)
    have hfq : PolynomialCondition_2 f (corollariesInProof_95 e) (corollariesInProof_100 e H + H) := hs.mono (eBound_8 e) (by omega)
    have canonicalHeights_8 := factorialInProof_138 hG0Impl hfG hGLeMul_2 hfq (by positivity) hSubMemPow F _
      (by have : (0 : ℝ) ≤ (maxDescendedBlowupData k (descendedBlowupData (e, H, n)) : ℝ) + corollariesInProof_102 (corollariesInProof_95 e) (corollariesInProof_100 e H) :=
            by positivity
          linarith) hPowLeG_3
    refine corollariesInProof_318 ?_ canonicalHeights_8
    have : ((maxDescendedBlowupData k (descendedBlowupData (e, H, n)) + corollariesInProof_102 (corollariesInProof_95 e) (corollariesInProof_100 e H) +
        factorialInProof_8 (corollariesInProof_95 e) (corollariesInProof_100 e H + H) : ℕ) : ℝ) ≤ maxDescendedBlowupData (k + 1) (e, H, n) := by
      exact_mod_cast hDescendedBlowupData
    push_cast at this
    linarith

end Corollaries
