import P.AbcPolynomialMethod.AbcOverRationals.TripleLogb
import P.AbcPolynomialMethod.NullSpaceVanishing.DepTotalDegree
import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTupleCondition
import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant
import P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition
import P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector
import P.AbcPolynomialMethod.NullSpaceVanishing.Bottom
import P.AbcPolynomialMethod.NullSpaceVanishing.DepHJ
import P.AbcPolynomialMethod.NullSpaceVanishing.OneLePow
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.EvalEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import P.AbcPolynomialMethod.NullSpaceVanishing.TwoFamGenSymData
import P.AbcPolynomialMethod.NullSpaceVanishing.IteratedPreimage
import P.AbcPolynomialMethod.NullSpaceVanishing.ConstantSizeCUnfold
import P.NumberFieldHouses.IdealNormBounds.ConstantSizeC
import P.AbcPolynomialMethod.NullSpaceVanishing.MvPolynomialCastRingHom
import P.AbcPolynomialMethod.TowerConstants.SubgroupElim
import P.AbcPolynomialMethod.AbcStatements.Tower
import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg
import P.GaussianGeometryExistence.Diophantine.BinaryGaussianModel
import P.AbcPolynomialMethod.GeneralPosition.DepDepIdentity
import P.AbcPolynomialMethod.GeneralPosition.DepEx
import P.AbcPolynomialMethod.GeneralPosition.TightDep
import P.RationalPointApproximation.Ultralimits.DepFrames
import P.AbcPolynomialMethod.NullSpaceVanishing.CoeffIdentity
import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTuple
import P.AbcPolynomialMethod.NullSpaceVanishing.HkOneLeCast
import P.NumberFieldHouses.IdealNormBounds.BlockSize
import P.EffectiveVojtaInequality.RestrictionOfScalars.ArithmeticCondition
import P.EffectiveVojtaInequality.RestrictionOfScalars.CharpolyHouse
import P.EffectiveVojtaInequality.RestrictionOfScalars.HouseFinal
import P.NumberFieldHouses.IdealNormBounds.BoundedDegree
import P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding
import P.NumberFieldHouses.IdealNormBounds.FinrankBoundFinrankNonneg
import P.NumberFieldHouses.IdealNormBounds.FinrankCastPos
import P.NumberFieldHouses.IdealNormBounds.Ideal
import P.NumberFieldHouses.IdealNormBounds.Split
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.Arithmetic
import P.AbcPolynomialMethod.AbcNullCertificates.PrimeSubfieldCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
import P.AbcPolynomialMethod.AllDegreesAbcConstants.SigDiff
import P.AbcPolynomialMethod.AbcNullCertificates.AlgebraMapIdentity
import P.AbcPolynomialMethod.AbcNullCertificates.SubmoduleSpan
import P.AbcPolynomialMethod.AllDegreesAbcConstants.MvPolynomial
import P.AbcPolynomialMethod.AbcNullCertificates.SubfieldGrpOver
import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticConditionAuxiliary
import P.ResidueGeometry.PrimeErrorTerms.LogTpos2
import P.ResidueGeometry.PrimeErrorTerms.HzErr2
import P.ResidueGeometry.PrimeErrorTerms.LogPowBound2
import P.ResidueGeometry.PrimeErrorTerms.PowBoundLog2
import P.ResidueGeometry.PrimeErrorTerms.CastNonnegLog2
import P.ResidueGeometry.PrimeErrorTerms.LogPowBound
import P.ResidueGeometry.PrimeErrorTerms.LeTransLtOfLtOfLe
import P.GaussianGeometryMethod.AllDegreesFormSteps.VarArithmetic
import P.AbcPolynomialMethod.AbcNullCertificates.PolynomialAlgebraLemmas
import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT
import P.ResidueGeometry.UnipotentAveraging.ETHl
import P.ResidueGeometry.PrimeErrorTerms.PrimesErr
import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialCondition
import P.AbcPolynomialMethod.TowerConstants.LetILeTrans

namespace Arithmetic.RationalAbc
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ConstantTuple ConstantTuple.RuleSystem
open ConstantTuple.SizedImpl (powLeMax powBoundInProof_94 powBoundInProof_136)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}

theorem cardLeAdd_5 (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a) :
    Fintype.card (subgroupInProof ι κ φ s) ≤ (2 * s + 3) * a := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.mul_le_mul_left s hφ, Nat.mul_le_mul_left s hι]

theorem cardLeAdd_8 (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a)
    (hn : 0 < n) : Fintype.card (elimInr (subgroupInProof_11 ι κ φ n s)) ≤ (2 * s + 3) * a * n := by
  have dep : ∀ l, subgroupInProof_11 ι κ φ n s l ≤ n := fun l => by unfold subgroupInProof_11; split <;> omega
  have h := Fintype.card_le_of_injective
    (fun v : elimInr (subgroupInProof_11 ι κ φ n s) => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (dep _)⟩ : Fin n))) (by
      rintro ⟨⟨l, i⟩, hi⟩ ⟨⟨l', j⟩, hj⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right n (cardLeAdd_5 hι hκ hφ ha))
end

theorem powBoundInProof_489 {k s d n : ℕ} (hk : 1 ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    WittCoordinateVanishing.arithmeticExplicitInequalities d n (intermediateFieldInProof_7 k s) ≤ (2 * k + 2) ^ (n + (4 * s + 15) * n) := by
  have h₁ : (n - 1).factorial ≤ (2 * k + 2) ^ n :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have h₂ : n * d * intermediateFieldInProof_7 k s ≤ (2 * k + 2) ^ (4 * s + 14) := by
    rw [powIdentity_58 k s hk]
    calc _ ≤ (2 * k + 2) * (2 * k + 2) * ((2 * k + 2) * (2 * k + 2) ^ (4 * s + 11)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
              (Nat.mul_le_mul (by omega) (powBoundInProof_94 hk le_rfl))
      _ = _ := by rw [← pow_succ', mul_assoc, ← pow_succ', ← pow_succ']
  have h₃ : 2 * n * d * intermediateFieldInProof_7 k s + 1 ≤ (2 * k + 2) ^ (4 * s + 15) := by
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 14) := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_right ((2 * k + 2) ^ (4 * s + 14)) (show 4 ≤ 2 * k + 2 by omega)
    rw [mul_assoc 2 n, mul_assoc 2, show 4 * s + 15 = 4 * s + 14 + 1 from rfl, pow_succ']
    omega
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₃ _)

theorem powBoundInProof_499 {k s d n a : ℕ} (hk : 1 ≤ k) (hd : d ≤ a) :
    gBImpl d n k s ≤ (2 * k + 2) ^ ((4 * s + 14) * 3 ^ (n * a)) := by
  have h₁ : gBImpl d n k s ≤ arithmeticConstantTuple_4 (n * a) (intermediateFieldInProof_7 k s) :=
      powBoundLeTrans.1 (n * d) (n * a) _ _ (Nat.mul_le_mul_left n hd) le_rfl
  have h₂ : 8 * intermediateFieldInProof_7 k s + 8 ≤ (2 * k + 2) ^ (4 * s + 14) := by
    have hX := Nat.mul_le_mul_left k (powBoundInProof_94 (s := s) hk le_rfl)
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 11) := Nat.one_le_pow _ _ (by omega)
    have h3 : 8 * k + 8 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 8 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2 + 16 * k) := by ring
      omega
    rw [powIdentity_58 k s hk, show 4 * s + 14 = 3 + (4 * s + 11) by ring, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h3)
    rw [add_mul, mul_assoc 8 k]
    omega
  rw [pow_mul]
  exact (h₁.trans (powBoundLeTrans.2 _ _)).trans (Nat.pow_le_pow_left h₂ _)

theorem logLePow_38 {a k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ a) :
    Real.log ((gBImpl d n k s + 2) * (k + 1)) ≤ (((2 * k + 2) ^ (n * a + 4) : ℕ) : ℝ) := by
  have hg := powBoundInProof_499 (s := s) (n := n) hk hd
  have hG : (4 * s + 14) * 3 ^ (n * a) + 2 ≤ (2 * k + 2) ^ (n * a + 3) := by
    have h1 : 1 ≤ 3 ^ (n * a) := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 4 * s + 16 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 24 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2) := by ring
      omega
    calc _ ≤ 3 ^ (n * a) * (4 * s + 16) := by nlinarith
      _ ≤ (2 * k + 2) ^ (n * a) * (2 * k + 2) ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h3
      _ = _ := (pow_add _ _ _).symm
  generalize (4 * s + 14) * 3 ^ (n * a) = G at hg hG
  have h₁ : (gBImpl d n k s + 2) * (k + 1) ≤ (2 * k + 2) ^ (G + 2) := by
    have h1 : 1 ≤ (2 * k + 2) ^ G := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_left ((2 * k + 2) ^ G) (show 4 ≤ 2 * k + 2 by omega)
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₂ : ((gBImpl d n k s : ℝ) + 2) * (k + 1) ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (G + 2) := by
    exact_mod_cast h₁
  have h₃ : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
  refine (Real.log_le_log (by positivity) h₂).trans ?_
  rw [Real.log_pow, show n * a + 4 = n * a + 3 + 1 from rfl, pow_succ, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 hG) h₃ (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem powBoundLeRfl [CardNatAbsCondition] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k E : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 1 ≤ a)
    (hak : a ≤ k)
    (hn0Impl : 0 < n) (hn : n ≤ k) (hs : s ≤ k) (hR : CardNatAbsCondition.sz k = (2 * k + 2) ^ E)
    (hE : (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2) ≤ E)
    (hCardBound_12 : resultantIffRoots ι n s k ≤ WittCoordinateVanishing.arithmeticExplicitInequalities (Fintype.card ι) n (intermediateFieldInProof_7 k s)) :
        toAffinePoint_2 ι κ φ n s k := by
  have hk : 1 ≤ k := ha.trans hak
  have q := powLeMax k
  have hX := powBoundInProof_94 (s := s) hk le_rfl
  have hg := hCardBound_12.trans (powBoundInProof_489 hk (hι.trans hak) hn)
  have hw : s + ((n + (4 * s + 15) * n + 1) * a + 2) + n * a + 18 + 4 * s ≤ E := by
    have h₁ : a ≤ n * a := Nat.le_mul_of_pos_left a hn0Impl
    have h₂ : (4 * s + 14) * ((2 * s + 3) * a * n) = (n + (4 * s + 15) * n) * a + 2 * (n * a) +
      (8 * s ^ 2 + 36 * s + 24) * (n * a) := by ring
    rw [add_mul _ 1]
    omega
  have he : 4 * (s + 1) + (4 * s + 11) + (4 * s + 11 + 1) * ((2 * s + 3) * a * n) < E := by
    have := Nat.mul_le_mul_right ((2 * s + 3) * a * n) (show 4 * s + 11 + 1 ≤ 4 * s + 14 by omega)
    omega
  clear hE hCardBound_12
  generalize n + (4 * s + 15) * n = G at hg hw
  have hPolynomialEqZero_2 : G + 1 ≤ (G + 1) * a := Nat.le_mul_of_pos_right _ ha
  have up : ∀ {e : ℕ}, e ≤ E → (2 * k + 2) ^ e ≤ CardNatAbsCondition.sz k := fun h =>
    hR ▸ Nat.pow_le_pow_right (by omega) h
  have one : ∀ e : ℕ, 1 ≤ (2 * k + 2) ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have four : ∀ e : ℕ, 4 * (2 * k + 2) ^ e ≤ (2 * k + 2) ^ (e + 1) := fun e => by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hg1 : resultantIffRoots ι n s k + 1 ≤ (2 * k + 2) ^ (G + 1) := by
    have := four G
    have := one G
    omega
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le two_pos (powBoundInProof_163 k s hk))
  have hMulLeMulLeftIdentity := (Nat.mul_le_mul_left 4 hX).trans (four _)
  refine ⟨hs, intermediateFieldPos_2 k s hk, ?_, ?_, ?_, ?_, ?_⟩
  · have hB : (1 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * k + 2 by omega)
    have hB0 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := one_pos.trans hB
    have hθ : 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) ≤ intermediateFieldInProof_2 k s / 2 := by
      rw [intermediateFieldEqPow k s hk, div_div]
      refine one_div_le_one_div_of_le (mul_pos hXPos two_pos) ?_
      have h4 : (4 : ℝ) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤
          ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) := by exact_mod_cast hMulLeMulLeftIdentity
      linarith
    have hc := Nat.mul_le_mul_left (4 * s + 11 + 1) (cardLeAdd_8 (s := s) hι hκ hφ ha hn0Impl)
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hθ _)
    rw [hR, Nat.cast_pow, div_pow, one_pow, ← pow_mul,
        div_lt_div_iff₀ (pow_pos hB0 _) (pow_pos hB0 _), one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (powBoundInProof_136 hk le_rfl) (pow_pos hB0 _).le) ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hB (by omega)
  · rw [intermediateFieldEqPow k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ hXPos]
    have h3 : 3 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ CardNatAbsCondition.sz k :=
      (Nat.mul_le_mul_right _ (by norm_num)).trans (hMulLeMulLeftIdentity.trans (up (by omega)))
    exact_mod_cast h3
  · exact lt_of_lt_of_le (by omega) (hg1.trans (up (by omega)))
  · have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have differentiableOnEqExp := logLePow_38           (n := n) hk hs hι
    have heq : eCImpl k / k * (CardNatAbsCondition.sz k : ℝ) = (CardNatAbsCondition.sz k : ℝ) / (12 * (k : ℝ) ^ 3) := by
      unfold eCImpl; field_simp
    have h₁ : (k + 1) * (2 * k + 2)   ^ (n * a + 4) ≤ (2 * k + 2) ^ (n * a + 4 + 1) := by
      rw [pow_succ' _ (n * a + 4)]
      exact Nat.mul_le_mul_right _    (by omega)
    have h₂ : ((k + 1) * (2 * k +     2) ^ (n * a + 4) + 2) * (12 * k ^ 3) ≤ CardNatAbsCondition.sz k := by
      have h4 := four (n * a + 4 +    1)
      have h1 := one (n * a + 4 +     1)
      refine le_trans ?_ (up (e :=    n * a + 4 + 1 + 1 + 4) (by omega))
      rw [pow_add _ (n * a + 4 + 1    + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (((k : ℝ) + 1) * (((2   * k + 2) ^ (n * a + 4) : ℕ) : ℝ) + 2) * (12 * (k : ℝ) ^ 3) ≤
        CardNatAbsCondition.sz k := by
      exact_mod_cast h₂
    rw [heq, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₃
    gcongr
  · have h₁ : (k + 2) ^ s ≤ (2 * k + 2) ^ s := Nat.pow_le_pow_left (by omega) _
    have h₂ : (resultantIffRoots ι n s k + 1) ^ Fintype.card ι ≤ (2 * k + 2) ^ ((G + 1) * a) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hg1 _).trans (Nat.pow_le_pow_right (one _) hι)
    have h₃ := four ((G + 1) * a)
    have h₄ := four ((G + 1) * a + 1)
    have h₅ := one ((G + 1) * a)
    refine le_trans ?_ (up (e := s + ((G + 1) * a + 2)) (by omega))
    rw [pow_add _ s]
    exact Nat.mul_le_mul h₁ (le_trans (by omega) h₄)

@[reducible] def factorialBoundPowLePowRight (a s n : ℕ) : CardNatAbsCondition where
  sz := towerConstantsSize_2 a s n
  factorialBound k := by
    have h : (2 * k + 2) ^ 8 ≤ towerConstantsSize_2 a s n k := Nat.pow_le_pow_right (by omega) (by omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 :=
        (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  normLePow d n M := min (WittCoordinateVanishing.arithmeticExplicitInequalities d n M) (arithmeticConstantTuple_2 d n M)
  powBoundInProof_92 _ _ _ := min_le_right _ _

end Arithmetic.RationalAbc
