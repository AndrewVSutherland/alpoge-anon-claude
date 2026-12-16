import P.EffectiveVojtaInequality.DegreeOneCharPStep.LenDen

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.RationalPointInProof

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem depMembership_8 : (1 : MatrixCoeffCarrier K n ι) ∈ submoduleDep p (fun _ : ι => n) K 1 0 := by
  simpa using powMemDep (p := p) (zero_mem (submoduleDep p (fun _ : ι => n) K 1 0)) 0

def fractionRing_3 (d : MatrixCoeffCarrier K n ι) (hd : d ≠ 0) (lam : ℝ) : WittVectorDegrees.MulCompatibleAddSubgroups (FractionRing (MatrixCoeffCarrier K n ι)) where
  F x :=
    { carrier := {y | ∃ B ∈ submoduleDep p (fun _ : ι => n) K 1 (lam * x),
        algebraMap _ (FractionRing (MatrixCoeffCarrier K n ι)) d ^ x * y = algebraMap _ _ B}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
        exact ⟨B + B', add_mem hB hB', by rw [mul_add, h, h', map_add]⟩
      neg_mem' := by
        rintro a ⟨B, hB, h⟩
        exact ⟨-B, neg_mem hB, by rw [mul_neg, h, map_neg]⟩ }
  one := ⟨1, by simpa using depMembership_8 (p := p) (K := K) (n := n) (ι := ι), by simp⟩
  mul := by
    rintro x x' a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    have hd' : algebraMap _ (FractionRing (MatrixCoeffCarrier K n ι)) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
    refine ⟨B * B', ?_, ?_⟩
    · have := mulMemDep hB hB'
      rw [show lam * ((x + x' : ℤ) : ℝ) = lam * x + lam * x' by push_cast; ring]
      exact this
    · rw [zpow_add₀ hd', map_mul, ← h, ← h']
      ring

theorem monotoneFractionRing (d : MatrixCoeffCarrier K n ι) (hd : d ≠ 0) {lam : ℝ}
    (hdl : d ∈ submoduleDep p (fun _ : ι => n) K 1 lam) : Monotone (fractionRing_3 (p := p) d hd lam).F := by
  intro x x' hxx' y ⟨B, hB, h⟩
  have hd' : algebraMap _ (FractionRing (MatrixCoeffCarrier K n ι)) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x' = x + k := ⟨(x' - x).toNat, by omega⟩
  refine ⟨d ^ k * B, ?_, ?_⟩
  · have := mulMemDep (powMemDep hdl k) hB
    rw [show lam * ((x + k : ℤ) : ℝ) = k * lam + lam * x by push_cast; ring]
    exact this
  · rw [zpow_add₀ hd', zpow_natCast, map_mul, map_pow, ← h]
    ring

end Helpers

theorem charPFractionRing (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    WittVectorCoeffCondition p K n := by
  intro ι c Dv hn hD0 hDv E hE j hj
  have : CharP (FractionRing (MatrixCoeffCarrier K n ι)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (MatrixCoeffCarrier K n ι))).injective p
  set d : FractionRing (MatrixCoeffCarrier K n ι) := algebraMap _ _ (Dv.coeff 0) with hSubEqD
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD0
  set lam : ℝ := c * p / p ^ n with lamInProof_115
  have hcoefImpl : ∀ i < n, Dv.coeff i ∈ submoduleDep p (fun _ : ι => n) K 1 (lam * p ^ i) := fun i hi => by
    have := hDv i hi
    rw [show c * (p : ℝ) ^ (i + 1) / p ^ n = lam * p ^ i by rw [lamInProof_115, pow_succ]; ring] at this
    exact this
  have hc0 : Dv.coeff 0 ∈ submoduleDep p (fun _ : ι => n) K 1 lam := by simpa using hcoefImpl 0 hn
  have hm := monotoneFractionRing (p := p) (Dv.coeff 0) hD0 hc0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set X : WittVector p (FractionRing (MatrixCoeffCarrier K (m + 1) ι)) :=
    WittVector.teichmuller p d⁻¹ * WittVector.map (algebraMap _ _) Dv with logInProof_180
  have hXc : ∀ i, X.coeff i = d⁻¹ ^ p ^ i * algebraMap _ _ (Dv.coeff i) := fun i => by
    rw [logInProof_180, WittVectorDegrees.wittVectorEqCoeff, WittVector.map_coeff]
  have hClosedBallMembership : X.coeff 0 = 1 := by rw [hXc, pow_zero, pow_one, ← hSubEqD, inv_mul_cancel₀ hd]
  have hXR : WittVectorDegrees.CoeffCondition_3 (fractionRing_3 (p := p) (Dv.coeff 0) hD0 lam) 0 m X := by
    intro i hi
    rcases i with _ | k
    · refine ⟨1, by simpa using depMembership_8 (p := p) (K := K) (n := m + 1) (ι := ι), ?_⟩
      rw [hClosedBallMembership]; simp
    · refine ⟨Dv.coeff 0 ^ (k * p ^ (k + 1)) * Dv.coeff (k + 1), ?_, ?_⟩
      · have := mulMemDep (powMemDep hc0 (k * p ^ (k + 1))) (hcoefImpl (k + 1) (by omega))
        rw [show lam * (((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) : ℤ) =
          ((k * p ^ (k + 1) : ℕ) : ℝ) * lam + lam * (p : ℝ) ^ (k + 1) by push_cast; ring]
        exact this
      · rw [show ((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) =
          ((k * p ^ (k + 1) + p ^ (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hXc,
          ← hSubEqD, map_mul, map_pow, ← hSubEqD, pow_add]
        rw [show d ^ (k * p ^ (k + 1)) * d ^ p ^ (k + 1) * (d⁻¹ ^ p ^ (k + 1) *
            algebraMap _ _ (Dv.coeff (k + 1))) = d ^ (k * p ^ (k + 1)) * (d * d⁻¹) ^ p ^ (k + 1) *
            algebraMap _ _ (Dv.coeff (k + 1)) by ring, mul_inv_cancel₀ hd, one_pow, mul_one]
  have hY := (WittVectorDegrees.CoeffCondition_3.pow hm hXR (p ^ m - 1)).toI hm
  have hEX : E * X = WittVector.teichmuller p d⁻¹ := by
    rw [logInProof_180, mul_comm E, mul_assoc, hE, mul_one]
  have htrImpl : WittVector.truncate (m + 1) E =
      WittVector.truncate (m + 1) (WittVector.teichmuller p d⁻¹ * X ^ (p ^ m - 1)) := by
    have h1 := WittVectorDegrees.wittVectorEqOne (m := m) hClosedBallMembership
    have hp : p ^ m - 1 + 1 = p ^ m :=
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    calc WittVector.truncate (m + 1) E
        = WittVector.truncate (m + 1) E * WittVector.truncate (m + 1) (X ^ p ^ m) := by
          rw [h1, mul_one]
      _ = WittVector.truncate (m + 1) (E * X ^ p ^ m) := by rw [map_mul]
      _ = _ := by
        have hUnderIdentity : X ^ p ^ m = X * X ^ (p ^ m - 1) := by rw [← pow_succ', hp]
        rw [hUnderIdentity, ← mul_assoc, hEX]
  have hDenEqOne : E.coeff j = d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j := by
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) htrImpl
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVectorDegrees.wittVectorEqCoeff] at this
    exact this
  obtain ⟨B, hB, hBeq⟩ := hY j (by omega)
  refine ⟨B, ?_, ?_⟩
  · refine depIffSupport.2 fun a ha => (depIffSupport.1 hB a ha).trans ?_
    rw [lamInProof_115]
    push_cast
    have hpj : (0 : ℝ) ≤ c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) := by positivity
    have : c * (p : ℝ) / p ^ (m + 1) * (((0 : ℝ) + m) * (p : ℝ) ^ j) =
        m * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) := by rw [pow_succ (p : ℝ) j]; ring
    rw [this, show ((m : ℝ) + 1) * c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) =
      ((m : ℝ) + 1) * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) by ring]
    nlinarith
  · rw [hDenEqOne, ← hBeq, map_pow, ← hSubEqD,
      show ((0 : ℤ) + (m : ℤ)) * (p : ℤ) ^ j = ((m * p ^ j : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast,
      show (m + 1) * p ^ j = m * p ^ j + p ^ j by ring, pow_add]
    rw [show d ^ (m * p ^ j) * d ^ p ^ j * (d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j) =
      d ^ (m * p ^ j) * (d * d⁻¹) ^ p ^ j * (X ^ (p ^ m - 1)).coeff j by ring, mul_inv_cancel₀ hd,
      one_pow, mul_one]

end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
