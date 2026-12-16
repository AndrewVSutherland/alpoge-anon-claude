module
public import P.FixedDegreeWittMethod.BlowupSubstitution.Factorial
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticSubmoduleMatrix
public import P.FixedDegreeWittMethod.BlowupSubstitution.NatDegree
public import P.FixedDegreeWittMethod.BlowupSubstitution.CoeCastHom
public import P.FixedDegreeWittMethod.BlowupSubstitution.AlgHomLiftEquiv
public import P.FixedDegreeWittMethod.BlowupSubstitution.RangeNatDegree
public import P.FixedDegreeWittMethod.BlowupSubstitution.Prime
public import P.FixedDegreeWittMethod.BlowupSubstitution.FinsuppSingle
public import P.FixedDegreeWittMethod.BlowupSubstitution.MvPolynomial
public import P.FixedDegreeWittMethod.BlowupSubstitution.MvPolynomial2
public import P.FixedDegreeWittMethod.BlowupSubstitution.SubmoduleMvPolynomial
public import P.AbcRelativeForms.PadicValuations.HeightOneSpectrum2
public import P.FixedDegreeWittMethod.BlowupSubstitution.HyyHy
public import P.AbcRelativeForms.PadicValuations.ValuationIdentityCastPos
public import P.FixedDegreeWittMethod.BlowupSubstitution.LamCondition
public import P.FixedDegreeWittMethod.BlowupSubstitution.Multipliers
public import P.FixedDegreeWittMethod.BlowupSubstitution.LogBoundFilter
public import P.FixedDegreeWittMethod.BlowupSubstitution.LogInvLogLeIffLeExp
public import P.FixedDegreeWittMethod.BlowupSubstitution.RootInfinitePlace

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.ArithmeticCondition_3.NatDegreeXLeCoreTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.BlowupSubstitution Arithmetic.WittVectorMethod.BlowupSubstitution.PsSeparableXTheory

theorem powBoundInProof_1704 {J X subBound_86 : ℝ} {k k' l D₀ c s C₁ W A dg : ℕ} (hk : 0 < k)
    (hl : k * ((2 * D₀ + c + s + 3) * C₁ + 3) ≤ l) (hk' : 1 ≤ k') (hJ0Impl : 0 ≤ J)
    (hbig : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J) (hE : (A : ℝ) * subBound_86 ≤ J) (hX : J / k ≤ X) :
    J / k' ≤ l * X - (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) - D₀ - W - A * (subBound_86 + (dg : ℝ) ^ 2) := by
  have mvPolynomialInProof_4 := subBound_2 J X subBound_86 k k' _ D₀ c s C₁ W A dg hk rfl hk' hJ0Impl hbig hE hX
  have more := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hl)
    ((div_nonneg hJ0Impl (Nat.cast_nonneg k)).trans hX)
  linarith

theorem hcardLogNonneg (hIntegrableGtMul : ModelNumberFieldCondition) (hM : ClsPrimesCondition_2) {γ Φ B : Type} [Fintype B] {s : ℕ} (𝓜 : ModelInProof γ s Φ B)
    {k c D₀ C₁ l W dg C A k' κ m J₀ J₁ : ℕ} (hs : 0 < s) (hk : 0 < k) (hPolynomialGtAlgebraMap : 0 < W)
    (hl : k * ((2 * D₀ + c + s + 3) * C₁ + 3) ≤ l) (torsionPoints : k ≤ dg) (hA : W + C * (4 * W + 1) ≤ A)
    (hk' : k + 2 * C₁ + 1 + 2 * 2 ^ l + A + D₀ + 4 * W ≤ k') (hJ₁ : J₀ + (D₀ + W + A * dg ^ 2 + A + 1) ≤ J₁)
    (realInProof_89 : ∀ (J : ℝ) (cp : γ → ℤ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] (ϑ : L), 1 ≤ J →
      (∀ g, intLogHeight (cp g) ≤ J) → (∀ i, Height.logHeight₁ (t i) ≤ k * J) → polynomialAlgebraicNumbers cp t 𝓜.dl ≠ 0 →
      subInProof_4 cp (fun i => (t i : L)) ϑ 𝓜.W = 0 →
      ∃ v : ℤ, v ≠ 0 ∧ intLogHeight v ≤ C₁ * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val cp t ϑ a) ∧
        ∀ τ : L →+* ℂ, ‖τ (𝓜.val cp t ϑ a)‖ ≤ Real.exp (C₁ * J))
    (𝒜 : icc_4 B s A → algIcc γ Φ B s A) (singleMembership_10 : ∀ singleMembership, (𝒜 singleMembership).inf = singleMembership)
    (h𝒜 : ∀ singleMembership, RenameInlCondition 𝓜 l c W D₀ (𝒜 singleMembership))
    (hRootInProof_4 : ∀ singleMembership cp, 𝓜.ValuationConditionConjCondition cp → ∀ (p : ℕ) [Fact p.Prime], 2 * 2 ^ l ≤ p → A < p →
      ∃ (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin s => 2 ^ l + 1)
        (R : icc_4 B s A → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
        Q₀ ≠ 0 ∧ Q₀ ∈ submoduleDep p _ _ 1 (4 * W : ℕ) ∧ ∀ f, R f ∈ submoduleDep p _ _ 1 (D₀ + 4 * W : ℕ) ∧
          R f ∈ submoduleDep p _ _ (Sum.elim 0 1) (4 * W : ℕ) ∧ (𝒜 singleMembership).SubfieldWittVectorCondition cp p (2 ^ l + 1) f Q₀ (R f))
    (isCoprimeIdeal_4 : ∀ singleMembership, HeightLogHeightCondition_5 (𝒜 singleMembership) dg (2 ^ l + 1) C (4 * W) k' κ m J₀ J₀) : HeightLogHeightCondition_3 𝓜 k κ m J₁ J₁ := by
  intro J cp t E hJImpl hQ logHeightInProof_19 ht hdl hsep hE hGt_9 L _ _ _ ϑ w β τ βi hcard hcardInProof_7 hcardInProof_9 hEvalDerivationEqZero hw hSphereMembership
  have hlpImpl : ∀ x : ℤ, 0 ≤ intLogHeight x := fun x => Real.log_nonneg (le_max_left _ _)
  have hbig : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J :=
    le_trans (by exact_mod_cast (show D₀ + W + A * dg ^ 2 ≤ J₁ by omega)) hJImpl
  have hQ1Impl : (1 : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show 1 ≤ J₁ by omega)
  have aevalInProof_86 : (A : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show A ≤ J₁ by omega)
  have hJ₀ : (J₀ : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show J₀ ≤ J₁ by omega)
  have hJ1 : (1 : ℝ) ≤ J := hQ1Impl.trans hJImpl
  have hJ0Impl : (0 : ℝ) ≤ J := zero_le_one.trans hJ1
  have hHsome_3 : ∀ g, intLogHeight (cp g) ≤ J := fun g =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right hQ1Impl (hlpImpl (cp g))) (hQ g)
  have hMulLeExp_5 : (A : ℝ) * intLogHeight E ≤ J := (mul_le_mul_of_nonneg_right aevalInProof_86 (hlpImpl E)).trans hGt_9
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  have hHsome_2 : (C₁ : ℝ) ≤ k' := by exact_mod_cast (show C₁ ≤ k' by omega)
  have hAddIdentity_128 : 2 * (C₁ : ℝ) + 1 ≤ k' := by exact_mod_cast (show 2 * C₁ + 1 ≤ k' by omega)
  have hCastNeZeroDistinct_7 : polynomialAlgebraicNumbers cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0 := by
    rw [castHomMvPolynomialGt]
    exact_mod_cast hdl
  obtain ⟨-, hinv, oneLeExpExp, -, -⟩ := logHeightInProof_19 L (fun i => ((t i : ℚ) : L)) ϑ (𝓜.val cp t ϑ)
    (isUnit_iff_ne_zero.mpr hCastNeZeroDistinct_7) hEvalDerivationEqZero (fun f => by rw [ModelInProof.val]; field_simp)
  have hLeftNeZeroOfMulEqOneDistinct : ∀ y, 𝓜.val cp t ϑ y ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (hinv y).1
  obtain ⟨v, hv0Impl, hSubmoduleIdentity_5, hIntervalIntegrableEqBy_2⟩ := realInProof_89 J cp t L ϑ hJ1 hHsome_3 ht hdl hEvalDerivationEqZero
  obtain ⟨a, Ps, cls, singleMembership, ha, hPs, hAevalIdentity_7, hfi, hineq⟩ := hIntegrableGtMul Φ B s A l c W D₀ (C * (4 * W + 1)) dg L
    (𝓜.val cp t ϑ) 𝓜.inv 𝓜.fr 𝓜.primrecGtUnpair_2 w β τ βi v E ((C₁ : ℝ) * J) hs hPolynomialGtAlgebraMap hA hv0Impl hE hSubmoduleIdentity_5
    (fun y => ⟨(hinv y).1, (hIntervalIntegrableEqBy_2 y).1, (hIntervalIntegrableEqBy_2 y).2 τ⟩) hw
  beta_reduce at hAevalIdentity_7 hfi hineq
  obtain ⟨hcrImpl, hWeq, hnone, hsome, -⟩ := h𝒜 singleMembership
  have hAevalEqAlgebraMap_3 := fun f => elimIdentity_61 (h𝒜 singleMembership) cp t a ϑ hCastNeZeroDistinct_7 (fun n => (ha n).1) f
  have hif : ∀ f : icc_4 B s A, (if (𝒜 singleMembership).multiplicityLeMul f then (C : ℝ) * (((4 * W : ℕ) : ℝ) + 1) else 0) =
      if f.2.1 = 0 then 0 else ((C * (4 * W + 1) : ℕ) : ℝ) := by
    intro f
    cases hb : (𝒜 singleMembership).multiplicityLeMul f
    · simp [(hcrImpl f).mp hb]
    · have : f.2.1 ≠ 0 := fun h0 => by simp [(hcrImpl f).mpr h0] at hb
      simp [this]
  refine isCoprimeIdeal_4 singleMembership J cp (Sum.elim t a) 1 ?_ ?_ (hnoneHsome (h𝒜 singleMembership) logHeightInProof_19) ?_ ?_ ?_ one_ne_zero ?_
    L ϑ Ps cls w τ (hcard.trans torsionPoints) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hJ₀.trans hJImpl
  · exact fun g => (mul_le_mul_of_nonneg_right hJ₀ (hlpImpl _)).trans (hQ g)
  · rintro (i | n)
    · exact (ht i).trans (mul_le_mul_of_nonneg_right hkk' hJ0Impl)
    · have h2 := (ha n).2
      have h3 := mul_le_mul_of_nonneg_right hAddIdentity_128 hJ0Impl
      simp only [Sum.elim_inr]
      linarith
  · obtain ⟨-, -, -, -, logHeightLeFinrank⟩ := h𝒜 singleMembership
    obtain ⟨hD, -⟩ := logHeightLeFinrank cp ℚ (Sum.elim t a) 0
    exact (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (ha n).1⟩).ne_zero
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.separable_X
    · rw [(hsome f i).1, renameIdentity_22]
      exact hsep _
  · exact (le_of_eq (by simp [intLogHeight] : intLogHeight 1 = 0)).trans (mul_nonneg (Nat.cast_nonneg _) hJ0Impl)
  · rw [hWeq, renameIdentity_22]
    exact hcardInProof_7
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.Splits.X
    · rw [(hsome f i).1, renameIdentity_22]
      exact hcardInProof_9 _
  · rw [hWeq, PsSeparableXTheory.renameEqInl]
    exact hEvalDerivationEqZero
  · intro f
    rw [(hAevalEqAlgebraMap_3 f).2.1]
    exact div_ne_zero (pow_ne_zero _ (hLeftNeZeroOfMulEqOneDistinct _))
      (mul_ne_zero (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)) (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)))
  · intro q hq i
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hint : IsIntegral ℤ ((((v : ℚ) * t i : ℚ)) : L) := by
      have := (hIntervalIntegrableEqBy_2 (𝓜.fr 𝓜.root i)).1
      rw [oneLeExpExp i] at this
      rw [Rat.cast_mul, Rat.cast_intCast]
      exact this
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algHom_iff (x := (v : ℚ) * t i) ((Algebra.ofId ℚ L).restrictScalars ℤ)
        (algebraMap ℚ L).injective).mp (by simpa using hint))
    exact padicValRatNonneg_4 hv0Impl (fun h => hq ((hPs q).mpr h)) (by simpa using hz)
  · exact (logBound_385 hM hv0Impl hPs).trans (hSubmoduleIdentity_5.trans (mul_le_mul_of_nonneg_right hHsome_2 hJ0Impl))
  · intro q hq
    obtain ⟨hβ, univInvFun, sinInProof_4⟩ := hAevalIdentity_7 q hq
    have hyz := (hAevalEqAlgebraMap_3 (cls q)).1 (fun y => (w q).valuation L y ≤ 1) univInvFun
    refine ⟨(hw q).1, hyz.1, hyz.2, fun hc0 => ?_⟩
    obtain ⟨hδ, hEImpl⟩ := sinInProof_4 ((hcrImpl (cls q)).mp hc0)
    refine ⟨hδ, ?_⟩
    rintro (_ | j) g hg
    · rw [(hAevalEqAlgebraMap_3 (cls q)).2.2.1, map_zero]
    · rw [(hAevalEqAlgebraMap_3 (cls q)).2.2.2 j, hβ, castHomMvPolynomialGt, map_mul, map_ratCast, (hw q).2 hEImpl j g hg]
  · rw [singleMembership_10 singleMembership]
    intro i
    have hn := ((hAevalEqAlgebraMap_3 singleMembership).1 (fun y => ‖τ y‖ ≤ 1) hfi).1 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact hJ0Impl
  · rw [singleMembership_10 singleMembership]
    intro i
    have hn := ((hAevalEqAlgebraMap_3 singleMembership).1 (fun y => ‖τ y‖ ≤ 1) hfi).2 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact hJ0Impl
  · rw [singleMembership_10 singleMembership]
    simp only [fun f => (hAevalEqAlgebraMap_3 f).2.1, hif]
    refine le_trans ?_ hineq
    exact powBoundInProof_1704 hk hl (by omega) hJ0Impl hbig hMulLeExp_5 hSphereMembership
  · intro p _ hp _
    obtain ⟨Q₀, R, hAevalGtElim, hDegreeEqWithBot, hR⟩ := hRootInProof_4 singleMembership cp logHeightInProof_19 p (by omega) (by omega)
    refine ⟨Q₀, R, hAevalGtElim, qMemDep hDegreeEqWithBot (by exact_mod_cast (show 4 * W ≤ k' by omega)), fun f =>
      ⟨qMemDep (hR f).1 (by exact_mod_cast (show D₀ + 4 * W ≤ k' by omega)), (hR f).2.1, (hR f).2.2⟩⟩

def factorialInProof_116 (b : ℕ) : ℕ := logPowBound_2 b (factorialInProof_33 b) b b

def factorialInProof_117 (b : ℕ) : ℕ := 27 * factorialInProof_33 b * b ^ 2 * (4 * factorialInProof_116 b)

def factorialInProof_129 (b : ℕ) : ℕ := b * ((2 * factorialInProof_117 b + 4 * factorialInProof_116 b + b + 3) * coeCastHom b + 3)

def elimInProof_12 (b : ℕ) : ℕ := 2 ^ factorialInProof_129 b * b * (factorialInProof_129 b + 4 * factorialInProof_116 b) + 4 * factorialInProof_116 b

def elimLog_2 (logInProof : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  elimInProof_12 b + logInProof b (2 ^ factorialInProof_129 b + 1) * (4 * elimInProof_12 b + 1)

def powLeAdd (logInProof : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  b + 2 * coeCastHom b + 1 + 2 * 2 ^ factorialInProof_129 b + elimLog_2 logInProof b + factorialInProof_117 b + 4 * elimInProof_12 b

def elimLogLog (logInProof : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := b * (3 * (2 * elimLog_2 logInProof b + 1) ^ b)

end Arithmetic.WittVectorMethod.ArithmeticCondition_3.NatDegreeXLeCoreTheory

namespace Arithmetic.WittVectorMethod.ArithmeticCondition_3
open ArithmeticProofFramework Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.BlowupSubstitution NatDegreeXLeCoreTheory

def logFactorial_4 (logInProof : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  arithmeticSubmoduleMatrix_32 b (elimLogLog logInProof b) (factorialInProof_129 b) (elimLog_2 logInProof b + elimInProof_12 b + factorialInProof_117 b + 1) +
    (5 * b + 2 ^ factorialInProof_129 b + 4 * elimInProof_12 b + powLeAdd logInProof b + 3 * elimLogLog logInProof b + 3) +
    (factorialInProof_117 b + elimInProof_12 b + elimLog_2 logInProof b * b ^ 2 + elimLog_2 logInProof b + 1)

theorem logLogFactorial (naturalInProof_51 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], CharPAuxiliary.CardCondition_3 p K)
    (logInProof : ℕ → ℕ → ℕ) : FinrankBoundLogCondition_2 logInProof (logFactorial_4 logInProof) := by
  intro zilberPinkHeightsIdentity finrankBound_3 coreInProof_102 γ Φ B _ _ _ s 𝓜 k b m hs hk hb constructionInProof
  have hLF : ∀ (p : ℕ) [Fact p.Prime], WittVectorCardCondition p (ResidueGeometry.PrimeFieldClosure p) := fun p _ =>
    primeCharP_11 p _ (naturalInProof_51 p _) (primeCharP_5 p _ rangeNatDegree) (primeCharP_6 p _ (primeInProof_4 p) rangeNatDegree)
      (primeCharP_4 p _ (primeInProof_4 p) rangeNatDegree) (genHunit _)
  have hsbImpl : s ≤ b := by omega
  have hkbImpl : k ≤ b := by omega
  have hB : Fintype.card B ≤ b := by omega
  have hg : 1 ≤ factorialInProof_33 b := by
    rw [factorialInProof_33]
    omega
  have hc : 1 ≤ factorialInProof_116 b := Nat.le_add_left 1 _
  have hcountImpl : 100 * Fintype.card B * ((𝓜.W.natDegree + 1) * factorialInProof_33 b ^ s) *
      (2000 * factorialInProof_33 b * s ^ 3) ^ s < 2 ^ factorialInProof_116 b := by
    refine lt_of_le_of_lt ?_ (powBoundStrictBound b (factorialInProof_33 b) b b)
    have hb0Impl : 0 < b := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 hB)
      (Nat.mul_le_mul (Nat.succ_le_succ constructionInProof.2.1.1) (Nat.pow_le_pow_right hg hsbImpl)))
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsbImpl 3)) s).trans
        (Nat.pow_le_pow_right (by positivity) hsbImpl))
  obtain ⟨D₀, hFactorialIdentity⟩ : ∃ D₀, D₀ = 27 * factorialInProof_33 b * s ^ 2 * (4 * factorialInProof_116 b) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ factorialInProof_129 b * s * (factorialInProof_129 b + 4 * factorialInProof_116 b) + 4 * factorialInProof_116 b :=
    ⟨_, rfl⟩
  have hDle : D₀ ≤ factorialInProof_117 b := by
    rw [hFactorialIdentity, factorialInProof_117]
    gcongr
  have hWleImpl : W ≤ elimInProof_12 b := by
    rw [hW, elimInProof_12]
    gcongr
  have hn := cardLePow_50 (B := B) (s := s) hB hsbImpl (le_refl (elimLog_2 logInProof b))
  rw [← elimLogLog] at hn
  have hsize : logFactorial_4 logInProof b = _ := logFactorial_4.eq_1 logInProof b
  have primeCondition_24 : 0 < 2 ^ factorialInProof_129 b := Nat.two_pow_pos _
  have hElimLogEqZeroLe : 0 ≤ elimLog_2 logInProof b * b ^ 2 := Nat.zero_le _
  refine hcardLogNonneg (rootInfinitePlace_2 hoverIntermediateField hyyHy valuationIdentityCastPos lamCondition_11 multipliersInProof logBoundFilter (expBoundHNpos lamCondition_11))
    multipliersInProof 𝓜 (c := 4 * factorialInProof_116 b) (D₀ := D₀) (C₁ := coeCastHom b) (l := factorialInProof_129 b) (W := W) (dg := b)
    (C := logInProof b (2 ^ factorialInProof_129 b + 1)) (A := elimLog_2 logInProof b) (k' := powLeAdd logInProof b)
    (J₀ := finrankBound_3 (logFactorial_4 logInProof b) m) hs hk (by omega) ?_ hkbImpl ?_ ?_ ?_
    (fun _ _ _ _ _ _ _ hJImpl hκ ht hdl hValuePos_4 => vNeIsIntegral 𝓜 hk hkbImpl hsbImpl constructionInProof.1 constructionInProof.2.1 constructionInProof.2.2.1 hJImpl hκ ht hdl hValuePos_4)
    (algIcc_2 𝓜 _ (factorialInProof_129 b) (4 * factorialInProof_116 b) W D₀) (fun _ => rfl) (algIccSingleMembership 𝓜 _ _ _ _) ?_
    fun singleMembership => coreInProof_102 b _ γ (Fin s) _ _ _ _ _ (4 * W) _ (logFactorial_4 logInProof b) m (Nat.succ_pos _) ?_
      (Polynomial.natDegree_map_le.trans constructionInProof.2.1.1) ?_ ?_
      (algIccSingleMembership_2 constructionInProof hn (E := elimLog_2 logInProof b + elimInProof_12 b + factorialInProof_117 b + 1) (by omega)
        (by omega) singleMembership)
  · rw [factorialInProof_129]
    gcongr
  · rw [elimLog_2]
    gcongr
  · rw [powLeAdd]
    omega
  · have hpos : 0 < logFactorial_4 logInProof b := by omega
    have hmul := Nat.le_mul_of_pos_right (finrankBound_3 (logFactorial_4 logInProof b) m) hpos
    rw [finrankBoundSize, add_one_mul]
    omega
  · intro singleMembership cp hcp p _ hp hA
    subst hFactorialIdentity hW
    exact subfieldNeSubmoduleDep hLF 𝓜 hs (factorialBound_32 constructionInProof) hc hcountImpl _ (algIccSingleMembership 𝓜 _ _ _ _ singleMembership) cp hcp p hp hA
  · rw [powLeAdd]
    omega
  · rintro f (_ | i)
    · exact Polynomial.natDegree_X_le.trans (by omega)
    · exact Polynomial.natDegree_map_le.trans (constructionInProof.2.2.2.1 _).1
  · rw [Fintype.card_prod (icc_4 B s (elimLog_2 logInProof b)) Bool, Fintype.card_bool, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_option, Fintype.card_unit, Fintype.card_fin]
    omega

end Arithmetic.WittVectorMethod.ArithmeticCondition_3
