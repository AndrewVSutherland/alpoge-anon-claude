import P.EffectiveAbelianVarieties.RiemannForms.FlatLeCard
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.TowerConst
import P.EffectiveAbelianVarieties.ComputableUniformBounds.Tangent

namespace BotLtDvdMulTheory

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module ThetaConstants ThetaConstants.repEqZero NumberField

def factorialInProof_4 (n : ℕ) : ℕ :=
  ((2 * n ^ 2) ^ (2 * (8 * n))).factorial * (((8 * n) ^ (2 * n)).factorial * (n * (2 * n ^ 2))) + n

theorem liftNumberField_2 {K M : snocLast} [NumberField K] [NumberField M] {A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : GaloisIsCommMonObjOfIsProperOfTheory.dim A ≤ n) (hR : R ≠ 0) (idealAbsNorm_16 : R ≤ n) (hRDivisibility_2 : 8 ∣ R)
    {S : Finset (GaloisIsCommMonObjOfIsProperOfTheory.MatrixSubmoduleArithmeticAction K)} (good : ∀ w ∉ S, GaloisIsCommMonObjOfIsProperOfTheory.MvPolynomialSubtypeCondition A w) {e ε} {X : Ab M e ε (Fin (GaloisIsCommMonObjOfIsProperOfTheory.dim A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : subfieldInProof_2 (A := comapIffValuation A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0) (hmn : m ≤ n)
    (lift : ∀ γ : DualCondition K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : AllData.MatrixMvPolynomialMatrixZeroLocus (comapIffValuation A), (8 * m) • P = 0 → γ • P = P) → KInProof ε π φ γ) :
    ∃ (L : snocLast) (_ : NumberField L) (y : ExplicitAbelianVarieties.MatrixRootIntermediateFieldData g R L), y.Ω = W ∧ finrank ℚ L ≤ factorialInProof_4 n ∧
      K ≤ L ∧ ∀ w ∉ S, ¬ GaloisIsCommMonObjOfIsProperOfTheory.Dv w (factorialInProof_4 n).factorial → ∀ γ, GaloisIsCommMonObjOfIsProperOfTheory.ValuationCondition_2 w γ → ∀ x ∈ L, γ.1 x = x := by
  have hε := X.minpolyIdentity.ex
  have hR' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR
  have honeImpl : ε (1 / R ^ 2) ^ (2 * R ^ 2) = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    field_simp)
  have height : ε (1 / 8) = ε (1 / R ^ 2) ^ (R * (R / 8)) := e.injective (by
    rw [map_pow, hε, hε, ex, ex, ← Complex.exp_nat_mul, Nat.cast_mul, Nat.cast_div_charZero hRDivisibility_2]
    congr 1
    push_cast
    field_simp)
  have hN : 2 * R ^ 2 ≠ 0 := by positivity
  have hNBound_4 : 2 * R ^ 2 ≤ 2 * n ^ 2 := by gcongr
  obtain ⟨K₁, _, le₁, hζ, logInProof_16, hSpecMapEqCover_2⟩ := zIdentity_5 (K := K) hN honeImpl
  have h8Impl : 8 * m ≠ 0 := by omega
  have fin := E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf (comapIffValuation A) h8Impl
  obtain ⟨K₂, _, le₂, logSubmatrixDet, hSpecMapEqCover⟩ := yIdentity_2
    ((DistribMulAction.toAddMonoidEnd (DualCondition K) (AllData.MatrixMvPolynomialMatrixZeroLocus (comapIffValuation A))).comp (AlgebraicNumberSetting.finrankBound le₁)) fin
    ((ChartsAndUniformization.finInf _ (comapIffValuation A) _ h8Impl).2.le.trans ((Nat.pow_le_pow_right h8Impl.bot_lt
      (Nat.mul_le_mul_left 2 hA)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hmn) _)))
    ((E3.pIdentity_2 fin).imp fun S k γ => k (AlgebraicNumberSetting.finrankBound le₁ γ))
  obtain ⟨Y, rfl, hY⟩ := flatLeCard z (le₁.trans le₂) fun γ =>
    lift _ (γ.2 _ (le₂ (by rw [height]; exact pow_mem hζ _))) ((hSpecMapEqCover (AlgebraicNumberSetting.finrankBound le₂ γ)).1 γ.2)
  obtain ⟨L, _, hToNNRealIdentity, hYIdentityPowLePowRight, hFixingSubgroupEqIntermediateField_2⟩ := yIdentity_2 Y.Φ (submoduleLePow_4 hN).1 (((submoduleLePow_4 hN).2.trans (Nat.pow_le_pow_right hN.bot_lt
    (Nat.mul_le_mul_left 2 hg))).trans (Nat.pow_le_pow_left hNBound_4 _)) (Y.avImpl.cont _ hN)
  have mem (b : toLexInProof (Fin g) R) : Y.θ (natDegreeEqEval b) ∈ L := aMemRange fun γ =>
    wittVectorAddIdentityEq Y.avImpl (g := AlgebraicNumberSetting.finrankBound hToNNRealIdentity γ) hR ((hFixingSubgroupEqIntermediateField_2 _).1 γ.2) (NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem hR b)
  have deg : finrank ℚ L ≤ factorialInProof_4 n := (hYIdentityPowLePowRight.trans (Nat.mul_le_mul_left _ (logSubmatrixDet.trans
    (Nat.mul_le_mul_left _ (logInProof_16.trans (Nat.mul_le_mul hK hNBound_4)))))).trans (Nat.le_add_right _ n)
  have hn : n ≤ factorialInProof_4 n := Nat.le_add_left n _
  generalize factorialInProof_4 n = D at deg hn
  refine ⟨L, inferInstance, ⟨Y.Ω, e.comp (algebraMap _ _), fun b => ⟨_, mem b⟩, z.sg,
    ⟨⟨_, hToNNRealIdentity (le₂ hζ)⟩, (hε _).trans (by simp)⟩, Y.c, (algebraicNumbersNeZero Y.minpolyIdentity 0).elim fun _ => left_ne_zero_of_mul,
    funext fun b => ?_⟩, rfl, deg,
    (le₁.trans le₂).trans hToNNRealIdentity, fun w hw hf γ h => ?_⟩
  · rw [ExplicitAbelianVarieties.intermediateFieldInProof_3, show mvPolynomialEqAeval b = existsEncArr (natDegreeEqEval b) by ext <;> simp [mvPolynomialEqAeval, existsEncArr, natDegreeEqEval], Y.minpolyIdentity.polynomialMvPolynomial]
    rfl
  obtain ⟨F, h⟩ := h
  let E : RankMatrixCondition w := ⟨F.p, F.e, F.above⟩
  have hp := E.prime.out
  have hbig {a : ℕ} (ha : a ≠ 0) (han : a ≤ n) : ¬ E.p ∣ a := fun c => hf ((E.valuationIff_4 _).2
    (Int.natCast_dvd_natCast.2 (c.trans (Nat.dvd_factorial ha.bot_lt (han.trans hn)))))
  have hValueEqZero_17 := hbig hR idealAbsNorm_16
  have coprimeCard : ¬ E.p ∣ 2 * R ^ 2 := fun c => hValueEqZero_17 ((hp.dvd_mul.1 c).elim
    (fun c => c.trans (.trans (by norm_num) hRDivisibility_2)) hp.dvd_of_dvd_pow)
  have hRangeNotMem {a : ℕ} (c : Dv w a) : E.p ∣ a := Int.natCast_dvd_natCast.1 ((E.valuationIff_4 _).1 c)
  have mulEqIsOfFinOrder (a : ℕ) (P : AllData.MatrixMvPolynomialMatrixZeroLocus (comapIffValuation A)) (c : ¬ E.p ∣ a) : a • P = 0 → (⟨γ.1, γ.2⟩ : DualCondition K) • P = P :=
    good w hw γ ⟨F, h⟩ a P (mt hRangeNotMem c)
  have h₁ := hSpecMapEqCover_2 γ (AlgebraicNumbersCondition.zIdentity_15 E (mt hRangeNotMem coprimeCard) h honeImpl)
  have h₂ := (hSpecMapEqCover ⟨γ.1, h₁⟩).2 fun P => mulEqIsOfFinOrder _ P fun c =>
    (hp.dvd_mul.1 c).elim (fun c => hValueEqZero_17 (c.trans hRDivisibility_2)) (hbig hm hmn)
  exact (hFixingSubgroupEqIntermediateField_2 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ hp mulEqIsOfFinOrder _ coprimeCard)

theorem liftNumberField {K M : snocLast} [NumberField K] [NumberField M] {A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : GaloisIsCommMonObjOfIsProperOfTheory.dim A ≤ n) (hR : R ≠ 0) (idealAbsNorm_16 : R ≤ n) (hRDivisibility_2 : 8 ∣ R)
    {S : Finset (GaloisIsCommMonObjOfIsProperOfTheory.MatrixSubmoduleArithmeticAction K)} (good : ∀ w ∉ S, GaloisIsCommMonObjOfIsProperOfTheory.MvPolynomialSubtypeCondition A w) {e ε} {X : Ab M e ε (Fin (GaloisIsCommMonObjOfIsProperOfTheory.dim A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : subfieldInProof_2 (A := comapIffValuation A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0) (hmn : m ≤ n)
    (lift : ∀ γ : DualCondition K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : AllData.MatrixMvPolynomialMatrixZeroLocus (comapIffValuation A), (8 * m) • P = 0 → γ • P = P) → KInProof ε π φ γ) :
    ∃ (L : snocLast) (_ : NumberField L) (y : ExplicitAbelianVarieties.MatrixRootIntermediateFieldData g R L), y.Ω = W ∧ finrank ℚ L ≤ factorialInProof_4 n ∧
      Real.log |(discr L : ℝ)| ≤ towerConstImpl (factorialInProof_4 n) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) := by
  obtain ⟨L, _, y, h₁, h₂, -, h₃⟩ := liftNumberField_2 hK hA hR idealAbsNorm_16 hRDivisibility_2 good z hg hm hmn lift
  exact ⟨L, _, y, h₁, h₂, logLeTowerConst h₂ S h₃⟩

end BotLtDvdMulTheory
