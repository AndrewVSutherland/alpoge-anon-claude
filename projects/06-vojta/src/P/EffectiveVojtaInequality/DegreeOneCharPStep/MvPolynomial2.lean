import P.EffectiveVojtaInequality.FunctionFieldDerivations.EffectiveFormLiftCondition
import P.EffectiveVojtaInequality.DegreeOneCharPStep.DegreeCarrier
import P.EffectiveVojtaInequality.DegreeOneCharPStep.PderivLogHeight
import P.EffectiveVojtaInequality.DegreeOneCharPStep.InlInr
import P.NumberFieldHouses.SlopeTwoReduction.ExpOneLeExp

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl.NormAlgebraMapMulSuccTheory
open MvPolynomial NumberField Module Arithmetic.V
open Arithmetic.V.DegreeOneTransfer (specialize)
open Arithmetic.V.EffectiveForm (Bounded)
open Arithmetic.V.EffectiveForm.ModelProximityRelations.FiniteOfDegreeEqTotalDegreeTheory (boundedDegreeMvPolynomial boundedDegree_21 boundedDegreeDegree)
open Arithmetic.V.EffectiveForm.SizeCalculus.PolynomialMvPolynomialCondition_5 (boundedDegree_6 boundedDegree_3 boundedDegree)
open Arithmetic.V.EffectiveForm.HeightBounds.MvPolynomialIsHomogeneousCondition_11 (boundedDegreeRename)
open Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory (renameIdentity renameIdentity_5)

variable {γ α β σ μ : Type}

def mvPolynomialInProof_71 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl _) => X (.inr (.inr (.inl 1))) -
      (1 + X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 2))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem mvPolynomialIdentity_36 {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R)
    (q : β ⊕ Unit ⊕ μ × μ) :
    specialize c (mvPolynomialInProof_71 den num e E mon q) =
      mvPolynomialInProof_28 (specialize c den) (fun l => specialize c (num l)) e E mon q := by
  have hX : ∀ v : ArithmeticCarrier_2 α β μ, specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ, specialize c (P - Q) = specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have haddImpl : ∀ P Q : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ, specialize c (P + Q) = specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ, specialize c (P * Q) = specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have hpowImpl : ∀ (P : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ) (m : ℕ), specialize c (P ^ m) = specialize c P ^ m :=
    fun P m => map_pow _ P m
  have honeImpl : specialize c (1 : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ) = 1 := map_one _
  rcases q with l | _ | ⟨b, i⟩
  · simp only [mvPolynomialInProof_71, mvPolynomialInProof_28, hsub, hmul, hX, renameIdentity]
  · simp only [mvPolynomialInProof_71, mvPolynomialInProof_28, hsub, haddImpl, hmul, hpowImpl, honeImpl, hX, renameIdentity]
  · simp only [mvPolynomialInProof_71, mvPolynomialInProof_28, hsub, haddImpl, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ ArithmeticCarrier_2 α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      renameIdentity_5]
    simp

theorem boundedDegreeMvPolynomial_2 {τ : Type} : Bounded 0 (1 : MvPolynomial τ ℤ) := by
  have h := boundedDegreeDegree (τ := τ) 0
  simpa using h

theorem boundedDegree_4 {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (hP : Bounded g P) (m : ℕ) :
    Bounded (g * m) (P ^ m) := by
  induction m with
  | zero => simpa using (boundedDegreeMvPolynomial_2 (τ := τ))
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact boundedDegree_3 ih hP

theorem boundedDegreeDen (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) {g : ℕ} (hg : 1 ≤ g) (hden : Bounded g den) (hnum : ∀ l, Bounded g (num l))
    (hE : E ≤ g) (hmonImpl : ∀ i, (mon i).degree ≤ g) (q : β ⊕ Unit ⊕ μ × μ) :
    Bounded (g * g + g + 4) (mvPolynomialInProof_71 den num e E mon q) := by
  have naturalInProof_39 : g * E ≤ g * g := Nat.mul_le_mul_left g hE
  rcases q with l | _ | ⟨b, i⟩
  · simp only [mvPolynomialInProof_71]
    exact boundedDegree (by omega) (boundedDegree_21 (boundedDegree_3 (boundedDegreeRename _ hden) (boundedDegreeMvPolynomial _))
      (boundedDegree (by omega) (boundedDegreeRename _ (hnum l))))
  · simp only [mvPolynomialInProof_71]
    have h1 := boundedDegree_3 (boundedDegreeMvPolynomial (Sum.inr (Sum.inr (Sum.inl 0)) : γ ⊕ ArithmeticCarrier_2 α β μ))
      (boundedDegree_4 (boundedDegreeRename (Sum.map id (Sum.inl ∘ Sum.inl)) hden) E)
    have h2 := boundedDegree_6 (boundedDegree (Nat.zero_le (1 + g * E)) boundedDegreeMvPolynomial_2) h1
    exact boundedDegree (by omega) (boundedDegree_21 (boundedDegree (by omega : 1 ≤ 1 + g * E + 1) (boundedDegreeMvPolynomial _)) h2)
  · simp only [mvPolynomialInProof_71]
    have h1 := boundedDegree_3 (boundedDegreeMvPolynomial (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : γ ⊕ ArithmeticCarrier_2 α β μ))
      (boundedDegreeRename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (boundedDegreeDegree (mon i)))
    have h2 := boundedDegree_3 (boundedDegreeMvPolynomial (Sum.inr (Sum.inr (Sum.inl 2)) : γ ⊕ ArithmeticCarrier_2 α β μ))
      (boundedDegreeMvPolynomial (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ ArithmeticCarrier_2 α β μ))
    have h3 := boundedDegree_6 (boundedDegree (by have := hmonImpl i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (boundedDegree (by omega : 1 + 1 ≤ g + 1) h2)
    exact boundedDegree (by nlinarith) (boundedDegree_21 (boundedDegree (by omega : 1 ≤ g + 1 + 1) (boundedDegreeMvPolynomial _)) h3)

theorem mvPolynomialInductionOnEq {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (P : MvPolynomial (γ ⊕ α) ℤ) : map f (specialize c P) = specialize (f ∘ c) P := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => cases i <;> simp [hP]

theorem logIdentity_28 {F : Type} [Field F] [NumberField F] (w : ℕ) (hw : 1 ≤ w) :
    normFinrank (w : 𝓞 F) = Real.log w := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
    rw [show (w : 𝓞 F) = algebraMap ℤ (𝓞 F) (w : ℤ) by simp, Algebra.norm_algebraMap, RingOfIntegers.rank]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  unfold normFinrank Arithmetic.intLogHeight
  rw [hnorm]
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right (one_le_pow₀ hw1), Real.log_pow]
  field_simp

theorem coeffNeZero_2 {p : ℕ} [Fact p.Prime] {x : WittVectorSubfieldCarrier p} (hx : IsUnit x) : x.coeff 0 ≠ 0 := by
  have h := hx.map WittVector.constantCoeff
  exact h.ne_zero

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl.NormAlgebraMapMulSuccTheory
