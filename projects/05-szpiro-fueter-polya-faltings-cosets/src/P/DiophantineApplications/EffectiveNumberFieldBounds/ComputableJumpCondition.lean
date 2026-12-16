module
public import P.DiophantineApplications.ConsecutiveSquareValues.NaiveHeightLE

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField IsDedekindDomain Module Polynomial AbcStatement Arithmetic.V.EffectiveForm

def NumberFieldNatDegreeCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : F[X]) (n : ℕ) (b : ℝ) (x : F), P.natDegree ≤ n →
    (∀ k, ht (P.coeff k) ≤ b) → ht (P.eval x) ≤ n * ht x + (n + 1) * (b + 1)

def NumberFieldCondition_16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : ℚ) (g : ℕ),
    (NaiveHeightLE g q → ht (q : F) ≤ g) ∧ (ht (q : F) ≤ g → NaiveHeightLE (3 ^ g) q)

def NumberFieldAevalCondition : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (P : F[X])
    (n : ℕ) (b : ℝ) (ρ : L), P ≠ 0 → P.natDegree ≤ n → (∀ k, ht (P.coeff k) ≤ b) →
      aeval ρ P = 0 → ht ρ ≤ 2 * (n + 1) * b + 1

def NumberFieldHeightOneSpectrum_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Y : Finset F) (b : ℝ), (∀ y ∈ Y, ht y ≤ b) →
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), logIdeal_2 S ≤ 2 * Y.card * b ∧
      ∀ v ∉ S, ∀ y ∈ Y, y ≠ 0 → v.valuation F y = 1

def NumberFieldMatrixCondition_27 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (M : Matrix ι κ F) (c : ι → F) (b : ℝ), 0 ≤ b → (∀ i j, ht (M i j) ≤ b) →
      (∀ i, ht (c i) ≤ b) → (∃ x, M.mulVec x = c) → ∃ x, M.mulVec x = c ∧
        ∀ j, ht (x j) ≤ (8 * ((Fintype.card κ : ℝ) + 1)) ^ Fintype.card ι * (b + 1)

def NumberFieldMultisetCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Multiset F) (b : ℝ), 0 ≤ b → (∀ r ∈ s, ht r ≤ b) →
    ∀ k, ht ((s.map fun r => X - C r).prod.coeff k) ≤ 2 ^ s.card * (b + 1)

def NumberFieldMvPolynomialCondition_37 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (p : ι → MvPolynomial (Fin 2) F) (n : ℕ) (b : ℝ), 0 ≤ b → (∀ j, (p j).totalDegree ≤ n) →
      (∀ j m, ht ((p j).coeff m) ≤ b) → Real.log (max (Height.mulHeightBound p) 1) ≤
        finrank ℚ F * (((n : ℝ) + 1) ^ 2 * (1 + Fintype.card ι * b))

def NumberFieldOpensConditionCondition (G : ℕ → ℕ) : Prop :=
  ∀ (g k : ℕ) (F : Type) [Field F] [NumberField F] (A B D : F[X]), k ≤ g → OpensCondition g A →
    OpensCondition g B → OpensCondition g D →
    (∃ u v : F[X], u.natDegree ≤ k ∧ v.natDegree ≤ k ∧ u * A + v * B = D) →
      ∃ u v : F[X], u.natDegree ≤ k ∧ v.natDegree ≤ k ∧ OpensCondition (G g) u ∧
        OpensCondition (G g) v ∧ u * A + v * B = D

def LiftCondition_149 : Prop := ∀ G G', Lift G G' → NumberFieldMatrixCondition_27 → NumberFieldOpensConditionCondition G'

def NumberFieldOpensConditionCondition_3 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), OpensCondition g A →
    OpensCondition g B → IsCoprime A B →
      ∃ u v : F[X], OpensCondition (G g) u ∧ OpensCondition (G g) v ∧ u * A + v * B = 1

def NumberFieldOpensConditionCondition_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A q : F[X]), A ≠ 0 → OpensCondition g A →
    OpensCondition g (A * q) → OpensCondition (G g) q

def LiftCondition_198 : Prop :=
  ∀ G G', Lift G G' → NumberFieldOpensConditionCondition G → NumberFieldOpensConditionCondition_3 G' ∧ NumberFieldOpensConditionCondition_2 G'

def DivisorsCardCondition_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P Q : F[X]), P ≠ 0 → OpensCondition g P →
    Q.Monic → Q ∣ P → OpensCondition (G g) Q

def LiftCondition_160 : Prop :=
  ∀ G G', Lift G G' → NumberFieldAevalCondition → NumberFieldMultisetCondition → DivisorsCardCondition_2 G'

def NumberFieldFinrankCondition_213 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (α : F), finrank ℚ F ≤ g → ht α ≤ g →
    ∃ (f : ℤ[X]) (c : ℚ), c ≠ 0 ∧ NatDegreeCoeffCondition_3 (G g) f ∧
      f.map (Int.castRingHom ℚ) = C c * minpoly ℚ α

def LiftCondition_103 : Prop := ∀ G G', Lift G G' → NumberFieldFinrankCondition_213 G'

def NumberFieldFinrankCondition_174 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P : F[X]), finrank ℚ F ≤ g →
    OpensCondition g P → P.Separable → ∃ f : ℤ[X], NatDegreeCoeffCondition_3 (G g) f ∧
      (f.map (Int.castRingHom ℚ)).Separable ∧ P ∣ f.map (Int.castRingHom F)

def LiftCondition_68 : Prop :=
  ∀ G G', Lift G G' → NumberFieldAevalCondition → NumberFieldFinrankCondition_213 G → NumberFieldFinrankCondition_174 G'

def TopologicalSpaceDimCondition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    {x : F | ht x ≤ g}.encard ≤ G g

def ModelConditionCondition_2 : Prop := ∀ G G', Lift G G' → NumberFieldFinrankCondition_213 G → TopologicalSpaceDimCondition G'

def NumberFieldMvPolynomialCondition_49 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F)
    (Q : Fin 2 → MvPolynomial (Fin 2) F), TotalDegreeCoeffCondition_2 g P → (∀ i, TotalDegreeCoeffCondition_2 g (Q i)) →
      TotalDegreeCoeffCondition_2 (G g) (MvPolynomial.bind₁ Q P)

def LiftCondition_101 : Prop := ∀ G G', Lift G G' → NumberFieldMvPolynomialCondition_49 G'

def MvPolynomialTotalDegreeCondition_47 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (Q : MvPolynomial (Fin 2) ℚ), Q ≠ 0 → Q.totalDegree ≤ g →
    (∀ m, NaiveHeightLE g (Q.coeff m)) → ∀ t : Fin 2 → ℚ, MvPolynomial.eval t Q = 0 →
      Exceptional (G g) t

def LiftCondition_203 : Prop := ∀ G G', Lift G G' → MvPolynomialTotalDegreeCondition_47 G'

def OpensConditionSeparableCondition (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (P : F[X]), g₀ ≤ g → OpensCondition g P → P.Separable → ∀ x : F, P.eval x ≠ 0 →
    ((P.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ heightOneSpectrumValuation_11 P x + G g

def LiftNumberFieldCondition_4 : Prop :=
  ∀ G G', Lift G G' → NumberFieldNatDegreeCondition_2 → NumberFieldAevalCondition → NumberFieldFinrankCondition_174 G → NumberFieldOpensConditionCondition_2 G →
    ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ), finrank ℚ F ≤ g₀ → CastRingHomSeparableCondition_27 F G g₀ →
      OpensConditionSeparableCondition F G' g₀

def CardCondition_55 (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (R : Finset F), g₀ ≤ g → R.card ≤ g → (∀ ρ ∈ R, ht ρ ≤ g) → ∀ x ∉ R,
    ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ heightOneSpectrumValuation_12 R x + G g

def LiftNumberFieldCondition : Prop :=
  ∀ G G', Lift G G' → NumberFieldMultisetCondition → ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ),
    OpensConditionSeparableCondition F G g₀ → CardCondition_55 F G' g₀

def ComputableCondition_119 : Prop :=
  ∀ A : ℕ → ℕ → ℕ → ℕ → ℕ,
    (Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2) → Computable (boxSumStep A)

def ComputableJumpCondition_3 : Prop :=
  ∀ G : ℕ → ℕ, Computable G → (∀ k, Computable (iterate99Pow G k)) ∧ Computable (jump G)

end Corollaries.EffectiveNumberFieldBounds
