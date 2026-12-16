module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

section Defs
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def submoduleInProof_58 (F : Type) [Field F] [Algebra F K] (t : K) (d : ℕ) : Set K :=
  {f | IsIntegral (Algebra.adjoin F {t}) f ∧ IsIntegral (Algebra.adjoin F {t⁻¹}) (f / t ^ d)}

def aevalDerivative_3 (D : Derivation F K K) (t : K) (r : F[X]) (e i : ℕ) (f : K) : K :=
  (e : K) * (aeval t r * D f) + (i : K) * (aeval t (derivative r) * f)

def aevalDerivative_4 (D : Derivation F K K) (t : K) (r : F[X]) (i : ℕ) : ℕ → K → K
  | 0 => id
  | n + 1 => aevalDerivative_3 D t r (n + 1) i ∘ aevalDerivative_4 D t r i n

def aevalDerivative_2 (D : Derivation F K K) (t : K) (r : F[X]) (n : ℕ) : ℕ → K → K
  | 0 => id
  | M + 1 => aevalDerivative_2 D t r n M ∘ aevalDerivative_4 D t r (M + 1) n

end Defs

variable (G : ℕ → ℕ)

def ValuationConditionNumberField : Prop := ∀ G : ℕ → ℕ, ValuationCondition G → ∀ (F K : Type) [Field F] [NumberField F]
  [Field K] [Algebra F K] (P₀ : F[X][X]) (t₀ y₀ : K) (g : ℕ) (H : ℝ), IsCurveFunctionField F K →
  IsModel P₀ t₀ y₀ → DegreeLe P₀ g → height P₀ ≤ H →
    ∃ (t y : K) (P : F[X][X]) (e : ℕ), IsModel P t y ∧ P.Monic ∧ DegreeLe P (G^[3] g) ∧
      height P ≤ G^[3] g * (1 + H) ∧ e ≤ G^[3] g ∧
      InlCondition F t y (G^[3] g) (G^[3] g * (1 + H)) t₀ ∧ InlCondition F t y (G^[3] g) (G^[3] g * (1 + H)) y₀ ∧
      IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin F {t⁻¹}) f → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
        aeval t⁻¹ q * f = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j

def ValuationConditionNumberField_5 : Prop := ValuationConditionJumpCondition → CharZeroTranscendentalCondition → NumberFieldIsIntegralCondition → ∀ G : ℕ → ℕ, ValuationCondition G →
  SubmonoidConditionRepCondition G → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (t y : K)
  (P : F[X][X]) (e g : ℕ) (H : ℝ), IsCurveFunctionField F K → IsModel P t y → P.Monic → DegreeLe P (G^[3] g) →
  height P ≤ G^[3] g * (1 + H) → e ≤ G^[3] g → 0 ≤ H →
  IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) →
  (∀ f : K, IsIntegral (Algebra.adjoin F {t⁻¹}) f → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
    aeval t⁻¹ q * f = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j) →
    ∃ 𝓑 : MatrixIsSymmHermiteHermiteData F K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) ∧
      Fintype.card 𝓑.CardCarrier ≤ jump G g ∧ (∀ l, 𝓑.d l ≤ jump G g) ∧
      (∀ l, InlCondition F t y (jump G g) (jump G g * (1 + H)) (𝓑.ω l) ∧
        InlCondition F t y (jump G g) (jump G g * (1 + H)) (𝓑.dual l)) ∧
      ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ jump G g * (1 + H)

def NumberFieldMonicCondition_8 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (P : F[X][X]) (t y : K) (g : ℕ) (H : ℝ), IsModel P t y → P.Monic → DegreeLe P g →
  height P ≤ H → P.discr ≠ 0 ∧ P.discr.natDegree ≤ 2 * g ^ 2 ∧
    (∀ j, ht (P.discr.coeff j) ≤ G g * (1 + H)) ∧ ∃ r : F[X], Squarefree r ∧ r ∣ P.discr ∧
      P.discr ∣ r ^ P.discr.natDegree ∧ ∀ j, ht (r.coeff j) ≤ G g * (1 + H)

def CharZeroDerivationCondition_33 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k : ℕ) (O : ValuationSubring K),
  IsCurveFunctionField F K → IsModel P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  (∀ c : F, algebraMap F K c ∈ O) → t ∈ O →
    (O.valuation (aeval t r) = 1 → ∀ f ∈ O, D f ∈ O) ∧
    (O.valuation (aeval t r) < 1 → ∃ (e : ℕ) (π : K), 0 < e ∧ e ≤ P.natDegree ∧ π ≠ 0 ∧
      O.valuation π < 1 ∧ (∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m) ∧
      O.valuation (aeval t r) = O.valuation π ^ e ∧
      ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
        O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
          O.valuation f)

def CharZeroDerivationCondition_36 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k M : ℕ), IsCurveFunctionField F K →
  IsModel P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  P.natDegree * P.discr.natDegree ≤ M → ∀ (f : K) (A : F[X][X]),
    aeval t P.discr * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y →
      IsIntegral (Algebra.adjoin F {t}) (aevalDerivative_2 D t r P.natDegree M f)

def CharZeroDerivationCondition_39 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K) (k M : ℕ), IsCurveFunctionField F K →
  IsModel P t y → P.Monic → D t = 1 → Squarefree r → P.discr ∣ r ^ k →
  P.natDegree * P.discr.natDegree ≤ M → ∀ x : K, IsIntegral (Algebra.adjoin F {t}) x →
    ∃ (A : F[X][X]) (c : ℕ → ℕ → F), x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
      ∑ j ∈ Finset.range P.natDegree, ∑ i ∈ Finset.range (2 * P.discr.natDegree),
        algebraMap F K (c j i) * aevalDerivative_2 D t r P.natDegree M (t ^ i * y ^ j / aeval t P.discr)

def ValuationConditionNumberField_2 : Prop := ∀ G : ℕ → ℕ, ValuationCondition G → SubmonoidConditionRepCondition G → ∀ (F K : Type) [Field F]
  [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (r : F[X]) (D : Derivation F K K)
  (g M : ℕ) (H : ℝ), IsModel P t y → D t = 1 → DegreeLe P g → height P ≤ H → 0 ≤ H →
  P.discr ≠ 0 → P.discr.natDegree ≤ g → r.natDegree ≤ g → M ≤ g →
  (∀ j, ht (P.discr.coeff j) ≤ H) → (∀ j, ht (r.coeff j) ≤ H) →
    ∀ i j, i < 2 * P.discr.natDegree → j < P.natDegree →
      InlCondition F t y (G^[(g + 2) ^ 9] g) (G^[(g + 2) ^ 9] g * (1 + H))
        (aevalDerivative_2 D t r P.natDegree M (t ^ i * y ^ j / aeval t P.discr))

def NumberFieldMonicCondition_6 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (e g : ℕ) (H : ℝ) (ι : Type) [Fintype ι] (f : ι → K), IsCurveFunctionField F K →
  IsModel P t y → P.Monic → DegreeLe P g → height P ≤ H → e ≤ g → Fintype.card ι ≤ g →
  IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e) →
  (∀ x : K, IsIntegral (Algebra.adjoin F {t⁻¹}) x → ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧
    aeval t⁻¹ q * x = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j) →
  (∀ i, IsIntegral (Algebra.adjoin F {t}) (f i) ∧ InlCondition F t y g H (f i)) →
  (∀ x : K, IsIntegral (Algebra.adjoin F {t}) x → ∃ (A : F[X][X]) (c : ι → F),
    x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y + ∑ i, algebraMap F K (c i) * f i) →
    ∀ d : ℕ, ∃ s : Finset K, s.card ≤ G (g + d) ∧
      (∀ b ∈ s, b ∈ submoduleInProof_58 F t d ∧ InlCondition F t y (G (g + d)) (G (g + d) * (1 + H)) b) ∧
      ∀ x ∈ submoduleInProof_58 F t d, x ∈ Submodule.span F (s : Set K)

def CharZeroMonicCondition_5 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : ℕ) (s : ℕ → Finset K), IsCurveFunctionField F K → IsModel P t y → P.Monic →
  (∀ j < P.natDegree, IsIntegral (Algebra.adjoin F {t⁻¹}) (y ^ j / t ^ D)) →
  (∀ d ≤ D, (∀ b ∈ s d, b ∈ submoduleInProof_58 F t d) ∧
    ∀ x ∈ submoduleInProof_58 F t d, x ∈ Submodule.span F (s d : Set K)) →
    ∃ 𝓑 : MatrixIsSymmHermiteHermiteData F K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) ∧
      (∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) ∧
      (∀ l, 𝓑.d l ≤ D) ∧ 𝓑.ω 0 = 1 ∧ ∀ l, l ≠ 0 → ∃ b ∈ s (𝓑.d l),
        𝓑.ω l = b - ((Algebra.trace F⟮t⟯ K b : F⟮t⟯) : K) / (P.natDegree : K)

def NumberFieldMonicCondition_10 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), IsCurveFunctionField F K → IsModel P 𝓑.t y →
  P.Monic → DegreeLe P g → height P ≤ H → (∀ l, 𝓑.d l ≤ g) →
    (∀ b, InlCondition F 𝓑.t y g H b → InlCondition F 𝓑.t y (G g) (G g * (1 + H))
      (b - ((Algebra.trace F⟮𝓑.t⟯ K b : F⟮𝓑.t⟯) : K) / (P.natDegree : K))) ∧
    ((∀ l, InlCondition F 𝓑.t y g H (𝓑.ω l)) → (∀ l, InlCondition F 𝓑.t y (G g) (G g * (1 + H)) (𝓑.dual l)) ∧
      ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ G g * (1 + H))

def LiftCondition_194 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → NumberFieldMonicCondition_8 G'
def LiftCondition_168 : Prop := NumberFieldIsIntegralCondition → CharZeroDerivationCondition_33
def LiftCondition_144 : Prop := CharZeroDerivationCondition_33 → CharZeroDerivationCondition_36
def LiftCondition_178 : Prop := CharZeroDerivationCondition_33 → CharZeroDerivationCondition_39
def LiftCondition_181 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → NumberFieldMonicCondition_6 G'
def LiftCondition_174 : Prop := CharZeroTranscendentalCondition → CharZeroMonicCondition_5
def LiftCondition_179 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → NumberFieldMonicCondition_10 G'

def LiftConditionCondition_12 : Prop := LiftCondition_194 → LiftCondition_168 →
  LiftCondition_144 → LiftCondition_178 → ValuationConditionNumberField_2 → LiftCondition_181 → LiftCondition_174 →
  LiftCondition_179 → ValuationConditionNumberField_5

def CorollariesCurvesCondition_17 : Prop := ValuationConditionNumberField → ValuationConditionNumberField_5 → LiftConditionLiftCondition_2

end Corollaries.Curves
