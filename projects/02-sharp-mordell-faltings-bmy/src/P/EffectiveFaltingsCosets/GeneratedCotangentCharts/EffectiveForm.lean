module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.NumberFieldMvPolynomialRelationsData
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.UnivImage

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveFormImpl
open Arithmetic.V.EffectiveForm

variable {r : ℕ} {B : Finset (Fin (r + 1))}

def effectiveForm_5 {k : Type} [Field k] [NumberField k] (Z : IsAlgClosedCharZeroCondition_2 k r) {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ) : Fin ω.g → Fin Z.n → Z.K :=
  fun a i => Z.natDegreeIdentity ω a (Z.D i)

def univImageEffectiveForm {k : Type} [Field k] [NumberField k] (Z : IsAlgClosedCharZeroCondition_2 k r) {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ) (t : Z.K) (e : ℕ) {F : Type} [Field F]
    (φ : Arithmetic.V.PointImpl Z.K F) (v : AbsoluteValue F ℝ) (b : Fin (r + 1)) : ℝ :=
  ⨆ f : Z.univImage_3 (effectiveForm_5 Z ω) t e b, v (φ.val f)

def matrixLead {k : Type} [Field k] [NumberField k] (Z : IsAlgClosedCharZeroCondition_2 k r) (w : EffectiveFormCarrier r B → Z.K)
    {F : Type} [Field F] (φ : Arithmetic.V.PointImpl Z.K F) (I : Fin Z.n → EffectiveFormCarrier r B) : F :=
  (Matrix.of fun j t => φ.val (Z.D j (w (I t))) / φ.val (w (I t))).det

def effectiveForm_15 (G : ℕ → ℕ) (m : ℕ) : ℕ := G^[10] m

def effectiveForm_14 (G : ℕ → ℕ) (m d : ℕ) : ℕ := 2 * G (G^[12] m + d)

end EffectiveFormImpl

end Corollaries.GeneratedCotangent
