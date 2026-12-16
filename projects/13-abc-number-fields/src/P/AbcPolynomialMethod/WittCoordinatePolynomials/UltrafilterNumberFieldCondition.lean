import P.AbcPolynomialMethod.WittCoordinatePolynomials.Point

section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives
open NumberField Module AbcStatement Filter Matrix

structure UltrafilterNumberFieldFieldCharData (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] :
    Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  val : ∀ i, L → F i
  val_one : ∀ᶠ i in U, val i 1 = 1
  val_add : ∀ x y, ∀ᶠ i in U, val i (x + y) = val i x + val i y
  val_mul : ∀ x y, ∀ᶠ i in U, val i (x * y) = val i x * val i y
  bounded : ∀ x, ∃ C : ℝ, ∀ᶠ i in U, ht (val i x) ≤ C * J i
  complete : ∀ (a : ∀ i, F i) (C : ℝ), (∀ᶠ i in U, ht (a i) ≤ C * J i) → ∃ x, ∀ᶠ i in U,
      val i x = a i

attribute [instance] UltrafilterNumberFieldFieldCharData.field UltrafilterNumberFieldFieldCharData.charZero

def UltrafilterNumberFieldFieldCharData.CharZeroCondition {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)]
    (𝔸 : UltrafilterNumberFieldFieldCharData U J F) (x : 𝔸.L) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ i in U, ht (𝔸.val i x) ≤ ε * J i

def elimPadicNorm (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)

structure UltrafilterTendstoTendstoCharZero : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : UltrafilterNumberFieldFieldCharData U J fun _ => ℚ
  E : ℕ → Finset Nat.Primes
  η : ℝ
  mass : ∀ᶠ i in U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * J i

structure FieldCharZeroCharZeroData (𝒮 : UltrafilterTendstoTendstoCharZero) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  ι : K →+* 𝒮.𝔸.L
  κ : IntermediateField ℚ K
  mem_iff : ∀ x, x ∈ κ ↔ 𝒮.𝔸.CharZeroCondition (ι x)
  gEqInl : ∀ y, 𝒮.𝔸.CharZeroCondition y → ∃ x, ι x = y
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] FieldCharZeroCharZeroData.field FieldCharZeroCharZeroData.charZero

namespace FieldCharZeroCharZeroData
variable {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮)

def CharZeroCondition_4 (i : ℕ) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ 𝒮.E i → elimPadicNorm w (𝒮.𝔸.val i (X.ι f)) = 1

def coeffIdentity_2 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : X.K) : Fin r → 𝒮.𝔸.L :=
  fun a => X.ι (v a f / f)

def matrixDet_6 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (i : ℕ)
    (w : Option Nat.Primes) : ℝ :=
  ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 i w (f k)},
    elimPadicNorm w (𝒮.𝔸.val i (Matrix.of fun a k => m (f.1 k) a).det)

def integralIdentity {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) : ℝ :=
  limsup (fun i => (∑ᶠ w, Real.log (X.matrixDet_6 Φ m i w)) / 𝒮.J i) 𝒮.U

def integralIdentityCoeffIdentity {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.integralIdentity Φ (X.coeffIdentity_2 X.D) - X.integralIdentity Φ (X.coeffIdentity_2 v)

end FieldCharZeroCharZeroData

def UltrafilterNumberFieldCondition : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)], Tendsto J U atTop → Nonempty (UltrafilterNumberFieldFieldCharData U J F)

end Arithmetic.V.UltrafilterLogDerivatives
