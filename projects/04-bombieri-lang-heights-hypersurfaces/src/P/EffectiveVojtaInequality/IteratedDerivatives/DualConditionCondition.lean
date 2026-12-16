module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives
open NumberField Module AbcStatement Filter Matrix

structure UltrafilterNumberFieldFieldCharData (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)] :
    Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  val : ∀ i, L → F i
  val_one : ∀ᶠ i in U, val i 1 = 1
  val_add : ∀ x y, ∀ᶠ i in U, val i (x + y) = val i x + val i y
  val_mul : ∀ x y, ∀ᶠ i in U, val i (x * y) = val i x * val i y
  bounded : ∀ x, ∃ C : ℝ, ∀ᶠ i in U, ht (val i x) ≤ C * J i
  complete : ∀ (a : ∀ i, F i) (C : ℝ), (∀ᶠ i in U, ht (a i) ≤ C * J i) → ∃ x, ∀ᶠ i in U, val i x = a i

attribute [instance] UltrafilterNumberFieldFieldCharData.field UltrafilterNumberFieldFieldCharData.charZero

def UltrafilterNumberFieldFieldCharData.CharZeroCondition {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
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

def CharZeroCondition_2 (Φ : Finset X.K) : Prop :=
  (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 + (X.T i)⁻¹ ∈ Φ

def CharZeroCondition_4 (i : ℕ) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ 𝒮.E i → elimPadicNorm w (𝒮.𝔸.val i (X.ι f)) = 1

def coeffIdentity_2 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : X.K) : Fin r → 𝒮.𝔸.L := fun a => X.ι (v a f / f)

def matrixDet_6 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) : ℝ :=
  ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 i w (f k)},
    elimPadicNorm w (𝒮.𝔸.val i (Matrix.of fun a k => m (f.1 k) a).det)

def integralIdentity {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) : ℝ :=
  limsup (fun i => (∑ᶠ w, Real.log (X.matrixDet_6 Φ m i w)) / 𝒮.J i) 𝒮.U

def ElimExpCondition {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (a : Fin r) (μ : ℝ) : Prop :=
  ∀ᶠ i in 𝒮.U, ∀ w, ∀ f ∈ Φ, X.CharZeroCondition_4 i w f →
    elimPadicNorm w (𝒮.𝔸.val i (m f a)) ≤ w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1

def MatrixDetCondition_6 {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ a, X.ElimExpCondition Φ (fun f => e *ᵥ X.coeffIdentity_2 v f) a μ

def LinearIndependentCondition {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def SubmoduleSpanCondition_7 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.LinearIndependentCondition v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def integralIdentityCoeffIdentity {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.integralIdentity Φ (X.coeffIdentity_2 X.D) - X.integralIdentity Φ (X.coeffIdentity_2 v)

def AlgebraicIndependentCondition {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧ ∀ a k, v a (t k) = 0
end FieldCharZeroCharZeroData

def UltrafilterNumberFieldCondition : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)], Tendsto J U atTop → Nonempty (UltrafilterNumberFieldFieldCharData U J F)

def FieldRangeSubfieldCondition : Prop := ∀ 𝒮 : UltrafilterTendstoTendstoCharZero, (∀ y : Finset 𝒮.𝔸.L, ∃ X : FieldCharZeroCharZeroData 𝒮,
    X.ι.fieldRange = Subfield.closure ({x | 𝒮.𝔸.CharZeroCondition x} ∪ y)) ∧ ∀ X : FieldCharZeroCharZeroData 𝒮, X.SubmoduleSpanCondition_7 X.D

open Classical in
def PrimesLogCondition_8 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ b : Option Nat.Primes → B,
    ∑ᶠ w, (Real.log (elimPadicNorm w (𝒮.𝔸.val i (X.ι (matrixDet_2 X.D (ξ (b w)))))) -
      w.elim 0 fun q => if ∃ k, elimPadicNorm w (𝒮.𝔸.val i (X.ι (ξ (b w) k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i

def DerivationCondition_6 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (Φ Φ' : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.CharZeroCondition_2 Φ → X.CharZeroCondition_2 Φ' → Φ ⊆ Φ' → X.LinearIndependentCondition v → X.integralIdentityCoeffIdentity Φ v ≤ X.integralIdentityCoeffIdentity Φ' v

def DerivationLamCondition : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ), 0 < lam → X.CharZeroCondition_2 Φ → X.SubmoduleSpanCondition_7 v →
    (∀ Φ', X.CharZeroCondition_2 Φ' → Φ ⊆ Φ' → X.MatrixDetCondition_6 Φ' v (-lam)) → X.AlgebraicIndependentCondition v

def DerivationCondition_2 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.CharZeroCondition_2 Φ → X.LinearIndependentCondition v → X.AlgebraicIndependentCondition v → X.integralIdentityCoeffIdentity Φ v ≤ 𝒮.η

def CharZeroCondition_6 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (Φ : Finset X.K), X.CharZeroCondition_2 Φ →
  ∀ ε > (0 : ℝ), X.MatrixDetCondition_6 Φ X.D (𝒮.η + ε)

def DualConditionCondition_8 : Prop := DualCondition_2 → MatrixDetNumberFieldCondition {1} → PrimesLogCondition_8

end Arithmetic.V.UltrafilterLogDerivatives
