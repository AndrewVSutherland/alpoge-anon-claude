module
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

theorem coneIdentity_24 {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, MeasurableCondition n (a α)) (h1 : ∀ α, ∀ μ ∈ windowRange p, a α 0 μ ≤ 1) (u : σ → (ZMod (p ^ n))ˣ)
    {Δ : Type} {Z : MixedSampleSpace → Δ} (κ : σ → Δ → ZMod (p ^ n)) {E : MixedSampleSpace → σ → ZMod (p ^ n)} (hE : IsUniformLocal E)
    (hi : Indep E Z) :
    Cone.lNeCard S n a (fun ω α => (u α : ZMod (p ^ n)) * E ω α + κ α (Z ω)) ⊞₂ entropyFiltration W Z =
      Cone.lNeCard S n a E ⊞₂ entropyFiltration W Z := by
  classical
  obtain ⟨hEImpl, hi'⟩ := hi.mvPolynomialDvdAeval hE fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
  have key := addIdentity_10 (Cone.spanIdentityEqv S ha).eqv (Cone.hEAddMonoidHomGt S ha h1) hEImpl hi' fun d α => κ α d
  have hcoord : ∀ α, IsUniformLocal fun ω => E ω α := fun α =>
    hE.comp (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
  have mkRep : Cone.lNeCard S n a (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (E ω)) =
      Cone.lNeCard S n a E :=
    spanIdentity fun α _ => Cone.spanRangeIdentity_8 S (ha α) (u α) (hcoord α)
  rw [mkRep, one_smul] at key
  exact key

end ZeroFreeHalfPlane.Field
