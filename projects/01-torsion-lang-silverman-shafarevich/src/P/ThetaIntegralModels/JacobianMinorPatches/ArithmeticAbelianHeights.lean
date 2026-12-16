module
public import P.ThetaIntegralModels.ThetaFunctionCharts.IsNoetherianRingCharZeroCondition
public import P.ThetaIntegralModels.JacobianMinorPatches.IsReducedRankCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open MvPolynomial Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

variable (B : Type) {K ι : Type} [CommRing B] [Field K] [Algebra B K]

def submoduleLeSum (y : ι → K) : Subalgebra B K :=
  Algebra.adjoin B (Set.range fun p : ι × ι => y p.1 / y p.2)

theorem subsetAdjoinMem_2 (y : ι → K) (a c : ι) : y a / y c ∈ submoduleLeSum B y :=
  Algebra.subset_adjoin ⟨(a, c), rfl⟩

theorem chartBound (y : ι → K) (c : ι) : chartImpl B y c ≤ submoduleLeSum B y :=
  Algebra.adjoin_mono (by rintro _ ⟨a, rfl⟩; exact ⟨(a, c), rfl⟩)

def valInvSubtype {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) : (submoduleLeSum B y)ˣ where
  val := ⟨y a / y o, subsetAdjoinMem_2 B y a o⟩
  inv := ⟨y o / y a, subsetAdjoinMem_2 B y o a⟩
  val_inv := Subtype.ext (by simp [div_mul_div_cancel₀ (hy o), hy a])
  inv_val := Subtype.ext (by simp [div_mul_div_cancel₀ (hy a), hy o])

def chartInProof (y : ι → K) (c : ι) : chartImpl B y c →ₐ[B] submoduleLeSum B y :=
  Subalgebra.inclusion (chartBound B y c)

def iteratedPreimage_2 (y : ι → K) (o : ι) (m : ℕ) : iteratedPreimage B y m →ₗ[B] submoduleLeSum B y where
  toFun s := ⟨s / y o ^ m, chartBound B y o (aevalMemChart s.2 o)⟩
  map_add' _ _ := Subtype.ext (add_div _ _ _)
  map_smul' _ _ := Subtype.ext (smul_div_assoc _ _ _)

abbrev evalEqZero_4 (y : ι → K) : Ideal (MvPolynomial ι B) := RingHom.ker (aeval (R := B) y)

variable (T : Type) [CommRing T] [Algebra B T]

def unitsTensorProduct {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) : (T ⊗[B] submoduleLeSum B y)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight (R := B) (A := T) (B := submoduleLeSum B y)).toMonoidHom
    (valInvSubtype B hy o a)

abbrev idealMvPolynomial_18 (y : ι → K) : Ideal (MvPolynomial ι T) :=
  (evalEqZero_4 B y).map (MvPolynomial.map (algebraMap B T))

def algebraTensorModuleRid {M : Type} [AddCommGroup M] [Module B M] (l : M →ₗ[B] B) : T ⊗[B] M →ₗ[T] T :=
  (AlgebraTensorModule.rid B T T).toLinearMap ∘ₗ l.baseChange T

def ChartMembershipChartCondition (y : ι → K) : Prop :=
  ∀ a c, (1 : T) ⊗ₜ[B] (⟨_, chartMembership y a c⟩ : chartImpl B y c) ∈
    nonZeroDivisors (T ⊗[B] chartImpl B y c)

def InjectiveTensorProductCondition (y : ι → K) : Prop :=
  ∀ c, Function.Injective (Algebra.TensorProduct.map (AlgHom.id T T) (chartInProof B y c))

def InjectiveIteratedPreimageCondition {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (n : ℕ) : Prop :=
  ∀ m, n ≤ m → Function.Injective ((iteratedPreimage_2 B y o m).baseChange T) ∧
    ∀ z : T ⊗[B] submoduleLeSum B y, (∀ c, (((unitsTensorProduct B T hy o c)⁻¹ : (T ⊗[B] submoduleLeSum B y)ˣ) :
      T ⊗[B] submoduleLeSum B y) ^ m * z ∈ subalgebraInProof_24 T (unitsTensorProduct B T hy o) c) ↔
        z ∈ LinearMap.range ((iteratedPreimage_2 B y o m).baseChange T)

def IsSmoothIsSaturatedCondition [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (n : ℕ) : Prop :=
  Function.Injective (algebraMap T (T ⊗[B] submoduleLeSum B y)) ∧ InjectiveTensorProductCondition B T y ∧
    IdealMvPolynomialAevalEqZeroLinear (idealMvPolynomial_18 B T y) (unitsTensorProduct B T hy o) ∧
    (∀ q m, n ≤ m → LinearMapMulLeftCondition (idealMvPolynomial_18 B T y) q m) ∧ InjectiveIteratedPreimageCondition B T hy o n

def arithmeticAbelianHeights_10 {A : Type} [CommRing A] {g : ℕ} (u : A) (i : Fin g) : A :=
  if (i : ℕ) = 0 then 1 else u

end Arithmetic.AbelianHeights.MinorPatches
