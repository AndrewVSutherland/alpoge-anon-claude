module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeights

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open MvPolynomial Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

def InjectiveAlgebraMapCondition_2 : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] (g : ℕ) (y : ι → K)
    (P : DerivDerivationVolumeMinorData B ν g y), Function.Injective (algebraMap B K) →
    (∀ E E' j f, algebraMap B K (P.minor E) * P.field E' j f =
      ∑ i, algebraMap B K (P.minor (Function.update E' j (E i))) * P.field E i f) ∧
    (∀ E E' j e, P.minor E * P.minor (Function.update E' j e) =
      ∑ i, P.minor (Function.update E' j (E i)) * P.minor (Function.update E i e)) ∧
    (∀ E i j, P.minor (Function.update E j (E i)) = if i = j then P.minor E else 0) ∧
    ∀ E E', (Matrix.of fun b i => P.minor (Function.update E' b (E i))).det * P.minor E' =
      P.minor E' ^ g * P.minor E

def ChartAdjoinCondition : Prop :=
  ∀ (B K ι : Type) [CommRing B] [Field K] [Algebra B K] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι),
    (∀ c (v : submoduleLeSum B y), v ∈ subalgebraInProof_24 B (valInvSubtype B hy o) c ↔ (v : K) ∈ chartImpl B y c) ∧
    Algebra.adjoin B (Set.range (fun a => (valInvSubtype B hy o a : submoduleLeSum B y)) ∪
      Set.range fun a => (((valInvSubtype B hy o a)⁻¹ : (submoduleLeSum B y)ˣ) : submoduleLeSum B y)) = ⊤ ∧
    ∀ c, Algebra.Smooth B (chartImpl B y c) →
      Algebra.FormallySmooth B (subalgebraInProof_24 B (valInvSubtype B hy o) c)

def DerivKaehlerDifferentialCondition {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}
    (P : DerivDerivationVolumeMinorData B ν g y) : Prop :=
  ∀ (m : ℕ) (u v : Fin m → submoduleLeSum B y), (∀ j, ∑ i, (u i : K) * P.deriv j (v i) = 0) →
    ∑ i, u i • KaehlerDifferential.D B (submoduleLeSum B y) (v i) = 0

def ArithmeticAbelianHeightsCondition_179 : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] (g : ℕ) (y : ι → K)
    (P : DerivDerivationVolumeMinorData B ν g y) (c : ι), (∀ a, y a ≠ 0) → P.ChartDerivCondition c → DerivKaehlerDifferentialCondition P

def IsUnitMinorCondition : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] [Nonempty ι] (g : ℕ) (y : ι → K)
    (P : DerivDerivationVolumeMinorData B ν g y) (E : Fin g → ν), (∀ a, y a ≠ 0) → IsUnit (P.minor E) →
    DerivKaehlerDifferentialCondition P → ∃ e : Module.Basis (Fin g) (submoduleLeSum B y) Ω[submoduleLeSum B y⁄B],
      (∀ (v : submoduleLeSum B y) i, algebraMap B K (arithmeticAbelianHeights_10 (P.minor E) i) *
        (e.repr (KaehlerDifferential.D B (submoduleLeSum B y) v) i : K) = P.field E i v) ∧
      ∀ c a, ∃ (m : ℕ) (u v : Fin m → submoduleLeSum B y),
        (∀ i, (u i : K) ∈ chartImpl B y c ∧ (v i : K) ∈ chartImpl B y c) ∧
          e a = ∑ i, u i • KaehlerDifferential.D B (submoduleLeSum B y) (v i)

def CharZeroInjectiveCondition : Prop :=
  ∀ (A K : Type) [CommRing A] [Field K] [CharZero K] (i : A →+* K) (σ : K →+* K),
    Function.Injective i →
    AddSubgroup.closure (⋃ d : ℤ, {v : A | σ (i v) = 2 ^ d * i v}) = ⊤ →
    ∀ (V : Type) [CommRing V] (ξ : A →+* V) (τ : Vˣ), ∃ finiteIndexInProof : A →+* V,
      ∀ (d : ℤ) (v : A), σ (i v) = 2 ^ d * i v → finiteIndexInProof v = (τ ^ d : Vˣ) * ξ v

def IsDomainIsFractionRingCondition_3 : Prop :=
  ∀ (k A L : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Field L] [Algebra A L]
    [IsFractionRing A L] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (t : kˣ),
    ∃ (s : A →ₐ[k] A) (σ : L →+* L), (∀ d, ∀ a ∈ 𝒜 d, s a = (t : k) ^ d • a) ∧
      ∀ a, σ (algebraMap A L a) = algebraMap A L (s a)

def AlgebraMapCondition_24 : Prop :=
  ∀ (B T S V : Type) [CommRing B] [CommRing T] [CommRing S] [CommRing V] [Algebra B T]
    [Algebra B S] (α : T →+* V) (γ : S →+* V),
    (∀ b, α (algebraMap B T b) = γ (algebraMap B S b)) →
      ∃ ψ : T ⊗[B] S →+* V, ∀ t s, ψ (t ⊗ₜ s) = α t * γ s

theorem algebraMapToAlgebra_5 : AlgebraMapCondition_24 := fun B T S V _ _ _ _ _ _ α γ h => by
  let := (α.comp (algebraMap B T)).toAlgebra
  exact ⟨(Algebra.TensorProduct.lift (R := B) (S := B) ⟨α, fun _ => rfl⟩ ⟨γ, fun b => (h b).symm⟩
    fun _ _ => .all _ _).toRingHom, fun _ _ => rfl⟩

end Arithmetic.AbelianHeights.MinorPatches
