module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.EvalGt
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.RegAt
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AevalIdentity
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogNonneg

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.MvPowerSeriesPderivTheory
open NumberField MvPolynomial Arithmetic.V.EffectiveForm

variable {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {carrierInProof_17 : Type} [Fintype carrierInProof_17]
  {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} {ω : MvPolynomialHomogeneousIsData_2 ρ} {F : Type} [Field F] [Algebra k F]
  {ι T : Type} {x : ι → F} {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}
  {arithmeticInProof_3 : T → ι → MvPolynomial ι ℤ} {m derivOfComplex : ℕ}

theorem sizedPointSubmodule_2 (hD : IntermediateFieldAdjoinCondition_2 g θ ρ ω) (hgm : g ≤ m) (o : Fin (r + 1))
    (pointSubmodule : Fin (r + 1) → ι) (realInProof_69 : ι) (hAlgebraMapIdentity_14 : x realInProof_69 = algebraMap k F θ)
    (hAlgebraMapIdentity_13 : w realInProof_69 = algebraMap F (MvPowerSeries T F) (x realInProof_69)) (hDb : ∀ t l, Bounded derivOfComplex (arithmeticInProof_3 t l))
    (hDw : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (arithmeticInProof_3 t l)) (a : Fin ω.g)
    (t : T) : SizedImpl w J 1 (2 * m + derivOfComplex) (mvPowerSeries_9 ω o w pointSubmodule a t) := by
  have hr := hD.addLeG
  have hc := hD.arithmeticIdentity
  have hcoefImpl : ∀ l, SizedImpl w J 0 g (aeval (fun l ↦ w (pointSubmodule l)) (ω.c a o l)) := by
    intro l
    obtain ⟨q, hq, hs⟩ := hc a o l
    set y : Option (Fin (r + 1)) → MvPowerSeries T F := fun o' ↦ o'.elim (w realInProof_69) (w ∘ pointSubmodule)
    have hy : y none = algebraMap k (MvPowerSeries T F) θ := by
      simp only [y, Option.elim_none, hAlgebraMapIdentity_13, hAlgebraMapIdentity_14, ← IsScalarTower.algebraMap_apply]
    have hspec := aevalIdentity_48 (L := MvPowerSeries T F) θ q y hy
    rw [hs] at hspec
    have hAevalEqIdeal : aeval y q = aeval w (rename (fun o' ↦ o'.elim realInProof_69 pointSubmodule) q) := by
      rw [aeval_rename]
      exact congrArg (fun z ↦ aeval z q) (funext fun o' ↦ by cases o' <;> rfl)
    have hArgIdentity_5 : aeval (fun l ↦ w (pointSubmodule l)) (ω.c a o l) =
        aeval w (rename (fun o' ↦ o'.elim realInProof_69 pointSubmodule) q) := by
      rw [← hAevalEqIdeal]
      simp only [MvPolynomial.aeval_def, algebraMap_int_eq] at hspec ⊢
      rw [RingHom.ext_int (algebraMap ℤ (MvPowerSeries T F)) (Int.castRingHom _)]
      exact hspec.symm
    rw [hArgIdentity_5]
    exact sizedDim_2 (Bounded.rename _ hq)
  have htermImpl : ∀ l ∈ (Finset.univ : Finset (Fin (r + 1))), SizedImpl w J 1 (g + derivOfComplex)
      (aeval (fun l ↦ w (pointSubmodule l)) (ω.c a o l) * MvPowerSeries.pderiv t (w (pointSubmodule l))) := by
    intro l _
    simpa using (hcoefImpl l).mul (sizedMvPowerSeries hDb hDw t (pointSubmodule l))
  have hsum := SizedImpl.mprInProof Finset.univ htermImpl
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  exact hsum.mono (by omega)

theorem sizedPointSubmodule (hD : IntermediateFieldAdjoinCondition_2 g θ ρ ω) (hgm : g ≤ m) (o : Fin (r + 1))
    (pointSubmodule : Fin (r + 1) → ι) (realInProof_69 : ι) (hAlgebraMapIdentity_14 : x realInProof_69 = algebraMap k F θ)
    (hAlgebraMapIdentity_13 : w realInProof_69 = algebraMap F (MvPowerSeries T F) (x realInProof_69)) (hDb : ∀ t l, Bounded derivOfComplex (arithmeticInProof_3 t l))
    (hDw : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (arithmeticInProof_3 t l)) {n : ℕ}
    (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) :
    SizedImpl w J n (n * (2 * m + derivOfComplex + n)) (mvPowerSeries_12 ω o w pointSubmodule ν I) := by
  have h := SizedImpl.det (M := Matrix.of fun i j ↦ mvPowerSeries_9 ω o w pointSubmodule (I i) (ν j))
    (fun i j ↦ sizedPointSubmodule_2 hD hgm o pointSubmodule realInProof_69 hAlgebraMapIdentity_14 hAlgebraMapIdentity_13 hDb hDw (I i) (ν j))
  simpa [mvPowerSeries_12, Fintype.card_fin] using h

end Corollaries.GeneratedCotangent.MvPowerSeriesPderivTheory
