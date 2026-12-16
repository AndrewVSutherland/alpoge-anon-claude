module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open KaehlerDifferential

namespace CharZeroAlgebraMapCondition

variable {g : ℕ} {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private lemma sMulCommClass : SMulCommClass L' K K' :=
  ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩

attribute [local instance] sMulCommClass

variable (g L K L' K') in
private def exteriorPowerMulti_3 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  { ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      fun _ => (KaehlerDifferential.map L L' K K').restrictScalars K with
    map_eq_zero_of_eq' := fun v i j hvImpl hij =>
      (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
        (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [hvImpl]) hij }

variable (g L K L' K') in
private def exteriorPowerAlternatingMapLinear_2 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (exteriorPowerMulti_3 g L K L' K')

private lemma exteriorPowerEqAlgebraMap (c : K) (x : Fin g → K) :
    exteriorPowerAlternatingMapLinear_2 g L K L' K' (c • exteriorPower.ιMulti K g fun j => D L K (x j)) =
      algebraMap K K' c • exteriorPower.ιMulti K' g fun j => D L' K' (algebraMap K K' (x j)) := by
  rw [LinearMap.map_smul, exteriorPowerAlternatingMapLinear_2, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    algebraMap_smul]
  simp [exteriorPowerMulti_3]

private lemma algebraMapIdentity_322 (φ : K) (x : Fin g → K) :
    exteriorPowerAlternatingMapLinear_2 g L K L' K' (natDegreeIdentity L φ x) = natDegreeIdentity L' (algebraMap K K' φ) (algebraMap K K' ∘ x) :=
  exteriorPowerEqAlgebraMap φ x

theorem algebraMapEqZero_8 {n : ℕ} (φ : Fin n → K) (x : Fin n → Fin g → K) (h : ∑ j, natDegreeIdentity L (φ j) (x j) = 0) :
    ∑ j, natDegreeIdentity L' (algebraMap K K' (φ j)) (algebraMap K K' ∘ x j) = 0 := by
  have := congrArg (exteriorPowerAlternatingMapLinear_2 g L K L' K') h
  simpa [map_sum, algebraMapIdentity_322] using this

end CharZeroAlgebraMapCondition

public theorem letIToAlgebra_9 : ConeConditionCondition_13 := by
  intro hB L F L' F' _ _ _ _ _ _ _ a ψ g n φ x hψ
  letI : Algebra L L' := a.toAlgebra
  letI : Algebra F F' := ψ.toAlgebra
  letI : Algebra L F' := ((algebraMap L' F').comp a).toAlgebra
  haveI : IsScalarTower L L' F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L F F' := IsScalarTower.of_algebraMap_eq fun r => (RingHom.congr_fun hψ r).symm
  have fwd : ∀ {n : ℕ} (φ : Fin n → F) (x : Fin n → Fin g → F), ∑ j, natDegreeIdentity L (φ j) (x j) = 0 →
      ∑ j, natDegreeIdentity L' (ψ (φ j)) (ψ ∘ x j) = 0 := fun φ x h => CharZeroAlgebraMapCondition.algebraMapEqZero_8 (L := L) (L' := L') φ x h
  refine ⟨fwd φ x, fun _ ⟨T, hT⟩ h => ?_⟩
  obtain ⟨c, hc, -⟩ := ((hB L F g T).2.2 hT).1 (∑ j, natDegreeIdentity L (φ j) (x j))
  have h2 : ∑ j : Fin (n + 1), natDegreeIdentity L ((Fin.cons (-c) φ : Fin (n + 1) → F) j)
      ((Fin.cons T x : Fin (n + 1) → Fin g → F) j) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hc]
    simp only [natDegreeIdentity, neg_smul, neg_add_cancel]
  have h3 := fwd _ _ h2
  rw [Fin.sum_univ_succ] at h3
  simp only [Fin.cons_zero, Fin.cons_succ] at h3
  rw [h, add_zero] at h3
  haveI : CharZero L' := charZero_of_injective_algebraMap a.injective
  have hind : AlgebraicIndependent L' (ψ ∘ T) :=
    (hT.1.map' (f := IsScalarTower.toAlgHom L F F') ψ.injective).extendScalars L'
  have hNeInProof := ((hB L' F' g (ψ ∘ T)).2.1).mp hind
  have hsmImpl : natDegreeIdentity L' (ψ (-c)) (ψ ∘ T) = ψ (-c) • natDegreeIdentity L' 1 (ψ ∘ T) := by simp [natDegreeIdentity, smul_smul]
  rw [hsmImpl] at h3
  have hc0 : c = 0 := by simpa using (smul_eq_zero.mp h3).resolve_right hNeInProof
  rw [hc, hc0]
  simp [natDegreeIdentity]

end Arithmetic.AbelianHeights.Dual
