module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.UltrafilterOnePoint

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ]

theorem existsSubfieldSub (a : Action Γ M) (V : M.F) (h : ∀ g, a.smul g V = V) :
    ∃ (N : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (d : FiniteMassSubmoduleSystem.LaxHom M N) (V' : N.F) (b : Action Γ N), FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe d V V' ∧
      (∀ g, b.smul g V' = V') ∧
      (∀ g (ι : Type) [Fintype ι] (S : M.Sub ι),
        (b.hom g).app ι (d.app ι S) = d.app ι ((a.hom g).app ι S)) ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        conePairing V (fibZMod p C z s) ≤ ∑ v ∈ C, conePairing V (z v) →
          d.mapFiltration (fibZMod p C z s) = fibZMod p C (fun v => d.mapFiltration (z v)) s :=
  let ⟨D, _, N, U, V', b, hD, H⟩ := FiniteMassSubmoduleSystem.ultrafilterLeAtTop M V (IntegralMonoUltrafilterTheory.toF a) h
  ⟨N, _, V', IntegralMonoUltrafilterTheory.heightConjectureArithmetic b, H.2.1, H.2.2.2.1, fun g ι _ S => (H.2.2.1 g ι S).symm,
    fun C z s hs =>
    appGtGt p _ _ _ D U hD (IntegralMonoUltrafilterTheory.sumMemUniv C z (conePairing V) ▸ hs)⟩

theorem existsSubfieldOnePoint (V : M.F) :
    ∃ (N : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (d : FiniteMassSubmoduleSystem.LaxHom M N) (V' : N.F), FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe d V V' ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        conePairing V (fibZMod p C z s) ≤ ∑ v ∈ C, conePairing V (z v) →
          d.mapFiltration (fibZMod p C z s) = fibZMod p C (fun v => d.mapFiltration (z v)) s :=
  let ⟨N, d, V', _, h⟩ :=
    existsSubfieldSub (IntegralMonoUltrafilterTheory.heightConjectureArithmetic (FiniteMassSubmoduleSystem.ClosedAppSubAppData.triv Unit _)) V fun _ => rfl
  ⟨N, d, V', h.1, h.2.2.2⟩

end ArithmeticProofFramework.ResidueGeometry
