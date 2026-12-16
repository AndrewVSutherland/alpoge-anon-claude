module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.Chart

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace IsAlgClosedCharZeroCondition_2

variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : IsAlgClosedCharZeroCondition_2 k r) {carrierInProof_17 : Type}
  {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k}

def matrixIdentity_3 (ω : MvPolynomialHomogeneousIsData_2 ρ) (I₀ I : Fin Z.n → Fin ω.g) : Z.K :=
  Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω a (Z.D i)) I / Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω a (Z.D i)) I₀

end IsAlgClosedCharZeroCondition_2

def RegAt {ι T F : Type} [Field F] (x : ι → F) (w : ι → MvPowerSeries T F)
    (f : MvPowerSeries T F) : Prop :=
  ∃ G H : MvPolynomial ι F, eval x H ≠ 0 ∧ f * aeval w H = aeval w G

section Series

variable {k : Type} [Field k] {r : ℕ} {carrierInProof_17 : Type} {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k}
  (ω : MvPolynomialHomogeneousIsData_2 ρ) (o : Fin (r + 1)) {ι T F : Type} [Field F] [Algebra k F]
  (w : ι → MvPowerSeries T F) (pointSubmodule : Fin (r + 1) → ι)

def mvPowerSeries_9 (a : Fin ω.g) (t : T) : MvPowerSeries T F :=
  ∑ l, aeval (fun l => w (pointSubmodule l)) (ω.c a o l) * MvPowerSeries.pderiv t (w (pointSubmodule l))

def mvPowerSeries_12 {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) : MvPowerSeries T F :=
  (Matrix.of fun i j => mvPowerSeries_9 ω o w pointSubmodule (I i) (ν j)).det

def mvPowerSeries_14 {n : ℕ} (ν : Fin n ≃ T) (I₀ I : Fin n → Fin ω.g) : MvPowerSeries T F :=
  mvPowerSeries_12 ω o w pointSubmodule ν I * (mvPowerSeries_12 ω o w pointSubmodule ν I₀)⁻¹

end Series

end Corollaries.GeneratedCotangent
