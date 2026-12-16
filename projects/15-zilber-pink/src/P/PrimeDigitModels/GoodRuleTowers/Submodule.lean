module
public import P.PrimeDigitModels.GoodRuleTowers.LeShift
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Right

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.TripleIndATheory
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {n : ℕ} {x y z : PrimePowerFiltrationRule W n}

private def triImpl (x y z : PrimePowerFiltrationRule W n) (A D Z : MixedSampleSpace → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (hz : Eqv z) {A D Z : MixedSampleSpace → ZMod (p ^ n)}
  (h : DependsOnIndATheory.LeadInlCarrier A D Z) (hZImpl : IsUniformLocal Z)
include hx hy hz h hZImpl

private theorem triIdentity_8 : triImpl x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (distIdentity_3 h.indA (hx.isCentered A h.indAInProof) (hx.eqv.aevalEqU h.indAInProof)
    ((hy.eqv.aevalEqU h.indAInProof_2).mono (DependsOnIndATheory.submoduleInjective D Z))
    ((hz.aevalEqU hZImpl).mono (DependsOnIndATheory.submoduleInjective_2 D Z))).2

private theorem triIdentity_10 : triImpl x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [triIdentity_8 hx hy hz h hZImpl, boxMidIdentityEq (x A)]
  exact (distIdentity_3 h.indepInProof_8 (hy.isCentered D h.indAInProof_2) (hy.eqv.aevalEqU h.indAInProof_2)
    ((hx.eqv.aevalEqU h.indAInProof).mono (DependsOnIndATheory.submoduleInjective A Z))
    ((hz.aevalEqU hZImpl).mono (DependsOnIndATheory.submoduleInjective_2 A Z))).2.symm

private theorem triIdentity_5 {κ : ZMod (p ^ n)} (s : IsDenseHjTheory.LeShift κ x y) :
    triImpl x y z (fun ω => A ω + κ * D ω) D Z = triImpl x y z A D Z := by
  rw [triIdentity_8 hx hy hz (h.left fun q => κ * q.1) hZImpl, triIdentity_8 hx hy hz h hZImpl, s A D h.valuationIdentity_2]

omit [W.IsDense] hx hy hz in
private theorem triIdentity_3 {κ : ZMod (p ^ n)} (s : IsDenseHjTheory.LeShift κ y z)
    (A' : MixedSampleSpace → ZMod (p ^ n)) :
    triImpl x y z A' (fun ω => D ω + κ * Z ω) Z = triImpl x y z A' D Z := by
  rw [triImpl, triImpl, s D Z (indepIff.2 ⟨h.indAInProof_2, hZImpl, h.valueEqZero_69⟩)]

private theorem triIdentity_9 {κ κ' : ZMod (p ^ n)} (s : IsDenseHjTheory.LeShift κ x y)
    (s' : IsDenseHjTheory.LeShift κ' y z) :
    triImpl x y z (fun ω => A ω + κ * κ' * Z ω) D Z = triImpl x y z A D Z := by
  have h₁ : DependsOnIndATheory.LeadInlCarrier (fun ω => A ω + -κ * D ω) D Z := h.left fun q => -κ * q.1
  rw [show (fun ω => A ω + κ * κ' * Z ω) = fun ω => A ω + -κ * D ω + κ * (D ω + κ' * Z ω) from
    funext fun ω => by ring, ← triIdentity_3 h hZImpl s',
    triIdentity_5 hx hy hz (h₁.right (κ' * ·)) hZImpl s, triIdentity_3 h hZImpl s',
    ← triIdentity_5 hx hy hz h₁ hZImpl s]
  congr 1; funext ω; ring

end Triple

theorem submoduleInProof_185 (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)}
    (s : IsDenseHjTheory.LeShift κ x y) (s' : IsDenseHjTheory.LeShift κ' y z) : IsDenseHjTheory.LeShift (κ * κ') x z :=
  fun E E' hE => by
  obtain ⟨u, u', ind⟩ := indepIff.1 hE
  obtain ⟨D, hD⟩ := DependsOnIndATheory.qEqZero u ind
  have key := triIdentity_9 hx hy hz hD u' s s'
  rw [triIdentity_10 hx hy hz (hD.left fun q => κ * κ' * q.2) u', triIdentity_10 hx hy hz hD u'] at key
  have fix : ∀ F, IsUniformLocal F → IsDeterminedBy F (pairVariables E E') → IsFixedByStabilizer (pairVariables E E') (x F ⊞₂ z E') := fun F hF hFE =>
    (submoduleMatrixIsClosed _).1.box _ ((hx.eqv.aevalEqU hF).mono hFE) _ ((hz.aevalEqU u').mono (DependsOnIndATheory.submoduleInjective_2 E E'))
  have c := (distIdentity_3 hD.indepInProof_8 (hy.isCentered D hD.indAInProof_2) (hy.eqv.aevalEqU hD.indAInProof_2)
    (fix _ (indepIff.1 (IsDenseHjTheory.addGt_4 hE (κ * κ'))).1
      fun ω ω' e => by simp_all [Prod.ext_iff]) (fix E u (DependsOnIndATheory.submoduleInjective E E'))).1
  simpa [key] using c

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.TripleIndATheory
