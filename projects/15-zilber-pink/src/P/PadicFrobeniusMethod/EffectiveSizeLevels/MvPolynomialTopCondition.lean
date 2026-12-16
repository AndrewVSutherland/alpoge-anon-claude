import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.EToSubring
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SubalgebraAut
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring2
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ExponentiationThreshold
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.subringInProof_3
open Matrix PureShimura.L PureShimura.ChevalleyGroups
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (StdIsUnitSepKaData)
variable {F : Type} [Field F] (O : ValuationSubring F) {a b c : Type} {n l : ℕ}
variable {O} {E E' E'' : Matrix (Fin n) b F}
variable {A A' g g' : FlipCondition n F}
variable {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ}
def MvPolynomialTopCondition_184 : Prop := PadicFrobenius.SubalgebraPrimeCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 2)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p n _ H μ _ _ => ∀ (F : Type) [Field F] (O : ValuationSubring F),
  (∀ d : ℕ, d.Coprime p → IsUnit (d : O.toSubring)) → TwoFamGenSymData H O.toSubring ∧ ∀ A A' : FlipCondition n F, MvPolynomialIsHomogeneousCondition H.L A → A * A' = 1 →
    subalgebraInProof O (A * diagonalFMembership F H μ 1 * A') → subalgebraInProof O (A * diagonalFMembership F H (-μ) 1 * A') →
    ∃ m m', MvPolynomialIsHomogeneousCondition H.L m' ∧ m' * m = 1 ∧ m' ∈ submoduleInProof_7 H F (evalGt ⊤ μ) ∧ subalgebraInProof O (A * m) ∧ subalgebraInProof O (m' * A')
theorem subalgebraAutSubmoduleMatrix : MvPolynomialTopCondition_184 := fun n l H σ => by
  obtain ⟨c, c0, h⟩ := subalgebraAut n l H σ
  obtain ⟨c', h'⟩ := Decompositions.matrixSubring_25 σ
  obtain ⟨𝒟, -, h⟩ := h ⊤
  refine ⟨c + c', by omega, fun _ p μ hp k w F _ O u => ?_⟩
  have v : ∀ c < p, IsUnit (c.factorial : O.toSubring) := fun c k => u _ (hp.coprime_factorial_of_lt k).symm
  have γ := h' c' le_rfl _ (v c' (by omega))
  obtain ⟨r, m, q⟩ := Decompositions.mulEqOne_25 (v c (by omega))
  replace q : r * c.factorial = 1 := by simpa [mul_comm] using q
  refine ⟨γ.toTwoFamGenSymData, fun A A' a e => ?_⟩
  obtain ⟨δ, ⟨-, k, hk, s⟩, -⟩ := (h F ⟨r, trivial, q⟩ A).1 ⟨⟨⟨A, A', e, mul_eq_one_comm.1 e⟩, rfl⟩, a⟩
  exact matrixMembership γ w a e (valuationIdentityIdentity_5 (γ.map O.toSubring.subtype).two ▸ hk) (subalgebraInProof.smul (g := δ.map Int.cast) (fun _ _ => intCast_mem O _) m)
    (by rw [Matrix.smul_mul, ← s, smul_smul, q, one_smul])
end PureShimura.PadicEtaleCharts.subringInProof_3
