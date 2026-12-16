import P.PadicFrobeniusMethod.WeightSupportedMatrices.ElimZeroCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.A
open Matrix Dt K
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank submoduleAddSubmonoid MvPolynomialIsHomogeneousCondition_4 EtaleCoordinates)
section
variable {n l m : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p} {P Q P' Q' : Pt e} {y y' : MatrixMvPolynomialCondition D.n ℝ}
  {a u η : FlipCondition D.n (expAevalIdentity p)} {c : EtaleCoordinates e.w C e.s 3} {h : FlipCondition e.s.N ℂ} {τ τ₂ : ℂ ≃+* ℂ} {τ' τ₂' : e.w.V →+* e.w.V}
variable (h3 : 3 < p) (fn : YUCondition) (G : TwoFamGenSymData e τ τ')
include h3 fn G
omit h3 fn G
theorem selGrp_10 (grp : MvPolynomialTopCondition_7) (fn : YUCondition) : MvPolynomialTopCondition_18 := fun D C g selImpl => by
  obtain ⟨c1, -, grp⟩ := grp D C g selImpl
  refine ⟨c1 + 3, by omega, fun p _ e he hc f P => ?_⟩
  obtain ⟨-, G2, MvPolynomialIdealCondition, subgroupInProof_6, -⟩ := grp p e he (by omega)
  have h3 : 3 < p := by omega
  obtain ⟨⟨_, G'⟩, G⟩ := powEqAlgebraMap h3 fn subgroupInProof_6
  obtain ⟨τ', G⟩ := G f
  have co : ∀ (f : ℕ) a, ((e.σ ^ f : e.K ≃+* e.K) a : ℂ) = (e.v.σ ^ f : ℂ ≃+* ℂ) a := fun f a => by
    induction f with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ f ih => rw [pow_succ', pow_succ']; exact (e.hK.1 _).trans (congrArg e.v.σ ih)
  exact ⟨fun c x h u => (existsDerivation h3 fn G u).imp fun _ t => t.1, fun P' s => ⟨fun Q Q' s' =>
    ⟨aIdentity_58 h3 fn G s s', yMembershipCoprimeMatrix h3 fn G s s', subringInProof_217 h3 fn G s s'⟩, fun η g => existsDerivationMatrix h3 fn G (subringCover MvPolynomialIdealCondition) s (G2 g),
    finrankIdentity_69 s _ (co f), fun P'' s' => by rw [pow_succ']; exact measureCoprimeMatrix h3 fn G G' s s', fun h b => toRingHomSubtype_2 h3 fn G s _ (co f) fun a =>
      RingEquiv.congr_fun ((pow_succ e.σ f).symm.trans (pow_succ' e.σ f)) a⟩⟩
end PureShimura.PadicFrobenius.A
