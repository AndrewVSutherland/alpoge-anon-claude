import P.PadicFrobeniusMethod.EtaleChartHenselLifting.CoprimeOneLeftToLoc
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialTopCondition7
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringNat
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialInstMax
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.MatrixDetCondition
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank DisjointRenamingCondition submoduleInProof_49 MvPolynomialSubringCondition)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L N d k : ℕ} {α β : FlipCondition D.n ℚ} {y y' : MatrixMvPolynomialCondition D.n ℝ} {E E' : subringInProof_4 e}
  {κ κ' : FlipCondition D.n (expAevalIdentity p)}
section
variable {a a' : MvPolynomialTotalDegreeCondition e L} {ξ finiteIndexInProof Γ}
variable (elimBound : SubringCountableCondition) {φ : a.R →+* a.R} (l : matrixInProof_3.Lift a φ) {x : a.R →+* e.W}
include elimBound l
end
variable {a a' : MvPolynomialTotalDegreeCondition e 3} {φ : a.R →+* a.R} (h3 : 3 < p) (hδ : DenEqvCondition D D p e.δ ∧ DisjointRenamingCondition e.w D e.δ) (m : a ∈ e.𝒜 3) (l : matrixInProof_3.Lift a φ)
  (f : matrixInProof_3.AddSubgroupMonoEqZeroOfNegEqZeroOf (e.Φ a φ))
include h3 hδ m l f
variable (notBallCountable : PureShimura.E.SubfieldExplicitInequalities D) (m' : a' ∈ e.𝒜 3)
include notBallCountable m'
omit h3 hδ m l f notBallCountable m' in
theorem submoduleMatrixSubring (elimBound : SubringCountableCondition) (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9) (idealIdentity : MvPolynomialTopCondition_6) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) (rtImpl : MvPolynomialTopCondition_22) (matrixEtaleLam : MvPolynomialTopCondition_17) (mulIdentityCard : MvPolynomialTopCondition_85) : MvPolynomialTopCondition_158 := fun D 𝒞 g s => by
  obtain ⟨c1, _, rtImpl⟩ := rtImpl D 𝒞 g s
  obtain ⟨c2, -, matrixEtaleLam⟩ := matrixEtaleLam D 𝒞 g s
  obtain ⟨c3Impl, -, mulIdentityCard⟩ := mulIdentityCard D 𝒞 g s
  obtain ⟨ofNatCond, -, K⟩ := mvPolynomialToLoc (mvPolynomialInstMax (submoduleInProof_18.matrixSubring ty nat idealIdentity)) D 𝒞 g s
  refine ⟨c1 + c2 + c3Impl + ofNatCond, by omega, fun p _ e u l N α valuationLtOne => ?_⟩
  have c := Nat.coprime_one_left p
  have one : PIntegralAutomorphism D p 1 := ⟨1, c, botLtIdentity⟩
  replace K : submoduleInProof_18.submoduleSubmonoidEnd p e.H e.μ ⊤ := K p e u (by omega)
  obtain ⟨E₀, ⟨F, -, -, etaleLam, -⟩, rtImpl⟩ := rtImpl p e u (by omega)
  replace matrixEtaleLam := matrixEtaleLam p e u (by omega) 1 c
  obtain ⟨ev, _, -, _, -, _, -, _, _, _, _, -, _, -, hα, -, _, _, o₁, hScInProof_31, -⟩ := id valuationLtOne
  replace mulIdentityCard := mulIdentityCard p e u (by omega) N α D.y₀ 1 1 α valuationLtOne one one (by simp) hα 1 c
  have notBallCountable := (derivationEqTop D _ s e.factorialBound).1
  obtain ⟨-, P, -, hInlIdentity_18, -⟩ := elimBound.2 p e.toLoc
  obtain ⟨a₀, m₀, x₀, F₀, u₀⟩ := e.matrixInProof_50.cover 1 (algebraicIndependentEqZero 1 D.y₀) c (by rw [adjoinIff]; exact subringMatrix_2 o₁)
  obtain ⟨φ₀, l₀⟩ := submoduleInProof_18.existsMatrixLift e m₀
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨E, o⟩, -, l, f⟩ := e.matrixInProof_50.can _ a₀ m₀ φ₀ x₀ _ F₀ l₀ u₀ (e.matrixInProof_50.hs _ a₀ m₀ φ₀ 1 1 x₀ F₀ l₀ c botLtIdentity u₀)
  obtain ⟨a₁, m₁, x₁, F₁, u₁⟩ := e.matrixInProof_50.cover 1 (algebraicIndependentEqZero α (algebraicIndependentEqZero 1 D.y₀)) c (by rw [adjoinIff]; exact subringMatrix_2 hScInProof_31)
  obtain ⟨φ₁, l₁⟩ := submoduleInProof_18.existsMatrixLift e m₁
  obtain ⟨U, x, x', Γ, fa, z, -, -, rfl, -⟩ := mulIdentityCard a m a₁ m₁ ξ x₁ E F₁ o u₁
  obtain ⟨a', m', -, -, finiteIndexInProof, φ', -, ⟨E', o'⟩, -, l', f'⟩ := e.matrixInProof_50.can _ a₁ m₁ φ₁ _ _ F₁ l₁ u₁ (by
    rw [← hs2Impl, RingHom.comp_apply, ← mapDetIsRegularEq]
    exact ((matrixEtaleLam a m a₁ m₁ N _ U x x' Γ fa).2.2.2.1 φ₁ l₁).map _)
  obtain ⟨U, x, x', Γ, fa, z, logDetEqMax, rfl, rfl, t⟩ := mulIdentityCard a m a' m' ξ finiteIndexInProof E E' o o'
  obtain ⟨psImpl, hFiniteIndexEqBy, cm, -, off, -⟩ := matrixEtaleLam a m a' m' N _ U x x' Γ fa
  have mulMemAdjoin : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp logDetEqMax
  obtain ⟨_, _, v, t'⟩ := off _ mulMemAdjoin
  obtain ⟨w, ε, k, hMulLeftCancelIdentity, hLeMulOfOneLeRightIdentity, -, hfInProof_11⟩ := rtImpl 1 c a m 1 _ E one o
  obtain rfl : z.comp x = w := RingHom.ext fun r => injectiveInProof_9 e.toLoc (RingHom.congr_fun k r)
  obtain ⟨h, b⟩ := sumCongrDotProductSmulEq elimBound l K m f fun G b => nonsingInvMulCancelRightKerRange hMulLeftCancelIdentity.1 hLeMulOfOneLeRightIdentity (diagonalInProof _) (hfInProof_11 G b)
  obtain ⟨h', b'⟩ := sumCongrDotProductSmulEq elimBound l' K m' f' (x := z.comp x') fun G b' => aIdentityAddMem (kerRange hFiniteIndexEqBy z) (IsRegular.of_ne_zero fun n => by
    obtain ⟨t1, -, _, _, -, q, t⟩ := t
    exact (isUnitIdentity q t1 t).ne_zero (((ofRealEqOne e).map_det (Γ.map z)).symm.trans (by rw [n, map_zero])))
    ((show G * _ = _ from cm _ _ z _ G P hInlIdentity_18 b b') ▸ mulEqSubmodule (kerRange (kerRange hFiniteIndexEqBy z) _) (kerRange (filterInProof_4.1 f) _))
  exact ⟨cartanMatrixIdentity notBallCountable t t' v, univIdentity_2 K.hp.2 etaleLam.del m l f notBallCountable m' (matrixInProof_124 mvPolynomialIsHomogeneous ev) t fun r k => by
    have := unfoldSearchProcedureGt (e.ι.comp z) U.j x x' Γ r
    rw [mulMemAdjoin] at this
    rw [← this, isHausdorff U.pad fun i => psImpl i r fun α y _ _ _ o t => k α y _ _ _ o t ▸ dvd_zero _, map_zero],
    continuousLinearMapInProof K.hp.2 etaleLam.del m l f notBallCountable m' elimBound l' f' t h h' (cm _ _ z _ _ P hInlIdentity_18 b b')⟩
end PureShimura.PadicEtaleCharts.MatrixDetCondition
