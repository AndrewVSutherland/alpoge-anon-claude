import P.PadicFrobeniusMethod.EtaleChartHenselLifting.CgPad
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.MvPolynomialInstMax
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.MatrixSubringElimBound3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.N
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices PadicFrobenius.K PadicFrobenius.A
open Dt hiding mk
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over)
open MvPolynomial (eval₂Hom)
open Ideal.Quotient (mk)
section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U : PadEtaleLamMvPolynomialMvPowerData p W m} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {g g' G G' : FlipCondition n A}
end
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L L' L'' d j N : ℕ} {a a' : MvPolynomialTotalDegreeCondition e L} {b b' : MvPolynomialTotalDegreeCondition e L'} {c : MvPolynomialTotalDegreeCondition e L''}
  {α α' β β' : FlipCondition D.n ℚ} {U : supportSup e} {A : Type} [CommRing A] {y y' y'' : MatrixMvPolynomialCondition D.n ℝ} {k k' : FlipCondition D.n (expAevalIdentity p)} {E E' : subringInProof_4 e}
  {ξ : a.R →+* e.w.V} {finiteIndexInProof : a'.R →+* e.w.V} {Γ : FlipCondition e.s.N e.w.V} {η : b.R →+* a.R} {η' : b'.R →+* a'.R}
  {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
variable (κ : X.submoduleSubmonoidEnd e) (expLeNorm : 3 ∣ L)
include κ expLeNorm
omit expLeNorm
variable (ha : a ∈ e.𝒜 L)
include ha
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g β)
include hb o
omit o
variable (ha' : a' ∈ e.𝒜 L) (hb' : b' ∈ e.𝒜 L') (e3Impl : IsHausdorffCondition) {x : a.R →+* U.S} {x' : a'.R →+* U.S} {G : FlipCondition e.s.N U.S}
include ha' hb' e3Impl expLeNorm
omit κ ha hb ha' hb' e3Impl expLeNorm
theorem matrixSubringElimBound_4 (elimBound : SubringCountableCondition) (toAffinePoint : PrimeMatrixCondition) (e1 : ProdSymCondition) (e2 : SubmoduleNonnegativeCondition) (e3Impl : IsHausdorffCondition) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) (matrixEtaleLam : MvPolynomialTopCondition_17) : MvPolynomialTopCondition_85 := PureShimura.PadicFrobenius.SubgroupTopCondition.up (
  (((matrixSubring elimBound).depGt (Q := fun {D _ _ _} _ => PureShimura.E.SubfieldExplicitInequalities D) (mvPolynomialTop fun D _ _ _ e s _ => (derivationEqTop D _ s e.factorialBound).1)).depGt matrixEtaleLam).mono
    fun {D _ p _} e ⟨⟨κ, notBallCountable⟩, matrixEtaleLam⟩ N α y β β' α' ⟨_, M₀, c₀, b, hb, b', hb', U, x, x', Γ, fa, z, s, t⟩ ⟨d, cd, h⟩ ⟨d', hContDiffOnEqBy, h'⟩ r r'
      M countableMvPolynomial a ha a' ha' ξ finiteIndexInProof E E' u u' => by
  obtain ⟨d, cd, h, h'⟩ : ∃ d, Nat.Coprime d p ∧ DenEqvCondition D D d β ∧ DenEqvCondition D D d β' :=
    ⟨_, cd.mul_left hContDiffOnEqBy, X.mulOneInProof_3 h h'.1, mul_comm d' d ▸ X.mulOneInProof_3 h' h.1⟩
  obtain ⟨L, algebraMapInProof, l, l'⟩ : ∃ L, Nat.Coprime L p ∧ 3 * M₀ ∣ 3 * L ∧ M * d ^ 2 ∣ L :=
    ⟨_, c₀.mul_left (countableMvPolynomial.mul_left (cd.pow_left 2)), mul_dvd_mul_left 3 (dvd_mul_right _ _), dvd_mul_left _ _⟩
  rw [← mulIdentity_6, r, mulIdentity_6] at u'
  obtain rfl : β' * α * β⁻¹ = α' := by rw [← r, mul_assoc, mulEqOne_3 h, mul_one]
  obtain ⟨r, -, _, _, v, v', -⟩ := id t
  obtain ⟨c, m, η, g, θ, f, ζ, _, o, q, s₁, rfl, v⟩ := evalEqFderiv κ (ξ := z.comp x) hb ha countableMvPolynomial cd h algebraMapInProof l l' v u
  obtain ⟨c', m', η', g', θ', f', ζ', _, o', q', s₂, rfl, v'⟩ := evalEqFderiv κ (ξ := z.comp x') hb' ha' countableMvPolynomial cd h' algebraMapInProof l l' v' u'
  obtain ⟨T, π, x₁, x₂, w, hm, zilberPinkConjectureEqToL, k₁, k₂, rfl, rfl, rfl⟩ : ∃ (T : supportSup e) (π : _) (x₁ : c.R →+* T.S) (x₂ : c'.R →+* T.S) (w : T.S →+* e.W),
      MvPolynomialIsHomogeneousCondition U T π ∧ T.TrdegOverCondition ∧ π.comp x = x₁.comp η ∧ π.comp x' = x₂.comp η' ∧ w.comp π = z ∧ w.comp x₁ = ζ ∧ w.comp x₂ = ζ' := by
    obtain ⟨T₁, π₁, x₁, w₁, h1, -, k1Impl, rfl, rfl⟩ := ext κ m hb o toAffinePoint e1 x z ζ s₁
    obtain ⟨T, π, x₂, w, h2, zilberPinkConjectureEqToL, k2Impl, rfl, rfl⟩ := ext κ m' hb' o' toAffinePoint e1 (π₁.comp x') w₁ ζ' s₂
    exact ⟨T, _, π.comp x₁, x₂, w, h1.comp h2, zilberPinkConjectureEqToL, congrArg π.comp k1Impl.symm, k2Impl.symm, rfl, rfl, rfl⟩
  have s : w ∈ T.mvPowerSeries_2 := (hm.jjImpl w).symm.trans s
  have fa := (matrixEtaleLam M₀ c₀ b hb b' hb' N _ U x x' Γ fa).2.2.2.2.2.1 T π hm
  change ConstVarSaturationData e N b b' _ α y ((e.ι.comp w).comp (π.comp x)) ((e.ι.comp w).comp (π.comp x')) ((Γ.map π).map (e.ι.comp w)) at t
  rw [k₁, k₂] at fa t
  have expLeNorm := dvd_mul_right 3 L
  have l' : 3 * M * d ^ 2 ∣ 3 * L := by rw [mul_assoc]; exact mul_dvd_mul_left 3 l'
  have := NeZero.of_pos (Nat.mul_pos three_pos (X.powIdentity_29 algebraMapInProof))
  obtain ⟨_, etaleLam, k, fa⟩ := existsEval_2 κ expLeNorm m hb m' hb' e3Impl (dvd_mul_right _ _) o o' zilberPinkConjectureEqToL fa fun z j =>
    ⟨existsSubring_18 κ m e1 e2 e3Impl zilberPinkConjectureEqToL s v z j, existsSubring_18 κ m' e1 e2 e3Impl zilberPinkConjectureEqToL s v' z j⟩
  have t := adjoinIffSingleIdentity κ expLeNorm o o' (dvd_mul_right _ _) v v' t expSym_3 (ofRealIdentity_4 (x := x₁) (x' := x₂) (e.ι.comp w) _ _)
  obtain ⟨_, _, -, t'⟩ := (matrixEtaleLam L algebraMapInProof c m c' m' N _ _ _ _ _ fa).2.2.2.2.1 _ (freeAlgebraLePow s)
  obtain ⟨_, e', t', -⟩ := existsY t' v v'
  obtain rfl := eIdentitySubmoduleSubgroupEq κ expLeNorm notBallCountable t t' e'
  obtain ⟨_, _, fa⟩ := existsEvalMatrix κ expLeNorm m ha m' ha' e3Impl cd l' h h' q q' r r' fa t'.2.1
  exact ⟨_, _, _, _, fa, w, s, rfl, rfl, matrixInProof_339 κ expLeNorm cd l' h h' q q' r r' t expSym_3 (ofRealIdentity_4 (x := x₁) (x' := x₂) (e.ι.comp w) _ _)⟩)
end PureShimura.PadicEtaleCharts.N
