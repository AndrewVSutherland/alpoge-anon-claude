import P.PadicFrobeniusMethod.FrobeniusDeformations.RescaleToLoc
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusDeformations.RedColIdentity
import P.PadicFrobeniusMethod.FrobeniusDeformations.RedFrame
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.X
open Matrix Dt K FrobeniusMatrices IsLocalRing MvPowerSeries
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates Over)
section
variable {n l p : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] {X' Y G G₁ k : FlipCondition n A}
end
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p}
theorem mvPolynomialTop_9 (k : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 4)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) submoduleSubmonoidEnd) (finrankIdentityNeZero : PrimeLiftCondition) (bothIdealIdentity : MvPolynomialTopCondition_14) : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 5)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) MvPowerSeriesIsReducedIdealRescale := PureShimura.PadicFrobenius.X.ExponentiationCondition.up ( (k.depGt ((mvPolynomialMono bothIdealIdentity).depGt (mvPolynomialMono (idealMemSpanSingletonSelf finrankIdentityNeZero)))).mono
  fun _ ⟨κ, ⟨_, v⟩, _, u⟩ => ⟨κ, finrankIdentityNeZero, v, fun r N 𝔞 => let ⟨_, _, _, w, w', _, s, t, _⟩ := 𝔞.ok
    let ⟨h1, h2, h3, _⟩ := (u _ _ N _ _ _ κ.pW s).2.2 1 _ _ _ _ r.finrankEqSubmodule.1 t; ⟨h1, h2 ▸ w, h3 ▸ w'⟩⟩)
variable {L L' N d : ℕ} {r : subringPadicAlgCl e.toLoc} {𝔞 : AdImpl r N} {P P' Q Q' : Pt e}
namespace MvPowerSeriesIsReducedIdealRescale
variable (κ : MvPowerSeriesIsReducedIdealRescale e)
include κ
section
variable {a : EtaleCoordinates e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 L) {G k : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)} {f : a.R →+* SubmoduleSystemMatrixCondition 1 e.W}
include ha
end
variable {a a' c : EtaleCoordinates e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W}
theorem coprimeX (etaleLamMatrix : redFrame (rfl : MvPolynomialTopCondition_33 = ExponentiationCondition (naturalInProof_36 := _) (Sₜ := _) _) e) (cp : L.Coprime p) (hc : c ∈ e.𝒜 _) {η g x'' E} (o : Over c a' η g 1)
    (w : c.subringInProof_3 (e.ι.comp x'') Q.y E) (s : 𝔞.MatrixTranslateIsSymmPhaseCases a a' x (x''.comp η) P Q) : 𝔞.MatrixTranslateIsSymmPhaseCases a c x x'' P Q := by
  obtain ⟨ha, ha', endInProof_4, mQ, f, k, f', k', rfl, e', T, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have c1 := Nat.coprime_one_left p
  have expLeNorm := dvd_mul_right 3 L
  have wn := comapIdentity_4 (κ.mulEqSum r N 𝔞).1.wn.2 (r.φ₁ ^ N : _ →+* _)
  have subfieldInProof_4 := famLoc F' constantCoeff (constantCoeffIdentity r)
  rw [e'] at subfieldInProof_4 W'
  obtain ⟨⟨f₁, k₁⟩, ⟨F₁, rfl, e₁⟩, -⟩ := κ.finrankBound_3 (r := r) hc wn ((κ.mulIff_13 hc κ.pW κ.liftInProof ha' c1 botLtIdentity o).2 subfieldInProof_4)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((κ.finrankBound_3 ha' wn subfieldInProof_4).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨κ.mulIffMulAssoc hc κ.pS (κ.liftInProof_8 r) ha' c1 botLtIdentity o F₁, rfl, Matrix.map_mul.trans ((congrArg (· * _) e₁).trans
      ((mul_assoc _ _ _).trans ((congrArg _ (mulEqOne_23 _)).trans (mul_one _))))⟩ ⟨F', e', rfl⟩)
  have pd := κ.pderivEqTotalDegree r.ringHomDFunLike.1
  obtain ⟨z, m, rfl⟩ := κ.generalTypeAdjoin_2 hc (x := r.ι.comp f₁) pd ha' o (t (.id _)).1
  obtain ⟨Y₁, t₁⟩ := κ.existsValuationBoundX hc pd m
  obtain rfl := κ.yIdentity_12 ha' pd (t (.id _)).1 (κ.idealComapMulAssoc hc pd m ha' o t₁) t
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.existsIsUnit_2 ha T.1 hs
  refine ⟨ha, hc, endInProof_4, mQ, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, e₁ ▸ eIdentitySubringSubtype κ.submoduleSubgroup expLeNorm expLeNorm o w W'⟩, z, Y₁, t₁,
    etaleLamMatrix L cp a ha _ _ _ (ringHomDFunLike r) N a' ha' c hc η g _ _ G₁ z _ o fr u (κ.degreeOfEqMinpoly hc w pd m) ?_⟩
  convert ψ using 1
  have i := mulEqOne_18 (g := g) (r.ι.comp f₁)
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (mulEqOne_23 (g := g) f₁), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g.1.map z * (Y₁ * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _))).symm
end MvPowerSeriesIsReducedIdealRescale
end PureShimura.PadicFrobenius.X
