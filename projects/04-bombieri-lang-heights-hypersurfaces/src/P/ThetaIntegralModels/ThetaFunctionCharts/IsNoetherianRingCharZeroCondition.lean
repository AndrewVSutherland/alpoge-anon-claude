module
public import P.ThetaIntegralModels.ThetaFunctionCharts.IdealEqTop
public import P.ThetaNullHeights.GradedReductionModels.RedCoord
public import P.ThetaIntegralModels.UniformCechExactness.LinearOrderIsEmptyCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Arithmetic.CharZeroOpensCondition TensorProduct

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

variable (K) in
def localizationAwayMap (h : R) : Subalgebra R K := Algebra.adjoin R {(algebraMap R K h)⁻¹}

def depInProof_12 {ι : Type} (y : ι → K) {m : ℕ} (β : Fin m → ι) : K := ∏ i, y (β i)

theorem depMemIteratedPreimage (B : Type) [CommRing B] [Algebra B K] {ι : Type} (y : ι → K) {m : ℕ}
    (β : Fin m → ι) : depInProof_12 y β ∈ iteratedPreimage B y m := by
  induction m with
  | zero => simp [depInProof_12, iteratedPreimage, Submodule.one_eq_span]
  | succ m ih =>
    rw [depInProof_12, Fin.prod_univ_castSucc, iteratedPreimage, pow_succ]
    exact Submodule.mul_mem_mul (ih _) (Submodule.subset_span ⟨_, rfl⟩)

variable (R K) in
structure OpenFrameMemberRedData (g : ℕ) where
  carrierInProof_3 : Type
  carrierInProof_4 : Type
  Open : Type
  SubfieldWittVectorCondition : Type
  Frame : Type
  Member : Type
  [carrierInProof_41 : Fintype carrierInProof_3]
  [linearOrderCarrier : LinearOrder carrierInProof_3]
  [carrierInProof_38 : Fintype carrierInProof_4]
  [openInProof : Fintype Open]
  [redInProof_20 : Fintype SubfieldWittVectorCondition]
  [frameInProof_112 : Fintype Frame]
  [memberInProof : Fintype Member]
  [memberInProof_2 : DecidableEq Member]
  injective : Function.Injective (algebraMap R K)
  scale : K →+* K
  exists_sum : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
    (∀ d, scale (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d
  coord : carrierInProof_3 → K
  valueNeZero_16 : ∀ a, coord a ≠ 0
  hScaleEqCoord : ∀ a, scale (coord a) = coord a
  origin : carrierInProof_3
  den : Open → R
  den_ne_zero : ∀ k, den k ≠ 0
  hScaleEqAlgebraMap : ∀ k, ∃ d : ℕ, scale (algebraMap R K (den k)) = 2 ^ d * algebraMap R K (den k)
  deriv : Fin g → Derivation R K K
  carrierInProof_2 : carrierInProof_4 → Fin g → K
  volume : K
  minor : (Fin g → carrierInProof_4) → R
  naturalInProof_5 : ℕ
  integerInProof_2 : ℕ
  hScaleEqDeriv : ∀ j f, scale (deriv j f) = deriv j (scale f)
  hScaleEqPow : ∀ e j, scale (carrierInProof_2 e j) = 2 ^ naturalInProof_5 * carrierInProof_2 e j
  hScaleEqVolume : scale volume = 2 ^ integerInProof_2 * volume
  denCoord : ∀ k, DerivDerivationVolumeMinorData (localizationAwayMap K (den k)) carrierInProof_4 g coord
  hDenCoordEqDeriv : ∀ k j f, (denCoord k).deriv j f = deriv j f
  hDenCoordIdentity : ∀ k, (denCoord k).carrierInProof_2 = carrierInProof_2
  hDenCoordEqVolume : ∀ k, (denCoord k).volume = volume
  hDenCoordEqAlgebraMap : ∀ k E, (denCoord k).minor E = algebraMap R _ (minor E)
  smooth : ∀ k c, Algebra.Smooth (localizationAwayMap K (den k)) (chartImpl (localizationAwayMap K (den k)) coord c)
  faithful : ∀ k c, (denCoord k).ChartDerivCondition c
  submoduleIdentity : ∀ k, MvPolynomialAevalCondition_11 (localizationAwayMap K (den k)) coord
  order : ℕ
  evalEqZero_6 : ∀ k (B' : Type) [CommRing B'] [Algebra (localizationAwayMap K (den k)) B'] (q m : ℕ), order ≤ m →
    UniformCechExactness.CardFilterCardCondition
      (UniformCechExactness.endMvPolynomial (RingHom.ker (aeval (R := localizationAwayMap K (den k)) coord)) (Unit →₀ B'))
      (UniformCechExactness.submoduleMvPolynomial_3 (RingHom.ker (aeval (R := localizationAwayMap K (den k)) coord)) (Unit →₀ B')) q m
  rank : ℕ
  projective : ∀ k, Module.Projective (localizationAwayMap K (den k)) (iteratedPreimage (localizationAwayMap K (den k)) coord order)
  finrank_eq : ∀ k, Module.finrank (localizationAwayMap K (den k)) (iteratedPreimage (localizationAwayMap K (den k)) coord order) = rank + 1
  mvPolynomialIteratedPreimage : SubfieldWittVectorCondition → (Fin (order + 2) → carrierInProof_3) → R
  monicConditionFactorial : ℕ
  redInProof_4 : ∀ l γ,
    scale (algebraMap R K (mvPolynomialIteratedPreimage l γ)) = 2 ^ monicConditionFactorial * algebraMap R K (mvPolynomialIteratedPreimage l γ)
  form : ∀ k, SubfieldWittVectorCondition → iteratedPreimage (localizationAwayMap K (den k)) coord (order + 2) →ₗ[localizationAwayMap K (den k)] localizationAwayMap K (den k)
  hFormEqAlgebraMap : ∀ k l γ, form k l ⟨depInProof_12 coord γ, depMemIteratedPreimage _ _ _⟩ = algebraMap R _ (mvPolynomialIteratedPreimage l γ)
  hIteratedPreimageEqForm : ∀ k, ∃ s : SubfieldWittVectorCondition → iteratedPreimage (localizationAwayMap K (den k)) coord (order + 2), ∀ t, t = ∑ l, form k l t • s l
  supportLeLog : ℕ
  independent : ∀ k (A : Type) [Field A] (x : localizationAwayMap K (den k) →+* A), (supportLeLog : A) ≠ 0 → ∃ β : Fin rank → Fin order → carrierInProof_3,
    LinearIndependent A fun b (l : (Fin g → carrierInProof_4) × Fin g × SubfieldWittVectorCondition) => x (form k l.2.2
      ⟨_, (denCoord k).fieldMemIteratedPreimage valueNeZero_16 l.1 l.2.1 origin
        (depMemIteratedPreimage _ coord (β b))⟩)
  exists_point : ∀ k (A : Type) [Field A] (x : localizationAwayMap K (den k) →+* A),
    ∃ e : chartImpl (localizationAwayMap K (den k)) coord origin →+* A, ∀ b, e (algebraMap _ _ b) = x b
  frame : Frame → Member → R
  jacobian : Frame → R
  naturalInProof_7 : ℕ
  hScaleEqAlgebraMap_2 : ∀ f i, scale (algebraMap R K (frame f i)) = 2 * algebraMap R K (frame f i)
  hScaleEqAlgebraMap_3 : ∀ f, scale (algebraMap R K (jacobian f)) = 2 ^ naturalInProof_7 * algebraMap R K (jacobian f)
  formallySmoothBase : ∀ k, Algebra.FormallySmooth ℤ (localizationAwayMap K (den k))
  partDerivative : ∀ k f, PDerivationLifts.PartDerivationExpandOnFunData ℤ (fun i => algebraMap R (localizationAwayMap K (den k)) (frame f i))
    (algebraMap R (localizationAwayMap K (den k)) (jacobian f))

attribute [instance] OpenFrameMemberRedData.carrierInProof_41 OpenFrameMemberRedData.linearOrderCarrier OpenFrameMemberRedData.carrierInProof_38
  OpenFrameMemberRedData.openInProof OpenFrameMemberRedData.redInProof_20 OpenFrameMemberRedData.frameInProof_112 OpenFrameMemberRedData.memberInProof
  OpenFrameMemberRedData.memberInProof_2

namespace OpenFrameMemberRedData

variable {g : ℕ} (F : OpenFrameMemberRedData R K g)

structure NumberFieldFinrankCondition (k : Type) [Field k] where
  Red : Type
  [redInProof_21 : CommRing Red]
  [isDomainRed : IsDomain Red]
  [redInProof_19 : Algebra k Red]
  red : R →+* Red
  grade : ℕ → Submodule k Red
  [submoduleIdentity : GradedAlgebra grade]
  hAdjoinEqTop : Algebra.adjoin k (Set.range red) = ⊤
  hRedMemGrade : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r → red r ∈ grade d
  hValueNeZero_8 : (F.supportLeLog : k) ≠ 0
  hRedNeZero_2 : ∀ i, red (F.den i) ≠ 0
  hRedNeZero : ∀ f, red (F.jacobian f) ≠ 0
  qMemAlgebraMap : ∀ u v : Red, v ≠ 0 → (∀ i, ∃ n : ℕ, v ∣ red (F.den i) ^ n * u) → v ∣ u
  regular : ∀ (i : F.Open) (L : Type) [Field L] [Algebra Red L] [IsFractionRing Red L]
    [Algebra (localizationAwayMap K (F.den i)) L],
    (∀ r, algebraMap (localizationAwayMap K (F.den i)) L (algebraMap R _ r) = algebraMap Red L (red r)) → ∀ a c,
      (1 : L) ⊗ₜ[localizationAwayMap K (F.den i)] (⟨_, chartMembership F.coord a c⟩ : chartImpl (localizationAwayMap K (F.den i)) F.coord c) ∈
        nonZeroDivisors (L ⊗[localizationAwayMap K (F.den i)] chartImpl (localizationAwayMap K (F.den i)) F.coord c)

attribute [instance] NumberFieldFinrankCondition.redInProof_21 NumberFieldFinrankCondition.isDomainRed NumberFieldFinrankCondition.redInProof_19 NumberFieldFinrankCondition.submoduleIdentity

def sNeToFinset {k : Type} [Field k] (ρ : F.NumberFieldFinrankCondition k) : PDerivationLifts.UltrafilterTendstoTendstoCharZero k where
  Base := R
  Red := ρ.Red
  EtaleCoordinates := F.carrierInProof_3
  Func := Fin F.order → F.carrierInProof_3
  SubfieldWittVectorCondition := (Fin g → F.carrierInProof_4) × Fin g × F.SubfieldWittVectorCondition
  Frame := F.Frame
  Coord := F.Member
  dim := g
  order := F.order
  maxMaxCandidateOrder := F.order + 2
  rank := F.rank
  red := ρ.red
  grade := ρ.grade
  frame := F.frame
  jacobian := F.jacobian
  naturalInProof_7 := F.naturalInProof_7
  hRedMemGrade_2 f := ρ.hRedMemGrade _ _ (F.hScaleEqAlgebraMap_3 f)
  integerInProof_5 := 0
  monicConditionFactorial := F.monicConditionFactorial + F.integerInProof_2 + (g - 1 : ℤ) * F.naturalInProof_5
  integerInProof_2 := -F.integerInProof_2

end OpenFrameMemberRedData

def IsNoetherianRingCharZeroCondition_2 : Prop :=
  ∀ (R K : Type) [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ), 0 < g →
    ∀ (F : OpenFrameMemberRedData R K g) (k : Type) [Field k] (ρ : F.NumberFieldFinrankCondition k), Nonempty F.Open →
      ∃ 𝒜 : PDerivationLifts.GenIndexLocRedData (F.sNeToFinset ρ),
        (∀ (A : Type) [CommRing A] (x : ρ.Red →+* A) i E,
          IsUnit (x (ρ.red (F.den i * F.minor E))) → ρ.red (F.minor E) ≠ 0 → 𝒜.ElimCondition_2 x) ∧
        ∀ (A : Type) [Field A] (x : ρ.Red →+* A) i, x (ρ.red (F.den i)) ≠ 0 → 𝒜.RegularImpl x

end Arithmetic.AbelianHeights
