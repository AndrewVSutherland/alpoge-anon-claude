import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.TaylorExpansion
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.L

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

def weierstrassCurve_15 (l : R) : WeierstrassCurve R := { a₁ := 0, a₂ := -(1 + l), a₃ := 0, a₄ := l, a₆ := 0 }

def submoduleZMod_10 (l : R) : R[X] := X * (X - 1) * (X - Polynomial.C l)

end Ring

section periodPair_42

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 y1Impl : L) (hx : x1 ∈ O) (hy : y1Impl ∈ O)

def mvPolynomialInProof_124 : MvPolynomial (Fin 2) O →+* O := MvPolynomial.eval ![⟨x1, hx⟩, ⟨y1Impl, hy⟩]

def idealMvPolynomial_4 : Ideal (MvPolynomial (Fin 2) O) :=
  RingHom.ker ((IsLocalRing.residue O).comp (mvPolynomialInProof_124 O x1 y1Impl hx hy))

instance idealMvPolynomial_4.isPrimeInProof_4 : (idealMvPolynomial_4 O x1 y1Impl hx hy).IsPrime := RingHom.ker_isPrime _

def submoduleSubfield : Type := Localization.AtPrime (idealMvPolynomial_4 O x1 y1Impl hx hy)

instance submoduleSubfield.instSubmoduleSubfield : CommRing (submoduleSubfield O x1 y1Impl hx hy) :=
  inferInstanceAs (CommRing (Localization.AtPrime (idealMvPolynomial_4 O x1 y1Impl hx hy)))

instance submoduleSubfield.instMvPolynomialSubmoduleSubfield : Algebra (MvPolynomial (Fin 2) O) (submoduleSubfield O x1 y1Impl hx hy) :=
  inferInstanceAs (Algebra (MvPolynomial (Fin 2) O) (Localization.AtPrime (idealMvPolynomial_4 O x1 y1Impl hx hy)))

instance submoduleSubfield.instSubmoduleSubfield_2 : Algebra O (submoduleSubfield O x1 y1Impl hx hy) :=
  inferInstanceAs (Algebra O (Localization.AtPrime (idealMvPolynomial_4 O x1 y1Impl hx hy)))

instance submoduleSubfield.isLocalizationAlgebraMapSubmonoid : IsLocalization (idealMvPolynomial_4 O x1 y1Impl hx hy).primeCompl (submoduleSubfield O x1 y1Impl hx hy) :=
  inferInstanceAs (IsLocalization (idealMvPolynomial_4 O x1 y1Impl hx hy).primeCompl
    (Localization.AtPrime (idealMvPolynomial_4 O x1 y1Impl hx hy)))

def isLocalizationLift : submoduleSubfield O x1 y1Impl hx hy →+* O :=
  IsLocalization.lift (M := (idealMvPolynomial_4 O x1 y1Impl hx hy).primeCompl) (g := mvPolynomialInProof_124 O x1 y1Impl hx hy) fun u =>
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => u.2 (RingHom.mem_ker.2 h0)

def submoduleSubfield_22 : submoduleSubfield O x1 y1Impl hx hy := algebraMap (MvPolynomial (Fin 2) O) (submoduleSubfield O x1 y1Impl hx hy) (MvPolynomial.X 0)

def submoduleSubfield_4 : submoduleSubfield O x1 y1Impl hx hy := algebraMap (MvPolynomial (Fin 2) O) (submoduleSubfield O x1 y1Impl hx hy) (MvPolynomial.X 1)

def submoduleSubfield_3 : submoduleSubfield O x1 y1Impl hx hy :=
  submoduleSubfield_22 O x1 y1Impl hx hy - submoduleSubfield_4 O x1 y1Impl hx hy ^ 2 * Ring.inverse (submoduleSubfield_22 O x1 y1Impl hx hy * (submoduleSubfield_22 O x1 y1Impl hx hy - 1))

def submoduleSubfield_23 (u : submoduleSubfield O x1 y1Impl hx hy) : submoduleSubfield O x1 y1Impl hx hy := (derivative (submoduleZMod_10 (submoduleSubfield_3 O x1 y1Impl hx hy))).eval u

noncomputable def submoduleSubfield_24 : ℕ → submoduleSubfield O x1 y1Impl hx hy × submoduleSubfield O x1 y1Impl hx hy
  | 0 => (0, 0)
  | 1 => (submoduleSubfield_22 O x1 y1Impl hx hy, submoduleSubfield_4 O x1 y1Impl hx hy)
  | 2 =>
    let ℓ := submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_22 O x1 y1Impl hx hy) * Ring.inverse (2 * submoduleSubfield_4 O x1 y1Impl hx hy)
    ((weierstrassCurve_15 (submoduleSubfield_3 O x1 y1Impl hx hy)).toAffine.addX (submoduleSubfield_22 O x1 y1Impl hx hy) (submoduleSubfield_22 O x1 y1Impl hx hy) ℓ,
      (weierstrassCurve_15 (submoduleSubfield_3 O x1 y1Impl hx hy)).toAffine.addY (submoduleSubfield_22 O x1 y1Impl hx hy) (submoduleSubfield_22 O x1 y1Impl hx hy)
        (submoduleSubfield_4 O x1 y1Impl hx hy) ℓ)
  | n + 3 =>
    let q := submoduleSubfield_24 (n + 2)
    let ℓ := (q.2 - submoduleSubfield_4 O x1 y1Impl hx hy) * Ring.inverse (q.1 - submoduleSubfield_22 O x1 y1Impl hx hy)
    ((weierstrassCurve_15 (submoduleSubfield_3 O x1 y1Impl hx hy)).toAffine.addX q.1 (submoduleSubfield_22 O x1 y1Impl hx hy) ℓ,
      (weierstrassCurve_15 (submoduleSubfield_3 O x1 y1Impl hx hy)).toAffine.addY q.1 (submoduleSubfield_22 O x1 y1Impl hx hy) q.2 ℓ)

def submoduleSubfield_5 (N : ℕ) : submoduleSubfield O x1 y1Impl hx hy := (submoduleSubfield_24 O x1 y1Impl hx hy (N - 1)).1 - submoduleSubfield_22 O x1 y1Impl hx hy

def submoduleSubfield_30 (N : ℕ) : Fin 5 → submoduleSubfield O x1 y1Impl hx hy :=
  let l := submoduleSubfield_3 O x1 y1Impl hx hy
  let x := fun i => (submoduleSubfield_24 O x1 y1Impl hx hy i).1
  let a2 := -(1 + l)
  let mvPolynomialBound_2 := ∑ i ∈ Finset.Ioo 0 N, x i
  let t1 := ∑ i ∈ Finset.Ioo 0 N, submoduleSubfield_23 O x1 y1Impl hx hy (x i)
  let t2 := ∑ i ∈ Finset.Ioo 0 N, (2 * (submoduleZMod_10 l).eval (x i) + x i * submoduleSubfield_23 O x1 y1Impl hx hy (x i))
  let n : submoduleSubfield O x1 y1Impl hx hy := N
  let p := (a2 * Ring.inverse 3 - mvPolynomialBound_2) * Ring.inverse n
  let Q := (a2 ^ 2 - 3 * (l - 5 * t1)) * Ring.inverse (9 * n ^ 2)
  let R := (2 * a2 ^ 3 * Ring.inverse 27 - a2 * (l - 5 * t1) * Ring.inverse 3 +
      (-4 * a2 * t1 - 7 * t2)) * Ring.inverse (2 * n ^ 3)
  ![l, Ring.inverse (2 * l * (l - 1)), p + l, Q, R]

end periodPair_42

def ValuationAnalyticAtCondition {L : Type} [Field L] (O : ValuationSubring L) (analyticAtInProof : L) (N : ℕ) : Prop :=
  O.valuation (2 * (N : L)) = 1 ∧ O.valuation (3 : L) = 1 ∧ O.valuation analyticAtInProof = 1 ∧
    O.valuation (1 - analyticAtInProof) = 1

def AlgebraMapCondition_19 {L : Type} [Field L] {O : ValuationSubring L} {B : Type} [CommRing B] [Algebra O B]
    (d : Derivation ℤ B B) : Prop :=
  ∀ c : O, d (algebraMap O B c) = 0

abbrev laurentSeries {L : Type} [Field L] (φ : PowerSeries L) : LaurentSeries L := HahnSeries.ofPowerSeries ℤ L φ

def CharZeroAnalyticAtCondition : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (analyticAtInProof x1 y1Impl : L)
    (h : (weierstrassCurveSubmodule analyticAtInProof).toAffine.Nonsingular x1 y1Impl) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 y1Impl h) = N → ValuationAnalyticAtCondition O analyticAtInProof N →
      ∃ (hx : x1 ∈ O) (hy : y1Impl ∈ O),
        O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧
        IsUnit (2 * submoduleSubfield_4 O x1 y1Impl hx hy) ∧
        (∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((submoduleSubfield_24 O x1 y1Impl hx hy i).1 - submoduleSubfield_22 O x1 y1Impl hx hy)) ∧
        IsUnit (submoduleSubfield_22 O x1 y1Impl hx hy * (submoduleSubfield_22 O x1 y1Impl hx hy - 1)) ∧
        ((isLocalizationLift O x1 y1Impl hx hy (submoduleSubfield_3 O x1 y1Impl hx hy) : O) : L) = analyticAtInProof ∧
        ∀ (E : Type) [Field E] [DecidableEq E] (α : submoduleSubfield O x1 y1Impl hx hy →+* E) (i : ℕ), 0 < i → i < N →
          ∃ (h1 : (weierstrassCurveSubmodule (α (submoduleSubfield_3 O x1 y1Impl hx hy))).toAffine.Nonsingular (α (submoduleSubfield_22 O x1 y1Impl hx hy))
              (α (submoduleSubfield_4 O x1 y1Impl hx hy)))
            (hi : (weierstrassCurveSubmodule (α (submoduleSubfield_3 O x1 y1Impl hx hy))).toAffine.Nonsingular (α (submoduleSubfield_24 O x1 y1Impl hx hy i).1)
              (α (submoduleSubfield_24 O x1 y1Impl hx hy i).2)),
            Point.some _ _ hi = i • Point.some _ _ h1

def CharZeroAnalyticAtCondition_2 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (analyticAtInProof x1 y1Impl : L)
    (h : (weierstrassCurveSubmodule analyticAtInProof).toAffine.Nonsingular x1 y1Impl) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 y1Impl h) = N → ValuationAnalyticAtCondition O analyticAtInProof N →
      ∀ (hx : x1 ∈ O) (hy : y1Impl ∈ O),
        ∃ d : Derivation ℤ (submoduleSubfield O x1 y1Impl hx hy) (submoduleSubfield O x1 y1Impl hx hy), AlgebraMapCondition_19 (O := O) d ∧
          d (submoduleSubfield_22 O x1 y1Impl hx hy) = 2 * submoduleSubfield_4 O x1 y1Impl hx hy ∧
          d (submoduleSubfield_4 O x1 y1Impl hx hy) = submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_22 O x1 y1Impl hx hy) ∧
          d (submoduleSubfield_3 O x1 y1Impl hx hy) = 0 ∧
          (∀ i : ℕ, 0 < i → i < N →
            d (submoduleSubfield_24 O x1 y1Impl hx hy i).1 = 2 * (i : submoduleSubfield O x1 y1Impl hx hy) * (submoduleSubfield_24 O x1 y1Impl hx hy i).2 ∧
            d (submoduleSubfield_24 O x1 y1Impl hx hy i).2 = (i : submoduleSubfield O x1 y1Impl hx hy) * submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_24 O x1 y1Impl hx hy i).1) ∧
          isLocalizationLift O x1 y1Impl hx hy (submoduleSubfield_5 O x1 y1Impl hx hy N) = 0 ∧
          ((isLocalizationLift O x1 y1Impl hx hy (d (submoduleSubfield_5 O x1 y1Impl hx hy N)) : O) : L) = -2 * (N : L) * y1Impl ∧
          IsUnit (isLocalizationLift O x1 y1Impl hx hy (d (submoduleSubfield_5 O x1 y1Impl hx hy N)))

open Classical in
def CharZeroAnalyticAtCondition_3 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (analyticAtInProof x1 y1Impl : L)
    (h : (weierstrassCurveSubmodule analyticAtInProof).toAffine.Nonsingular x1 y1Impl) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 y1Impl h) = N → ValuationAnalyticAtCondition O analyticAtInProof N →
      ∀ (hx : x1 ∈ O) (hy : y1Impl ∈ O),
        (∃ DA : Derivation ℤ (submoduleSubfield O x1 y1Impl hx hy) (submoduleSubfield O x1 y1Impl hx hy), AlgebraMapCondition_19 (O := O) DA ∧
          DA (submoduleSubfield_3 O x1 y1Impl hx hy) = 1 ∧ DA (submoduleSubfield_5 O x1 y1Impl hx hy N) = 0) ∧
        ∀ DA : Derivation ℤ (submoduleSubfield O x1 y1Impl hx hy) (submoduleSubfield O x1 y1Impl hx hy), AlgebraMapCondition_19 (O := O) DA →
          DA (submoduleSubfield_3 O x1 y1Impl hx hy) = 1 → DA (submoduleSubfield_5 O x1 y1Impl hx hy N) = 0 →
            let Φ := IsogenyEstimates.G.powerSeries_11 DA ((algebraMap O L).comp (isLocalizationLift O x1 y1Impl hx hy))
            Φ (submoduleSubfield_5 O x1 y1Impl hx hy N) = 0 ∧
            Φ (submoduleSubfield_3 O x1 y1Impl hx hy) = PowerSeries.C analyticAtInProof + PowerSeries.X ∧
            ∃ hT : (weierstrassCurveSubmodule (laurentSeries (Φ (submoduleSubfield_3 O x1 y1Impl hx hy)))).toAffine.Nonsingular
                (laurentSeries (Φ (submoduleSubfield_22 O x1 y1Impl hx hy))) (laurentSeries (Φ (submoduleSubfield_4 O x1 y1Impl hx hy))),
              addOrderOf (Point.some _ _ hT) = N ∧
              (∀ i : Fin 5, laurentSeries (Φ (submoduleSubfield_30 O x1 y1Impl hx hy N i)) =
                elimGt (laurentSeries (Φ (submoduleSubfield_3 O x1 y1Impl hx hy))) (AddSubgroup.zmultiples (Point.some _ _ hT)) i) ∧
              ∀ i : Fin 5, Φ (submoduleSubfield_30 O x1 y1Impl hx hy N i) = PowerSeries.mk fun j =>
                ((Nat.factorial j : ℚ)⁻¹) • MvPolynomial.aeval
                  (elimGt analyticAtInProof (AddSubgroup.zmultiples (Point.some x1 y1Impl h))) ((⇑(D ℤ))^[j] (MvPolynomial.X i))

def TendstoFilterCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (N k : ℕ)
    (analyticAtInProof x1 y1Impl l' analyticAtToAffine analyticAtToAffine_2 : F) (h : (weierstrassCurveSubmodule analyticAtInProof).toAffine.Nonsingular x1 y1Impl)
    (h' : (weierstrassCurveSubmodule l').toAffine.Nonsingular analyticAtToAffine analyticAtToAffine_2),
    5 ≤ N → addOrderOf (Point.some x1 y1Impl h) = N → addOrderOf (Point.some analyticAtToAffine analyticAtToAffine_2 h') = N →
    Core.numberFieldHeightOneSpectrum w (2 * (N : F)) = 1 → Core.numberFieldHeightOneSpectrum w 3 = 1 → Core.numberFieldHeightOneSpectrum w (k.factorial : F) = 1 →
    Core.numberFieldHeightOneSpectrum w analyticAtInProof = 1 → Core.numberFieldHeightOneSpectrum w (1 - analyticAtInProof) = 1 → Core.numberFieldHeightOneSpectrum w l' = 1 → Core.numberFieldHeightOneSpectrum w (1 - l') = 1 →
    Core.numberFieldHeightOneSpectrum w (analyticAtToAffine - x1) < 1 → Core.numberFieldHeightOneSpectrum w (analyticAtToAffine_2 - y1Impl) < 1 → l' ≠ analyticAtInProof →
      Core.TaylorExpansionImpl w (elimGt analyticAtInProof (AddSubgroup.zmultiples (Point.some x1 y1Impl h)))
        (elimGt l' (AddSubgroup.zmultiples (Point.some analyticAtToAffine analyticAtToAffine_2 h'))) k

def SubmoduleFinrankCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (N M : ℕ) (analyticAtInProof x1 y1Impl : F)
    (h : (weierstrassCurveSubmodule analyticAtInProof).toAffine.Nonsingular x1 y1Impl),
    analyticAtInProof ≠ 0 → analyticAtInProof ≠ 1 → 5 ≤ N → addOrderOf (Point.some x1 y1Impl h) = N →
      Core.IntermediateFieldSubmoduleMatrixData (elimGt analyticAtInProof (AddSubgroup.zmultiples (Point.some x1 y1Impl h))) M → N ≤ 16 * M ^ 9

end

end IsogenyEstimates.L
