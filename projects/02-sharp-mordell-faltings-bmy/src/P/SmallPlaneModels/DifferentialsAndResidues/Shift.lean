module
public import P.SmallPlaneModels.DifferentialsAndResidues.CoeffEvalEval

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open Polynomial TruncatedWittVectorCarrier
open scoped Polynomial.Bivariate
variable (p : ℕ) [Fact p.Prime] (k : Type) {K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (TruncatedWittVectorCarrier p k) A]

structure RedMapAddMapMulRedData (red : A →+* K) (D : A → K) : Prop where
  map_add : ∀ u v, D (u + v) = D u + D v
  map_mul : ∀ u v, D (u * v) = red u ^ p * D v + red v ^ p * D u
  map_algebraMap : ∀ l : TruncatedWittVectorCarrier p k, D (algebraMap (TruncatedWittVectorCarrier p k) A l) = 0

@[ext] structure RedAlgebraMapTagRedData (red : A →+* K) where
  hom : A →+* TruncatedWittVectorCarrier p K
  hRedIdentity_2 : ∀ u, toFunCoeff (hom u) = red u
  hAlgebraMapEqTag : ∀ l : TruncatedWittVectorCarrier p k, hom (algebraMap (TruncatedWittVectorCarrier p k) A l) = tagInProof (algebraMap k K) l

variable (K A) in
structure RedCoordAlgebraMapRedData where
  red : A →+* K
  coord : A
  polynomialIdentityEqAlgebraMap_2 : ∀ l : TruncatedWittVectorCarrier p k, red (algebraMap (TruncatedWittVectorCarrier p k) A l) = algebraMap k K (toFunCoeff l)
  redIsUnit : ∀ u, red u ≠ 0 → IsUnit u
  hValueEqZero_12 : ∀ D, RedMapAddMapMulRedData p k red D → D coord = 0 → ∀ u, D u = 0
  redInProof_10 : Nonempty (RedAlgebraMapTagRedData p k red)

variable {p k}

namespace RedAlgebraMapTagRedData
variable {red : A →+* K}

def logHeightLeFinrank_3 (φ : RedAlgebraMapTagRedData p k red) (u : A) : K := coeffInProof_5 (φ.hom u)

theorem addEqDep (φ : RedAlgebraMapTagRedData p k red) (u v : A) :
    φ.logHeightLeFinrank_3 (u + v) = φ.logHeightLeFinrank_3 u + φ.logHeightLeFinrank_3 v + depInProof_6 p (red u) (red v) := by
  simp only [logHeightLeFinrank_3, map_add, coeffIdentity_50, hRedIdentity_2]

theorem mulEqRed [CharP K p] (φ : RedAlgebraMapTagRedData p k red) (u v : A) :
    φ.logHeightLeFinrank_3 (u * v) = red u ^ p * φ.logHeightLeFinrank_3 v + red v ^ p * φ.logHeightLeFinrank_3 u := by
  simp only [logHeightLeFinrank_3, map_mul, coeffIdentity_48, hRedIdentity_2]

theorem algebraMapIdentity_135 (φ : RedAlgebraMapTagRedData p k red) (l : TruncatedWittVectorCarrier p k) :
    φ.logHeightLeFinrank_3 (algebraMap (TruncatedWittVectorCarrier p k) A l) = algebraMap k K (coeffInProof_5 l) := by
  simp only [logHeightLeFinrank_3, hAlgebraMapEqTag, coeffIdentity_41]

theorem aevalAevalEqAlgebraMap_5 (φ : RedAlgebraMapTagRedData p k red) (x y : A) (Q : (TruncatedWittVectorCarrier p k)[X][Y]) :
    φ.hom (aevalAeval x y Q) = (mapRingHomTag (algebraMap k K) Q).evalEval (φ.hom x) (φ.hom y) := by
  have h : φ.hom.comp (aevalAeval x y : (TruncatedWittVectorCarrier p k)[X][Y] →ₐ[TruncatedWittVectorCarrier p k] A).toRingHom =
      (evalEvalRingHom (φ.hom x) (φ.hom y)).comp (mapRingHom (mapRingHom (tagInProof (algebraMap k K)))) := by
    ext c <;> simp [φ.hAlgebraMapEqTag]
  exact congr($h Q)

theorem redGtSub [CharP K p] (φ φ' : RedAlgebraMapTagRedData p k red) :
    RedMapAddMapMulRedData p k red fun u => φ'.logHeightLeFinrank_3 u - φ.logHeightLeFinrank_3 u where
  map_add u v := by simp only [addEqDep]; ring
  map_mul u v := by simp only [mulEqRed]; ring
  map_algebraMap l := by simp only [algebraMapIdentity_135, sub_self]

end RedAlgebraMapTagRedData

namespace RedCoordAlgebraMapRedData
variable (M : RedCoordAlgebraMapRedData p k K A)

abbrev Lift : Type := RedAlgebraMapTagRedData p k M.red

abbrev algebraMapIdentity : K := M.red M.coord

theorem redEqAevalAeval (x y : A) (Q : (TruncatedWittVectorCarrier p k)[X][Y]) :
    M.red (aevalAeval x y Q) = aevalAeval (M.red x) (M.red y) (natDegreeMapLeArithmetic Q) := by
  have h : M.red.comp (aevalAeval x y : (TruncatedWittVectorCarrier p k)[X][Y] →ₐ[TruncatedWittVectorCarrier p k] A).toRingHom =
      (aevalAeval (M.red x) (M.red y) : k[X][Y] →ₐ[k] K).toRingHom.comp (mapRingHom (mapRingHom toFunCoeff)) := by
    ext c <;> simp [M.polynomialIdentityEqAlgebraMap_2]
  exact congr($h Q)

theorem aevalIdentity_108 (x : A) (Q : (TruncatedWittVectorCarrier p k)[X]) : M.red (aeval x Q) = aeval (M.red x) (Q.map toFunCoeff) := by
  have h : M.red.comp (algebraMap (TruncatedWittVectorCarrier p k) A) = (algebraMap k K).comp toFunCoeff :=
    RingHom.ext M.polynomialIdentityEqAlgebraMap_2
  rw [aeval_def, aeval_def, hom_eval₂, h, eval₂_map]

theorem redIdentity_8 (u : A) : M.red (Ring.inverse u) = (M.red u)⁻¹ := by
  by_cases hu : IsUnit u
  · refine (eq_inv_of_mul_eq_one_left ?_)
    rw [← map_mul, Ring.inverse_mul_cancel u hu, map_one]
  · have h0 : M.red u = 0 := by_contra fun h => hu (M.redIsUnit u h)
    rw [Ring.inverse_non_unit u hu, map_zero, h0, inv_zero]

variable [CharP K p] (d : Derivation k K K)

theorem redGt : RedMapAddMapMulRedData p k M.red fun u => d (M.red u) ^ p where
  map_add u v := by simp only [map_add, add_pow_char]
  map_mul u v := by simp only [map_mul, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow]
  map_algebraMap l := by
    simp only [M.polynomialIdentityEqAlgebraMap_2, Derivation.map_algebraMap, zero_pow (Fact.out : p.Prime).ne_zero]

def shift (φ : M.Lift) (ξ : K) : M.Lift where
  hom :=
    { toFun u := φ.hom u + truncateSurjective (ξ * d (M.red u) ^ p)
      map_one' := by
        simp [Derivation.map_one_eq_zero, zero_pow (Fact.out : p.Prime).ne_zero]
      map_mul' u v := by
        rw [map_mul, add_mul, mul_add, mul_add, mulEqZero_28, add_zero, mulEqPow_17,
          mul_comm (truncateSurjective _) (φ.hom v), mulEqPow_17, φ.hRedIdentity_2, φ.hRedIdentity_2, add_assoc, ← addIdentity_399]
        congr 2
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_pow_char, mul_pow, mul_pow]
        ring
      map_zero' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
      map_add' u v := by
        simp only [map_add, add_pow_char, mul_add, addIdentity_399]
        abel }
  hRedIdentity_2 u := by simp [φ.hRedIdentity_2]
  hAlgebraMapEqTag l := by
    simp [M.polynomialIdentityEqAlgebraMap_2, φ.hAlgebraMapEqTag, zero_pow (Fact.out : p.Prime).ne_zero]

theorem shiftEqRed (φ : M.Lift) (ξ : K) (u : A) :
    (M.shift d φ ξ).logHeightLeFinrank_3 u = φ.logHeightLeFinrank_3 u + ξ * d (M.red u) ^ p :=
  coeffIdentity_61 _ _

variable {d}

theorem valueEqZero_203 {u : A} (hu : d (M.red u) ≠ 0) : ∃ φ : M.Lift, φ.logHeightLeFinrank_3 u = 0 := by
  obtain ⟨φ⟩ := M.redInProof_10
  refine ⟨M.shift d φ (-φ.logHeightLeFinrank_3 u / d (M.red u) ^ p), ?_⟩
  rw [shiftEqRed, div_mul_cancel₀ _ (pow_ne_zero _ hu), add_neg_cancel]

variable (hd : d M.algebraMapIdentity = 1)
include hd

theorem redIdentity_14 {D : A → K} (hD : RedMapAddMapMulRedData p k M.red D) (u : A) : D u = d (M.red u) ^ p * D M.coord := by
  have hE : RedMapAddMapMulRedData p k M.red fun v => D v - d (M.red v) ^ p * D M.coord :=
    have h := M.redGt d
    { map_add v w := by rw [hD.map_add, h.map_add]; ring
      map_mul v w := by rw [hD.map_mul, h.map_mul]; ring
      map_algebraMap l := by rw [hD.map_algebraMap, h.map_algebraMap, zero_mul, sub_zero] }
  have h0 : D M.coord - d (M.red M.coord) ^ p * D M.coord = 0 := by
    rw [show M.red M.coord = M.algebraMapIdentity from rfl, hd, one_pow, one_mul, sub_self]
  exact sub_eq_zero.mp (M.hValueEqZero_12 _ hE h0 u)

theorem subEqRed (φ φ' : M.Lift) (u : A) :
    φ'.logHeightLeFinrank_3 u - φ.logHeightLeFinrank_3 u = d (M.red u) ^ p * (φ'.logHeightLeFinrank_3 M.coord - φ.logHeightLeFinrank_3 M.coord) :=
  M.redIdentity_14 hd (φ.redGtSub φ') u

theorem coordSubSelfEq {φ φ' : M.Lift} {u : A} (hu : d (M.red u) ≠ 0) (h : φ.logHeightLeFinrank_3 u = φ'.logHeightLeFinrank_3 u) :
    φ = φ' := by
  have hc : φ'.logHeightLeFinrank_3 M.coord - φ.logHeightLeFinrank_3 M.coord = 0 := by
    have := M.subEqRed hd φ φ' u
    rw [h, sub_self, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (pow_ne_zero _ hu)
  refine RedAlgebraMapTagRedData.ext (RingHom.ext fun v => uEqV (by rw [φ.hRedIdentity_2, φ'.hRedIdentity_2]) ?_)
  have := M.subEqRed hd φ φ' v
  rw [hc, mul_zero, sub_eq_zero] at this
  exact this.symm

end RedCoordAlgebraMapRedData
end Arithmetic.CurveReduction
