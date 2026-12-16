module

public import P.AbcPolynomialMethod.WittExtensionAxioms.FgSpanSingletonAdm
public import P.AbcPolynomialMethod.WittExtensionAxioms.OfFnTorUnits
import P.ResidueGeometry.GroupActionModules.MapEqConsIffDiteEqRight

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

private theorem appBound (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp).pow (n := n)
  refine ⟨k + 1, Int.modEq_iff_dvd.2 ⟨-1, ?_⟩⟩
  have e := congrArg (Nat.cast : ℕ → ℤ) hk
  push_cast at e
  rw [e]
  ring

omit [Fact p.Prime] in
private theorem zModIdentity_117 {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e := (ZMod.intCast_eq_intCast_iff _ _ (p ^ n)).2 (by simpa using hh)
  push_cast at e
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ e

private theorem perfectRingSubfield_2 (ι : Type) : PerfectRing (ι → PrimeFieldClosure p) p := by
  first | infer_instance | exact ⟨(PerfectRing.bijective_frobenius (R := PrimeFieldClosure p) (p := p)).comp_left⟩

private theorem wittVectorIdentity_130 {n : ℕ} {z r : ℤ} 
    (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (PrimeFieldClosure p)).coeff j = (r : WittVector p (PrimeFieldClosure p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  refine WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.2 fun j hj => ?_
  rw [← Int.cast_sub, hk, Int.cast_mul, mul_comm, Int.cast_natCast, Nat.cast_pow]
  exact WittVector.mul_pow_charP_coeff_zero _ hj

private abbrev wittVector_22 (ξ : WittVector p (ι → PrimeFieldClosure p)) (i : ι) : WittVector p (PrimeFieldClosure p) :=
  WittVector.map (Pi.evalRingHom (fun _ => PrimeFieldClosure p) i) ξ

private def submoduleSubfield_38 (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → PrimeFieldClosure p)  : submoduleSubfieldSubfield_2 p m ι :=
  [(c • basisVec 1, τ), (-(c • basisVec 1), -τ)]

private def ofFnSubmoduleSubfield (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → PrimeFieldClosure p)) : submoduleSubfieldSubfield_2 p m ι :=
  (List.ofFn fun j : Fin (m + 1) =>
    submoduleSubfield_38 p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem submoduleSubfieldEqColIdentity (c : ℤ) (τ : ι → PrimeFieldClosure p) :
    finiteDimensionalAdjoin (submoduleSubfield_38 p m c τ) = smImpl (c • (colIdentity τ - colIdentity (-τ))) (basisVec 1) := by
  rw [smul_sub, sub_eq_add_neg, addIdentity_37, submoduleSubfieldSubfieldEq, colIdentityEqFinsupp, colIdentityEqFinsupp]
  simp [finiteDimensionalAdjoin, submoduleSubfield_38]

private theorem flattenEqSum (l : List (submoduleSubfieldSubfield_2 p m ι)) : finiteDimensionalAdjoin l.flatten = (l.map finiteDimensionalAdjoin).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [addIdentity_112, ih]

private theorem submoduleSubfieldIdentity_12 [CharP (ι → PrimeFieldClosure p) p] [PerfectRing (ι → PrimeFieldClosure p) p] (h : ℤ)
    (ξ : WittVector p (ι → PrimeFieldClosure p)) :
    finiteDimensionalAdjoin (ofFnSubmoduleSubfield m h ξ) = smImpl (colIdentityCoeff (m + 1) h ξ) (basisVec 1) := by
  rw [ofFnSubmoduleSubfield, flattenEqSum, List.map_ofFn, List.sum_ofFn, colIdentityCoeff]
  refine (Finset.sum_congr rfl fun j _ => submoduleSubfieldEqColIdentity _ _).trans ?_
  exact (map_sum (AddMonoidHom.mk' (smImpl · (basisVec 1 : VectorModPow p m)) (addIdentity_37 · · _)) (fun j : Fin (m + 1) =>
    ((p : ℤ) ^ (j : ℕ) * h) •
      (colIdentity (ξ.coeff j ^ p ^ (m + 1 - 1 - j)) - colIdentity (-ξ.coeff j ^ p ^ (m + 1 - 1 - j))))
    _).symm

namespace SubfieldActSubgroupZModModulesData
private theorem zeroSmulEq : X.finsuppEqAdd 0 = X.nlImpl 0 := by
  rw [SubfieldActSubgroupZModModulesData.finsuppEqAdd, zero_smul, X.mvPolynomialIdentity_33]

private theorem submoduleEqMvPolynomial_2 (u : VectorModPow p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.a (submoduleInProof_42 0 u) * subgroupSub ((X.nlImpl 0).tor p D t) * X.a (submoduleInProof_42 0 (-u)) =
      subgroupSub ((X.mvPolynomialInProof_3 u).tor p D t) := by
  rw [X.torEqSubfield, X.subfieldEqMvPolynomial_3, mul_assoc, ← map_mul, ← submoduleIdentity_21, add_neg_cancel, submoduleEqZ, map_one,
    mul_one]

theorem torUnitsEqTor (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : PrimeFieldClosure p) : subgroupSub (torUnits X.finsuppEqAdd D w τ) =
    X.gam 0 ((w * 2⁻¹) • basisVec 1) D τ * X.gam 0 (-((w * 2⁻¹) • basisVec 1)) D (-τ) := by
  rcases GroupWithZero.eq_zero_or_unit τ with rfl | ⟨t, rfl⟩
  · simp [torUnitsEqOne, gamEqOne]
  have hn : -(t : PrimeFieldClosure p) = ((-1 * t : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) := by simp
  have key : X.a (submoduleInProof_42 0 ((w * 2⁻¹) • basisVec 1)) * (subgroupSub ((X.nlImpl 0).tor p D (-1)))⁻¹ *
      X.a (submoduleInProof_42 0 (-((w * 2⁻¹) • basisVec 1))) = subgroupSub ((X.finsuppEqAdd (w * 2⁻¹)).tor p D (-1)) := by
    rw [← map_inv, ← map_inv, inv_neg_one]
    exact X.submoduleEqMvPolynomial_2 _ D (-1)
  rw [hn, gam, gam, dite_eq_right t.ne_zero, dite_eq_right (Units.ne_zero _),
    Units.mk0_val, Units.mk0_val,
    torUnits, dite_eq_right t.ne_zero, Units.mk0_val, torZMod, X.zeroSmulEq]
  simp only [map_mul, map_inv, ← key]
  group

private theorem submoduleSubfieldEqTorUnits {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c)
    (τ : ι → PrimeFieldClosure p) (D : ℕ) (i : ι) :
    X.subInProof_11 (submoduleSubfield_38 p m c τ) D i = subgroupSub (torUnits X.finsuppEqAdd D w (τ i)) := by
  rw [torUnitsEqTor, hc, Int.cast_smul_eq_zsmul]
  simp [subInProof_11, subInProof_6, submoduleSubfieldSubfield_2.at, submoduleSubfield_38]

private theorem flattenEqProd (l : List (submoduleSubfieldSubfield_2 p m ι)) (D : ℕ) (i : ι) :
    X.subInProof_11 l.flatten D i = (l.map fun 𝔴 => X.subInProof_11 𝔴 D i).prod := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [mulIdentity_337, ih]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem wittVectorIdentity_83 (ξ : WittVector p (ι → PrimeFieldClosure p)) (D : ℕ) (i : ι) :
    X.subInProof_11 (ofFnSubmoduleSubfield m h ξ) D i = subgroupSub (ofFnTorUnits X.finsuppEqAdd D (wittVector_22 ξ i)) := by
  rw [ofFnSubmoduleSubfield, flattenEqProd, ofFnTorUnits, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  simp only [Function.comp_apply]
  rw [X.submoduleSubfieldEqTorUnits (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [zModIdentity_117 hh]; push_cast; rfl)]
  simp [wittVector_22]

section ConeClosedBallCondition
variable [CharP (ι → PrimeFieldClosure p) p] [PerfectRing (ι → PrimeFieldClosure p) p]
include hh

private theorem wittVectorGt_7 (ξ : WittVector p (ι → PrimeFieldClosure p)) (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) :
    AtTopCondition p (fun D i => subgroupSub (ofFnTorUnits X.finsuppEqAdd D (wittVector_22 ξ i)) • X.pxImpl (smImpl χ (basisVec 1)) D i)
      (X.pxImpl (smImpl (colIdentityCoeff (m + 1) h ξ + χ) (basisVec 1))) := by
  simpa only [X.wittVectorIdentity_83 hh, submoduleSubfieldIdentity_12, addIdentity_37] using X.addGt_32 (ofFnSubmoduleSubfield m h ξ) (smImpl χ (basisVec 1))

private theorem wittVectorGt_8 (ξ : WittVector p (ι → PrimeFieldClosure p)) :
    AtTopCondition p (fun D i => subgroupSub (ofFnTorUnits X.finsuppEqAdd D (wittVector_22 ξ i)) • (X.finsuppEqAdd 0).up)
      (X.pxImpl (smImpl (colIdentityCoeff (m + 1) h ξ) (basisVec 1))) := by
  simpa [subringMvPowerSeries_3, aevalIdentityIdentity_18, X.zeroSmulEq, aevalIdentityIdentity_2] using X.wittVectorGt_7 hh ξ 0

private theorem wittVectorGt_10 (hp : p ≠ 2) (ξ ε : WittVector p (ι → PrimeFieldClosure p)) :
    AtTopCondition p (fun D i => subgroupSub (ofFnTorUnits X.finsuppEqAdd D (wittVector_22 (ξ + ε) i)) • (X.finsuppEqAdd 0).up)
      fun D i => subgroupSub (ofFnTorUnits X.finsuppEqAdd D (wittVector_22 ξ i)) • subgroupSub (ofFnTorUnits X.finsuppEqAdd D (wittVector_22 ε i)) •
        (X.finsuppEqAdd 0).up := by
  exact (X.wittVectorGt_8 hh (ξ + ε)).trans <| (X.submoduleSubfield_15 (addMemPow hp hh ξ ε)).trans <|
    (X.wittVectorGt_7 hh ξ _).symm.trans
      ((X.wittVectorGt_8 hh ε).smul fun D i => subgroupSub (ofFnTorUnits X.finsuppEqAdd D (wittVector_22 ξ i))).symm
end ConeClosedBallCondition

variable (hp : p ≠ 2)
include hp
theorem wittVectorSubfield_3 : AtTopCondition p (ι := WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p))
    (fun D q => subgroupSub ((ofFnTorUnits X.finsuppEqAdd D q.2)⁻¹ * (ofFnTorUnits X.finsuppEqAdd D q.1)⁻¹ * ofFnTorUnits X.finsuppEqAdd D (q.1 + q.2)) •
      (X.finsuppEqAdd 0).up)
    fun _ _ => (X.finsuppEqAdd 0).up := by
  obtain ⟨h, hh⟩ := appBound hp (m + 1)
  haveI := perfectRingSubfield_2 (p := p) (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p))
  let ξ : WittVector p (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p) → PrimeFieldClosure p) :=
    WittVector.mk p fun n q => q.1.coeff n
  let ε : WittVector p (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p) → PrimeFieldClosure p) :=
    WittVector.mk p fun n q => q.2.coeff n
  have e1 : ∀ q, wittVector_22 ξ q = q.1 := fun q => WittVector.ext fun n => rfl
  have e2 : ∀ q, wittVector_22 ε q = q.2 := fun q => WittVector.ext fun n => rfl
  have e3Impl : ∀ q, wittVector_22 (ξ + ε) q = q.1 + q.2 := fun q =>
    (map_add (WittVector.map _) ξ ε).trans (by rw [← wittVector_22, ← wittVector_22, e1, e2])
  refine (AtTopCondition.of_eqImpl fun D q => ?_).trans ((((X.wittVectorGt_10 hh hp ξ ε).smul fun D q =>
    subgroupSub ((ofFnTorUnits X.finsuppEqAdd D q.2)⁻¹ * (ofFnTorUnits X.finsuppEqAdd D q.1)⁻¹))).trans (AtTopCondition.of_eqImpl fun D q => ?_))
  · simp only [e3Impl, map_mul, mul_smul]
  · simp only [e1, e2, map_mul, map_inv, mul_smul, inv_smul_smul]

private theorem valuationEqOne_20 (r : ℤ) :
    AtTopCondition p (ι := Unit) (fun D _ => subgroupSub (ofFnTorUnits X.finsuppEqAdd D r) • (X.finsuppEqAdd 0).up)
      fun _ _ => (X.finsuppEqAdd r).up := by
  obtain ⟨h, hh⟩ := appBound hp (m + 1)
  haveI := perfectRingSubfield_2 (p := p) Unit
  have e : ∀ i : Unit, wittVector_22 (r : WittVector p (Unit → PrimeFieldClosure p)) i = r := fun _ => map_intCast _ _
  have e3Impl : AtTopCondition p (X.pxImpl (smImpl (r • colIdentity 1) (basisVec 1))) fun _ (_ : Unit) => (X.finsuppEqAdd r).up := by
    rw [colIdentityEqFinsupp]
    exact (X.subfieldGtMvPolynomial _).trans (AtTopCondition.of_eqImpl fun _ _ => by rw [SubfieldActSubgroupZModModulesData.finsuppEqAdd, Int.cast_smul_eq_zsmul])
  simpa only [e] using (X.wittVectorGt_8 hh _).trans ((X.submoduleSubfield_15 (wittVectorMemPow hp hh r)).trans e3Impl)

theorem neZeroPowNeZero : AtTopCondition p (ι := ℤ) (fun D z => subgroupSub (ofFnTorUnits X.finsuppEqAdd D z) • (X.finsuppEqAdd 0).up)
    fun _ z => (X.finsuppEqAdd z).up := by
  haveI : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine AtTopCondition.finiteRangeBddAbove (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have hj : ((j.val : ℤ) : ZMod (p ^ (m + 1))) = j := by simp
  refine (AtTopCondition.of_eqImpl fun D z => ?_).trans (((X.valuationEqOne_20 hp j.val).comp fun _ _ => ()).trans
    (AtTopCondition.of_eqImpl fun D z => ?_)) <;> have hz : ((z : ℤ) : ZMod (p ^ (m + 1))) = j := z.2
  · rw [ofFnProdEq _ _ (wittVectorIdentity_130 (hz.trans hj.symm))]
  · exact congrArg (fun w => (X.finsuppEqAdd w).up) (hj.trans hz.symm)
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules
