import P.NumberFieldAbc.FixedDegreeInequality.ElimInr2
import P.NumberFieldAbc.FixedDegreeInequality.HfinCompHspanMap
import P.NumberFieldAbc.FixedDegreeInequality.HxFilter
import P.NumberFieldAbc.FixedDegreeInequality.InjectiveCard
import P.NumberFieldAbc.FixedDegreeInequality.SubMembershipInr

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

namespace PrimeCharPCondition_43

section metricSpaceDist
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R ι κ : Type} [CommRing R]

private abbrev LaurentPolynomialCarrier (R ι κ : Type) [CommRing R] (m : ℕ) : Type :=
  idealMvPowerSeries (idealMvPowerSeries (LaurentPolynomial R) fun _ : ι => m + 1) fun _ : κ => m + 1

variable (p m) in
private def laurentPolynomial_2 (R ι : Type) [CommRing R] :
    idealMvPowerSeries R (fun _ : ι => m + 1) →+* idealMvPowerSeries (LaurentPolynomial R) fun _ : ι => m + 1 :=
  (toAffinePoint_24 fun v : elimInr (fun _ : ι => m + 1) => LaurentPolynomial.T (-1) ^ p ^ v.1.2).comp
    (MvPolynomial.map LaurentPolynomial.C)

variable (p m) in
private def elimInrLaurentPolynomial [DecidableEq κ] (k : κ) :
    idealMvPowerSeries (idealMvPowerSeries R fun _ : ι => m + 1) (fun _ : κ => m + 1) →+* LaurentPolynomialCarrier R ι κ m :=
  (toAffinePoint_24 fun v : elimInr (fun _ : κ => m + 1) =>
    C (LaurentPolynomial.T 1) ^ (if v.1.1 = k then p ^ v.1.2 else 0)).comp
    (MvPolynomial.map (laurentPolynomial_2 p m R ι))

omit [Fact p.Prime] in
private theorem laurentPolynomialIdentity (r : R) :
    laurentPolynomial_2 p m R ι (C r) = C (LaurentPolynomial.C r) := by
  rw [laurentPolynomial_2, RingHom.comp_apply, map_C, toAffinePoint_24, eval₂Hom_C]

omit [Fact p.Prime] in
private theorem laurentPolynomialIdentity_2 (v : elimInr fun _ : ι => m + 1) :
    laurentPolynomial_2 p m R ι (X v) = C (LaurentPolynomial.T (-1) ^ p ^ v.1.2) * X v := by
  rw [laurentPolynomial_2, RingHom.comp_apply, map_X, toAffinePoint_24, eval₂Hom_X']

omit [Fact p.Prime] in
private theorem addEqLaurentPolynomial_2 [DecidableEq κ] (k : κ) (s : idealMvPowerSeries R fun _ : ι => m + 1) :
    elimInrLaurentPolynomial p m k (C s : idealMvPowerSeries (idealMvPowerSeries R fun _ : ι => m + 1) fun _ : κ => m + 1) =
      C (laurentPolynomial_2 p m R ι s) := by
  rw [elimInrLaurentPolynomial, RingHom.comp_apply, map_C, toAffinePoint_24, eval₂Hom_C]

omit [Fact p.Prime] in
private theorem addEqLaurentPolynomial [DecidableEq κ] (k : κ) (v : elimInr fun _ : κ => m + 1) :
    elimInrLaurentPolynomial p m k (X v : idealMvPowerSeries (idealMvPowerSeries R fun _ : ι => m + 1) fun _ : κ => m + 1) =
      C (C (LaurentPolynomial.T 1) ^ (if v.1.1 = k then p ^ v.1.2 else 0)) * X v := by
  rw [elimInrLaurentPolynomial, RingHom.comp_apply, map_X, toAffinePoint_24, eval₂Hom_X']

omit [Fact p.Prime] in
private theorem coeffEqLaurentPolynomial [DecidableEq κ] (k : κ)
    (g : idealMvPowerSeries (idealMvPowerSeries R fun _ : ι => m + 1) fun _ : κ => m + 1) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1)
    (c : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    ((elimInrLaurentPolynomial p m k g).coeff I).coeff c = LaurentPolynomial.C ((g.coeff I).coeff c) *
      LaurentPolynomial.T ((mapDomainEqDegree p I k : ℤ) -
        (Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ)) := by
  rw [elimInrLaurentPolynomial, RingHom.comp_apply, coeffEqProd, coeff_map,
    prodEqFinsupp I (fun v => if v.1.1 = k then p ^ v.1.2 else 0), ← map_pow, coeff_C_mul,
    laurentPolynomial_2, RingHom.comp_apply, coeffEqProd, coeff_map,
    prodEqFinsupp c (fun v => p ^ v.1.2), LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
    sub_eq_add_neg, LaurentPolynomial.T_add]
  simp only [mapDomainEqDegree, mul_one, mul_neg]
  ring

end metricSpaceDist

section Bounded
variable {R ι κ : Type} [CommRing R] {m : ℕ}

variable (R ι κ m) in
private def addSubgroupInProof_10 (D : ℤ) : AddSubgroup (LaurentPolynomialCarrier R ι κ m) :=
  addSubgroupMvPolynomial_3 (addSubgroupMvPolynomial_3 (addSubgroupLaurentPolynomial R D))

private theorem boundedDegree_3 {D E : ℤ} {g h : LaurentPolynomialCarrier R ι κ m} (hg : g ∈ addSubgroupInProof_10 R ι κ m D)
    (hh : h ∈ addSubgroupInProof_10 R ι κ m E) : g * h ∈ addSubgroupInProof_10 R ι κ m (D + E) :=
  mulMembership_11 (fun _ hx _ hy => mulMembership_11 (fun _ ha _ hb => mulMemAdd_9 ha hb) hx hy) hg hh

private theorem boundedDegree {D E : ℤ} (h : D ≤ E) : addSubgroupInProof_10 R ι κ m D ≤ addSubgroupInProof_10 R ι κ m E :=
  addSubgroupBound_2 (addSubgroupBound_2 (ltOfLeOfLtLe h))

private theorem laurentPolynomialMembership_3 : (1 : LaurentPolynomial R) ∈ addSubgroupLaurentPolynomial R 0 := by
  simpa using laurentPolynomialMembership_2 (1 : R)

private theorem addSubgroupMembership_17 {b : LaurentPolynomial R} {D : ℤ} (hb : b ∈ addSubgroupLaurentPolynomial R D) :
    (C (C b) : LaurentPolynomialCarrier R ι κ m) ∈ addSubgroupInProof_10 R ι κ m D :=
  mvPolynomialMembership_14 (mvPolynomialMembership_14 hb)

private theorem addSubgroupMembership_18 (v : elimInr fun _ : κ => m + 1) :
    (X v : LaurentPolynomialCarrier R ι κ m) ∈ addSubgroupInProof_10 R ι κ m 0 :=
  mvPolynomialMembership_17 (by simpa using mvPolynomialMembership_14 (σ := elimInr fun _ : ι => m + 1) laurentPolynomialMembership_3) v

private theorem addSubgroupMembership_15 (v : elimInr fun _ : ι => m + 1) :
    (C (X v) : LaurentPolynomialCarrier R ι κ m) ∈ addSubgroupInProof_10 R ι κ m 0 :=
  mvPolynomialMembership_14 (mvPolynomialMembership_17 laurentPolynomialMembership_3 v)

private theorem powMemAddSubgroup {D : ℤ} {g : LaurentPolynomialCarrier R ι κ m} (hg : g ∈ addSubgroupInProof_10 R ι κ m D)
    (e : ℕ) : g ^ e ∈ addSubgroupInProof_10 R ι κ m (e * D) := by
  induction e with
  | zero => simpa using addSubgroupMembership_17 (R := R) (ι := ι) (κ := κ) (m := m) laurentPolynomialMembership_3
  | succ e ih =>
    rw [pow_succ]
    have := boundedDegree_3 ih hg
    rwa [show ((e : ℤ) * D + D) = ((e + 1 : ℕ) : ℤ) * D by push_cast; ring] at this

private theorem prodMemAddSubgroup_2 {α : Type} (s : Finset α) (f : α → LaurentPolynomialCarrier R ι κ m)
    (d : α → ℤ) (h : ∀ i ∈ s, f i ∈ addSubgroupInProof_10 R ι κ m (d i)) :
    ∏ i ∈ s, f i ∈ addSubgroupInProof_10 R ι κ m (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using addSubgroupMembership_17 (R := R) (ι := ι) (κ := κ) (m := m) laurentPolynomialMembership_3
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact boundedDegree_3 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

variable (R ι κ m) in
private def subringInProof_171 : Subring (LaurentPolynomialCarrier R ι κ m) where
  carrier := addSubgroupInProof_10 R ι κ m 0
  mul_mem' hg hh := by simpa using boundedDegree_3 hg hh
  one_mem' := by simpa using addSubgroupMembership_17 (R := R) (ι := ι) (κ := κ) (m := m) laurentPolynomialMembership_3
  add_mem' := (addSubgroupInProof_10 R ι κ m 0).add_mem
  zero_mem' := (addSubgroupInProof_10 R ι κ m 0).zero_mem
  neg_mem' := (addSubgroupInProof_10 R ι κ m 0).neg_mem

end Bounded

section Points
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R ι κ : Type} [CommRing R] [Fintype κ] [DecidableEq κ]

variable (m) in
private def valuationSubringInProof_18 (R ι κ : Type) [CommRing R] : R →+* LaurentPolynomialCarrier R ι κ m :=
  C.comp (C.comp LaurentPolynomial.C)

variable (p m) in
private def aevalIdentityLaurentPolynomial_2 (R ι κ : Type) [CommRing R] : Pt p κ (LaurentPolynomialCarrier R ι κ m) :=
  aevalIdentity p (fun _ : κ => m + 1) (idealMvPowerSeries (LaurentPolynomial R) fun _ : ι => m + 1)

variable (p m) in
private def aevalIdentityLaurentPolynomial (R ι κ : Type) [CommRing R] : Pt p ι (LaurentPolynomialCarrier R ι κ m) :=
  Pt.map C (aevalIdentity p (fun _ : ι => m + 1) (LaurentPolynomial R))

variable (p m) in
private def wittVector_91 (R ι : Type) [CommRing R] (k : κ) : WittVector p (LaurentPolynomialCarrier R ι κ m) :=
  WittVector.teichmuller p (C (C (LaurentPolynomial.T 1)) : LaurentPolynomialCarrier R ι κ m) *
    aevalIdentityLaurentPolynomial_2 p m R ι κ k

variable (p m) in
private def zMod_75 (x : Pt p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) :
    Pt p ι (LaurentPolynomialCarrier R ι κ m) := fun l =>
  WittVector.map (valuationSubringInProof_18 m R ι κ) (x l) + aevalIdentityLaurentPolynomial p m R ι κ l * aevalIdentityLaurentPolynomial_2 p m R ι κ k +
    ∑ k' ∈ Finset.univ.erase k, WittVector.map (valuationSubringInProof_18 m R ι κ) (ν l k') *
      aevalIdentityLaurentPolynomial_2 p m R ι κ k'

omit [Fact p.Prime] [Fintype κ] in
private theorem valuationSubringIdentity_18 (k : κ) :
    (elimInrLaurentPolynomial p m k).comp (C.comp C) = valuationSubringInProof_18 m R ι κ := by
  refine RingHom.ext fun r => ?_
  simp [addEqLaurentPolynomial_2, laurentPolynomialIdentity, valuationSubringInProof_18]

omit [Fintype κ] in
private theorem wittVectorIdentity_117 [CharP (LaurentPolynomialCarrier R ι κ m) p] (k k' : κ) :
    WittVector.map (elimInrLaurentPolynomial p m k) (aevalIdentity p (fun _ : κ => m + 1) (idealMvPowerSeries R fun _ : ι => m + 1) k') =
      if k' = k then wittVector_91 p m R ι k else aevalIdentityLaurentPolynomial_2 p m R ι κ k' := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, aevalIdentityEqZero]
  by_cases hk : k' = k
  · subst hk
    simp only [↓reduceIte, wittVector_91, wittVectorEqCoeff_11, aevalIdentityLaurentPolynomial_2, aevalIdentityEqZero]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceDIte]
      rw [addEqLaurentPolynomial]
      simp [map_pow]
    · simp [hj]
  · simp only [hk, ↓reduceIte, aevalIdentityLaurentPolynomial_2, aevalIdentityEqZero]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceDIte]
      rw [addEqLaurentPolynomial]
      simp [hk]
    · simp [hj]

omit [Fintype κ] in
private theorem wittVectorIdentity_120 [CharP (LaurentPolynomialCarrier R ι κ m) p] (k : κ) (l : ι) :
    WittVector.map ((elimInrLaurentPolynomial p m k).comp C) (aevalIdentity p (fun _ : ι => m + 1) R l) =
      WittVector.teichmuller p (C (C (LaurentPolynomial.T (-1))) : LaurentPolynomialCarrier R ι κ m) *
        aevalIdentityLaurentPolynomial p m R ι κ l := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, wittVectorEqCoeff_11, aevalIdentityLaurentPolynomial, Pt.map, WittVector.map_coeff,
    aevalIdentityEqZero, aevalIdentityEqZero]
  split_ifs with hj
  · rw [RingHom.comp_apply, addEqLaurentPolynomial_2, laurentPolynomialIdentity_2, map_mul, map_pow, map_pow]
    rfl
  · simp

end Points

section Expansion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K R ι κ : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype κ] [DecidableEq κ]

omit [Fact p.Prime] [Fintype κ] in
private theorem algebraMapIdentity_232 (k : κ) (r : K) :
    elimInrLaurentPolynomial p m k (algebraMap K (idealMvPowerSeries (idealMvPowerSeries R fun _ : ι => m + 1) fun _ : κ => m + 1) r) =
      algebraMap K (LaurentPolynomialCarrier R ι κ m) r := by
  simp [addEqLaurentPolynomial_2, laurentPolynomialIdentity,
    LaurentPolynomial.algebraMap_apply]

private theorem filterEqZMod [CharP (LaurentPolynomialCarrier R ι κ m) p] (Q : MatrixCoeffCarrier K (m + 1) ι)
    (x : Pt p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ) :
    elimInrLaurentPolynomial p m k (filterInProof_3 p m (Pt.map C x) (matrixWittVector_6 p m a k ν) Q) =
      ev K _ (fun l => zMod_75 p m x ν k l + (a l : WittVector p _) * wittVector_91 p m R ι k)
        Q := by
  rw [filterInProof_3, subfieldIdentity _ (algebraMapIdentity_232 k)]
  refine congrArg (fun z => ev K _ z Q) (funext fun l => ?_)
  have hBA : WittVector.teichmuller p (C (C (LaurentPolynomial.T (-1))) : LaurentPolynomialCarrier R ι κ m) *
      WittVector.teichmuller p (C (C (LaurentPolynomial.T 1)) : LaurentPolynomialCarrier R ι κ m) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← LaurentPolynomial.T_add]
    simp
  have hrestImpl : ∑ k' ∈ Finset.univ.erase k, WittVector.map (elimInrLaurentPolynomial p m k)
      (WittVector.map C (matrixWittVector_6 p m a k ν l k') *
        aevalIdentity p (fun _ : κ => m + 1) (idealMvPowerSeries R fun _ : ι => m + 1) k') =
      ∑ k' ∈ Finset.univ.erase k, WittVector.map (valuationSubringInProof_18 m R ι κ) (ν l k') *
        aevalIdentityLaurentPolynomial_2 p m R ι κ k' := by
    refine Finset.sum_congr rfl fun k' hk' => ?_
    have hNeInProof := Finset.ne_of_mem_erase hk'
    simp only [matrixWittVector_6, hNeInProof, ↓reduceIte, map_mul, wittVectorIdentity_41, valuationSubringIdentity_18,
      wittVectorIdentity_117]
  have hk : WittVector.map (elimInrLaurentPolynomial p m k) (WittVector.map C (matrixWittVector_6 p m a k ν l k) *
      aevalIdentity p (fun _ : κ => m + 1) (idealMvPowerSeries R fun _ : ι => m + 1) k) =
      ((a l : WittVector p _) + WittVector.teichmuller p
        (C (C (LaurentPolynomial.T (-1))) : LaurentPolynomialCarrier R ι κ m) * aevalIdentityLaurentPolynomial p m R ι κ l) *
        wittVector_91 p m R ι k := by
    simp only [matrixWittVector_6, ↓reduceIte, map_mul, map_add, map_natCast, wittVectorIdentity_41,
      wittVectorIdentity_120, wittVectorIdentity_117]
  simp only [Pt.map]
  rw [map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hrestImpl, hk, wittVectorIdentity_41,
    wittVectorIdentity_41, RingHom.comp_assoc, valuationSubringIdentity_18, zMod_75, wittVector_91]
  linear_combination (aevalIdentityLaurentPolynomial p m R ι κ l * aevalIdentityLaurentPolynomial_2 p m R ι κ k) * hBA

end Expansion

section Universal
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K R ι κ : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype κ] [DecidableEq κ]

variable (p m K) in
private def evalAeval_3 (x : Pt p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) :
    idealMvPowerSeries (idealMvPowerSeries K fun _ : ι => m + 1) (fun _ : Unit => m + 1) →+* LaurentPolynomialCarrier R ι κ m :=
  eval₂Hom (aeval fun v : elimInr (fun _ : ι => m + 1) => (zMod_75 p m x ν k v.1.1).coeff v.1.2 :
      idealMvPowerSeries K (fun _ : ι => m + 1) →ₐ[K] LaurentPolynomialCarrier R ι κ m).toRingHom
    fun v => (wittVector_91 p m R ι k).coeff v.1.2

omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
private theorem algebraMapEqLaurentPolynomial (r : K) :
    algebraMap K (LaurentPolynomialCarrier R ι κ m) r = C (C (LaurentPolynomial.C (algebraMap K R r))) := by
  simp [LaurentPolynomial.algebraMap_apply]

private theorem evalAevalEqAlgebraMap (x : Pt p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ)
    (r : K) : evalAeval_3 p m K x ν k (algebraMap K _ r) = algebraMap K _ r := by
  simp [evalAeval_3, MvPolynomial.algebraMap_eq]

private theorem evalAevalEqWittVector [CharP (LaurentPolynomialCarrier R ι κ m) p] (Q : MatrixCoeffCarrier K (m + 1) ι)
    (x : Pt p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ) :
    evalAeval_3 p m K x ν k (filterInProof_3 p m (aevalIdentity p (fun _ : ι => m + 1) K)
        (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q) =
      ev K _ (fun l => WittVector.init (m + 1) (zMod_75 p m x ν k l) +
        (a l : WittVector p _) * wittVector_91 p m R ι k) Q := by
  rw [filterInProof_3, subfieldIdentity _ (evalAevalEqAlgebraMap x ν k)]
  refine congrArg (fun z => ev K _ z Q) (funext fun l => ?_)
  have h1 : WittVector.map (evalAeval_3 p m K x ν k)
      (WittVector.map C (aevalIdentity p (fun _ : ι => m + 1) K l)) =
      WittVector.init (m + 1) (zMod_75 p m x ν k l) := by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, WittVector.map_coeff, aevalIdentityEqZero, wittVectorEqCoeff_7]
    split_ifs with hj
    · simp [evalAeval_3]
    · simp
  have h2 : ∀ u : Unit, WittVector.map (evalAeval_3 p m K x ν k)
      (aevalIdentity p (fun _ : Unit => m + 1) (idealMvPowerSeries K fun _ : ι => m + 1) u) = wittVector_91 p m R ι k := by
    intro u
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, aevalIdentityEqZero]
    split_ifs with hj
    · simp [evalAeval_3]
    · rw [wittVector_91, wittVectorEqCoeff_11, aevalIdentityLaurentPolynomial_2, aevalIdentityEqZero]
      simp [hj]
  simp only [Pt.map, Fintype.sum_unique, Matrix.of_apply, map_add, map_mul, map_natCast, h1, h2]

private theorem zModMemWittVector (x : Pt p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) (l : ι) :
    zMod_75 p m x ν k l ∈ (WittVector.map (p := p) (subringInProof_171 R ι κ m).subtype).range := by
  have hc : ∀ w : WittVector p R, WittVector.map (valuationSubringInProof_18 m R ι κ) w ∈
      (WittVector.map (p := p) (subringInProof_171 R ι κ m).subtype).range := fun w =>
    powerSeriesIff_2.2 fun j => by
      rw [WittVector.map_coeff]
      exact addSubgroupMembership_17 (laurentPolynomialMembership_2 _)
  have hz : aevalIdentityLaurentPolynomial p m R ι κ l ∈
      (WittVector.map (p := p) (subringInProof_171 R ι κ m).subtype).range :=
    powerSeriesIff_2.2 fun j => by
      rw [aevalIdentityLaurentPolynomial, Pt.map, WittVector.map_coeff, aevalIdentityEqZero]
      split_ifs
      · exact addSubgroupMembership_15 _
      · rw [map_zero]
        exact (subringInProof_171 R ι κ m).zero_mem
  have hu : ∀ k', aevalIdentityLaurentPolynomial_2 p m R ι κ k' ∈
      (WittVector.map (p := p) (subringInProof_171 R ι κ m).subtype).range := fun k' =>
    powerSeriesIff_2.2 fun j => by
      rw [aevalIdentityLaurentPolynomial_2, aevalIdentityEqZero]
      split_ifs
      · exact addSubgroupMembership_18 _
      · exact (subringInProof_171 R ι κ m).zero_mem
  exact add_mem (add_mem (hc _) (mul_mem hz (hu k))) (sum_mem fun k' _ => mul_mem (hc _) (hu k'))

omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
private theorem aevalMemSubring_3 (g : elimInr (fun _ : ι => m + 1) → LaurentPolynomialCarrier R ι κ m)
    (hg : ∀ v, g v ∈ subringInProof_171 R ι κ m) (q : idealMvPowerSeries K fun _ : ι => m + 1) :
    aeval g q ∈ subringInProof_171 R ι κ m := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C, algebraMapEqLaurentPolynomial]
    exact addSubgroupMembership_17 (laurentPolynomialMembership_2 _)
  | add f h hf hh =>
    rw [map_add]
    exact add_mem hf hh
  | mul_X f v hf =>
    rw [map_mul, aeval_X]
    exact mul_mem hf (hg v)

omit [Fintype κ] [DecidableEq κ] in
private theorem wittVectorMemAddSubgroup [CharP (LaurentPolynomialCarrier R ι κ m) p] (k : κ) (j : ℕ) :
    (wittVector_91 p m R ι k).coeff j ∈ addSubgroupInProof_10 R ι κ m ((p ^ j : ℕ) : ℤ) := by
  rw [wittVector_91, wittVectorEqCoeff_11]
  have h1 := powMemAddSubgroup (addSubgroupMembership_17 (ι := ι) (κ := κ) (m := m)
    (laurentPolynomialMembership (R := R) 1)) (p ^ j)
  have h2 : (aevalIdentityLaurentPolynomial_2 p m R ι κ k).coeff j ∈ addSubgroupInProof_10 R ι κ m 0 := by
    rw [aevalIdentityLaurentPolynomial_2, aevalIdentityEqZero]
    split_ifs
    · exact addSubgroupMembership_18 _
    · exact (addSubgroupInProof_10 R ι κ m 0).zero_mem
  simpa using boundedDegree_3 h1 h2

omit [Fact p.Prime] in
private theorem supportIdentity_18 (γ : ProjectiveVarietiesCondition fun _ : Unit => m + 1) :
    ((mapDomainEqDegree p γ () : ℕ) : ℤ) = ∑ v ∈ γ.support, (γ v : ℤ) * ((p ^ v.1.2 : ℕ) : ℤ) := by
  simp [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum]

private theorem evalAevalMemAddSubgroup [CharP (LaurentPolynomialCarrier R ι κ m) p] (x : Pt p ι R)
    (ν : Matrix ι κ (WittVector p R)) (k : κ) (D : ℕ)
    (P : idealMvPowerSeries (idealMvPowerSeries K fun _ : ι => m + 1) fun _ : Unit => m + 1)
    (hP : ∀ γ ∈ P.support, mapDomainEqDegree p γ () ≤ D) : evalAeval_3 p m K x ν k P ∈ addSubgroupInProof_10 R ι κ m D := by
  rw [P.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun γ hγ => ?_
  rw [evalAeval_3, coe_eval₂Hom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h1 := aevalMemSubring_3 (K := K) _
    (fun v => powerSeriesIff_2.1 (zModMemWittVector x ν k v.1.1) v.1.2) (P.coeff γ)
  have h2 := prodMemAddSubgroup_2 γ.support
    (fun v => (wittVector_91 p m R ι k).coeff v.1.2 ^ γ v)
    (fun v => (γ v : ℤ) * ((p ^ v.1.2 : ℕ) : ℤ))
    (fun v _ => powMemAddSubgroup (wittVectorMemAddSubgroup k v.1.2) (γ v))
  rw [← supportIdentity_18] at h2
  have h3 := boundedDegree_3 h1 h2
  rw [zero_add] at h3
  exact boundedDegree (by exact_mod_cast hP γ hγ) h3

end Universal

end PrimeCharPCondition_43

open PrimeCharPCondition_43 in
theorem subsingletonOrNontrivialAbsurd : PrimeCharPCondition_43 := by
  intro p _ m B T K R ι κ _ _ _ _ _ _ _ Q x ν a k I ha hdir hI c hc
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact absurd (Subsingleton.elim _ _) (mem_support_iff.1 hc)
  have : CharP (LaurentPolynomialCarrier R ι κ m) p := charP_of_injective_algebraMap' K p
  have hmem : elimInrLaurentPolynomial p m k (filterInProof_3 p m (Pt.map C x) (matrixWittVector_6 p m a k ν) Q) ∈
      addSubgroupInProof_10 R ι κ m ((T * p ^ m : ℕ) : ℤ) := by
    have e := evalIdentity_5 (K := K) (n := m)
      (z := fun l => zMod_75 p m x ν k l + (a l : WittVector p _) * wittVector_91 p m R ι k)
      (z' := fun l => WittVector.init (m + 1) (zMod_75 p m x ν k l) +
        (a l : WittVector p _) * wittVector_91 p m R ι k)
      (fun _ _ hj => (wittVectorEqCoeff_15 hj).symm) Q
    rw [filterEqZMod, e, ← evalAevalEqWittVector]
    exact evalAevalMemAddSubgroup x ν k _ _ fun γ hγ => hdir a ha γ hγ
  have hcoefImpl : ∀ n, ((T * p ^ m : ℕ) : ℤ) < n → (((elimInrLaurentPolynomial p m k
      (filterInProof_3 p m (Pt.map C x) (matrixWittVector_6 p m a k ν) Q)).coeff I).coeff c).coeff n = 0 :=
    hmem I c
  rw [coeffEqLaurentPolynomial] at hcoefImpl
  by_contra hle
  have hlt := not_le.1 hle
  have h1 : (((T + 1) * p ^ m : ℕ) : ℤ) ≤ (mapDomainEqDegree p I k : ℤ) := by exact_mod_cast hI
  have h2 : ((Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ) : ℤ) <
      ((p ^ m : ℕ) : ℤ) := by exact_mod_cast hlt
  have h0 := hcoefImpl ((mapDomainEqDegree p I k : ℤ) -
    (Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ))
    (by push_cast at h1 h2 ⊢; linarith)
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at h0
  exact mem_support_iff.1 hc h0

end Arithmetic.FixedDegree

end

namespace Arithmetic.FixedDegree

theorem hxFilter_2 : ArithmeticFixedDegreeCondition_2 :=
  hfinCompHspanMap hxFilter subsingletonOrNontrivialAbsurd injectiveCard existsDualMapEqBotOfNotMem hmonoWittVector

end Arithmetic.FixedDegree
