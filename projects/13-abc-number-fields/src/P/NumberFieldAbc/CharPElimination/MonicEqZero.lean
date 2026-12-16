import P.NumberFieldAbc.CharPElimination.Split
import P.NumberFieldAbc.CharPElimination.LenPull
import P.NumberFieldAbc.CharPElimination.SubmoduleDepToAddSubgroup
import P.NumberFieldAbc.FixedDegreeInequality.MulLeMax

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : DataImpl p α β κ)

private def wittVectorSubfield_9 : WittVector p (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) :=
  mvPolynomialWittVector p (PrimeFieldClosure p) (aevalIdentity p (fun _ : α => D.n) (PrimeFieldClosure p)) D.den

private theorem qMemDep_2 {Q : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α} {γ γ' : ℝ}
    (h : Q ∈ submoduleDep p (fun _ : α => D.n) (PrimeFieldClosure p) 1 γ)
    (hle : γ ≤ γ') : Q ∈ submoduleDep p (fun _ : α => D.n) (PrimeFieldClosure p) 1 γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hle

private theorem powIdentity_224 : (p : ℝ) ^ D.n = (p : ℝ) ^ (D.n - 1) * p := by
  rw [← pow_succ, Nat.sub_add_cancel D.nStrictBound]

private theorem powIdentity_239 (j : ℕ) : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n =
    (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [D.powIdentity_224, pow_succ, mul_div_mul_right _ _ hp]

private theorem coeffMemSubmoduleDep_13 {j : ℕ} (hj : j < D.n) :
    D.wittVectorSubfield_9.coeff j ∈ submoduleDep p (fun _ : α => D.n) (PrimeFieldClosure p) 1
        (D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n) := by
  have hu : (0 : ℝ) ≤ 1 * p / (p : ℝ) ^ D.n := by positivity
  have hm := Arithmetic.WittVectorMethod.CharPElimination.monotoneInProof_22 p (PrimeFieldClosure p) D.n (ι := α) 1 hu
  have hK := Arithmetic.WittVectorMethod.CharPElimination.algebraMapMembership_13 p (PrimeFieldClosure p) D.n (ι := α) 1
      (1 * p / (p : ℝ) ^ D.n)
  have huni : ∀ a : α, WittVectorDegrees.AnalyticAtCondition (Arithmetic.WittVectorMethod.CharPElimination.submoduleDepToAddSubgroup p (PrimeFieldClosure p) D.n 1
      (1 * p / (p : ℝ) ^ D.n)) 1 j
      (aevalIdentity p (fun _ : α => D.n) (PrimeFieldClosure p) a) :=
    fun a => Arithmetic.WittVectorMethod.CharPElimination.aevalIdentityGt_2 p (PrimeFieldClosure p) D.n (fun _ => le_rfl) a hj
  have hD := Arithmetic.WittVectorMethod.CharPElimination.evalWittVector_7 p (PrimeFieldClosure p) hm hK zero_le_one huni D.hDenLeN
  have h : D.wittVectorSubfield_9.coeff j ∈
      submoduleDep p _ (PrimeFieldClosure p) 1 ((((D.N : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n)) :=
              hD j le_rfl
  refine D.qMemDep_2 h (le_of_eq ?_)
  push_cast
  ring

private theorem coeffMemSubmoduleDep_12 :
    D.wittVectorSubfield_9.coeff 0 ∈ submoduleDep p (fun _ : α => D.n) (PrimeFieldClosure p) 1 (D.N / (p : ℝ) ^ (D.n - 1)) := by
  refine D.qMemDep_2 (D.coeffMemSubmoduleDep_13 D.nStrictBound) (le_of_eq ?_)
  rw [mul_div_assoc, D.powIdentity_239 0, pow_zero, mul_one_div]

private theorem subfieldEqWittVector_4 :
    mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 D.den = WittVector.map (algebraMap _ D.Field) D.wittVectorSubfield_9 := by
  have hmapImpl : (WittVector.map (algebraMap (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) D.Field)).comp
      (mvPolynomialWittVector p (PrimeFieldClosure p) (aevalIdentity p (fun _ : α => D.n) (PrimeFieldClosure p))) = mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 := by
    rw [mvPolynomialWittVector, comp_eval₂Hom, mvPolynomialWittVector]
    congr 1
  rw [← hmapImpl]
  rfl

private theorem coeffNeZero_15 : D.wittVectorSubfield_9.coeff 0 ≠ 0 := by
  intro h
  apply D.subfieldNeZero
  have hptImpl : (D.valuationIdentity_4 ∘ Sum.inl : α → WittVector p D.Field) = D.denInProof_2 := rfl
  rw [hptImpl, D.subfieldEqWittVector_4, WittVector.map_coeff, h, map_zero]

private theorem algebraMapIdentity_225 {j : ℕ} (hj : j < D.n) :
    ∃ B ∈ submoduleDep p (fun _ : α => D.n) (PrimeFieldClosure p) 1 (D.n * D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n),
      algebraMap _ D.Field (D.wittVectorSubfield_9.coeff 0 ^ (D.n * p ^ j)) * D.wittVector_50.coeff j =
          algebraMap _ D.Field B := by
  have hE : WittVector.map (algebraMap _ D.Field) D.wittVectorSubfield_9 * D.wittVector_50 = 1 := by
    rw [← D.subfieldEqWittVector_4]
    exact D.subfieldEqOne
  exact charPFractionRing p (PrimeFieldClosure p) D.n D.N D.wittVectorSubfield_9 D.nStrictBound D.coeffNeZero_15
      (fun j hj => D.coeffMemSubmoduleDep_13 hj)
    D.wittVector_50 hE j hj

private def polynomialInProof_2 (e : ℕ) : Submodule (PrimeFieldClosure p) D.Field where
  carrier := {y | ∃ Q ∈ submoduleDep p (fun _ : α => D.n) (PrimeFieldClosure p) 1
      ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
    algebraMap _ D.Field Q = algebraMap _ D.Field (D.wittVectorSubfield_9.coeff 0) ^ (D.n * e) * y}
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro y z ⟨Q, hQ, hy⟩ ⟨Q', hQ', hz⟩
    exact ⟨Q + Q', Submodule.add_mem _ hQ hQ', by rw [map_add, hy, hz, mul_add]⟩
  smul_mem' := by
    rintro c y ⟨Q, hQ, hy⟩
    refine ⟨c • Q, Submodule.smul_mem _ c hQ, ?_⟩
    simp only [Algebra.smul_def]
    rw [map_mul, hy, ← IsScalarTower.algebraMap_apply]
    ring

private theorem polynomialIffSubmoduleDep {e : ℕ} {y : D.Field} : y ∈ D.polynomialInProof_2 e ↔
    ∃ Q ∈ submoduleDep p (fun _ : α => D.n) (PrimeFieldClosure p) 1 ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
      algebraMap _ D.Field Q = algebraMap _ D.Field (D.wittVectorSubfield_9.coeff 0) ^ (D.n * e) * y := Iff.rfl

private theorem polynomialBound_40 {e e' : ℕ} (h : e ≤ e') : D.polynomialInProof_2 e ≤ D.polynomialInProof_2 e' := by
  intro y hy
  obtain ⟨Q, hQ, complexInProof_11⟩ := D.polynomialIffSubmoduleDep.1 hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.polynomialIffSubmoduleDep.2 ⟨Q * D.wittVectorSubfield_9.coeff 0 ^ (D.n * k),
    D.qMemDep_2 (mulMemDep hQ (powMemDep D.coeffMemSubmoduleDep_12 _)) ?_, ?_⟩
  · have e1 : ((((D.n * D.N + 1) * e : ℕ) : ℝ)) / (p : ℝ) ^ (D.n - 1) + ((D.n * k : ℕ) : ℝ) *
        (D.N / (p : ℝ) ^ (D.n - 1)) =
        (((D.n * D.N + 1) * e + D.n * k * D.N : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1) := by
      push_cast
      ring
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hs.le
    exact_mod_cast (Nat.le_add_right _ k).trans (le_of_eq (by ring))
  · rw [map_mul, map_pow, complexInProof_11, show D.n * (e + k) = D.n * e + D.n * k by ring, pow_add]
    ring

private theorem mulMemPolynomial {e e' : ℕ} {y z : D.Field} (hy : y ∈ D.polynomialInProof_2 e) (hz : z ∈ D.polynomialInProof_2 e') :
    y * z ∈ D.polynomialInProof_2 (e + e') := by
  obtain ⟨Q, hQ, complexInProof_11⟩ := D.polynomialIffSubmoduleDep.1 hy
  obtain ⟨Q', hQ', hQz⟩ := D.polynomialIffSubmoduleDep.1 hz
  refine D.polynomialIffSubmoduleDep.2 ⟨Q * Q', D.qMemDep_2 (mulMemDep hQ hQ') (le_of_eq ?_), ?_⟩
  · push_cast
    ring
  · rw [map_mul, complexInProof_11, hQz, mul_add, pow_add]
    ring

private theorem polynomialMembership_2 : (1 : D.Field) ∈ D.polynomialInProof_2 0 := by
  have h := Arithmetic.WittVectorMethod.CharPElimination.depMemSubmoduleDep_3 p (PrimeFieldClosure p) (dep := fun _ : α => D.n) 1 (1 : PrimeFieldClosure p)
  rw [C_1] at h
  exact D.polynomialIffSubmoduleDep.2 ⟨1, D.qMemDep_2 h (le_of_eq (by simp)), by simp⟩

private theorem powMemPolynomial {e : ℕ} {y : D.Field} (hy : y ∈ D.polynomialInProof_2 e) (k : ℕ) :
    y ^ k ∈ D.polynomialInProof_2 (k * e) := by
  induction k with
  | zero => simpa using D.polynomialMembership_2
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact D.mulMemPolynomial ih hy

private theorem denMemPolynomial (a : α) {j : ℕ} (hj : j < D.n) :
    (D.denInProof_2 a).coeff j ∈ D.polynomialInProof_2 (p ^ j) := by
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hX : (aevalIdentity p (fun _ : α => D.n) (PrimeFieldClosure p) a).coeff j ∈
      submoduleDep p (fun _ : α => D.n) (PrimeFieldClosure p) 1 ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) *
              (1 * p / (p : ℝ) ^ D.n)) :=
    Arithmetic.WittVectorMethod.CharPElimination.aevalIdentityGt_2 p (PrimeFieldClosure p) D.n (τ := 1) (t₀ := 1)
        (fun _ => le_rfl) a hj j le_rfl
  refine D.polynomialIffSubmoduleDep.2 ⟨(aevalIdentity p (fun _ : α => D.n) (PrimeFieldClosure p) a).coeff j * D.wittVectorSubfield_9.coeff 0 ^ (D.n * p ^ j),
    D.qMemDep_2 (mulMemDep hX (powMemDep D.coeffMemSubmoduleDep_12 _)) (le_of_eq ?_), ?_⟩
  · have e1 : (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n) =
        (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
      rw [← D.powIdentity_239 j]
      push_cast
      ring
    rw [e1]
    field_simp
    push_cast
    ring
  · rw [map_mul, map_pow, mul_comm]
    rfl

private theorem wittVectorMemPolynomial {j : ℕ} (hj : j < D.n) : D.wittVector_50.coeff j ∈ D.polynomialInProof_2 (p ^ j) := by
  obtain ⟨B, hB, hBEImpl⟩ := D.algebraMapIdentity_225 hj
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.polynomialIffSubmoduleDep.2 ⟨B, D.qMemDep_2 hB ?_, by rw [← hBEImpl, map_pow]⟩
  rw [mul_div_assoc, D.powIdentity_239 j, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hs.le
  push_cast
  nlinarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j]

private theorem elimMemPolynomial (v : elimInr fun _ : Option α => D.n) :
    ((fun o : Option α => o.elim D.wittVector_50 D.denInProof_2) v.1.1).coeff v.1.2 ∈ D.polynomialInProof_2
        (p ^ v.1.2) := by
  obtain ⟨⟨o, j⟩, hj⟩ := v
  cases o with
  | none => exact D.wittVectorMemPolynomial hj
  | some a => exact D.denMemPolynomial a hj

private theorem subfieldMemPolynomial (m : ProjectiveVarietiesCondition fun _ : Option α => D.n) :
    ev (PrimeFieldClosure p) _ (fun o : Option α => o.elim D.wittVector_50 D.denInProof_2) (monomial m (1 : PrimeFieldClosure p)) ∈
      D.polynomialInProof_2 (Finsupp.weight (fun v : elimInr (fun _ : Option α => D.n) => p ^ v.1.2) m) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · rw [monomial_zero', C_1, map_one, map_zero]
    exact D.polynomialMembership_2
  · intro f g hf hg
    rw [← mul_one (1 : PrimeFieldClosure p), ← monomial_mul_monomial, map_mul, map_add]
    exact D.mulMemPolynomial hf hg
  · intro v k
    rw [← X_pow_eq_monomial, map_pow, Finsupp.weight_single, smul_eq_mul]
    have h : ev (PrimeFieldClosure p) _ (fun o : Option α => o.elim D.wittVector_50 D.denInProof_2) (X v) =
        ((fun o : Option α => o.elim D.wittVector_50 D.denInProof_2) v.1.1).coeff v.1.2 := by
      rw [ev, aeval_X]
    rw [h]
    exact D.powMemPolynomial (D.elimMemPolynomial v) k

private theorem finsuppIdentity_12 (m : ProjectiveVarietiesCondition fun _ : Option α => D.n) :
    asIdealEqP p 1 m = (Finsupp.weight (fun v : elimInr (fun _ : Option α => D.n) => p ^ v.1.2) m : ℕ) /
            (p : ℝ) ^ (D.n - 1) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp [asIdealEqP]
  · intro f g hf hg
    rw [asIdealEqP, map_add, ← asIdealEqP, ← asIdealEqP, hf, hg, map_add, Nat.cast_add, add_div]
  · intro v k
    rw [asIdealEqP, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
        one_mul, natDegreeBound,
      Nat.cast_mul, Nat.cast_pow, D.powIdentity_239 v.1.2]
    ring

theorem mvPolynomialIdentity_29 {b : ℕ} {y : D.Field} (hy : y ∈ D.isUnitGtElim b) :
    ∃ Q ∈ submoduleDep p (fun _ : α => D.n) (PrimeFieldClosure p) 1 ((D.n * D.N + 1) * b : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.subfieldInProof_12 ^ (D.n * b) * y := by
  obtain ⟨F, hF, hMvPolynomialEqZero_3⟩ := Submodule.mem_map.1 hy
  rw [AlgHom.toLinearMap_apply] at hMvPolynomialEqZero_3
  subst hMvPolynomialEqZero_3
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hmem : ev (PrimeFieldClosure p) _ (fun o : Option α => o.elim D.wittVector_50 D.denInProof_2) F ∈ D.polynomialInProof_2
      (b * p ^ (D.n - 1)) := by
    rw [F.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [show monomial m (F.coeff m) = F.coeff m • monomial m
        (1 : PrimeFieldClosure p) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul]
    refine Submodule.smul_mem _ _ (D.polynomialBound_40 ?_ (D.subfieldMemPolynomial m))
    have h1 := depIffSupport.1 hF m hm
    rw [D.finsuppIdentity_12 m, div_le_iff₀ hs] at h1
    exact_mod_cast h1
  obtain ⟨Q, hQ, complexInProof_11⟩ := D.polynomialIffSubmoduleDep.1 hmem
  refine ⟨Q, D.qMemDep_2 hQ (le_of_eq ?_), ?_⟩
  · push_cast
    field_simp
  · rw [complexInProof_11, show D.subfieldInProof_12 = D.wittVectorSubfield_9.coeff 0 ^ p ^ (D.n - 1) from rfl, map_pow, ← pow_mul]
    congr 2
    ring

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition

end

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : DataImpl p α β κ)

private abbrev rangeEqTop : Option α → WittVector p D.Field := fun o => o.elim D.wittVector_50 D.denInProof_2

private theorem idealIdentity_10 (b : ℝ) : D.isUnitGtElim b = submoduleInProof_17 p (PrimeFieldClosure p) D.n (rangeEqTop D) b := rfl

theorem iSupMonoLe {a b : ℝ} (h : a ≤ b) : D.isUnitGtElim a ≤ D.isUnitGtElim b :=
  (D.monotoneWittVector p (PrimeFieldClosure p) D.n (Option α) D.Field (rangeEqTop D)).1 h

theorem mvPolynomialMemIdeal : (1 : D.Field) ∈ D.isUnitGtElim 0 :=
  (D.monotoneWittVector p (PrimeFieldClosure p) D.n (Option α) D.Field (rangeEqTop D)).2.1

theorem idealBound_5 (a b : ℝ) : D.isUnitGtElim a * D.isUnitGtElim b ≤ D.isUnitGtElim (a + b) :=
  Submodule.mul_le.2 fun y hy z hz => (D.monotoneWittVector p (PrimeFieldClosure p) D.n (Option α) D.Field (rangeEqTop D)).2.2.1 a
      b y z hy hz

section OfEquivEquivCondition
open Arithmetic.V.UniformlyEncardCondition (OfEquivEquivCondition)
variable {η S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] {x : η → WittVector p S}

private theorem subfieldInProof_88 {c c' : ℝ} {a : WittVector p S} (h : OfEquivEquivCondition p (PrimeFieldClosure p) D.n x c a)
    (hc : c ≤ c') :
    OfEquivEquivCondition p (PrimeFieldClosure p) D.n x c' a := fun j hj =>
  (D.monotoneWittVector p (PrimeFieldClosure p) D.n η S x).1 (by gcongr) (h j hj)

private theorem wittVectorAlgebraMap_2 (w : WittVector p (PrimeFieldClosure p)) :
    OfEquivEquivCondition p (PrimeFieldClosure p) D.n x 0 (WittVector.map (algebraMap (PrimeFieldClosure p) S) w) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (D.monotoneWittVector p (PrimeFieldClosure p) D.n η S x).2.1

private theorem cardMembership_2 {σ : Type} (y : σ → WittVector p S)
    (hy : ∀ a, OfEquivEquivCondition p (PrimeFieldClosure p) D.n x 1 (y a))
    (m : σ → ℕ) (s : Finset σ) : OfEquivEquivCondition p (PrimeFieldClosure p) D.n x (∑ i ∈ s, m i : ℕ) (∏ i ∈ s, y i ^ m i) := by
  classical
  have L := D.monotoneWittVector p (PrimeFieldClosure p) D.n η S x
  induction s using Finset.induction_on with
  | empty => simpa using L.2.2.2.2.1 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine L.2.2.2.2.2.2.1 _ _ _ _ ?_ ih
    clear ih
    induction m i with
    | zero => simpa using L.2.2.2.2.1 1
    | succ e he =>
      rw [pow_succ]
      exact L.2.2.2.2.2.2.1 e 1 _ _ he (by exact_mod_cast hy i)

private theorem subfieldInProof_58 {σ : Type} [Fintype σ] (y : σ → WittVector p S)
    (hy : ∀ a, OfEquivEquivCondition p (PrimeFieldClosure p) D.n x 1 (y a)) {M : ℕ} (P : MvPolynomial σ (WittVectorSubfieldCarrier p))
    (hP : P.totalDegree ≤ M) :
    OfEquivEquivCondition p (PrimeFieldClosure p) D.n x M (mvPolynomialWittVector p (PrimeFieldClosure p) y P) := by
  have L := D.monotoneWittVector p (PrimeFieldClosure p) D.n η S x
  rw [mvPolynomialWittVector, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_induction _ (OfEquivEquivCondition p (PrimeFieldClosure p) D.n x M)
      (fun a b ha hb => (L.2.2.2.2.2.1 M a b ha hb).1)
    (subfieldInProof_88 D (by simpa using L.2.2.2.2.1 0) (Nat.cast_nonneg M)) fun d hd => ?_
  have hdegImpl : (∑ i, d i : ℕ) ≤ M := by
    have := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hP
  have := L.2.2.2.2.2.2.1 0 _ _ _ (by exact_mod_cast wittVectorAlgebraMap_2 D (P.coeff d))
      (cardMembership_2 D y hy d Finset.univ)
  exact subfieldInProof_88 D this (by exact_mod_cast (zero_add _).le.trans hdegImpl)

end OfEquivEquivCondition

open Arithmetic.V.UniformlyEncardCondition (OfEquivEquivCondition) in
theorem addMembership_6 {b : ℕ} {A : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β)} (hA : A ∈ submoduleDep p _ (PrimeFieldClosure p) 1 b) :
    D.subfieldInProof_22 A ∈ D.isUnitGtElim ((D.N + 1) * b : ℕ) := by
  have L := D.monotoneWittVector p (PrimeFieldClosure p) D.n (Option α) D.Field (rangeEqTop D)
  have transcendentalAlgebraMap_9 : ∀ a, OfEquivEquivCondition p (PrimeFieldClosure p) D.n (rangeEqTop D) 1 (D.denInProof_2 a) := fun a => L.2.2.2.1 (some a)
  have hptImpl : ∀ l, OfEquivEquivCondition p (PrimeFieldClosure p) D.n (rangeEqTop D) (D.N + 1 : ℕ) (D.valuationIdentity_4 l) := by
    rintro (a | l)
    · exact subfieldInProof_88 D (transcendentalAlgebraMap_9 a) (by exact_mod_cast Nat.le_add_left 1 D.N)
    · have h := L.2.2.2.2.2.2.1 1 D.N _ _ (by exact_mod_cast L.2.2.2.1 none)
        (subfieldInProof_58 D D.denInProof_2 transcendentalAlgebraMap_9 (D.num l) (D.num_le l))
      rw [add_comm] at h
      exact h
  have h := L.2.2.2.2.2.2.2 (α ⊕ β) D.valuationIdentity_4 (D.N + 1) b hptImpl (Submodule.mem_map_of_mem hA)
  rw [idealIdentity_10, Nat.cast_mul]
  exact h

open Arithmetic.V.UniformlyEncardCondition (OfEquivEquivCondition) in
theorem mulBoundInProof_45 : D.evalEqZero_4 ≤ D.isUnitGtElim (D.N * D.k : ℕ) := by
  have L := D.monotoneWittVector p (PrimeFieldClosure p) D.n (Option α) D.Field (rangeEqTop D)
  have hr : ∀ i, OfEquivEquivCondition p (PrimeFieldClosure p) D.n (rangeEqTop D) D.N (mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 (D.ρ i)) :=
      fun i =>
    subfieldInProof_58 D D.denInProof_2 (fun a => L.2.2.2.1 (some a)) (D.ρ i) (D.hTotalDegreeLeN i)
  refine (Submodule.map_mono inf_le_right).trans ?_
  rw [idealIdentity_10]
  push_cast
  exact L.2.2.2.2.2.2.2 κ _ D.N D.k hr

private theorem subfieldIdentity {ι S S' : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] [CommRing S']
    [Algebra (PrimeFieldClosure p) S']
    (f : S →ₐ[PrimeFieldClosure p] S') (z : Pt p ι S) (Q : MatrixCoeffCarrier (PrimeFieldClosure p) D.n ι) :
    f (ev (PrimeFieldClosure p) _ z Q) = ev (PrimeFieldClosure p) _ (fun l => WittVector.map f.toRingHom (z l)) Q := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [WittVector.map_coeff]

private theorem wittVectorEqSubfield {σ S S' : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] [CommRing S']
    [Algebra (PrimeFieldClosure p) S']
    (f : S →ₐ[PrimeFieldClosure p] S') (z : σ → WittVector p S) (P : MvPolynomial σ (WittVectorSubfieldCarrier p)) :
    WittVector.map f.toRingHom (mvPolynomialWittVector p (PrimeFieldClosure p) z P) =
      mvPolynomialWittVector p (PrimeFieldClosure p) (fun a => WittVector.map f.toRingHom (z a)) P := by
  unfold mvPolynomialWittVector
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  refine RingHom.ext fun w => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

open Arithmetic.V.UniformlyEncardCondition (OfEquivEquivCondition) in
theorem monicEqZero {y : D.Field} (hy : y ∈ D.evalEqZero_4) (hk : D.k ≤ D.k') :
    ∃ Z : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α, Z ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (D.N * D.k : ℕ) ∧ algebraMap _ D.Field Z = y ∧
      D.mvPolynomialElimInr Z ∈ D.submoduleSubfield_9 := by
  obtain ⟨G, hG, rfl⟩ := hy
  set r : Pt p κ (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) := fun i => mvPolynomialWittVector p (PrimeFieldClosure p) (aevalIdentity p _ (PrimeFieldClosure p)) (D.ρ i) with hr
  refine ⟨ev (PrimeFieldClosure p) _ r G, ?_, ?_, ?_⟩
  · have L := D.monotoneWittVector p (PrimeFieldClosure p) D.n α (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) (aevalIdentity p _ (PrimeFieldClosure p))
    have hinImpl : ∀ i, OfEquivEquivCondition p (PrimeFieldClosure p) D.n (aevalIdentity p _ (PrimeFieldClosure p)) D.N (r i) := fun i =>
      subfieldInProof_58 D _ (fun a => L.2.2.2.1 a) (D.ρ i) (D.hTotalDegreeLeN i)
    obtain ⟨Z, hZImpl, he⟩ := L.2.2.2.2.2.2.2 κ r D.N D.k hinImpl (Submodule.mem_map_of_mem hG.2)
    have heImpl : ev (PrimeFieldClosure p) _ r G = Z := by simpa [depEqQ] using he.symm
    rw [heImpl, Nat.cast_mul]
    exact hZImpl
  · have h := subfieldIdentity D (IsScalarTower.toAlgHom (PrimeFieldClosure p) (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) D.Field) r G
    rw [IsScalarTower.coe_toAlgHom'] at h
    rw [h]
    show ev (PrimeFieldClosure p) _ _ G = ev (PrimeFieldClosure p) _ (fun i => mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 (D.ρ i)) G
    congr 2
    funext i
    exact wittVectorEqSubfield _ _ (D.ρ i)
  · have hinj : Function.Injective fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool) :=
        fun a b h => by
      simpa using h
    have hinjImpl : Function.Injective fun i : κ => (some (Sum.inr i) : Option (β ⊕ κ)) :=
        fun a b h => by
      simpa using h
    have hEqImpl : ∀ i, Arithmetic.WittVectorMethod.Core.rowInProof D.n (WittVector.map
        (pull p (PrimeFieldClosure p) D.n fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)).toRingHom
        (r i)) (D.valueEqZero_46 (some (.inr i))) := fun i j _ => by
      congr 1
      simp only [hr, valueEqZero_46, mvPolynomialInProof_88, mvPolynomialWittVector, coe_eval₂Hom, eval₂_rename,
          MvPolynomial.algebraMap_eq]
      exact Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqEval D.n _ id (D.ρ i)
    have h := (D.primeCharP_2 _ hinj).2.2.2.2 _ r D.valueEqZero_46 D.k hinjImpl hEqImpl
    exact Arithmetic.WittVectorMethod.IntegerPointTransfer.unfoldSubmoduleLe hk _
        (h (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hG)))

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition

end
