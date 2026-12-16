import P.AbcPolynomialMethod.AuxiliaryBinaryForms.Chart
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WittVectorIdentity

open MvPolynomial
noncomputable section
namespace Arithmetic.ChartVanishingPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem powEqWittVector [CharP S p] {N : WittVector p S} (hN : N.coeff 0 = 0)
    (k : ℕ) : ∃ y, N ^ k = WittVector.verschiebung^[k] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    have hV : N = WittVector.verschiebung^[1] (N.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hN
    have h := WittVector.iterate_verschiebung_mul y (N.shift 1) k 1
    rw [← hV, ← hy, ← pow_succ] at h
    exact ⟨_, h⟩

private theorem wittVectorEqZero_5 [CharP S p] (n : ℕ) (y d : WittVector p S) :
    WittVector.truncate n (WittVector.verschiebung^[n] y * d) = 0 := by
  rw [WittVector.iterate_verschiebung_mul_left, ← map_zero (WittVector.truncate n)]
  exact DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => by
    rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hj, WittVector.zero_coeff]

private theorem wittVectorIdentity_109 [CharP S p] (u : WittVector p S) (e m : ℕ) :
    ∃ c, WittVector.truncate (m + 1) (WittVector.teichmuller p (u.coeff 0) ^ (e + m)) =
      WittVector.truncate (m + 1) (u ^ e * c) := by
  have hN : (WittVector.teichmuller p (u.coeff 0) - u).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero u (WittVector.teichmuller p (u.coeff 0) - u)
    rw [add_sub_cancel, WittVector.teichmuller_coeff_zero] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := powEqWittVector hN (m + 1)
  have hmem : (u + (WittVector.teichmuller p (u.coeff 0) - u)) ^ (e + m) ∈
      Ideal.span {u ^ e, (WittVector.teichmuller p (u.coeff 0) - u) ^ (m + 1)} :=
    Ideal.add_pow_mem_of_pow_mem_of_le (m := e) (n := m + 1) _ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (by omega)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hcd
  rw [← hcd, map_add, hy, mul_comm d, wittVectorEqZero_5, add_zero, mul_comm c]

private theorem wittVectorIdentity_25 {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ} {a b : WittVector p S}
    (h : WittVector.truncate n a = WittVector.truncate n b) :
    WittVector.truncate n (WittVector.map f a) = WittVector.truncate n (WittVector.map f b) :=
  DepWittVectorTheory.wittVectorIffCoeff.2 fun j hj => by
    rw [WittVector.map_coeff, WittVector.map_coeff, DepWittVectorTheory.wittVectorIffCoeff.1 h j hj]

end Witt

section UltrafilterTendstoAtTopRepData
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]

private theorem depEqMonomial_3 {ι : Type} {dep : ι → ℕ} (a : S) (J : ProjectiveVarietiesCondition dep) :
    ev K dep (fun l => WittVector.teichmuller p (C a) * aevalIdentity p dep S l) (monomial J 1) =
      monomial J (a ^ J.sum fun v k => p ^ v.1.2 * k) := by
  have h : ∀ v : elimInr dep, (WittVector.teichmuller p (C a) * aevalIdentity p dep S v.1.1).coeff v.1.2 =
      C a ^ p ^ v.1.2 * X v := fun v => by
    rw [WittVectorDegrees.wittVectorEqCoeff, DepWittVectorTheory.aevalIdentityEqZero]
  rw [ev, aeval_monomial, map_one, one_mul, monomial_eq]
  simp only [h, mul_pow, ← pow_mul, Finsupp.prod_mul, map_pow]
  congr 1
  rw [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]

private theorem arithmeticActionIdentity_154 {n : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p K)) (t : WittVector p S)
    (z : Fin n → WittVector p S) : WittVectorDegrees.arithmeticActionImpl B (fun i => t * z i) = fun i => t * WittVectorDegrees.arithmeticActionImpl B z i := by
  funext i
  simp only [WittVectorDegrees.arithmeticActionImpl, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end UltrafilterTendstoAtTopRepData

private theorem sumEqAdd_11 (p m : ℕ) (J : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    (J.sum fun v k => p ^ v.1.2 * k) = mapDomainEqDegree p J 0 + mapDomainEqDegree p J 1 := by
  rw [mapDomainEqDegree, mapDomainEqDegree, Finsupp.weight_apply, Finsupp.weight_apply, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l <;> simp [mul_comm]

section Subst
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

private theorem polynomialEqAlgebraMap (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (hB : B' * B = 1) (e : ℕ) :
    ∃ φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →ₐ[K] idealMvPowerSeries (idealMvPowerSeries K (depInProof 3 (m + 1))) (depInProof 2 (m + 1)),
      φ (X (succPos m)) = C (X (succPos m)) ∧ ∀ Q : idealMvPowerSeries K (depInProof 2 (m + 1)),
        φ (ev K _ (WittVectorDegrees.arithmeticActionImpl B' (supportMatrix p K m e)) Q) =
          ev K _ (Pt.map (IsScalarTower.toAlgHom K (idealMvPowerSeries K (depInProof 3 (m + 1)))
              (idealMvPowerSeries (idealMvPowerSeries K (depInProof 3 (m + 1))) (depInProof 2 (m + 1))) : _ →+* _) (WittVectorDegrees.arithmeticActionImpl B' (supportMatrix p K m e)) +
            fun l => WittVector.teichmuller p
                (C (X (succPos m) ^ (e + m)) : idealMvPowerSeries (idealMvPowerSeries K (depInProof 3 (m + 1))) (depInProof 2 (m + 1))) *
              aevalIdentity p (depInProof 2 (m + 1)) (idealMvPowerSeries K (depInProof 3 (m + 1))) l) Q := by
  obtain ⟨c, hc⟩ := wittVectorIdentity_109 (aevalIdentity p (depInProof 3 (m + 1)) K 1) e m
  have hu : (aevalIdentity p (depInProof 3 (m + 1)) K 1).coeff 0 = X (succPos m) := DepWittVectorTheory.aevalIdentityEqZero (succPos m)
  rw [hu] at hc
  set isAdicCompleteIdeal_2 := IsScalarTower.toAlgHom K (idealMvPowerSeries K (depInProof 3 (m + 1))) (idealMvPowerSeries (idealMvPowerSeries K (depInProof 3 (m + 1))) (depInProof 2 (m + 1)))
    with hCNotMemAdjoin
  set ε := aevalIdentity p (depInProof 2 (m + 1)) (idealMvPowerSeries K (depInProof 3 (m + 1))) with hε
  set t := WittVector.teichmuller p (C (X (succPos m) ^ (e + m)) : idealMvPowerSeries (idealMvPowerSeries K (depInProof 3 (m + 1))) (depInProof 2 (m + 1)))
    with ht
  have htc : WittVector.truncate (m + 1) t =
      WittVector.truncate (m + 1) (WittVector.map (isAdicCompleteIdeal_2 : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries (idealMvPowerSeries K (depInProof 3 (m + 1))) (depInProof 2 (m + 1))) (aevalIdentity p _ K 1) ^ e *
        WittVector.map (isAdicCompleteIdeal_2 : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries (idealMvPowerSeries K (depInProof 3 (m + 1))) (depInProof 2 (m + 1))) c) := by
    have h := wittVectorIdentity_25 (isAdicCompleteIdeal_2 : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries (idealMvPowerSeries K (depInProof 3 (m + 1))) (depInProof 2 (m + 1))) hc
    simp only [map_mul, map_pow, WittVector.map_teichmuller] at h
    rw [map_mul, map_pow, ← h, ht]
    simp [hCNotMemAdjoin, algebraMap_eq]
  set z : Pt p (Fin 3) (idealMvPowerSeries (idealMvPowerSeries K (depInProof 3 (m + 1))) (depInProof 2 (m + 1))) :=
    ![WittVector.map (isAdicCompleteIdeal_2 : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries (idealMvPowerSeries K (depInProof 3 (m + 1))) (depInProof 2 (m + 1))) (aevalIdentity p _ K 0) + t * WittVectorDegrees.arithmeticActionImpl B ε 1,
      WittVector.map (isAdicCompleteIdeal_2 : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries (idealMvPowerSeries K (depInProof 3 (m + 1))) (depInProof 2 (m + 1))) (aevalIdentity p _ K 1),
      WittVector.map (isAdicCompleteIdeal_2 : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries (idealMvPowerSeries K (depInProof 3 (m + 1))) (depInProof 2 (m + 1))) (aevalIdentity p _ K 2) + WittVector.map (isAdicCompleteIdeal_2 : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries (idealMvPowerSeries K (depInProof 3 (m + 1))) (depInProof 2 (m + 1))) c * WittVectorDegrees.arithmeticActionImpl B ε 0]
    with hz
  have hzu : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (ev K (depInProof 3 (m + 1)) z : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* _) (aevalIdentity p _ K l)) =
        WittVector.truncate (m + 1) (z l) := wittVectorIdentity_2 z
  refine ⟨ev K _ z, ?_, fun Q => ?_⟩
  · rw [depEqCoeff]
    show (z 1).coeff 0 = _
    rw [hz]
    simp [WittVector.map_coeff, hu, hCNotMemAdjoin]
  rw [subfieldIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun l => ?_) Q
  show WittVector.truncate (m + 1) (WittVector.map _ (WittVectorDegrees.arithmeticActionImpl B' (supportMatrix p K m e) l)) =
    WittVector.truncate (m + 1) (WittVector.map _ (WittVectorDegrees.arithmeticActionImpl B' (supportMatrix p K m e) l) + t * ε l)
  have hη : t * ε l = WittVectorDegrees.arithmeticActionImpl B' (fun i => t * WittVectorDegrees.arithmeticActionImpl B ε i) l := by
    rw [arithmeticActionIdentity_154, WittVectorDegrees.arithmeticActionIdentity_4, hB, WittVectorDegrees.arithmeticActionEqEval]
  rw [WittVectorDegrees.wittVectorEqArithmeticAction, WittVectorDegrees.wittVectorEqArithmeticAction, hη, ← congrFun (WittVectorDegrees.arithmeticActionIdentity_5 B' _ _) l]
  refine WittVectorDegrees.wittVectorIdentity_7 B' (fun i => ?_) l
  fin_cases i
  · show WittVector.truncate (m + 1) (WittVector.map _ (aevalIdentity p _ K 1 ^ e * aevalIdentity p _ K 2)) =
      WittVector.truncate (m + 1) (WittVector.map _ (aevalIdentity p _ K 1 ^ e * aevalIdentity p _ K 2) + t * WittVectorDegrees.arithmeticActionImpl B ε 0)
    simp only [map_mul, map_pow, map_add, hzu, htc]
    rw [hz]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero,
      map_add, map_mul]
    ring
  · show WittVector.truncate (m + 1) (WittVector.map _ (aevalIdentity p _ K 0)) =
      WittVector.truncate (m + 1) (WittVector.map _ (aevalIdentity p _ K 0) + t * WittVectorDegrees.arithmeticActionImpl B ε 1)
    rw [hzu, hz]
    rfl

end Subst

theorem mapDvdMapPow : PrimeCharPCondition_78 := by
  intro p _ K _ _ m B B' e g P I hB hP
  obtain ⟨φ, hMvPolynomialEqMkQ, hφ⟩ := polynomialEqAlgebraMap (m := m) B B' hB e
  have hdvd := map_dvd φ hP
  rw [map_pow, hMvPolynomialEqMkQ, hφ P, aevalIdentity_10 _ _ P subset_rfl, ← map_pow, C_dvd_iff_dvd_coeff] at hdvd
  have h := hdvd I
  simp only [← subfieldIdentity, depEqMonomial_3, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    C_mul_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at h
  split_ifs at h with hI
  · rwa [sumEqAdd_11, ← pow_mul, mul_comm] at h
  · rw [pderivIdentity_2, notMem_support_iff.1 hI, map_zero, mul_zero]
    exact dvd_zero _

end Arithmetic.ChartVanishingPolynomial
