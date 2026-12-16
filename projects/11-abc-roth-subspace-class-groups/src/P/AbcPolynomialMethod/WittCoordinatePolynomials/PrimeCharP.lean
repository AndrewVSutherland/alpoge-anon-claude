import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialSubmodule

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittVectorCharPTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section expansion
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

private theorem wittVectorEqSubfield {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (φ : S →+* S') (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a)
    (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (SharpInequalityReduction.mvPolynomialWittVector p K x P) = SharpInequalityReduction.mvPolynomialWittVector p K
        (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (SharpInequalityReduction.mvPolynomialWittVector p K x) =
      SharpInequalityReduction.mvPolynomialWittVector p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [SharpInequalityReduction.mvPolynomialWittVector, WittVector.map_coeff, hφ]
    · simp [SharpInequalityReduction.mvPolynomialWittVector]
  exact RingHom.congr_fun e P

private theorem coeffIdentity_97 {α S : Type} [CommRing S] [Algebra K S]
    {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a))
    (P : MvPolynomial α (WittVector p K)) {j : ℕ} (hj : j < N) :
    (SharpInequalityReduction.mvPolynomialWittVector p K x P).coeff j = (SharpInequalityReduction.mvPolynomialWittVector p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (SharpInequalityReduction.mvPolynomialWittVector p K x) =
      (WittVector.truncate N).comp (SharpInequalityReduction.mvPolynomialWittVector p K x') :=
    MvPolynomial.ringHom_ext
        (fun w => by simp [SharpInequalityReduction.mvPolynomialWittVector]) fun i => by simpa [SharpInequalityReduction.mvPolynomialWittVector] using h i
  exact DepWittVectorTheory.wittVectorIffCoeff.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
private def zMod_75 : Pt p ι (idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) fun _ : ι => n) :=
  Pt.map (C : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι →+* idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)
      fun _ : ι => n) (aevalIdentity p (fun _ : ι => n) K)

variable (p K n ι) in
private def upperHalfPlaneDivNatCastIm : Pt p ι (idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) fun _ : ι => n) :=
  zMod_75 p K n ι + aevalIdentity p (fun _ : ι => n) (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)

private theorem aevalIdentityEqCoeff_4 (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    isRelPrimeBind p (fun _ : ι => n) K ((SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) P).coeff j) =
      (SharpInequalityReduction.mvPolynomialWittVector p K (upperHalfPlaneDivNatCastIm p K n ι) P).coeff j := by
  change (WittVector.map (ev K (fun _ : ι => n) (upperHalfPlaneDivNatCastIm p K n ι) :
      SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι →+* idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)
          fun _ : ι => n) (SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p _ K) P)).coeff j = _
  rw [wittVectorEqSubfield _ (fun a => by simp)]
  exact coeffIdentity_97 (fun l => wittVectorIdentity_2 (upperHalfPlaneDivNatCastIm p K n ι) l) P hj

private theorem zModEqWittVector (P : MvPolynomial ι (WittVector p K)) :
    SharpInequalityReduction.mvPolynomialWittVector p K (zMod_75 p K n ι) P =
      WittVector.map (C : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι →+* idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)
          fun _ : ι => n)
        (SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) P) :=
  (wittVectorEqSubfield _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

private theorem coeffIffDegreeNonneg {m : ℕ} (a : WittVector p (idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)
    fun _ : ι => n)) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmodule_2 p K n ι) 0 m a := fun _ _ => coeffIff_7.2 fun J => xMemSubmodule_3 <| by
  simpa using degreeNonneg (p := p) (ω := 1) (fun _ => zero_le_one) J

omit [Fact p.Prime] in
private theorem aevalIdentityGt_4 {m : ℕ} (hm : m < n) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmodule_2 p K n ι) 1 m (aevalIdentity p
        (fun _ : ι => n) (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) l) := fun j hj => by
  classical
  refine coeffIff_7.2 fun J => ?_
  rw [DepWittVectorTheory.aevalIdentityIdentity (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_X]
  split_ifs with h
  · refine xMemSubmodule_3 ?_
    rw [← h, finsuppEqDep, inrIdentity_5]
    simp [DepWittVectorTheory.elimInrDep_4]
  · exact zero_mem _

private theorem algebraMapMembership_17 (a : K) :
    algebraMap K (idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) fun _ : ι => n) a ∈ (mvPolynomialSubmoduleDep p K n ι).F 0 :=
  coeffIff_8.2 fun J => by
    classical
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs with h
    · rw [← h, depEqZero_4, MvPolynomial.algebraMap_eq]; exact depMembership_5 a (by simp)
    · exact zero_mem _

private theorem zMod_245 {m : ℕ} (hm : m < n) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmoduleDep p K n ι) 1 m (zMod_75 p K n ι l) := fun j hj => by
  classical
  refine coeffIff_8.2 fun J => ?_
  simp only [zMod_75, Pt.map, WittVector.map_coeff,
    DepWittVectorTheory.aevalIdentityIdentity (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_C]
  split_ifs with h
  · rw [← h, depEqZero_4, sub_zero]
    exact depMembership_6 _ (le_of_eq (by rw [inrIdentity_5]; simp [DepWittVectorTheory.elimInrDep_4]))
  · exact zero_mem _

private theorem aevalIdentityGt_3 {m : ℕ} (hm : m < n) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmoduleDep p K n ι) 1 m (aevalIdentity p
        (fun _ : ι => n) (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) l) := fun j hj => by
  classical
  refine coeffIff_8.2 fun J => ?_
  rw [DepWittVectorTheory.aevalIdentityIdentity (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_X]
  split_ifs with h
  · rw [← h, finsuppEqDep, inrIdentity_5]
    exact depMembership_2 (by simp [DepWittVectorTheory.elimInrDep_4])
  · exact zero_mem _

private theorem asSumMapSum {m : ℕ} {z : ι → WittVector p (idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)
    fun _ : ι => n)}
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmoduleDep p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmoduleDep p K n ι) c m (SharpInequalityReduction.mvPolynomialWittVector p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun a ha => ?_
  rw [SharpInequalityReduction.mvPolynomialWittVector, eval₂Hom_monomial]
  have h1 : WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmoduleDep p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    WittVectorDegrees.AnalyticAtCondition.coeffEqSupport (fun w => algebraMapMembership_17 w) (P.coeff a)
  have h2 := finsuppGtPow (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono monotoneInProof_25 ?_
  have : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast (le_totalDegree ha).trans hP
  linarith

private theorem aevalIdentity_220 {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmodule_2 p K n ι) 1 m
      (SharpInequalityReduction.mvPolynomialWittVector p K (upperHalfPlaneDivNatCastIm p K n ι) P - SharpInequalityReduction.mvPolynomialWittVector p K (zMod_75 p K n ι)
          P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [SharpInequalityReduction.mvPolynomialWittVector, eval₂Hom_C, sub_self]; exact WittVectorDegrees.AnalyticAtCondition.aevalIff
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : SharpInequalityReduction.mvPolynomialWittVector p K (upperHalfPlaneDivNatCastIm p K n ι) (P * X l) -
          SharpInequalityReduction.mvPolynomialWittVector p K (zMod_75 p K n ι) (P * X l) =
        SharpInequalityReduction.mvPolynomialWittVector p K (upperHalfPlaneDivNatCastIm p K n ι) P * aevalIdentity p
            (fun _ : ι => n) (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) l +
          (SharpInequalityReduction.mvPolynomialWittVector p K (upperHalfPlaneDivNatCastIm p K n ι) P - SharpInequalityReduction.mvPolynomialWittVector p K (zMod_75 p K n
              ι) P) *
            zMod_75 p K n ι l := by
      simp only [map_mul, SharpInequalityReduction.mvPolynomialWittVector, eval₂Hom_X', upperHalfPlaneDivNatCastIm, Pi.add_apply]
      ring
    rw [e]
    exact (((coeffIffDegreeNonneg _).mul (aevalIdentityGt_4 hm l)).of_eqImpl (zero_add 1)).add
      ((hP.mul (coeffIffDegreeNonneg _)).of_eqImpl (add_zero 1))

private theorem coeffMemSubmodule_5 {r : Pt p κ (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)} (i : κ) {j : ℕ} (hj :
    j < n)
    {lo hi e : ℝ} (hl : lo ≤ (p : ℝ) ^ j * arithmeticSubmoduleMatrix_31 p n) (hh : (p : ℝ) ^ j * arithmeticSubmoduleMatrix_31 p n ≤ hi)
    (he : 0 ≤ e) : (r i).coeff j ∈ submoduleInProof_285 K r lo hi e := by
  have h1 : (r i).coeff j ∈ (submoduleDep_3 p (fun _ : κ => n) K 1 lo ⊓ submoduleDep p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (DepWittVectorTheory.elimInrDep_4 i j hj), Submodule.mem_inf.2
      ⟨depMemSubmoduleDep_14 _ (by rwa [inrIdentity_5]), depMembership_6 _ (by rwa [inrIdentity_5])⟩, depEqCoeff r _⟩
  have h := Submodule.mul_mem_mul h1
    (depMembership_2 (p := p) (dep := fun _ : ι => n) (K := K) (ω := 1) he)
  rwa [mul_one] at h

private theorem coeffMemPow_4 {r : Pt p κ (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)} {c : ℝ} (hc : 0 ≤ c)
    (i : κ) {j : ℕ}
    (hj : j < n) :
    (C ((r i).coeff j) : idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)
        fun _ : ι => n) ∈ (mvPolynomialSubmodule_5 K r c).F ((p : ℤ) ^ j) :=
  coeffIff_9.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, depEqZero_4, sub_zero, sub_zero]
      exact coeffMemSubmodule_5 i hj (by push_cast; rfl) (by push_cast; rfl)
        (mul_nonneg hc (mul_nonneg (by positivity) valueNonneg_115))
    · exact zero_mem _

variable (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)

private theorem aevalIdentityMembership_10 (hF : ∀ i, (F i).totalDegree ≤ c) (i : κ) {j : ℕ}
    (hj : j < n) :
    isRelPrimeBind p (fun _ : ι => n) K ((SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (mvPolynomialSubmodule_5 K
          (fun i => SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i)) c).F
        ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  set G := SharpInequalityReduction.mvPolynomialWittVector p K (upperHalfPlaneDivNatCastIm p K n ι) (F i) - SharpInequalityReduction.mvPolynomialWittVector p K (zMod_75 p
      K n ι) (F i)
  have hT : WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmoduleDep p K n ι) c (n - 1) G := by
    simp only [G, sub_eq_add_neg]
    exact (asSumMapSum (fun l => (zMod_245 hm l).add (aevalIdentityGt_3 hm l))
      c _ (hF i)).add (asSumMapSum (zMod_245 hm) c _ (hF i)).existsCharZeroIsAlgClosed
  have hG : WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmodule_5 K
      (fun i => SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i)) c) 1
      (n - 1) G := fun j' hj' =>
    pMembership_5 (aevalIdentity_220 hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmodule_5 K
      (fun i => SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i)) c) 1
      (n - 1) (SharpInequalityReduction.mvPolynomialWittVector p K (zMod_75 p K n ι) (F i)) := fun j' hj' => by
    rw [zModEqWittVector, WittVector.map_coeff, one_mul]
    exact coeffMemPow_4 (Nat.cast_nonneg c) i (by omega)
  simpa [G, aevalIdentityEqCoeff_4 _ hj] using (hY.add hG) j (by omega)

private theorem aevalIdentityMembership_9 (hF : ∀ i, (F i).totalDegree ≤ c) (a : ProjectiveVarietiesCondition fun _ : κ => n) :
    isRelPrimeBind p (fun _ : ι => n) K (ev K (fun _ : κ => n)
            (fun i => SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i)) (monomial a 1)) ∈
      (mvPolynomialSubmodule_5 K (fun i => SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact prodMemSum_2 _ a.support _ (fun v => a v) _ fun v _ =>
    aevalIdentityMembership_10 F c hF v.1.1 v.2

omit [Fact p.Prime] in
private theorem finsuppIdentity_12 (a : ProjectiveVarietiesCondition fun _ : κ => n) :
    asIdealEqP p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * arithmeticSubmoduleMatrix_31 p n := by
  rw [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inrIdentity_5]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

private theorem aevalIdentityMemSubmodule_2 [Finite ι] (hF : ∀ i, (F i).totalDegree ≤ c) (k : ℕ)
    (t b : ℝ) (I : ProjectiveVarietiesCondition fun _ : ι => n) (a : ProjectiveVarietiesCondition fun _ : κ => n) (addBoundCls : t ≤ asIdealEqP p 1 a)
    (hak : asIdealEqP p 1 a ≤ k) {B : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι} (hB : B ∈ submoduleDep p
        (fun _ : ι => n) K 1 b) :
    D p K I (ev K
        (fun _ : κ => n) (fun i => SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i))
        (monomial a 1) * B) ∈
      submoduleInProof_285 K (fun i => SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i)) (t - asIdealEqP p 1 I) k
        (b + c * k) := by
  classical
  have := Fintype.ofFinite ι
  rw [mulEqHasAntidiagonal]
  refine sum_mem fun x hx => ?_
  have hx' : asIdealEqP p 1 x.1 + asIdealEqP p 1 x.2 = asIdealEqP p 1 I := by
    rw [← addIdentity_99, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := coeffIff_9.1 (aevalIdentityMembership_9 F c hF a) x.1
  rw [← finsuppIdentity_12] at h1
  have h3 := mulMemSubmodule_5 h1 (depMembership x.2 hB)
  have hx1 : 0 ≤ asIdealEqP p 1 x.1 := degreeNonneg (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ asIdealEqP p 1 x.2 := degreeNonneg (ω := 1) (fun _ => zero_le_one) _
  have hTotalDegreeLePow : (c : ℝ) * asIdealEqP p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact submoduleBound_29 (by linarith) hak (by linarith) h3

end expansion

theorem primeCharP_9 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    SharpInequalityReduction.MvPolynomialWittVectorCondition p K n := by
  intro ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (aevalIdentityMemSubmodule_2 F c hF k t b I a
      (depIffSupport_3.1 (Submodule.mem_inf.1 hQ).1 a ha) (depIffSupport.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end ExplicitBounds.WittVectorCharPTheory
