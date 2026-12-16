import P.NumberFieldAbc.DenominatorBounds.EffectiveFormExplicitInequalities
import P.FixedDegreeWittMethod.CharacteristicPElimination.MemToAddSubgroupDep

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V

section wittVector_133
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {κ S : Type} [CommRing S] [Algebra K S]

omit [CharP K p] in
variable (p K) in
private def submoduleInProof_407 (n : ℕ) (r : κ → WittVector p S) (w : ℝ) : Submodule K S :=
  (submoduleDep_2 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

omit [CharP K p] in
private theorem submoduleBound_48 (n : ℕ) (r : κ → WittVector p S) (w w' : ℝ) :
    submoduleInProof_407 p K n r w * submoduleInProof_407 p K n r w' ≤ submoduleInProof_407 p K n r (w + w') := by
  rw [Submodule.mul_le]
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  exact ⟨P * Q, mulMemDep_3 hP hQ, by simp⟩

private theorem submoduleMembership_79 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) (n : ℕ) (r : κ → WittVector p S) (u : WittVector p S) :
    (1 : S) ∈ submoduleInProof_407 p K n r 0 * UniformlyEncardCondition.submoduleInProof_17 p K n (fun _ : Unit => u) 0 := by
  rw [← mul_one (1 : S)]
  refine Submodule.mul_mem_mul ⟨1, ?_, by simp⟩ (hL p K n Unit S fun _ => u).2.1
  rw [← MvPolynomial.C_1]
  exact Arithmetic.WittVectorMethod.CharPElimination.depMembership_19 1 1

private theorem mulMemSubmodule_12 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) (n : ℕ) (r : κ → WittVector p S) (u : WittVector p S)
    {w w' : ℝ} {s t : S} (hs : s ∈ submoduleInProof_407 p K n r w * UniformlyEncardCondition.submoduleInProof_17 p K n (fun _ : Unit => u) w)
    (ht : t ∈ submoduleInProof_407 p K n r w' * UniformlyEncardCondition.submoduleInProof_17 p K n (fun _ : Unit => u) w') :
    s * t ∈ submoduleInProof_407 p K n r (w + w') * UniformlyEncardCondition.submoduleInProof_17 p K n (fun _ : Unit => u) (w + w') := by
  have h := Submodule.mul_mem_mul hs ht
  rw [mul_mul_mul_comm] at h
  refine mul_le_mul' (submoduleBound_48 n r w w') ?_ h
  rw [Submodule.mul_le]
  intro y hy z hz
  exact (hL p K n Unit S fun _ => u).2.2.1 w w' y z hy hz

private theorem powMemSubmodule_13 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) (n : ℕ) (r : κ → WittVector p S) (u : WittVector p S)
    {w : ℝ} {s : S} (hs : s ∈ submoduleInProof_407 p K n r w * UniformlyEncardCondition.submoduleInProof_17 p K n (fun _ : Unit => u) w) (e : ℕ) :
    s ^ e ∈ submoduleInProof_407 p K n r (e * w) * UniformlyEncardCondition.submoduleInProof_17 p K n (fun _ : Unit => u) (e * w) := by
  induction e with
  | zero => simpa using submoduleMembership_79 hL n r u
  | succ e ih =>
    rw [pow_succ]
    have h := mulMemSubmodule_12 hL n r u ih hs
    rwa [show (e : ℝ) * w + w = ((e + 1 : ℕ) : ℝ) * w by push_cast; ring] at h

omit [CharP K p] in
private theorem coeffEqMvPolynomial_4 (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {m j : ℕ} (hj : j ≤ m) :
    (r i * u).coeff j = MvPolynomial.eval₂Hom (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : elimInr (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((aevalIdentity p (fun _ : κ => m + 1) (WittVectorMethod.RationalPointInProof.MatrixCoeffCarrier K (m + 1) Unit) i *
        WittVector.map MvPolynomial.C (aevalIdentity p (fun _ : Unit => m + 1) K ())).coeff j) := by
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : elimInr (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (aevalIdentity p (fun _ : κ => m + 1) (WittVectorMethod.RationalPointInProof.MatrixCoeffCarrier K (m + 1) Unit) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    simp only [aevalIdentity, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.eval₂Hom_X' (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : elimInr (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2) (⟨(i, k), hk'⟩ : elimInr fun _ : κ => m + 1)).symm
  have hU : ∀ k ≤ m, u.coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : elimInr (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (WittVector.map MvPolynomial.C (aevalIdentity p (fun _ : Unit => m + 1) K ()))).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.eval₂Hom_C]
    simp only [aevalIdentity, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.aeval_X (R := K) (fun v : elimInr (fun _ : Unit => m + 1) => u.coeff v.1.2)
      (⟨((), k), hk'⟩ : elimInr fun _ : Unit => m + 1)).symm
  rw [← WittVector.map_coeff, map_mul]
  refine WittVectorDegrees.wittVectorIffCoeff.1 ?_ j hj
  rw [map_mul, map_mul, WittVectorDegrees.wittVectorIffCoeff.2 hY, WittVectorDegrees.wittVectorIffCoeff.2 hU]

omit [CharP K p] in
private theorem coeffMemDep {n : ℕ} (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {j : ℕ} (hj : j < n) :
    (r i * u).coeff j ∈ submoduleInProof_407 p K n r ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) *
      UniformlyEncardCondition.submoduleInProof_17 p K n (fun _ : Unit => u) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have hZImpl : ∀ k < m + 1, (aevalIdentity p (fun _ : Unit => m + 1) K ()).coeff k ∈
      submoduleDep p _ K 1 (1 * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1))) := by
    intro k hk
    simp only [aevalIdentity, WittVector.coeff_mk, hk, ↓reduceDIte]
    refine depIffSupport.2 fun a ha => le_of_eq ?_
    rw [depIffSupport_2.1 (Arithmetic.WittVectorMethod.CharPElimination.depMembership_12 (p := p) (K := K) _) a ha]
    simp only [natDegreeBound]
    ring
  have h1 := (Arithmetic.WittVectorMethod.CharPElimination.depGtAevalIdentity (p := p) (K := K) (dep := fun _ : Unit => m + 1) (κ := κ) (m + 1) m 1
    (1 * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (Arithmetic.WittVectorMethod.CharPElimination.wittVectorGt_5 m (elimInr fun _ : κ => m + 1) 1 1 _ hZImpl) j hj'
  have h2 := (Arithmetic.WittVectorMethod.CharPElimination.depGtAevalIdentity_2 (p := p) (K := WittVectorMethod.RationalPointInProof.MatrixCoeffCarrier K (m + 1) Unit) (m + 1) m i).mul
    (Arithmetic.WittVectorMethod.CharPElimination.depWittVector (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1))
      (aevalIdentity p (fun _ : Unit => m + 1) K ())) j hj'
  have e1 : 1 * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [Arithmetic.WittVectorMethod.CharPElimination.depIff_3, e2] at h2
  have h1Impl := Arithmetic.WittVectorMethod.CharPElimination.depIffCoeff.1 h1
  rw [e1] at h1Impl
  rw [coeffEqMvPolynomial_4 (K := K) r u i hj', MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine Submodule.mul_mem_mul_rev ⟨MvPolynomial.monomial a 1, depIffSupport_2.2 fun b hb => ?_, ?_⟩ ⟨_, h1Impl a, rfl⟩
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact depIffSupport_2.1 h2 a ha
  · change MvPolynomial.aeval (fun v : elimInr (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (MvPolynomial.monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem depMemFinsupp (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {n : ℕ} (r : κ → WittVector p S) (u : WittVector p S)
    (a : ProjectiveVarietiesCondition fun _ : κ => n) :
    ev K (fun _ : κ => n) (fun i => r i * u) (MvPolynomial.monomial a 1) ∈
      submoduleInProof_407 p K n r (asIdealEqP p 1 a) * UniformlyEncardCondition.submoduleInProof_17 p K n (fun _ : Unit => u) (asIdealEqP p 1 a) := by
  classical
  induction a using Finsupp.induction with
  | zero => simpa [asIdealEqP] using submoduleMembership_79 hL n r u
  | single_add v e f _ _ ih =>
    rw [← one_mul (1 : K), ← MvPolynomial.monomial_mul_monomial, map_mul]
    have hvImpl : ev K (fun _ : κ => n) (fun i => r i * u) (MvPolynomial.monomial (Finsupp.single v e) 1) =
        (r v.1.1 * u).coeff v.1.2 ^ e := by
      rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
      change MvPolynomial.aeval (fun v : elimInr (fun _ : κ => n) => (r v.1.1 * u).coeff v.1.2) (MvPolynomial.X v) ^ e = _
      rw [MvPolynomial.aeval_X]
    have h := mulMemSubmodule_12 hL n r u (powMemSubmodule_13 hL n r u (coeffMemDep r u v.1.1 v.2) e) ih
    rw [hvImpl]
    have hd : asIdealEqP p 1 (Finsupp.single v e + f) = e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) + asIdealEqP p 1 f := by
      simp [asIdealEqP, Finsupp.weight_single, natDegreeBound]
    rwa [hd]

end wittVector_133

theorem mulLeAdd_10 (hL : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η κ S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (r : κ → WittVector p S) (u : WittVector p S)
    {c : ℕ} (hu : UniformlyEncardCondition.OfEquivEquivCondition p K n x c u) (k : ℕ) :
    submoduleInProof_57 p K n k (fun i => r i * u) ≤ submoduleInProof_57 p K n k r * UniformlyEncardCondition.submoduleInProof_17 p K n x ((c * k : ℕ) : ℝ) := by
  classical
  have hB : ∀ d : ℝ, d ≤ k →
      UniformlyEncardCondition.submoduleInProof_17 p K n (fun _ : Unit => u) d ≤ UniformlyEncardCondition.submoduleInProof_17 p K n x ((c * k : ℕ) : ℝ) := by
    intro d hd
    refine ((hL p K n Unit S fun _ => u).1 hd).trans ?_
    have h := (hL p K n η S x).2.2.2.2.2.2.2 Unit (fun _ => u) c k fun _ => hu
    simpa [Nat.cast_mul] using h
  have hA : ∀ d : ℝ, 1 ≤ d → d ≤ k → submoduleInProof_407 p K n r d ≤ submoduleInProof_57 p K n k r := by
    intro d h1 h2
    refine Submodule.map_mono fun P hP => ⟨depIffSupport_3.2 fun a ha => ?_, depIffSupport.2 fun a ha => ?_⟩
    · rw [depIffSupport_2.1 hP a ha]; exact h1
    · rw [depIffSupport_2.1 hP a ha]; exact h2
  rintro _ ⟨P, hP, rfl⟩
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : MvPolynomial.monomial a (P.coeff a) = P.coeff a • MvPolynomial.monomial a (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  have ha1Impl := depIffSupport_3.1 hP.1 a ha
  have ha2Impl := depIffSupport.1 hP.2 a ha
  exact Submodule.smul_mem _ _ (mul_le_mul' (hA _ ha1Impl ha2Impl) (hB _ ha2Impl) (depMemFinsupp hL r u a))


end Arithmetic.FixedDegree
