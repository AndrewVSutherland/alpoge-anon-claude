import P.AbcPolynomialMethod.WittTaylorShifts.Shift
import P.AbcPolynomialMethod.WittTaylorShifts.MvPolynomialWittVector

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V.EffectiveForm
open NumberFieldAbc.GrowthSteps.AevalEqBindAlgHomCTheory

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem iffIff_4 {κ S : Type} [CommRing S] {t : ℕ} {P : idealMvPowerSeries S fun _ : κ => m + 1} :
    P ∈ idealInProof_11 p m κ S t ↔ HermiteCondition p m t P :=
  Iff.rfl

omit [Fact p.Prime] in
private theorem renameInProof_3 {μ ν Ω : Type} [Field Ω] (q : idealMvPowerSeries Ω fun _ : μ => m + 1) :
    polynomialInProof_21 p m μ ν Ω (rename (elimInr_23 (m := m) (ν := ν)) q) =
      Polynomial.C (rename (elimInr_23 (m := m) (ν := ν)) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [polynomialInProof_21]
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q v hq =>
    rw [map_mul, map_mul, hq, rename_X, map_mul]
    congr 1
    rw [polynomialInProof_21, aeval_X]
    simp [elimInr_23]

private theorem wittVectorIdentity_66 {μ ν Ω : Type} [Field Ω] (k : ν) :
    WittVector.map (polynomialInProof_21 p m μ ν Ω).toRingHom
        (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) =
      WittVector.teichmuller p Polynomial.X *
        WittVector.map Polynomial.C
          (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) := by
  ext n
  rw [WittVectorDegrees.wittVectorEqCoeff, WittVector.map_coeff, WittVector.map_coeff]
  simp only [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polynomialInProof_21]
    erw [aeval_X]
    rfl
  · simp

private theorem wittVector_74 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) :
    (WittVector.map (p := p) g).comp (WittVector.map f) = WittVector.map (g.comp f) := by
  ext w n
  simp [WittVector.map_coeff]

private theorem wittVectorEqSubfield {K ι A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (φ : A →+* B) (hφ : φ.comp (algebraMap K A) = algebraMap K B) (z : Pt p ι A)
    (f : MvPolynomial ι (WittVector p K)) :
    WittVector.map φ (SharpInequalityReduction.mvPolynomialWittVector p K z f) = SharpInequalityReduction.mvPolynomialWittVector p K
        (fun l => WittVector.map φ (z l)) f := by
  simp only [SharpInequalityReduction.mvPolynomialWittVector, coe_eval₂Hom]
  rw [eval₂_comp_left, wittVector_74, hφ]
  rfl

omit [Fact p.Prime] in
private theorem monomialEqPolynomial {μ ν Ω : Type} [Field Ω] (b : ProjectiveVarietiesCondition fun _ : μ ⊕ ν => m + 1)
    (c : Ω) :
    polynomialInProof_21 p m μ ν Ω (monomial b c) = Polynomial.monomial (sumElimInProof p m b) (monomial b c) := by
  classical
  rw [polynomialInProof_21, aeval_monomial, monomial_eq, sumElimInProof, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem coeffIdentity_104 {μ ν Ω : Type} [Field Ω] (P : idealMvPowerSeries Ω fun _ : μ ⊕ ν => m + 1)
    (k : ℕ)
    (a : ProjectiveVarietiesCondition fun _ : μ ⊕ ν => m + 1) :
    ((polynomialInProof_21 p m μ ν Ω P).coeff k).coeff a = if sumElimInProof p m a = k then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [monomialEqPolynomial, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : sumElimInProof p m b = k <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem wittVectorGt_6 {K μ ν ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype ν]
    (f : MvPolynomial ι (WittVector p K)) (x₀ : Pt p ι (idealMvPowerSeries Ω fun _ : μ => m + 1)) (c' : ι → ν → Ω)
    (t j : ℕ) (hj : j ≤ m) (hx₀ : ∀ r ≤ m, HermiteCondition p m t ((SharpInequalityReduction.mvPolynomialWittVector p K x₀ f).coeff r)) :
    (SharpInequalityReduction.mvPolynomialWittVector p K
        (fun l => WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
        aevalIdentity p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) f).coeff j ∈
      idealInProof_9 p m μ ν Ω t (p ^ j) := by
  classical
  set R := idealMvPowerSeries Ω fun _ : μ ⊕ ν => m + 1
  set supportEqAlgebraMap : (idealMvPowerSeries Ω fun _ : μ => m + 1) →ₐ[Ω] R := rename (elimInr_23 (m := m) (ν := ν))
  set x₁ : Pt p ι R := fun l => WittVector.map supportEqAlgebraMap.toRingHom (x₀ l) with hx₁
  set y : Pt p ι R := fun l => ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
    aevalIdentity p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k) with hy
  have hToRingHomIdentity : (polynomialInProof_21 p m μ ν Ω).toRingHom.comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    refine RingHom.ext fun a => ?_
    change polynomialInProof_21 p m μ ν Ω (algebraMap K R a) = _
    rw [IsScalarTower.algebraMap_apply K Ω R, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hCK : (Polynomial.C : R →+* Polynomial R).comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    ext a
    simp [Polynomial.algebraMap_apply]
  have hRK : supportEqAlgebraMap.toRingHom.comp (algebraMap K (idealMvPowerSeries Ω fun _ : μ => m + 1)) = algebraMap K R := by
    ext a
    simp [supportEqAlgebraMap, IsScalarTower.algebraMap_apply K Ω R]
  have hptImpl : (fun l => WittVector.map (polynomialInProof_21 p m μ ν Ω).toRingHom (x₁ l + y l)) =
      (fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l) := by
    funext l
    rw [map_add, Pi.add_apply]
    congr 1
    · refine WittVector.ext fun n => ?_
      simp only [x₁, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact renameInProof_3 _
    · simp only [y, map_sum, map_mul, WittVector.map_teichmuller, wittVectorIdentity_66,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : (polynomialInProof_21 p m μ ν Ω).toRingHom (C (c' l k)) = Polynomial.C (C (c' l k)) := by
        simp [polynomialInProof_21, Polynomial.algebraMap_apply]
      rw [hc, mul_left_comm]
  set A : WittVector p (Polynomial R) :=
    eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      (fun l => WittVector.map Polynomial.C (x₁ l)) f
  set B : WittVector p (Polynomial R) :=
    WittVector.map (polynomialInProof_21 p m μ ν Ω).toRingHom (SharpInequalityReduction.mvPolynomialWittVector p K (x₁ + y) f)
  have hB : B = eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      ((fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l)) f := by
    simp only [B]
    rw [wittVectorEqSubfield _ hToRingHomIdentity, ← hptImpl]
    rfl
  have hdiff : B - A ∈ Ideal.span {WittVector.teichmuller p (Polynomial.X : Polynomial R)} := by
    rw [hB]
    exact evalMemI _ _ _ _
      (fun l => Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩) f
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hdiff
  have hA : A = WittVector.map Polynomial.C
      (WittVector.map supportEqAlgebraMap.toRingHom (SharpInequalityReduction.mvPolynomialWittVector p K x₀ f)) := by
    rw [wittVectorEqSubfield _ hRK, wittVectorEqSubfield _ hCK]
    rfl
  set I := Ideal.map (Polynomial.C : R →+* Polynomial R) (idealInProof_11 p m (μ ⊕ ν) Ω t)
  have hALeAdd : ∀ r ≤ j, (WittVector.map (Ideal.Quotient.mk I) A).coeff r = 0 := by
    intro r hr
    rw [hA, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (iffIff_4.2 (renameElimInr_2 (hx₀ r (hr.trans hj))))
  have hQExpansionIdentity : Ideal.Quotient.mk I (B.coeff j) =
      Ideal.Quotient.mk I (Polynomial.X ^ p ^ j * g.coeff j) := by
    have hBA : B = A + WittVector.teichmuller p Polynomial.X * g := by
      rw [mul_comm, hg]; ring
    rw [← WittVector.map_coeff, hBA, map_add, coeffIdentity_28 _ _ _ hALeAdd,
      WittVector.map_coeff, WittVectorDegrees.wittVectorEqCoeff]
  have hmem : B.coeff j - Polynomial.X ^ p ^ j * g.coeff j ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hQExpansionIdentity, sub_self]
  have castInProof_95 : B.coeff j = polynomialInProof_21 p m μ ν Ω ((SharpInequalityReduction.mvPolynomialWittVector p K (x₁ + y) f).coeff j) := by
    simp only [B, WittVector.map_coeff]
    rfl
  rw [idealIffSupport]
  intro a ha
  rcases le_or_gt (p ^ j) (sumElimInProof p m a) with hle | hlt
  · exact Or.inl hle
  right
  have hc := coeffIdentity_104 (p := p) ((SharpInequalityReduction.mvPolynomialWittVector p K (x₁ + y) f).coeff j) (sumElimInProof
      p m a) a
  simp only [ite_true] at hc
  have hk : (polynomialInProof_21 p m μ ν Ω ((SharpInequalityReduction.mvPolynomialWittVector p K (x₁ + y) f).coeff j)).coeff (sumElimInProof p m
      a) =
      (B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (sumElimInProof p m a) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', castInProof_95]
    simp [not_le.2 hlt]
  have hab : HermiteCondition p m t ((B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (sumElimInProof p m a)) :=
    iffIff_4.1 (Ideal.mem_map_C_iff.1 hmem _)
  refine hab a ?_
  rw [mem_support_iff, ← hk, hc]
  exact mem_support_iff.1 ha

private theorem aevalEqCoeff_3 {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : Pt p ι Ω) (P : MvPolynomial ι (WittVector p K)) :
    aeval (fun l => (x l).coeff 0)
        ((P.map (WittVector.map (algebraMap K Ω))).map WittVector.constantCoeff) =
      (SharpInequalityReduction.mvPolynomialWittVector p K x P).coeff 0 := by
  rw [aeval_def, eval₂_map, eval₂_map, ← WittVector.constantCoeff_apply, SharpInequalityReduction.mvPolynomialWittVector,
      coe_eval₂Hom,
    eval₂_comp_left, Algebra.algebraMap_self, RingHom.id_comp]
  rfl

private theorem univGt_4 {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype σ]
    [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : Pt p (σ ⊕ ν) Ω) (h0 : ∀ i, (SharpInequalityReduction.mvPolynomialWittVector p K x (ρ i)).coeff 0 = 0)
    (hJImpl : (SharpInequalityReduction.mvPolynomialWittVector p K x (matrixDependent ρ)).coeff 0 ≠ 0) :
    AevalPderivCondition (Finset.univ.map Function.Embedding.inl)
      (fun i => (mvPolynomialWittVector_10 (Ω := Ω) ρ i).map WittVector.constantCoeff) fun l => (x l).coeff 0 := by
  refine ⟨fun i hi => ?_, fun v hvImpl hsum => ?_⟩
  · cases i with
    | inl s => exact absurd (by simp) hi
    | inr i => simpa [mvPolynomialWittVector_10, aevalEqCoeff_3] using h0 i
  · let φ : MvPolynomial (σ ⊕ ν) (WittVector p K) →+* Ω :=
      WittVector.constantCoeff.comp (SharpInequalityReduction.mvPolynomialWittVector p K x)
    let N : Matrix ν ν Ω := Matrix.of fun i j => φ (pderiv (.inr j) (ρ i))
    have hdetImpl : N.det ≠ 0 := by
      have h1 : φ (matrixDependent ρ) = N.det := by
        rw [matrixDependent, RingHom.map_det]
        rfl
      rw [← h1]
      simpa [φ, WittVector.constantCoeff_apply] using hJImpl
    have hN : N.mulVec (fun j => v (.inr j)) = 0 := by
      funext i
      have h := hsum (.inr i) (by simp)
      simp only [mvPolynomialWittVector_10, Sum.elim_inr, pderiv_map, Fintype.sum_sum_type,
        aevalEqCoeff_3] at h
      have hl : ∀ s, v (.inl s) = 0 := fun s => hvImpl _ (by simp)
      simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, N, φ, RingHom.coe_comp,
        Function.comp_apply, WittVector.constantCoeff_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hdetImpl hN
    funext l
    cases l with
    | inl s => exact hvImpl _ (by simp)
    | inr j => exact congrFun hz j

private theorem oneLeDep {μ ν : Type} (v : elimInr fun _ : μ ⊕ ν => m + 1) :
    1 ≤ depInProof_2 p m v.1.2 := by
  have h2 : v.1.2 < m + 1 := v.2
  have hp := (Fact.out : p.Prime).pos
  unfold depInProof_2
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_pos hp _).ne' (by omega))

private theorem oneLeFinsupp_3 {μ ν : Type} {b : ProjectiveVarietiesCondition fun _ : μ ⊕ ν => m + 1}
    (hb : b ≠ 0) :
    1 ≤ Finsupp.weight (fun v : elimInr fun _ : μ ⊕ ν => m + 1 => depInProof_2 p m v.1.2) b := by
  obtain ⟨v, hvImpl⟩ := Finsupp.ne_iff.mp hb
  have hv0Impl : b v ≠ 0 := by simpa using hvImpl
  have hv' : v ∈ b.support := Finsupp.mem_support_iff.mpr hv0Impl
  rw [Finsupp.weight_apply, Finsupp.sum]
  calc 1 ≤ b v • depInProof_2 p m v.1.2 := by
        simp only [smul_eq_mul]
        exact Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero hv0Impl (Nat.pos_iff_ne_zero.mp (oneLeDep v)))
    _ ≤ ∑ x ∈ b.support, b x • depInProof_2 p m x.1.2 :=
        Finset.single_le_sum (f := fun x => b x • depInProof_2 p m x.1.2)
          (fun _ _ => Nat.zero_le _) hv'

private theorem dBound_4 {μ ν Ω : Type} [Field Ω] {w d E : ℕ}
    (F u : idealMvPowerSeries Ω fun _ : μ ⊕ ν => m + 1) (hF : HermiteCondition p m w F) (hu : constantCoeff u ≠ 0)
    (h : u ^ E * F ∈ idealInProof_9 p m μ ν Ω (w + 1) d) :
    ∀ a ∈ (zMemRange p m w F).support, d ≤ sumElimInProof p m a := by
  classical
  intro a ha
  set wt : ProjectiveVarietiesCondition (fun _ : μ ⊕ ν => m + 1) →+ ℕ :=
    Finsupp.weight (fun v : elimInr fun _ : μ ⊕ ν => m + 1 => depInProof_2 p m v.1.2) with hwt
  have hmem : ∀ b ∈ (u ^ E * F).support, d ≤ sumElimInProof p m b ∨ w + 1 ≤ finsuppWeight_4 p m b := h
  have hpa := mem_support_iff.mp ha
  rw [zMemRange, coeff_weightedHomogeneousComponent] at hpa
  have hwa :
      (Finsupp.weight fun v : elimInr fun _ : μ ⊕ ν => m + 1 => depInProof_2 p m v.1.2) a = w := by
    by_contra hc
    exact hpa (ite_eq_right hc)
  rw [ite_eq_left hwa] at hpa
  have hcoeff : (u ^ E * F).coeff a = constantCoeff u ^ E * F.coeff a := by
    rw [coeff_mul, Finset.sum_eq_single (0, a)]
    · change (u ^ E).coeff 0 * F.coeff a = _
      rw [← map_pow]
      rfl
    · rintro ⟨b, c⟩ hbc hNeInProof
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hbc
      simp only at hbc
      by_cases hc : F.coeff c = 0
      · simp [hc]
      · exfalso
        have hb : b ≠ 0 := by
          rintro rfl
          rw [zero_add] at hbc
          exact hNeInProof (by rw [hbc])
        have h1 : 1 ≤ wt b := oneLeFinsupp_3 (p := p) hb
        have h2 : w ≤ wt c := hF c (mem_support_iff.mpr hc)
        have h3 : wt a = wt b + wt c := by rw [← hbc, map_add]
        have h4 : wt a = w := hwa
        omega
    · intro h0
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add a)) h0
  have hNeInProof : (u ^ E * F).coeff a ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (pow_ne_zero _ hu) hpa
  rcases hmem a (mem_support_iff.mpr hNeInProof) with h1 | h1
  · exact h1
  · exfalso
    have h4 : finsuppWeight_4 p m a = w := hwa
    omega

private theorem evalIdentity_129 {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω] (x : Pt p ι Ω)
    (P : MvPolynomial ι (WittVector p K)) :
    eval x (P.map (WittVector.map (algebraMap K Ω))) = SharpInequalityReduction.mvPolynomialWittVector p K x P := by
  rw [MvPolynomial.eval_map]
  rfl

private theorem evalIdentity_148 {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (y : Pt p ι (idealMvPowerSeries Ω fun _ : κ => m + 1)) (P : MvPolynomial ι (WittVector p K)) :
    eval₂ (WittVector.map C) y (P.map (WittVector.map (algebraMap K Ω))) = SharpInequalityReduction.mvPolynomialWittVector p K y
        P := by
  rw [MvPolynomial.eval₂_map, wittVector_74]
  change _ = eval₂ (WittVector.map (algebraMap K _)) y P
  rw [IsScalarTower.algebraMap_eq K Ω (idealMvPowerSeries Ω fun _ : κ => m + 1), MvPolynomial.algebraMap_eq]

theorem hlengthCharP : ArithmeticCondition_59 := by
  intro hlength hENNRealBound hWittVectorGt p _ m θ K Ω σ ν μ _ _ _ _ _ _ _ _ _ _ ρ Q x v c w hV hEqImpl reflInProof_10 hSubmoduleCompletionWitt hAb I hI
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have h0 : ∀ i, (SharpInequalityReduction.mvPolynomialWittVector p K x (ρ i)).coeff 0 = 0 := fun i =>
    (hEqImpl i 0 (Nat.succ_pos m)).trans (WittVector.zero_coeff _ _ _)
  obtain ⟨x₀, hUnivEmbedding, finsuppSingle_53⟩ := hWittVectorGt p m (w + 1) Ω (σ ⊕ ν) μ (Finset.univ.map Function.Embedding.inl)
    (mvPolynomialWittVector_10 (Ω := Ω) ρ) x v (by
      rintro (s | i) hi
      · exact absurd (by simp) hi
      · simp only [mvPolynomialWittVector_10, Sum.elim_inr, evalIdentity_129]
        exact hEqImpl i)
    (univGt_4 ρ x h0 reflInProof_10) (by
      rintro (s | i) hi k
      · exact absurd (by simp) hi
      · simp only [mvPolynomialWittVector_10, Sum.elim_inr, MvPolynomial.pderiv_map, evalIdentity_129]
        exact hSubmoduleCompletionWitt i k)
  have hIsUnitIdentity_2 : ∀ i, ∀ r ≤ m, HermiteCondition p m (w + 1) ((SharpInequalityReduction.mvPolynomialWittVector p K x₀ (ρ i)).coeff r) := by
    intro i r hr
    have := finsuppSingle_53 (.inr i) (by simp) r hr
    simp only [mvPolynomialWittVector_10, Sum.elim_inr, evalIdentity_148] at this
    exact this
  let J₁ : σ ⊕ ν → μ ⊕ ν → Ω := fun l => Sum.elim 0 fun k => if l = .inr k then c k else 0
  have hHlengthIdentity := (hlength p m Ω (σ ⊕ ν) (μ ⊕ ν) 0 J₁).1
  have hlinImpl := ofFiniteElim hlength x (fun l => Sum.elim (v l) (0 : ν → Ω)) J₁ _ _
    (wittVectorGt_2 (ν := ν) x v x₀ hUnivEmbedding) hHlengthIdentity
  let x'' : Pt p (σ ⊕ ν) (idealMvPowerSeries Ω fun _ : μ ⊕ ν => m + 1) := fun l =>
    WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (if l = .inr k then c k else 0)) *
        aevalIdentity p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)
  have hx'' : ((fun l => WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom (x₀ l)) +
      fun l => WittVector.map C ((0 : Pt p (σ ⊕ ν) Ω) l) +
        ∑ k, WittVector.teichmuller p (C (J₁ l k)) *
        aevalIdentity p (fun _ : μ ⊕ ν => m + 1) Ω k) = x'' := by
    funext l
    simp [x'', J₁, Fintype.sum_sum_type]
  have hJImpl : ((fun l => Sum.elim (v l) (0 : ν → Ω)) + J₁) =
      fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0 := by
    funext l k
    rcases k with a | k <;> simp [J₁]
  rw [hx'', hJImpl] at hlinImpl
  obtain ⟨hXInProof_24, nonnegativeLeMax⟩ := hENNRealBound p m K Ω (σ ⊕ ν) (μ ⊕ ν) Q x _ x'' w hAb hlinImpl
  rw [← nonnegativeLeMax] at hI
  obtain ⟨E, hE⟩ := hV
  have hEImpl := Ideal.mem_map_of_mem (ev K (fun _ : σ ⊕ ν => m + 1) x'') hE
  rw [Ideal.map_span] at hEImpl
  have hsub : Ideal.span (⇑(ev K (fun _ : σ ⊕ ν => m + 1) x'') ''
      (⇑(ev K (fun _ : ν => m + 1)
          fun i => SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
        {P | P ∈ submoduleDep_3 p (fun _ : ν => m + 1) K 1 θ})) ≤ idealInProof_9 p m μ ν Ω (w + 1) (θ * p ^ m) := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    have hcomp : ev K (fun _ : σ ⊕ ν => m + 1) x''
        (ev K (fun _ : ν => m + 1)
          (fun i => SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P) =
        aeval (fun u : elimInr fun _ : ν => m + 1 =>
            (SharpInequalityReduction.mvPolynomialWittVector p K x'' (ρ u.1.1)).coeff u.1.2) P := by
      have logHeightLeFinrank : ev K (fun _ : ν => m + 1)
          (fun i => SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P =
              aeval (fun u :
            elimInr fun _ : ν => m + 1 =>
              (SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p
                  (fun _ : σ ⊕ ν => m + 1) K) (ρ u.1.1)).coeff u.1.2) P := rfl
      rw [logHeightLeFinrank, MvPolynomial.comp_aeval_apply]
      refine congrArg (fun g => aeval g P) (funext fun u => ?_)
      exact aevalIdentityEqCoeff x'' (ρ u.1.1) (Nat.lt_succ_iff.mp u.2)
    rw [hcomp]
    exact aevalMemIdeal _ (fun u => wittVectorGt_6 (ρ u.1.1) x₀ _ (w + 1) u.1.2
      (Nat.lt_succ_iff.mp u.2) (hIsUnitIdentity_2 u.1.1)) hP
  have hmem := hsub hEImpl
  rw [map_mul, map_pow, aevalIdentityEqCoeff x'' (matrixDependent ρ) (Nat.zero_le m)] at hmem
  have hu : constantCoeff ((SharpInequalityReduction.mvPolynomialWittVector p K x'' (matrixDependent ρ)).coeff 0) ≠ 0 := by
    rw [constantCoeffEqCoeff_2 x _ x'' hlinImpl]
    exact reflInProof_10
  have := dBound_4 _ _ hXInProof_24 hu hmem I hI
  rwa [sumElimEqInr] at this

end ExplicitBounds.NumberFieldAbc.GrowthSteps
