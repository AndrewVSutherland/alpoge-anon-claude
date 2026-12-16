import P.AbcPolynomialMethod.WittCoordinatePolynomials.PrimeCharPCondition

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittVectorCharPTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem depIdentity_32 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S) (y : Pt p ι S) (I : ProjectiveVarietiesCondition dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial I 1) =
      c ^ depInProof_2 p I * ev K dep y (monomial I 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittVectorDegrees.wittVectorEqCoeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  rw [depInProof_2, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem wittVectorIdentity_76 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    SharpInequalityReduction.mvPolynomialWittVector p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (SharpInequalityReduction.mvPolynomialWittVector p K z P) := by
  have h : SharpInequalityReduction.mvPolynomialWittVector p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (SharpInequalityReduction.mvPolynomialWittVector p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · ext j
      simp [SharpInequalityReduction.mvPolynomialWittVector, WittVector.map_coeff]
    · simp [SharpInequalityReduction.mvPolynomialWittVector]
  exact RingHom.congr_fun h P

private theorem coeffEqWittVector_7 {S : Type} [CommRing S] [CharP S p] {n j : ℕ}
    (hj : j < n) (η D : WittVector p S) :
    (η * (D * wittVector_45 n D)).coeff j =
      (η * WittVector.teichmuller p (D.coeff 0) ^ n).coeff j := by
  have h := congrArg (fun Z => (Z : TruncatedWittVector p n S).coeff ⟨j, hj⟩)
    (congrArg (WittVector.truncate n η * ·) (wittVectorIdentity_61 n D))
  simpa only [← map_mul, WittVector.coeff_truncate] using h

variable [CharP K p] {n : ℕ} {α β : Type} [Finite α] [Finite β]

omit [CharP K p] in
private theorem denSubmoduleDep_5 {S : Type} [Field S] [Algebra K S]
    [CharP S p] (φ : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {b : ℕ}
    {A : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β)} (hn : 0 < n) (hEqInProof_34 : SharpInequalityReduction.aevalIdentityInl_4 p K n
        (β := β) den ≠ 0)
    (hA : A ∈ submoduleDep p _ K 1 b) (hV : SharpInequalityReduction.InlDenCondition p K n den num A) :
    ∑ I ∈ depInProof_67 p (fun _ : α ⊕ β => n) b, D p K I A *
      ((wittVector_43 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - depInProof_2 p I)) *
        ev K _ (mvPolynomialInProof_89 p K n den num) (monomial I 1)) = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  set ψ : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β) →+* S := (φ : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β) →+* S)
  set arithmeticInProof_3 := wittVector_43 p K n (β := β) den
  set d₀ := φ (arithmeticInProof_3.coeff 0)
  have hd₀ : d₀ ≠ 0 := by
    refine fun h => hEqInProof_34 ?_
    have h0 : arithmeticInProof_3.coeff 0 = 0 := hφ (by rw [map_zero]; exact h)
    change arithmeticInProof_3.coeff 0 ^ p ^ (n - 1) = 0
    rw [h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have hU : IsUnit (WittVector.map ψ arithmeticInProof_3) :=
    WittVector.isUnit_of_coeff_zero_ne_zero _ (by rwa [WittVector.map_coeff])
  let X : Pt p (α ⊕ β) S := Pt.map ψ (aevalIdentity p _ K)
  let y : β → WittVector p S := fun l =>
    WittVector.map ψ (SharpInequalityReduction.mvPolynomialWittVector p K (fun a => aevalIdentity p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, WittVector.map ψ arithmeticInProof_3 * y l =
      WittVector.map ψ (SharpInequalityReduction.mvPolynomialWittVector p K (fun a => aevalIdentity p _ K (.inl a)) (num l)) := fun l => by
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : Pt p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a => WittVector.map ψ (aevalIdentity p _ K (.inl a)) := by
    funext a
    simp [η, X, Pt.map]
  have hden : SharpInequalityReduction.mvPolynomialWittVector p K ((X + η) ∘ Sum.inl) den = WittVector.map ψ arithmeticInProof_3 := by
    rw [hxl, wittVectorIdentity_76]
    rfl
  have hvan : ev K _ (X + η) A = 0 :=
    hV S (X + η) (by rwa [hden, WittVector.map_coeff]) fun l => by
      rw [hden, hxl, wittVectorIdentity_76, ← hy l]
      simp [η]
  have hDenIdentity_5 : ∀ I : ProjectiveVarietiesCondition fun _ : α ⊕ β => n, φ (ev K _ (mvPolynomialInProof_89 p K n den num) (monomial I 1)) =
      (d₀ ^ n) ^ depInProof_2 p I * ev K _ η (monomial I 1) := fun I => by
    rw [subfieldIdentity, ← depIdentity_32]
    congr 1
    refine evalIdentity_5 fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [mvPolynomialInProof_89, Pt.map, η]
    · have key : Pt.map ψ (mvPolynomialInProof_89 p K n den num) (.inr l) =
          (y l - X (.inr l)) * (WittVector.map ψ arithmeticInProof_3 * wittVector_45 n (WittVector.map ψ arithmeticInProof_3)) := by
        simp only [Pt.map, mvPolynomialInProof_89, Sum.elim_inr, SharpInequalityReduction.aevalIdentityInl_5, map_mul, map_neg,
            map_sub,
          wittVectorIdentity_81, ← hy l, X, arithmeticInProof_3, wittVector_43]
        ring
      rw [key, coeffEqWittVector_7 i.2, ← map_pow, mul_comm, WittVectorDegrees.wittVectorEqCoeff,
        WittVector.map_coeff, WittVectorDegrees.wittVectorEqCoeff]
      rfl
  have hsupp : (isRelPrimeBind p _ K A).support ⊆ depInProof_67 p (fun _ : α ⊕ β => n) b := by
    refine fun I hI => depIff_4.2 ?_
    by_contra! hlt
    obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hI)
    have h1 := depIffSupport.1 (depMembership I hA) a (mem_support_iff.mpr ha)
    linarith [degreeNonneg (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) a]
  apply hφ
  rw [map_zero, map_sum]
  calc _ = ∑ I ∈ depInProof_67 p (fun _ : α ⊕ β => n) b,
          d₀ ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        have hw := depLePow_2 hn (depIff_4.1 hI)
        rw [map_mul, map_mul, map_pow, hDenIdentity_5 I, show φ (D p K I A) = ev K _ X (D p K I A) by
          simpa only [depEqQ] using subfieldIdentity φ (aevalIdentity p (fun _ : α ⊕ β => n) K) (D p K I A)]
        rw [← Nat.sub_add_cancel hw, mul_add, pow_add, Nat.add_sub_cancel, ← pow_mul]
        ring
    _ = d₀ ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, aevalIdentity_10 X η A hsupp]
    _ = 0 := by rw [hvan, mul_zero]

theorem denSubmoduleDep_4 (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {b : ℕ} {A : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β)} (hn
        : 0 < n)
    (hEqInProof_34 : SharpInequalityReduction.aevalIdentityInl_4 p K n (β := β) den ≠ 0) (hA : A ∈ submoduleDep p _ K 1 b)
    (hV : SharpInequalityReduction.InlDenCondition p K n den num A) :
    ∑ I ∈ depInProof_67 p (fun _ : α ⊕ β => n) b, D p K I A *
      ((wittVector_43 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - depInProof_2 p I)) *
        ev K _ (mvPolynomialInProof_89 p K n den num) (monomial I 1)) = 0 := by
  let S := FractionRing (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β))
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  exact denSubmoduleDep_5 (IsScalarTower.toAlgHom K _ S)
    (IsFractionRing.injective _ _) den num hn hEqInProof_34 hA hV

end ExplicitBounds.WittVectorCharPTheory
