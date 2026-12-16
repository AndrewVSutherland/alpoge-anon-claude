module
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition2
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.BlowupSubstitution
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core

section eval
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem coeEvalEvalGt (φ : S →+* S') (c : γ → ℤ) (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (polynomialAlgebraicNumbers c x F) = polynomialAlgebraicNumbers c (fun v => φ (x v)) F := by
  simp only [polynomialAlgebraicNumbers, coe_eval₂Hom]
  rw [eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext v
    cases v <;> simp

theorem polynomialHomEvalGt (φ : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (subInProof_4 c x Θ a) = subInProof_4 c (fun v => φ (x v)) (φ Θ) a := by
  simp only [subInProof_4]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun F => coeEvalEvalGt φ c x F

variable {s : ℕ} {ν : Type}

theorem renameEqInl_2 (c : γ → ℤ) (x : Fin s ⊕ ν → S) (F : MvPolynomial (γ ⊕ Fin s) ℤ) :
    polynomialAlgebraicNumbers c x (rename (Sum.map id Sum.inl) F) = polynomialAlgebraicNumbers c (fun i => x (.inl i)) F := by
  simp only [polynomialAlgebraicNumbers, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext v
  cases v <;> rfl

theorem renameEqInl (c : γ → ℤ) (x : Fin s ⊕ ν → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    subInProof_4 c x Θ (a.map (rename (Sum.map id Sum.inl) : MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ]
      MvPolynomial (γ ⊕ (Fin s ⊕ ν)) ℤ).toRingHom) = subInProof_4 c (fun i => x (.inl i)) Θ a := by
  simp only [subInProof_4, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun F => renameEqInl_2 c x F

end eval

section level
variable {p : ℕ} [Fact p.Prime] {γ ι S : Type} [CommRing S]

theorem coeffIdentity_167 (c : γ → ℤ) (x : ι → WittVector p S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    (polynomialAlgebraicNumbers c x F).coeff 0 = polynomialAlgebraicNumbers c (fun v => (x v).coeff 0) F :=
  coeEvalEvalGt WittVector.constantCoeff c x F

theorem coeffIdentity_159 (c : γ → ℤ) (x : ι → WittVector p S) (Θ : WittVector p S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : (subInProof_4 c x Θ a).coeff 0 = subInProof_4 c (fun v => (x v).coeff 0) (Θ.coeff 0) a :=
  polynomialHomEvalGt WittVector.constantCoeff c x Θ a

theorem wittVectorEqCoeff_36 {n j : ℕ} (y : WittVector p S) (hj : j < n) :
    (WittVector.truncate n y).out.coeff j = y.coeff j := by
  have h := TruncatedWittVector.coeff_out (WittVector.truncate n y) ⟨j, hj⟩
  rw [WittVector.coeff_truncate] at h
  exact h

end level

section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem wittVectorIdentity_29 {n : ℕ} {a b : WittVector p S} (h : rowInProof n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2

theorem coeffIdentity_202 {m : ℕ} (x y : TruncatedWittVector p (m + 1) S) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
  obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
  simp only [← map_mul, WittVector.coeff_truncate, Fin.val_zero]
  exact WittVector.mul_coeff_zero a b

theorem wittVectorEqCoeff_35 {m : ℕ} (a : WittVector p S) : (WittVector.truncate (m + 1) a).coeff 0 = a.coeff 0 := by
  simp only [WittVector.coeff_truncate, Fin.val_zero]

theorem isUnitWittVector_3 {K : Type} [Field K] [CharP K p] [Algebra K S] (m : ℕ) {a : WittVector p S}
    (ha : IsUnit (a.coeff 0)) : IsUnit (WittVector.truncate (m + 1) a) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact IsUnit.of_mul_eq_one 1 (TruncatedWittVector.ext fun _ => Subsingleton.elim _ _)
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have h1 : (WittVector.teichmuller p b * a).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_comm, hb]
  have h2 : IsUnit (WittVector.truncate (m + 1) (WittVector.teichmuller p b * a)) := by
    refine IsUnit.of_pow_eq_one (n := p ^ m) ?_ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [← map_pow]
    exact WittVectorDegrees.wittVectorEqOne h1
  have h3 : WittVector.teichmuller p (a.coeff 0) * WittVector.teichmuller p b = 1 := by
    rw [← map_mul, hb, map_one]
  have h4 : a = WittVector.teichmuller p (a.coeff 0) * (WittVector.teichmuller p b * a) := by
    rw [← mul_assoc, h3, one_mul]
  rw [h4, map_mul]
  exact ((IsUnit.of_mul_eq_one _ h3).map (WittVector.truncate (m + 1))).mul h2

omit [Fact p.Prime] in
theorem aevalGt_5 {K : Type} [CommRing K] [Algebra K S] {ι : Type} {n : ℕ} {z z' : Pt p ι S}
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) (Q : idealMvPowerSeries K fun _ : ι => n) :
    ev K (fun _ : ι => n) z Q = ev K (fun _ : ι => n) z' Q := by
  simp only [ev]
  exact congrArg (fun f => aeval f Q) (funext fun v => h _ _ v.2)

end surjectiveEqCoeff

section homogeneous
variable {Φ : Type} {s m : ℕ}

def elimInr_84 : Φ ⊕ jacInProof s m → elimInr fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  Sum.elim (fun a => ⟨(.inl (.inl a), 0), Nat.succ_pos m⟩)
    (Sum.elim (fun v => ⟨(.inr v.1, (v.2 : ℕ)), v.2.isLt⟩) fun i => ⟨(.inl (.inr (.inr i)), 0), Nat.succ_pos m⟩)

def elimInr_70 : elimInr fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  ⟨(.inl (.inr (.inl ())), 0), Nat.succ_pos m⟩

theorem elimInr_89 (a : Φ) : (elimInr_84 (s := s) (m := m) (.inl a)).1 = (.inl (.inl a), 0) := rfl

theorem elimInr_86 (v : Option (Fin s) × Fin (m + 1)) :
    (elimInr_84 (Φ := Φ) (s := s) (m := m) (.inr (.inl v))).1 = (.inr v.1, (v.2 : ℕ)) := rfl

theorem elimInr_80 (i : Fin s) :
    (elimInr_84 (Φ := Φ) (s := s) (m := m) (.inr (.inr i))).1 = (.inl (.inr (.inr i)), 0) := rfl

variable {K : Type} [Field K]

def supportMonomial_34 (D : ℕ) (R : MvPolynomial (Φ ⊕ jacInProof s m) K) :
    idealMvPowerSeries K fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  ∑ b ∈ R.support, monomial (Finsupp.single elimInr_70 (D - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ jacInProof s m → ℕ) b) +
    Finsupp.mapDomain elimInr_84 b) (R.coeff b)

theorem prodGtElim_2 {A : Type} [CommRing A] (ϖ : A) (v : Φ → A) (L : jacInProof s m → A)
    (b : Φ ⊕ jacInProof s m →₀ ℕ) :
    (b.prod fun i k => Sum.elim (fun a => ϖ * v a) L i ^ k) =
      ϖ ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ jacInProof s m → ℕ) b * b.prod fun i k => Sum.elim v L i ^ k := by
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i <;> simp [mul_pow]

theorem aevalEqElimInr {A : Type} [CommRing A] [Algebra K A] (D : ℕ) (R : MvPolynomial (Φ ⊕ jacInProof s m) K)
    (hR : WittVectorDegrees.PolynomialCondition (Sum.elim 1 0 : Φ ⊕ jacInProof s m → ℕ) D R)
    (g : elimInr (fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1) → A) (v : Φ → A) (L : jacInProof s m → A)
    (hg : ∀ i, g (elimInr_84 i) = Sum.elim (fun a => g elimInr_70 * v a) L i) :
    aeval g (supportMonomial_34 D R) = g elimInr_70 ^ D * aeval (Sum.elim v L) R := by
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  rw [supportMonomial_34, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (h := fun x k => g x ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun x k => g x ^ k) (pow_zero _),
    Finsupp.prod_mapDomain_index (h := fun x k => g x ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [hg]
  have hD : g elimInr_70 ^ D = g elimInr_70 ^ (D - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ jacInProof s m → ℕ) b) *
      g elimInr_70 ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ jacInProof s m → ℕ) b := by
    rw [← pow_add, Nat.sub_add_cancel (hR b hb)]
  rw [prodGtElim_2, hD]
  ring

theorem powIdentity_1173 (p : ℕ) [Fact p.Prime] {ι : Type} (v : elimInr fun _ : ι => m + 1) :
    natDegreeBound p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1) = _
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem elimInrElim (p : ℕ) [Fact p.Prime] (ω : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) → ℝ) (a : ℝ) (ha1Impl : a ≤ 1)
    (inlInProof_61 : ∀ y, ω (.inl y) = a) (hInrNonneg : ∀ z, 0 ≤ ω (.inr z) ∧ ω (.inr z) ≤ 1) (i : Φ ⊕ jacInProof s m) :
    ω (elimInr_84 i).1.1 * natDegreeBound p (elimInr_84 i) ≤
      (a * ((Sum.elim 1 0 : Φ ⊕ jacInProof s m → ℕ) i : ℝ) + (Sum.elim 0 (smoothTransitionLog p) i : ℕ)) / (p : ℝ) ^ m := by
  have hpmImpl : 0 < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [powIdentity_1173]
  rcases i with a' | v | i
  · rw [elimInr_89]
    simp [inlInProof_61, div_eq_mul_inv]
  · rw [elimInr_86]
    simp only [Sum.elim_inr, Sum.elim_inl, smoothTransitionLog, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_pow]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg p) _) (hInrNonneg _).2) hpmImpl.le
  · rw [elimInr_80]
    simp only [Sum.elim_inr, inlInProof_61, smoothTransitionLog, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_one, pow_zero]
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right ha1Impl hpmImpl.le

theorem supportMonomialMemSubmoduleDep_2 (p : ℕ) [Fact p.Prime] (D κ : ℕ) (R : MvPolynomial (Φ ⊕ jacInProof s m) K)
    (hD : WittVectorDegrees.PolynomialCondition (Sum.elim 1 0 : Φ ⊕ jacInProof s m → ℕ) D R) (hκ : WittVectorDegrees.PolynomialCondition (Sum.elim 0 (smoothTransitionLog p)) κ R)
    (ω : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) → ℝ) (a : ℝ) (ha1Impl : a ≤ 1) (inlInProof_61 : ∀ y, ω (.inl y) = a)
    (hInrNonneg : ∀ z, 0 ≤ ω (.inr z) ∧ ω (.inr z) ≤ 1) :
    supportMonomial_34 D R ∈ submoduleDep p _ K ω ((a * D + κ) / (p : ℝ) ^ m) := by
  classical
  have hpmImpl : 0 < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine depIffSupport.2 fun e he => ?_
  rw [supportMonomial_34, mem_support_iff, coeff_sum] at he
  obtain ⟨b, hb, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have heImpl := mem_support_iff.2 hNeInProof
  rw [Finset.mem_singleton.1 (support_monomial_subset heImpl), mLeAdd]
  set W₁ := Finsupp.weight (Sum.elim 1 0 : Φ ⊕ jacInProof s m → ℕ) b
  set ValFrameCondition_2 := Finsupp.weight (Sum.elim 0 (smoothTransitionLog p) : Φ ⊕ jacInProof s m → ℕ) b
  have hstar : asIdealEqP p ω (Finsupp.single (elimInr_70 (Φ := Φ) (s := s) (m := m)) (D - W₁)) =
      ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) := by
    rw [asIdealEqP, Finsupp.weight_single, powIdentity_1173]
    show ((D - W₁ : ℕ) • (ω (.inl (.inr (.inl ()))) * ((p : ℝ) ^ 0 / (p : ℝ) ^ m))) = _
    rw [inlInProof_61, nsmul_eq_mul, pow_zero]
    ring
  have hmapImpl : asIdealEqP p ω (Finsupp.mapDomain elimInr_84 b) ≤ (a * W₁ + ValFrameCondition_2) / (p : ℝ) ^ m := by
    simp only [asIdealEqP, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • (ω v.1.1 * natDegreeBound p v))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    have hW : (a * W₁ + ValFrameCondition_2) / (p : ℝ) ^ m = ∑ i ∈ b.support, (b i : ℝ) *
        ((a * ((Sum.elim 1 0 : Φ ⊕ jacInProof s m → ℕ) i : ℝ) + (Sum.elim 0 (smoothTransitionLog p) i : ℕ)) / (p : ℝ) ^ m) := by
      simp only [W₁, ValFrameCondition_2, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hW, Finsupp.sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (elimInrElim p ω a ha1Impl inlInProof_61 hInrNonneg i) (Nat.cast_nonneg _)
  rw [hstar]
  have hk : ((D - W₁ : ℕ) : ℝ) + W₁ = D := by rw [← Nat.cast_add, Nat.sub_add_cancel (hD b hb)]
  have hL : (ValFrameCondition_2 : ℝ) ≤ κ := Nat.cast_le.2 (hκ b hb)
  calc ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) + asIdealEqP p ω (Finsupp.mapDomain elimInr_84 b)
      ≤ ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) + (a * W₁ + ValFrameCondition_2) / (p : ℝ) ^ m := by linarith
    _ = (a * (((D - W₁ : ℕ) : ℝ) + W₁) + ValFrameCondition_2) / (p : ℝ) ^ m := by ring
    _ ≤ (a * D + κ) / (p : ℝ) ^ m := by
      rw [hk]
      exact div_le_div_of_nonneg_right (by linarith) hpmImpl.le

end homogeneous

section algebra
variable {R : Type} [CommRing R]

theorem valueEqZero_719 {γ ι : Type} (c : γ → ℤ) (x : ι → R) (Θ : R) : subInProof_4 c x Θ 0 = 0 :=
  Polynomial.eval₂_zero _ _

theorem yEqP_2 {D Y y P : R} (hD : IsUnit D) (h : D * Y = y) (h' : y = D * P) : Y = P :=
  hD.mul_left_cancel (h.trans h')

theorem yEqMul_2 {D dl Y y P el G : R} (hD : IsUnit D) (hdl : IsUnit dl) (hY : D * Y = y)
    (hy : dl * y = D * P * el) (hG : dl * G = el) : Y = P * G :=
  (hD.mul hdl).mul_left_cancel (by linear_combination dl * hY + hy - D * P * hG)

theorem mulEqPow_34 {D dl U t y Z z matrixSubmoduleZMod SubringMvPolynomialCondition hLinearIndependentIdentity_12 truncateInProof_8 : R} {a b epImpl en ε : ℕ} (hab : b + en = a + epImpl + ε)
    (hD : IsUnit D) (hdl : IsUnit dl) (hU : IsUnit U) (hy : D * t = y) (h3 : dl * U ^ a * y = D * U ^ b * hLinearIndependentIdentity_12)
    (hz : D * Z = z) (h6Impl : dl * U ^ epImpl * z = D * U ^ en * truncateInProof_8) (hLe_48 : dl * matrixSubmoduleZMod = hLinearIndependentIdentity_12) (hGf : dl * SubringMvPolynomialCondition = truncateInProof_8)
    (hinv : SubringMvPolynomialCondition * matrixSubmoduleZMod = 1) : t * Z = U ^ ε := by
  have e1 : U ^ a * t = U ^ b * matrixSubmoduleZMod :=
    (hD.mul hdl).mul_left_cancel (by linear_combination dl * U ^ a * hy + h3 - D * U ^ b * hLe_48)
  have e2 : U ^ epImpl * Z = U ^ en * SubringMvPolynomialCondition :=
    (hD.mul hdl).mul_left_cancel (by linear_combination dl * U ^ epImpl * hz + h6Impl - D * U ^ en * hGf)
  refine (hU.pow (a + epImpl)).mul_left_cancel ?_
  rw [← pow_add, ← hab]
  linear_combination (U ^ epImpl * Z) * e1 + U ^ b * matrixSubmoduleZMod * e2 + U ^ b * U ^ en * hinv

theorem powIdentity_262 {D dl P U β be G el : R} {l D₀ N : ℕ} (hD : IsUnit D) (hdl : IsUnit dl)
    (hβ : D * β = be) (h4 : dl ^ l * P ^ D₀ * U ^ N * be = D * el ^ l) (hG : dl * G = el) :
    P ^ D₀ * U ^ N * β = G ^ l := by
  rw [← hG] at h4
  exact (hD.mul (hdl.pow l)).mul_left_cancel (by linear_combination dl ^ l * P ^ D₀ * U ^ N * hβ + h4)

theorem powIdentity_404 {D dl U Z z Ξ injectiveInProof_274 : R} {epImpl en : ℕ} (hD : IsUnit D) (hdl : IsUnit dl) (hz : D * Z = z)
    (h6Impl : dl * U ^ epImpl * z = D * U ^ en * Ξ) (hχ : dl * injectiveInProof_274 = Ξ) : injectiveInProof_274 * U ^ en = U ^ epImpl * Z :=
  (hD.mul hdl).mul_left_cancel (by linear_combination -(dl * U ^ epImpl) * hz - h6Impl + D * U ^ en * hχ)

theorem powIdentity_240 {U tgtInProof β P E G : R} {l D₀ N q : ℕ} (hU : IsUnit U) (hmainImpl : U ^ (N * q) * tgtInProof = G ^ (l * q) * E)
    (hβ : P ^ D₀ * U ^ N * β = G ^ l) : tgtInProof = β ^ q * (P ^ (D₀ * q) * E) := by
  refine (hU.pow (N * q)).mul_left_cancel ?_
  rw [hmainImpl, pow_mul G, ← hβ]
  ring

end algebra

end Arithmetic.WittVectorMethod.BlowupSubstitution
