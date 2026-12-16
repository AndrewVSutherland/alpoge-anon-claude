module
public import P.EffectiveHeightBounds.WittMinpolySplitting.DepthSplitting

@[expose] public section

namespace Arithmetic.AbelianHeights


section mulInverseCancel_2

variable {R W : Type*} [CommRing R] [CommRing W]

open Polynomial in
private theorem evalEqCoeff_13 (c F : W[X]) (hc : c.Monic) {d : ℕ} (hd : c.natDegree = d)
    (hd0Impl : 0 < d) (ρ : W) (hρ : c.eval ρ = 0) :
    F.eval ρ = ∑ i : Fin d, (F %ₘ c).coeff i * ρ ^ (i : ℕ) := by
  have hc1 : c ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  have hlt : (F %ₘ c).natDegree < d := hd ▸ natDegree_modByMonic_lt F hc hc1
  have h1 : F.eval ρ = (F %ₘ c).eval ρ := by
    conv_lhs => rw [← modByMonic_add_div F c]
    simp [hρ]
  rw [h1, eval_eq_sum_range' hlt]
  exact (Fin.sum_univ_eq_sum_range (fun i => (F %ₘ c).coeff i * ρ ^ i) d).symm

open Polynomial in
private theorem evalDvdMatrixDet (c h : W[X]) (hc : c.Monic) {d : ℕ} (hd : c.natDegree = d)
    (hd0Impl : 0 < d) (ρ : W) (hρ : c.eval ρ = 0) : h.eval ρ ∣ matrixDet_4 c d h := by
  classical
  set π := Ideal.Quotient.mk (Ideal.span {h.eval ρ})
  have hs : π (h.eval ρ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  set M := π.mapMatrix (matrixInProof_175 c d h)
  set v : Fin d → _ := fun i => π (ρ ^ (i : ℕ))
  have hvImpl : Matrix.vecMul v M = 0 := by
    funext j
    have hj := evalEqCoeff_13 c (X ^ (j : ℕ) * h) hc hd hd0Impl ρ hρ
    simp only [eval_mul, eval_pow, eval_X] at hj
    have : Matrix.vecMul v M j = π (ρ ^ (j : ℕ) * h.eval ρ) := by
      rw [hj, map_sum]
      simp only [Matrix.vecMul, dotProduct, v, M, RingHom.mapMatrix_apply, Matrix.map_apply,
        matrixInProof_175, coeffInProof_2, Matrix.of_apply, map_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this, map_mul, hs, mul_zero]
    rfl
  have hdetImpl : M.det • v = 0 := by
    have := congrArg (fun w => Matrix.vecMul w M.adjugate) hvImpl
    simpa [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul] using this
  have h0 : M.det = 0 := by
    have := congrFun hdetImpl ⟨0, hd0Impl⟩
    simpa [v] using this
  have : π (matrixDet_4 c d h) = 0 := by
    rw [matrixDet_4, RingHom.map_det]
    exact h0
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)

open Polynomial in
private theorem matrixDetIdentity (φ : R →+* W) (c h : R[X]) (hc : c.Monic) (d : ℕ) :
    φ (matrixDet_4 c d h) = matrixDet_4 (c.map φ) d (h.map φ) := by
  rw [matrixDet_4, RingHom.map_det, matrixDet_4]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, matrixInProof_175, coeffInProof_2,
    Matrix.of_apply]
  rw [show (X ^ (j : ℕ) * h.map φ : W[X]) = (X ^ (j : ℕ) * h).map φ by simp,
    ← map_modByMonic φ hc, coeff_map]

end mulInverseCancel_2

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial depthInProof

section mulInverseCancel

private theorem aevalEqSupport_5 {ι W : Type} [CommRing W] (T : ι → Prop) [DecidablePred T] (n : ι)
    (f : ι → W) (u : W) (hu : f n * u = 1) (E : MvPolynomial ι ℤ) :
    aeval f (mvPolynomialInProof_109 T n E) = f n ^ (E.support.sup (sumInProof_6 T)) *
      aeval (fun i => if T i then f i * u else f i) E := by
  classical
  set D := E.support.sup (sumInProof_6 T)
  conv_rhs => rw [E.as_sum]
  simp only [mvPolynomialInProof_109, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : sumInProof_6 T m ≤ D := Finset.le_sup hm
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp)]
  have hprodImpl : (m.prod fun i k => (if T i then f i * u else f i) ^ k) =
      (m.prod fun i k => f i ^ k) * u ^ sumInProof_6 T m := by
    simp only [Finsupp.prod, sumInProof_6, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_pow]
  rw [hprodImpl]
  have hD : f n ^ D = f n ^ (D - sumInProof_6 T m) * f n ^ sumInProof_6 T m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hu' : f n ^ sumInProof_6 T m * u ^ sumInProof_6 T m = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [hD]
  linear_combination (-(algebraMap ℤ W (E.coeff m)) * (m.prod fun i k => f i ^ k) *
    f n ^ (D - sumInProof_6 T m)) * hu'

variable {𝒞 : Cone} {d₀ d' p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem aevalEqWittVector (x : Pt p (depthInProof 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x inrInl_3)) (E : mvPolynomialInProof_47 𝒞 d₀ d') :
    ∃ U, IsUnit U ∧ aeval x (mvPolynomialInProof_59 E) = U * mvPolynomialWittVector_5 x E := by
  classical
  unfold mvPolynomialInProof_59
  rw [aevalEqSupport_5 _ _ x _ (Ring.mul_inverse_cancel _ h₁)]
  rw [aevalEqSupport_5 _ _ _ (Ring.inverse (x (den false))) (by
    simpa [inlInr_7, den] using Ring.mul_inverse_cancel _ h₂)]
  rw [aevalEqSupport_5 _ _ _ (Ring.inverse (x inrInl_3)) (by
    simpa [inlInr_7, inrInl_3] using Ring.mul_inverse_cancel _ h₃)]
  have e₁ : ¬ inlInr_7 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false) := by
    simp [inlInr_7, den]
  have e₂ : ¬ inlInr_7 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true inrInl_3 := by
    simp [inlInr_7, inrInl_3]
  have e₃ : ¬ inlInr_7 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false inrInl_3 := by
    simp [inlInr_7, inrInl_3]
  simp only [e₁, e₂, e₃, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc]
  refine ⟨_, ?_, congrArg₂ (· * ·) rfl ?_⟩
  · exact ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _)
  rw [mvPolynomialWittVector_5, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
  congr 1
  funext t
  rcases t with ⟨_ | _, _ | _⟩ | (_ | _) | _ <;>
    simp [wittVector_21, inlInr_7, inrInl_4, den, inrInl_3]

end mulInverseCancel

section Roots

variable {𝒞 : Cone} {d₀ d' p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem monicPolynomial (c : Bool) : (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  unfold polynomialMvPolynomial_9
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem aevalIdentity_358 (x : Pt p (depthInProof 𝒞 d₀ d') S) (ρ : WittVector p S) {κ : Type}
    (q : κ → Polynomial (mvPolynomialInProof_47 𝒞 d₀ d')) (G : MvPolynomial κ ℤ) :
    ((aeval q G).map (mvPolynomialWittVector_5 x)).eval ρ = aeval (fun v => ((q v).map (mvPolynomialWittVector_5 x)).eval ρ) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G₁ G₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X G v h => simp [h]

private theorem aevalIdentity_249 (c : Bool) (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (ρ : WittVector p S) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    ((aeval (frameInProof_15 c) G).map (mvPolynomialWittVector_5 x)).eval ρ = aeval (frameEval c x ρ) G :=
  aevalIdentity_358 x ρ _ G

private theorem monicNatDegree (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x inrInl_3))
    (ρ : WittVector p S)
    (hmonImpl : ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (mvPolynomialWittVector_5 x)).Monic)
    (hdegImpl : ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (mvPolynomialWittVector_5 x)).natDegree = d')
    (hd0Impl : 0 < d')
    (hρ : ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (mvPolynomialWittVector_5 x)).eval ρ = 0)
    (H : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d'))
    (hN : (aeval x (mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 true) d' H))).coeff 0 ≠ 0) :
    ((H.map (mvPolynomialWittVector_5 x)).eval ρ).coeff 0 ≠ 0 := by
  obtain ⟨U, -, hU⟩ := aevalEqWittVector x h₁ h₂ h₃ (matrixDet_4 (polynomialMvPolynomial_9 true) d' H)
  rw [hU, matrixDetIdentity _ _ _ (monicPolynomial true)] at hN
  obtain ⟨k, hk⟩ := evalDvdMatrixDet _ (H.map (mvPolynomialWittVector_5 x)) hmonImpl hdegImpl hd0Impl ρ hρ
  rw [hk, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero] at hN
  exact left_ne_zero_of_mul (right_ne_zero_of_mul hN)

private theorem monicNatDegree_2 (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x inrInl_3))
    (ρ : WittVector p S)
    (hmonImpl : ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (mvPolynomialWittVector_5 x)).Monic)
    (hdegImpl : ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (mvPolynomialWittVector_5 x)).natDegree = d')
    (hd0Impl : 0 < d')
    (hρ : ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (mvPolynomialWittVector_5 x)).eval ρ = 0)
    (F : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d'))
    (hF : ∀ k, aeval x (mvPolynomialInProof_59 (mvPolynomialInProof_132 true F k)) = 0) :
    (F.map (mvPolynomialWittVector_5 x)).eval ρ = 0 := by
  rw [evalEqCoeff_13 _ _ hmonImpl hdegImpl hd0Impl ρ hρ]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨U, hU, hE⟩ := aevalEqWittVector x h₁ h₂ h₃ (mvPolynomialInProof_132 true F k)
  rw [hF k] at hE
  have h0 : mvPolynomialWittVector_5 x ((F %ₘ polynomialMvPolynomial_9 true).coeff k) = 0 := (hU.mul_right_eq_zero).mp hE.symm
  rw [← Polynomial.map_modByMonic _ (monicPolynomial true), Polynomial.coeff_map, h0, zero_mul]

end Roots

private theorem sumNeZero_7 {K ι : Type} [Field K] [Fintype ι] (p g : ℕ) [Fact p.Prime]
    [CharP K p] (B w Q : ι → K) (G : K) (hG : G ≠ 0) (hbz : ∑ f, B f * w f ^ g = G ^ g)
    (hPowEqMatrix : ∀ f f', w f' ^ (p * g) * Q f = w f ^ (p * g) * Q f') (f₀ : ι) (hf₀ : Q f₀ ≠ 0) :
    ∑ f, B f ^ p * Q f ≠ 0 := by
  intro hsum
  have key : (∑ f, B f ^ p * Q f) * w f₀ ^ (p * g) = (G ^ g) ^ p * Q f₀ := by
    rw [← hbz, sum_pow_char, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [mul_assoc, mul_comm (Q f), hPowEqMatrix f f₀]
    ring
  rw [hsum, zero_mul] at key
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hG)) hf₀ key.symm

theorem hunitHsplit_2 : ConePrimeCondition_7 := by
  intro 𝒞 d₀ d' g e b a a' a₀ α
  refine ⟨0, fun p _ _ _ P hP R hR x ρ hAevalIdentity_6 hunit hsplit hP0 => ?_⟩
  classical
  have hu := isUnit_iff_ne_zero.mp hunit
  simp only [mvPolynomialInProof_94, map_mul, Fintype.prod_bool, aeval_X, WittVector.mul_coeff_zero,
    mul_ne_zero_iff] at hu
  obtain ⟨⟨⟨⟨⟨⟨hMulInverseCancel, h_df⟩, hMulInverseCancel_2⟩, ⟨⟨_, hA⟩, hG⟩, _⟩, hNa⟩, hArithmeticIdentity_2⟩, _⟩ := hu
  have hu₁ : IsUnit (x (den true)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hMulInverseCancel
  have hu₂ : IsUnit (x (den false)) := WittVector.isUnit_of_coeff_zero_ne_zero _ h_df
  have hu₃ : IsUnit (x inrInl_3) := WittVector.isUnit_of_coeff_zero_ne_zero _ hMulInverseCancel_2
  have hAevalIdentity_7 : ∀ i, aeval x (mvPolynomialInProof_59 (mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true i))
      = 0 := fun i => hAevalIdentity_6 (Sum.inl (true, i))
  obtain ⟨-, -, hMonoIdentity_6⟩ := hR
  rw [hMonoIdentity_6 (ResidueGeometry.PrimeFieldClosure p) x ρ hAevalIdentity_7 (isUnit_iff_ne_zero.mpr hMulInverseCancel) hsplit]
  have hmonImpl : ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (mvPolynomialWittVector_5 x)).Monic := by
    rw [hsplit]
    exact Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  have hdegImpl : ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (mvPolynomialWittVector_5 x)).natDegree = d' := by
    rw [hsplit, Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _]
    simp
  have oneLeExpExp : ∀ σ, ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (mvPolynomialWittVector_5 x)).eval (ρ σ)
      = 0 := fun σ => by
    rw [hsplit, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  refine mul_ne_zero (pow_ne_zero _ hMulInverseCancel) (Finset.prod_ne_zero_iff.mpr fun σ _ => ?_)
  have hd0Impl : 0 < d' := Fin.pos σ
  have nz := fun H hN => monicNatDegree x hu₁ hu₂ hu₃ (ρ σ) hmonImpl hdegImpl hd0Impl (oneLeExpExp σ) H hN
  have evalIff_4 := fun F hF => monicNatDegree_2 x hu₁ hu₂ hu₃ (ρ σ) hmonImpl hdegImpl hd0Impl (oneLeExpExp σ) F hF
  have hArithmeticActionMemA_2 := nz _ hA
  rw [Polynomial.map_comp, Polynomial.eval_comp] at hArithmeticActionMemA_2
  have hInlDistinct_3 : (frameEval true x (ρ σ) (Sum.inl a₀)).coeff 0 ≠ 0 := nz _ hNa
  have hrel : ∀ G ∈ 𝒞.mvPolynomialInProof_167, aeval (frameEval true x (ρ σ)) G = 0 := fun G hG => by
    have := evalIff_4 _ fun k => hAevalIdentity_6 (Sum.inl (true, Sum.inr (Sum.inl (⟨G, hG⟩, k))))
    rwa [aevalIdentity_249] at this
  have hptImpl : 𝒞.IsPointInProof (frameEval true x (ρ σ)) := by
    refine ⟨fun G hG => ?_, α, isUnit_iff_ne_zero.mpr ?_⟩
    · have hspanImpl : Ideal.span (𝒞.mvPolynomialInProof_167 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
        Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
      have hle : Ideal.span (𝒞.mvPolynomialInProof_167 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
          RingHom.ker (aeval (frameEval true x (ρ σ))) :=
        Ideal.span_le.mpr fun G' hG' => RingHom.mem_ker.mpr (hrel G' hG')
      exact RingHom.mem_ker.mp (hle (by rw [hspanImpl]; exact hG))
    · have := nz _ hArithmeticIdentity_2
      rwa [aevalIdentity_249] at this
  have hbz := evalIff_4 _ fun k => hAevalIdentity_6 (Sum.inl (true, Sum.inr (Sum.inr k)))
  simp only [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    aevalIdentity_249] at hbz
  have hWittVectorIdentity_16 := congrArg WittVector.constantCoeff hbz
  simp only [map_sub, map_sum, map_mul, map_pow, map_zero, sub_eq_zero] at hWittVectorIdentity_16
  have hG₀ := nz _ hG
  obtain ⟨f₀, hf₀⟩ := hP0 σ
  have hPowEqMatrix := (hP.2 (ResidueGeometry.PrimeFieldClosure p) (frameEval true x (ρ σ)) hptImpl).1
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hArithmeticActionMemA_2) (pow_ne_zero _ ?_)) (pow_ne_zero _ hInlDistinct_3)
  exact sumNeZero_7 p g _
    (fun f => (aeval (frameEval true x (ρ σ)) (𝒞.W f)).coeff 0) _ _ hG₀ hWittVectorIdentity_16 hPowEqMatrix f₀ hf₀

end Arithmetic.AbelianHeights
