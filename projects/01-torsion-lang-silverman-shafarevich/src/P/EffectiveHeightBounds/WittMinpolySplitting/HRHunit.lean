module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition
public import P.EffectiveHeightBounds.WittMinpolySplitting.PolynomialMvPolynomial
public import P.EffectiveHeightBounds.WittMinpolySplitting.HrootsHunit
public import P.EffectiveHeightBounds.WittMinpolySplitting.Coeff

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials depthInProof CoeffTruncateFunNthMulCoeffTheory

section Main

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem evalIdentity_223 (x : Pt p (depthInProof 𝒞 d₀ d') S) (ρ : WittVector p S)
    (q r : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d')) :
    polynomialMvPolynomial_30 x ρ (q.comp r) = (q.map (mvPolynomialWittVector_5 x)).eval (polynomialMvPolynomial_30 x ρ r) := by
  simp [polynomialMvPolynomial_30, Polynomial.map_comp, Polynomial.eval_comp]

private theorem aevalIdentity_241 (x : Pt p (depthInProof 𝒞 d₀ d') S) (ρ : WittVector p S)
    (f : 𝒞.θ ⊕ 𝒞.η → Polynomial (mvPolynomialInProof_47 𝒞 d₀ d'))
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    polynomialMvPolynomial_30 x ρ (aeval f G) = aeval (fun v => polynomialMvPolynomial_30 x ρ (f v)) G := by
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add G H hG hH => simp [hG, hH]
  | mul_X G v hG => simp [hG]

private theorem aevalIdentity_304 (x : Pt p (depthInProof 𝒞 d₀ d') S) (c : Bool)
    (ρ : WittVector p S) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    polynomialMvPolynomial_30 x ρ (aeval (frameInProof_15 c) G) = aeval (frameEval c x ρ) G :=
  aevalIdentity_241 x ρ _ G

private theorem powerSeriesIdentity (q : Polynomial (WittVector p S)) (r : WittVector p S) :
    (q.eval r).coeff 0 = (q.map WittVector.constantCoeff).eval (r.coeff 0) := by
  rw [← WittVector.constantCoeff_apply, ← WittVector.constantCoeff_apply, Polynomial.eval_map,
    ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id]

private theorem evalPolynomial (x : Pt p (depthInProof 𝒞 d₀ d') S) (c : Bool)
    (ρ : Fin d' → WittVector p S)
    (hρ : ∀ h : Polynomial (WittVector p S),
      matrixDet_4 ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)) d' h =
        ∏ σ, h.eval (ρ σ))
    (h : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d')) :
    (mvPolynomialWittVector_5 x (matrixDet_4 (polynomialMvPolynomial_9 c) d' h)).coeff 0 = ∏ σ, (polynomialMvPolynomial_30 x (ρ σ) h).coeff 0 := by
  rw [matrixDetIdentity _ (monicPolynomial c), hρ, ← WittVector.constantCoeff_apply, map_prod]
  rfl

private theorem valueEqZero_624 (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x inrInl_3)) (E : mvPolynomialInProof_47 𝒞 d₀ d')
    (hE : aeval x (mvPolynomialInProof_59 E) = 0) : mvPolynomialWittVector_5 x E = 0 := by
  obtain ⟨u, hu, he⟩ := aevalEqWittVector x h₁ h₂ h₃ E
  rw [he] at hE
  exact hu.mul_right_eq_zero.1 hE

private theorem coeffNeZero_13 (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (h₁ : IsUnit (x (den true))) (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x inrInl_3))
    (E : mvPolynomialInProof_47 𝒞 d₀ d') (hE : (aeval x (mvPolynomialInProof_59 E)).coeff 0 ≠ 0) :
    (mvPolynomialWittVector_5 x E).coeff 0 ≠ 0 := by
  obtain ⟨u, -, he⟩ := aevalEqWittVector x h₁ h₂ h₃ E
  rw [he, WittVector.mul_coeff_zero] at hE
  exact right_ne_zero_of_mul hE

private theorem coeffIdentity_8 [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (l : depthInProof 𝒞 d₀ d') :
    ev (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d') x (grpOver p _ _ (X l)) = (x l).coeff 0 ^ p := by
  have hu : (aevalIdentity p (depthInProof_3 𝒞 d₀ d') (ResidueGeometry.PrimeFieldClosure p) l).coeff 0 =
      X ⟨(l, 0), by simp [depthInProof_3]⟩ := by
    simp [aevalIdentity, depthInProof_3]
  have hx : ev (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d') x (X ⟨(l, 0), by simp [depthInProof_3]⟩) =
      (x l).coeff 0 :=
    MvPolynomial.aeval_X _ _
  rw [grpOver, MvPolynomial.aeval_X, hu, map_pow, hx]
  simp [depthInProof_3]

private theorem denIdentity_11 (x : Pt p (depthInProof 𝒞 d₀ d') S) (c : Bool) :
    mvPolynomialWittVector_5 x (X (den c)) = x (den c) := by
  cases c <;> simp [mvPolynomialWittVector_5, wittVector_21, den, inlInr_7, inrInl_4]

private theorem coeffDen {S : Type} [Field S] (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hunit :
      IsUnit ((aeval x (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0)) :
    (x (den true)).coeff 0 ≠ 0 ∧ (x (den false)).coeff 0 ≠ 0 ∧
    (x inrInl_3).coeff 0 ≠ 0 ∧
    (∀ c, (aeval x (mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 c) d'
      ((Polynomial.derivative (polynomialMvPolynomial_18 c)).comp (polynomialMvPolynomial_15 c))))).coeff 0 ≠ 0) ∧
    (∀ c, (aeval x (mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 c) d' (polynomialMvPolynomial_27 c)))).coeff 0 ≠ 0) ∧
    (aeval x (mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 true) d'
      (aeval (frameInProof_15 true) (𝒞.Δ α))))).coeff 0 ≠ 0 ∧
    (aeval x (mvPolynomialInProof_59 mvPolynomialInProof_258)).coeff 0 ≠ 0 := by
  have h := hunit.ne_zero
  rw [← WittVector.constantCoeff_apply] at h
  simp only [mvPolynomialInProof_94, map_mul, Fintype.prod_bool, aeval_X, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, ⟨⟨⟨-, hDt⟩, evalRingHomInProof_6⟩, ⟨⟨-, hDf⟩, hGf⟩⟩⟩, -⟩, hΔ⟩, hN⟩ := h
  rw [WittVector.constantCoeff_apply] at h₁ h₂ h₃ hDt evalRingHomInProof_6 hDf hGf hΔ hN
  exact ⟨h₁, h₂, h₃, fun c => by cases c; exacts [hDf, hDt],
    fun c => by cases c; exacts [hGf, evalRingHomInProof_6], hΔ, hN⟩

private theorem polynomialIdentity_61 [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth) (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (ρ : WittVector p S) :
    arithmeticAbelianHeights_14 g a b a₀ c P x ρ =
      (polynomialMvPolynomial_30 x ρ ((Polynomial.derivative (polynomialMvPolynomial_18 c)).comp (polynomialMvPolynomial_15 c))).coeff 0 ^ (p * g * a) *
        (∑ f, (polynomialMvPolynomial_30 x ρ (polynomialMvPolynomial_20 c f)).coeff 0 ^ p *
          ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth (frameEval c x ρ) (P f)) ^ a *
        ((frameEval c x ρ (Sum.inl a₀)).coeff 0) ^ (p - a * b) := by
  rw [arithmeticAbelianHeights_14, evalIdentity_223]
  rfl

private theorem wittVectorEval_5 (x : Pt p (depthInProof 𝒞 d₀ d') S) (g : ℕ) (c : Bool)
    (hclImpl : ∀ i, mvPolynomialWittVector_5 x (mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0)
    (r : WittVector p S)
    (hr : ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)).eval r = 0) :
    ∑ f, polynomialMvPolynomial_30 x r (polynomialMvPolynomial_20 c f) * aeval (frameEval c x r) (𝒞.W f) ^ g =
      polynomialMvPolynomial_30 x r (polynomialMvPolynomial_27 c) ^ g := by
  have h := valueEqZero_337 x c _ r (fun k => hclImpl (Sum.inr (Sum.inr k))) hr
  rw [map_sub, map_sum, map_pow, sub_eq_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, map_pow, aevalIdentity_304]

private theorem weightEqPow_2 {K : Type*} [Field K] {p a b g e k₁ wp weightInProof : ℕ}
    (hab : a * b ≤ p) (hw : a * e + 1 + weightInProof = a * g * k₁ + wp) (D D' G G' μ Y T T' : K) (hμ : μ ≠ 0)
    (h : T' * G ^ (p * g) * μ ^ (p * g * k₁) = T * G' ^ (p * g) * μ ^ (p * e + b)) :
    D' ^ (p * g * a) * T' ^ a * (μ * Y) ^ (p - a * b) * ((D * G) ^ (g * a)) ^ p * (μ ^ weightInProof) ^ p =
      D ^ (p * g * a) * T ^ a * Y ^ (p - a * b) * ((D' * G') ^ (g * a)) ^ p * (μ ^ wp) ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = a * b + q := ⟨p - a * b, by omega⟩
  have hq : a * b + q - a * b = q := by omega
  rw [hq]
  have h' : (T' * G ^ ((a * b + q) * g) * μ ^ ((a * b + q) * g * k₁)) ^ a =
      (T * G' ^ ((a * b + q) * g) * μ ^ ((a * b + q) * e + b)) ^ a := by rw [h]
  apply mul_right_cancel₀ (pow_ne_zero ((a * b + q) * g * k₁ * a) hμ)
  have E : (μ ^ wp) ^ (a * b + q) * μ ^ ((a * b + q) * g * k₁ * a) =
      μ ^ ((a * b + q) * (a * e + 1 + weightInProof)) := by
    rw [← pow_mul, ← pow_add, hw]
    congr 1
    ring
  linear_combination (D' ^ ((a * b + q) * g * a) * D ^ ((a * b + q) * g * a) * Y ^ q *
      μ ^ (q + weightInProof * (a * b + q))) * h' -
    (D ^ ((a * b + q) * g * a) * T ^ a * Y ^ q * ((D' * G') ^ (g * a)) ^ (a * b + q)) * E

end Main

private theorem depIdentity_79 {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {S T : Type}
    [CommRing S] [CommRing T] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] [Algebra (ResidueGeometry.PrimeFieldClosure p) T]
    (φ : S →ₐ[ResidueGeometry.PrimeFieldClosure p] T) (x : Pt p ι S) (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep) :
    ev (ResidueGeometry.PrimeFieldClosure p) dep (fun l => WittVector.map (φ : S →+* T) (x l)) Q =
      φ (ev (ResidueGeometry.PrimeFieldClosure p) dep x Q) := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

private theorem aevalEqWittVector_3 {p : ℕ} [Fact p.Prime] {ι : Type} {S T : Type} [CommRing S]
    [CommRing T] (φ : S →+* T) (x : ι → WittVector p S) (E : MvPolynomial ι ℤ) :
    aeval (fun l => WittVector.map φ (x l)) E = WittVector.map φ (aeval x E) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem hunitIsUnit_2 (hsplit : ConePrimeCondition) {𝒞 : Cone}
    {d₀ d' g e b a a' : ℕ}
    {a₀ : 𝒞.θ} {α : 𝒞.A} {p : ℕ} [Fact p.Prime] (hab : a * b ≤ p)
    {P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth} (hP : 𝒞.IsWeightedHomogeneousExpBound p g e b P)
    {R R' : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d')}
    (hR : SubmoduleDepVarsCondition p g a b a' a₀ true P R) (hR' : SubmoduleDepVarsCondition p g a b a' a₀ false P R')
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S]
    (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (hAevalIdentity_6 : ∀ i, aeval x (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (hunit :
      IsUnit ((aeval x (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0)) :
    ev (ResidueGeometry.PrimeFieldClosure p) _ x (grpOver p _ _ (X (surjectiveIffValuation 1)) * R) =
      ev (ResidueGeometry.PrimeFieldClosure p) _ x (grpOver p _ _ (X (surjectiveIffValuation 0)) * R') := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
  obtain ⟨hn₁, hn₂, hn₃, hD, hG, hΔ, hN⟩ := coeffDen x a₀ α hunit
  have hu₁ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₁
  have hu₂ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₂
  have hu₃ := WittVector.isUnit_of_coeff_zero_ne_zero _ hn₃
  have hMap_294 :
      ∀ c i, mvPolynomialWittVector_5 x (mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0 :=
    fun c i => valueEqZero_624 x hu₁ hu₂ hu₃ _ (hAevalIdentity_6 (Sum.inl (c, i)))
  have hPowIdentity_9 :
      ∀ i, mvPolynomialWittVector_5 x (mvPolynomialInProof_236 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') i) = 0 :=
    fun i => valueEqZero_624 x hu₁ hu₂ hu₃ _ (hAevalIdentity_6 (Sum.inr (Sum.inl i)))
  have hOverBound :
      x (surjectiveIffValuation 0) * mvPolynomialWittVector_5 x (mvPolynomialInProof_240 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') =
        x (surjectiveIffValuation 1) *
          mvPolynomialWittVector_5 x (mvPolynomialInProof_250 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') := by
    obtain ⟨u, hu, h₁, h₂⟩ := isUnitEqAeval x hu₁ hu₂ hu₃
      (mvPolynomialInProof_240 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') (mvPolynomialInProof_250 g e a a')
    have h := hAevalIdentity_6 (Sum.inr (Sum.inr 0))
    simp only [mvPolynomialInProof_146, mvPolynomialInProof_149, map_sub, map_mul, aeval_X, h₁, h₂] at h
    apply hu.mul_left_cancel
    linear_combination h
  obtain ⟨ρ, hc, hinj, hnorm⟩ := hsplit 𝒞 d₀ d' a₀ α true p S x hunit
  obtain ⟨ρ', hc', -, hIdealIdentity_12⟩ := hsplit 𝒞 d₀ d' a₀ α false p S x hunit
  have oneLeExpExp : ∀ σ,
      ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (mvPolynomialWittVector_5 x)).eval (ρ σ) =
        0 := by
    intro σ
    rw [hc, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  set hMap_300 : Fin d' → WittVector p S := fun σ => polynomialMvPolynomial_30 x (ρ σ) polynomialMvPolynomial_38
  set lam : Fin d' → WittVector p S := fun σ => polynomialMvPolynomial_30 x (ρ σ) polynomialMvPolynomial_39
  have hConstantCoeffApply : ∀ σ,
      ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (mvPolynomialWittVector_5 x)).eval (hMap_300 σ) =
        0 := by
    intro σ
    have h := valueEqZero_337 x true _ (ρ σ) (fun k => hPowIdentity_9 (Sum.inl k)) (oneLeExpExp σ)
    rwa [evalIdentity_223] at h
  have hinv : ∀ σ,
      ((polynomialMvPolynomial_42 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')).map (mvPolynomialWittVector_5 x)).eval (hMap_300 σ) =
        ρ σ := by
    intro σ
    have h := valueEqZero_337 x true _ (ρ σ) (fun k => hPowIdentity_9 (Sum.inr (Sum.inl k))) (oneLeExpExp σ)
    rw [map_sub, evalIdentity_223, sub_eq_zero] at h
    rw [h]
    simp [polynomialMvPolynomial_30]
  have hptImpl : ∀ σ, frameEval false x (hMap_300 σ) =
      fun v => lam σ ^ 𝒞.expBound v * frameEval true x (ρ σ) v := by
    intro σ
    funext v
    have h := valueEqZero_337 x true _ (ρ σ) (fun k => hPowIdentity_9 (Sum.inr (Sum.inr (v, k)))) (oneLeExpExp σ)
    rw [map_sub, evalIdentity_223, map_mul, map_pow, sub_eq_zero] at h
    exact h
  have hinjImpl : Function.Injective fun σ => (hMap_300 σ).coeff 0 := by
    intro σ τ hστ
    apply hinj
    simp only at hστ ⊢
    rw [← hinv σ, ← hinv τ, powerSeriesIdentity, powerSeriesIdentity, hστ]
  have hInjectiveEqHinj : Function.Injective hMap_300 := fun σ τ h => hinjImpl (by simp only [h])
  have hms := multisetIdentity_2 ρ' hMap_300 hInjectiveEqHinj (fun σ => by rw [← hc']; exact hConstantCoeffApply σ)
  have hprodImpl : ∀ {M : Type} [CommMonoid M] (F : WittVector p S → M),
      ∏ τ, F (ρ' τ) = ∏ σ, F (hMap_300 σ) := by
    intro M _ F
    rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod,
      show (Finset.univ.val.map fun τ => F (ρ' τ)) = (Finset.univ.val.map ρ').map F from
        (Multiset.map_map F ρ' _).symm, hms, Multiset.map_map]
    rfl
  have hcSImpl : (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (mvPolynomialWittVector_5 x) =
      ∏ σ, (Polynomial.X - Polynomial.C (hMap_300 σ)) := by
    rw [hc']
    exact hprodImpl fun r => Polynomial.X - Polynomial.C r
  have hPolynomialWittVector : ∀ h : Polynomial (WittVector p S),
      matrixDet_4 ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false).map (mvPolynomialWittVector_5 x)) d' h =
        ∏ σ, h.eval (hMap_300 σ) := fun h => by
    rw [hIdealIdentity_12 h]
    exact hprodImpl fun r => h.eval r
  have hroots : ∀ (c : Bool) (r : Fin d' → WittVector p S),
      (∀ h : Polynomial (WittVector p S),
        matrixDet_4 ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)) d' h =
          ∏ σ, h.eval (r σ)) →
      ∀ (E : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d')),
        (aeval x (mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 c) d' E))).coeff 0 ≠ 0 →
        ∀ σ, (polynomialMvPolynomial_30 x (r σ) E).coeff 0 ≠ 0 := by
    intro c r hr E hE σ
    have h := coeffNeZero_13 x hu₁ hu₂ hu₃ _ hE
    rw [evalPolynomial x c r hr] at h
    exact Finset.prod_ne_zero_iff.mp h σ (Finset.mem_univ σ)
  have hμ : ∀ σ, (lam σ).coeff 0 ≠ 0 := hroots true ρ hnorm _ hN
  have hLe_48 : ∀ σ, (polynomialMvPolynomial_30 x (ρ σ) (polynomialMvPolynomial_27 true)).coeff 0 ≠ 0 :=
    hroots true ρ hnorm _ (hG true)
  have hMvPolynomialEqZero : ∀ σ, (polynomialMvPolynomial_30 x (hMap_300 σ) (polynomialMvPolynomial_27 false)).coeff 0 ≠ 0 :=
    hroots false hMap_300 hPolynomialWittVector _ (hG false)
  have hDs : ∀ σ, (polynomialMvPolynomial_30 x (hMap_300 σ)
      ((Polynomial.derivative (polynomialMvPolynomial_18 false)).comp (polynomialMvPolynomial_15 false))).coeff 0 ≠ 0 :=
    hroots false hMap_300 hPolynomialWittVector _ (hD false)
  have hspanImpl : Submodule.span _ (𝒞.mvPolynomialInProof_167 : Set _) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  have hy : ∀ σ, 𝒞.IsPointInProof (frameEval true x (ρ σ)) := by
    intro σ
    refine ⟨fun G hIMembership => ?_, α, ?_⟩
    · have hle : 𝒞.I ≤ RingHom.ker (aeval (frameEval true x (ρ σ))).toRingHom := by
        rw [← hspanImpl]
        refine Submodule.span_le.mpr fun G hG => ?_
        have h := valueEqZero_337 x true _ (ρ σ)
          (fun k => hMap_294 true (Sum.inr (Sum.inl (⟨G, hG⟩, k)))) (oneLeExpExp σ)
        rw [aevalIdentity_304] at h
        exact RingHom.mem_ker.mpr h
      exact RingHom.mem_ker.mp (hle hIMembership)
    · have h := hroots true ρ hnorm _ hΔ σ
      rw [aevalIdentity_304] at h
      exact Ne.isUnit h
  have hw : a * e + 1 + (-(depthInProof_4 (𝒞 := 𝒞) g e a)).toNat =
      a * g * 𝒞.k₁ + (depthInProof_4 (𝒞 := 𝒞) g e a).toNat := by
    have h1 := Int.toNat_sub_toNat_neg (depthInProof_4 (𝒞 := 𝒞) g e a)
    have h2 : depthInProof_4 (𝒞 := 𝒞) g e a = a * ((e : ℤ) - g * 𝒞.k₁) + 1 := rfl
    zify
    linear_combination -h1 - h2
  have hw1 : 𝒞.expBound (Sum.inl a₀) = 1 := rfl
  have hstar : ∀ σ, arithmeticAbelianHeights_14 g a b a₀ false P x (hMap_300 σ) *
      (((polynomialMvPolynomial_30 x (ρ σ) ((Polynomial.derivative (polynomialMvPolynomial_18 true)).comp
        (polynomialMvPolynomial_15 true))).coeff 0 *
        (polynomialMvPolynomial_30 x (ρ σ) (polynomialMvPolynomial_27 true)).coeff 0) ^ (g * a)) ^ p *
      ((lam σ).coeff 0 ^ (-(depthInProof_4 (𝒞 := 𝒞) g e a)).toNat) ^ p =
      arithmeticAbelianHeights_14 g a b a₀ true P x (ρ σ) *
      (((polynomialMvPolynomial_30 x (hMap_300 σ) ((Polynomial.derivative (polynomialMvPolynomial_18 false)).comp
        (polynomialMvPolynomial_15 false))).coeff 0 *
        (polynomialMvPolynomial_30 x (hMap_300 σ) (polynomialMvPolynomial_27 false)).coeff 0) ^ (g * a)) ^ p *
      ((lam σ).coeff 0 ^ (depthInProof_4 (𝒞 := 𝒞) g e a).toNat) ^ p := by
    intro σ
    have hs := coeffIdentity_110 hP (frameEval true x (ρ σ)) (hy σ) (lam σ) (hμ σ)
      (fun f => polynomialMvPolynomial_30 x (ρ σ) (polynomialMvPolynomial_20 true f))
      (fun f => polynomialMvPolynomial_30 x (hMap_300 σ) (polynomialMvPolynomial_20 false f))
      (polynomialMvPolynomial_30 x (ρ σ) (polynomialMvPolynomial_27 true)) (polynomialMvPolynomial_30 x (hMap_300 σ) (polynomialMvPolynomial_27 false)) (hLe_48 σ)
      (wittVectorEval_5 x g true (hMap_294 true) (ρ σ) (oneLeExpExp σ))
      (by rw [← hptImpl σ]; exact wittVectorEval_5 x g false (hMap_294 false) (hMap_300 σ) (hConstantCoeffApply σ))
    rw [polynomialIdentity_61, polynomialIdentity_61, hptImpl σ]
    simp only [hw1, pow_one, WittVector.mul_coeff_zero]
    exact weightEqPow_2 hab hw _ _ _ _ _ _ _ _ (hμ σ) hs
  have hNF : ∀ (c : Bool) (r : Fin d' → WittVector p S),
      (∀ h : Polynomial (WittVector p S),
        matrixDet_4 ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)) d' h =
          ∏ σ, h.eval (r σ)) →
      (mvPolynomialWittVector_5 x (mvPolynomialInProof_298 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g a c)).coeff 0 =
        ∏ σ, ((polynomialMvPolynomial_30 x (r σ) ((Polynomial.derivative (polynomialMvPolynomial_18 c)).comp
          (polynomialMvPolynomial_15 c))).coeff 0 *
          (polynomialMvPolynomial_30 x (r σ) (polynomialMvPolynomial_27 c)).coeff 0) ^ (g * a) := by
    intro c r hr
    rw [mvPolynomialInProof_298, evalPolynomial x c r hr]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp only [map_pow, map_mul, ← WittVector.constantCoeff_apply]
  have hL : (mvPolynomialWittVector_5 x (mvPolynomialInProof_258 (𝒞 := 𝒞) (d₀ := d₀) (d' := d'))).coeff 0 =
      ∏ σ, (lam σ).coeff 0 := evalPolynomial x true ρ hnorm _
  have hquotInProof_2 :
      (mvPolynomialWittVector_5 x (mvPolynomialInProof_250 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')).coeff 0 =
      (x (den true)).coeff 0 ^ a' *
        (∏ σ, ((polynomialMvPolynomial_30 x (ρ σ) ((Polynomial.derivative (polynomialMvPolynomial_18 true)).comp
          (polynomialMvPolynomial_15 true))).coeff 0 * (polynomialMvPolynomial_30 x (ρ σ) (polynomialMvPolynomial_27 true)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (-(depthInProof_4 (𝒞 := 𝒞) g e a)).toNat := by
    rw [← hL, ← hNF true ρ hnorm, ← denIdentity_11 x true]
    simp only [mvPolynomialInProof_250, map_mul, map_pow, ← WittVector.constantCoeff_apply]
  have existsMemOfMeasureNeZeroOfAe :
      (mvPolynomialWittVector_5 x (mvPolynomialInProof_240 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')).coeff 0 =
      (x (den false)).coeff 0 ^ a' *
        (∏ σ, ((polynomialMvPolynomial_30 x (hMap_300 σ) ((Polynomial.derivative (polynomialMvPolynomial_18 false)).comp
          (polynomialMvPolynomial_15 false))).coeff 0 *
            (polynomialMvPolynomial_30 x (hMap_300 σ) (polynomialMvPolynomial_27 false)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (depthInProof_4 (𝒞 := 𝒞) g e a).toNat := by
    rw [← hL, ← hNF false hMap_300 hPolynomialWittVector, ← denIdentity_11 x false]
    simp only [mvPolynomialInProof_240, map_mul, map_pow, ← WittVector.constantCoeff_apply]
  have hplImpl := congrArg (fun w : WittVector p S => w.coeff 0 ^ p) hOverBound
  simp only [WittVector.mul_coeff_zero, hquotInProof_2, existsMemOfMeasureNeZeroOfAe] at hplImpl
  have hkeyImpl : (∏ σ, arithmeticAbelianHeights_14 g a b a₀ false P x (hMap_300 σ)) *
      (∏ σ, ((polynomialMvPolynomial_30 x (ρ σ) ((Polynomial.derivative (polynomialMvPolynomial_18 true)).comp
        (polynomialMvPolynomial_15 true))).coeff 0 *
          (polynomialMvPolynomial_30 x (ρ σ) (polynomialMvPolynomial_27 true)).coeff 0) ^ (g * a)) ^ p *
      ((∏ σ, (lam σ).coeff 0) ^ (-(depthInProof_4 (𝒞 := 𝒞) g e a)).toNat) ^ p =
      (∏ σ, arithmeticAbelianHeights_14 g a b a₀ true P x (ρ σ)) *
      (∏ σ, ((polynomialMvPolynomial_30 x (hMap_300 σ) ((Polynomial.derivative (polynomialMvPolynomial_18 false)).comp
        (polynomialMvPolynomial_15 false))).coeff 0 *
          (polynomialMvPolynomial_30 x (hMap_300 σ) (polynomialMvPolynomial_27 false)).coeff 0) ^ (g * a)) ^ p *
      ((∏ σ, (lam σ).coeff 0) ^ (depthInProof_4 (𝒞 := 𝒞) g e a).toNat) ^ p := by
    simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun σ _ => hstar σ
  rw [map_mul, map_mul, coeffIdentity_8, coeffIdentity_8,
    hR.2.2 S x ρ (fun i => hAevalIdentity_6 (Sum.inl (true, i))) (Ne.isUnit hn₁) hc,
    hR'.2.2 S x hMap_300 (fun i => hAevalIdentity_6 (Sum.inl (false, i))) (Ne.isUnit hn₂) hcSImpl]
  have hDenCoeff : ((x (den false)).coeff 0 ^ a' *
        (∏ σ, ((polynomialMvPolynomial_30 x (hMap_300 σ) ((Polynomial.derivative (polynomialMvPolynomial_18 false)).comp
          (polynomialMvPolynomial_15 false))).coeff 0 *
            (polynomialMvPolynomial_30 x (hMap_300 σ) (polynomialMvPolynomial_27 false)).coeff 0) ^ (g * a)) *
        (∏ σ, (lam σ).coeff 0) ^ (depthInProof_4 (𝒞 := 𝒞) g e a).toNat) ^ p ≠ 0 := by
    refine pow_ne_zero _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn₂) ?_) ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ (mul_ne_zero (hDs σ) (hMvPolynomialEqZero σ))
    · exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun σ _ => hμ σ)
  apply mul_right_cancel₀ hDenCoeff
  linear_combination (-((x (surjectiveIffValuation 1)).coeff 0 ^ p * (x (den true)).coeff 0 ^ (p * a') *
      (x (den false)).coeff 0 ^ (p * a'))) * hkeyImpl -
    ((x (den false)).coeff 0 ^ (p * a') * ∏ σ, arithmeticAbelianHeights_14 g a b a₀ false P x (hMap_300 σ)) * hplImpl

public theorem hRHunit : ConePrimeCondition_5 := by
  intro 𝒞 d₀ d' g e b a a' a₀ α p _ hab P hP R R' hR hR' S _ _ x hAevalIdentity_6 hunit
  let φ : S →ₐ[ResidueGeometry.PrimeFieldClosure p] AlgebraicClosure S :=
    IsScalarTower.toAlgHom (ResidueGeometry.PrimeFieldClosure p) S (AlgebraicClosure S)
  have hφ : Function.Injective φ := φ.toRingHom.injective
  have key := hunitIsUnit_2 (hrootsHunit_2 coeffInProof_24) hab hP hR
    hR' (AlgebraicClosure S)
    (fun l => WittVector.map (φ : S →+* AlgebraicClosure S) (x l))
    (fun i => by rw [aevalEqWittVector_3, hAevalIdentity_6 i, map_zero])
    (by rw [aevalEqWittVector_3, WittVector.map_coeff]; exact hunit.map φ)
  rw [depIdentity_79, depIdentity_79] at key
  exact hφ key

end Arithmetic.AbelianHeights
