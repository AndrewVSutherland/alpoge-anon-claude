module
public import P.EffectiveHeightBounds.WittMinpolySplitting.DepthSplitting

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberField Height Module depthInProof

private def DependentEqnMvPolynomialDependent.dependentEqn_2 {ι : Type} [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι)
    (D : MvPolynomial ι ℤ) : DependentEqnMvPolynomialDependent ι where
  dependent := V.dependent
  eqn := V.eqn
  Δ := V.Δ * D
  hMatrixDivisibility := V.hMatrixDivisibility.mul_right D

private theorem arithmeticLeTotalDegree {ι : Type} (F : MvPolynomial ι ℤ) (z : ι → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ l, Arithmetic.intLogHeight (z l) ≤ B) :
    Arithmetic.intLogHeight (eval z F) ≤
      F.totalDegree * B + Real.log (1 + ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|) := by
  set E := Real.exp B with hBallIdentity_2
  have hE1 : 1 ≤ E := Real.one_le_exp hB
  have hEIdentity_2 : ∀ l, |((z l : ℤ) : ℝ)| ≤ E := by
    intro l
    have h := hz l
    unfold Arithmetic.intLogHeight at h
    have hpos : 0 < max 1 |((z l : ℤ) : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc |((z l : ℤ) : ℝ)| ≤ max 1 |((z l : ℤ) : ℝ)| := le_max_right _ _
      _ = Real.exp (Real.log (max 1 |((z l : ℤ) : ℝ)|)) := (Real.exp_log hpos).symm
      _ ≤ E := Real.exp_le_exp.mpr h
  set D := F.totalDegree
  set T := ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|
  have hmonImpl : ∀ m ∈ F.support, |∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| ≤ E ^ D := by
    intro m hm
    rw [Finset.abs_prod]
    calc ∏ i ∈ m.support, |((z i : ℤ) : ℝ) ^ m i| ≤ ∏ i ∈ m.support, E ^ m i := by
          gcongr with i
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hEIdentity_2 i) _
      _ = E ^ (m.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
      _ ≤ E ^ D := pow_le_pow_right₀ hE1 (le_totalDegree hm)
  have habs : |((eval z F : ℤ) : ℝ)| ≤ T * E ^ D := by
    rw [eval_eq]
    push_cast
    calc _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ) * ∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)| * E ^ D := Finset.sum_le_sum fun m hm => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hmonImpl m hm) (abs_nonneg _)
      _ = T * E ^ D := by rw [Finset.sum_mul]
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hWittVectorGt : 1 ≤ E ^ D := one_le_pow₀ hE1
  have hmax : max 1 |((eval z F : ℤ) : ℝ)| ≤ (1 + T) * E ^ D :=
    max_le (by nlinarith) (by nlinarith)
  unfold Arithmetic.intLogHeight
  calc Real.log (max 1 |((eval z F : ℤ) : ℝ)|) ≤ Real.log ((1 + T) * E ^ D) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = D * B + Real.log (1 + T) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, hBallIdentity_2, Real.log_exp]
        ring

private theorem mulMemDep {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} {F G : idealMvPowerSeries K dep} (hF : F ∈ submoduleDep p dep K ω γ) (hG : G ∈ submoduleDep p dep K ω γ') :
    F * G ∈ submoduleDep p dep K ω (γ + γ') := by
  classical
  rw [submoduleDep, mem_restrictSupport_iff] at hF hG ⊢
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul F G (Finset.mem_coe.mp hm))
  have h₁ : asIdealEqP p ω m₁ ≤ γ := hF (Finset.mem_coe.mpr hm₁)
  have h₂ : asIdealEqP p ω m₂ ≤ γ' := hG (Finset.mem_coe.mpr hm₂)
  change asIdealEqP p ω (m₁ + m₂) ≤ γ + γ'
  simp only [asIdealEqP, map_add] at h₁ h₂ ⊢
  exact add_le_add h₁ h₂

private theorem depBound {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') {F : idealMvPowerSeries K dep} (hF : F ∈ submoduleDep p dep K ω γ) : F ∈ submoduleDep p dep K ω γ' := by
  rw [submoduleDep, mem_restrictSupport_iff] at hF ⊢
  exact fun m hm => (show asIdealEqP p ω m ≤ γ from hF hm).trans h

private theorem aevalIdentityIdentity_52 {p : ℕ} {ι K : Type} [Field K] (l : ι) :
    ∃ v : elimInr (fun _ : ι => 2), v.1 = (l, 0) ∧
      (aevalIdentity p (fun _ : ι => 2) K l).coeff 0 = (X v : idealMvPowerSeries K fun _ : ι => 2) :=
  ⟨⟨(l, 0), by norm_num⟩, rfl, by simp [aevalIdentity, WittVector.coeff_mk]⟩

private theorem depMembership_4 {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (l : ι) :
    grpOver p (fun _ : ι => 2) K (X l) ∈ submoduleDep p (fun _ : ι => 2) K 1 1 := by
  obtain ⟨v, hvImpl, hu⟩ := aevalIdentityIdentity_52 (p := p) (K := K) l
  rw [grpOver, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, X_pow_eq_monomial, submoduleDep,
    mem_restrictSupport_iff]
  intro m hm
  have hm' := support_monomial_subset (Finset.mem_coe.mp hm)
  rw [Finset.mem_singleton] at hm'
  subst hm'
  change asIdealEqP p 1 _ ≤ 1
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [asIdealEqP, natDegreeBound, Pi.one_apply, one_mul, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp), hvImpl, nsmul_eq_mul]
  field_simp
  simp

private theorem fMemSubmoduleDep_2 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {c γ : ℝ} {T : ι → Prop} {F : idealMvPowerSeries K dep} (hF : F ∈ submoduleDep p dep K 1 γ)
    (hT : ∀ v ∈ F.vars, T v.1.1) (hω : ∀ l, T l → ω l = c) (hc : 0 ≤ c) :
    F ∈ submoduleDep p dep K ω (c * γ) := by
  rw [submoduleDep, mem_restrictSupport_iff] at hF ⊢
  intro m hm
  have h₁ : asIdealEqP p 1 m ≤ γ := hF hm
  have h₂ : asIdealEqP p ω m = c * asIdealEqP p 1 m := by
    simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hvImpl => ?_
    rw [hω _ (hT v ((mem_vars_iff_mem_support v).2 ⟨m, Finset.mem_coe.mp hm, hvImpl⟩))]
    simp only [Pi.one_apply]
    ring
  change asIdealEqP p ω m ≤ c * γ
  rw [h₂]
  exact mul_le_mul_of_nonneg_left h₁ hc

private theorem aevalEqEval_6 {p : ℕ} [Fact p.Prime] {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (wittVector_2 p K z) F = ((eval z F : ℤ) : WittVector p K) := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, wittVector_2]

private theorem wittVectorEqSubfield_2 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (n : ℤ) :
    (n : WittVector p K).coeff 0 = (n : K) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := K)) n

private theorem coeffIdentity_8 {p : ℕ} {ι S K : Type} [Field K] [CommRing S]
    [Algebra K S] (x : Pt p ι S) (l : ι) :
    ev K (fun _ : ι => 2) x (grpOver p (fun _ : ι => 2) K (X l)) = (x l).coeff 0 ^ p := by
  obtain ⟨v, hvImpl, hu⟩ := aevalIdentityIdentity_52 (p := p) (K := K) l
  rw [grpOver, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_pow, ev, aeval_X, hvImpl]

private theorem subfieldNeZero_6 {𝒞 : Cone} {g e b : ℕ} (hsecImpl : 𝒞.PrimeSubfieldCondition_3 g e b) (d : ℕ) :
    ∃ p₁ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d → Pt p (𝒞.θ ⊕ 𝒞.η) (ResidueGeometry.PrimeFieldClosure p), (∀ j, 𝒞.IsPointInProof (x j)) →
        ∃ P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsWeightedHomogeneousExpBound p g e b P ∧
          ∀ j, ∃ f, ev (ResidueGeometry.PrimeFieldClosure p) _ (x j) (P f) ≠ 0 := by
  obtain ⟨p₀, hp₀⟩ := hsecImpl d
  refine ⟨p₀, fun p _ hp x hx => ?_⟩
  obtain ⟨P, h₁, h₂, h₃⟩ := hp₀ p hp x hx
  exact ⟨P, ⟨h₁, h₃⟩, h₂⟩

private theorem isUnitAeval {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S]
    {F G : MvPolynomial ι ℤ} (hFG : F ∣ G) (y : Pt p ι S) (h : IsUnit ((aeval y G).coeff 0)) :
    IsUnit ((aeval y F).coeff 0) := by
  obtain ⟨H, rfl⟩ := hFG
  rw [map_mul, WittVector.mul_coeff_zero] at h
  exact isUnit_of_mul_isUnit_left h

private theorem idealSpan_34 {𝒞 : Cone} {d₀ d' g e b a a' k : ℕ} {a₀ : 𝒞.θ} {α : 𝒞.A}
    [DecidableEq (depthInProof 𝒞 d₀ d')] (V : DependentEqnMvPolynomialDependent (depthInProof 𝒞 d₀ d'))
    (hV : ∀ j, V.Δ * mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j ∈
      Ideal.span (Set.range V.eqn))
    (hsplit : ConePrimeCondition) (hpts : ConePrimeCondition_2) {p₁ p₂ p₃ p₄ : ℕ}
    (hp₁ : ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d' → Pt p (𝒞.θ ⊕ 𝒞.η) (ResidueGeometry.PrimeFieldClosure p), (∀ j, 𝒞.IsPointInProof (x j)) →
        ∃ P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsWeightedHomogeneousExpBound p g e b P ∧
          ∀ j, ∃ f, ev (ResidueGeometry.PrimeFieldClosure p) _ (x j) (P f) ≠ 0)
    (hp₂ : ∀ (p : ℕ) [Fact p.Prime], p₂ < p → a * b ≤ p →
      ∀ P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsWeightedHomogeneousExpBound p g e b P →
        ∀ c : Bool, ∃ R, SubmoduleDepVarsCondition (d₀ := d₀) (d' := d') p g a b a' a₀ c P R)
    (hp₃ : ∀ (p : ℕ) [Fact p.Prime], p₃ < p → a * b ≤ p →
      ∀ (P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth), 𝒞.IsWeightedHomogeneousExpBound p g e b P →
      ∀ R R' : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d'),
        SubmoduleDepVarsCondition p g a b a' a₀ true P R → SubmoduleDepVarsCondition p g a b a' a₀ false P R' →
        ∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (depthInProof 𝒞 d₀ d') S),
          (∀ i, aeval x (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
          IsUnit ((aeval x (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
          ev (ResidueGeometry.PrimeFieldClosure p) _ x (grpOver p _ _ (X (surjectiveIffValuation 1)) * R) =
            ev (ResidueGeometry.PrimeFieldClosure p) _ x (grpOver p _ _ (X (surjectiveIffValuation 0)) * R'))
    (hp₄ : ∀ (p : ℕ) [Fact p.Prime], p₄ < p → a * b ≤ p →
      ∀ (P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth), 𝒞.IsWeightedHomogeneousExpBound p g e b P →
      ∀ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d'), SubmoduleDepVarsCondition p g a b a' a₀ true P R →
      ∀ (x : Pt p (depthInProof 𝒞 d₀ d') (ResidueGeometry.PrimeFieldClosure p))
        (ρ : Fin d' → WittVector p (ResidueGeometry.PrimeFieldClosure p)),
        (∀ i, aeval x (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        (polynomialMvPolynomial_9 true).map (mvPolynomialWittVector_5 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
        (∀ σ, ∃ f, ev (ResidueGeometry.PrimeFieldClosure p) _ (frameEval true x (ρ σ)) (P f) ≠ 0) →
        ev (ResidueGeometry.PrimeFieldClosure p) _ x R ≠ 0)
    (ζ : depthInProof 𝒞 d₀ d' → ℤ)
    (hζ : ∀ i, eval ζ (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (τ : depthInProof 𝒞 d₀ d' → ℝ) (τ₀ : ℝ) (hτ : ∀ l, inlInProof_9 true l → τ l = τ₀) (isSymmInProof_32 : 0 ≤ τ₀)
    (hk₁ : p₁ ≤ k) (hk₂ : p₂ ≤ k) (hk₃ : p₃ ≤ k) (hk₄ : p₄ ≤ k) (hab : a * b ≤ k)
    (hka : a' + 2 ≤ k) (p : ℕ) [Fact p.Prime] (hkp : k < p)
    (hM : ¬ (p : ℤ) ∣ eval ζ (V.Δ * mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)) :
    ∃ P R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : depthInProof 𝒞 d₀ d' => 2),
      P ∈ submoduleDep p _ _ 1 k ∧ R ∈ submoduleDep p _ _ 1 k ∧ P ∈ submoduleDep p _ _ τ (a' * τ₀) ∧
      ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) ζ) P ≠ 0 ∧
      ∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (depthInProof 𝒞 d₀ d') S),
        (V.dependentEqn_2 (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).IsPointInProof x →
        ev (ResidueGeometry.PrimeFieldClosure p) _ x P = ev (ResidueGeometry.PrimeFieldClosure p) _ x (grpOver p _ _ (X (surjectiveIffValuation 2)) * R) := by
  classical
  set x : Pt p (depthInProof 𝒞 d₀ d') (ResidueGeometry.PrimeFieldClosure p) := wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) ζ with hx
  have hAevalIdentity_6 : ∀ i, aeval x (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0 := by
    intro i
    rw [hx, aevalEqEval_6, hζ i, Int.cast_zero]
  have hnd : ¬ (p : ℤ) ∣ eval ζ (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) := by
    intro h
    apply hM
    rw [eval_mul]
    exact Dvd.dvd.mul_left h _
  have hunit : IsUnit ((aeval x (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) := by
    rw [hx, aevalEqEval_6, wittVectorEqSubfield_2, isUnit_iff_ne_zero]
    intro h
    exact hnd ((CharP.intCast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p _).mp h)
  have hDenDivisibility : (X (den true) : mvPolynomialInProof_47 𝒞 d₀ d') ∣
      mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold mvPolynomialInProof_94
    exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
  have hMatrixDetIdentity_3 : mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (frameInProof_15 true) (𝒞.Δ α))) ∣ mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold mvPolynomialInProof_94
    exact (dvd_mul_left _ _).mul_right _
  have hden : IsUnit ((x (den true)).coeff 0) := by
    have := isUnitAeval hDenDivisibility x hunit
    rwa [aeval_X] at this
  have hΔ := isUnitAeval hMatrixDetIdentity_3 x hunit
  obtain ⟨ρ, hρ, -, -⟩ := hsplit 𝒞 d₀ d' a₀ α true p (ResidueGeometry.PrimeFieldClosure p) x hunit
  have oneLeExpExp : ∀ σ, ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (mvPolynomialWittVector_5 x)).eval
      (ρ σ) = 0 := by
    intro σ
    rw [hρ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  have hy : ∀ σ, 𝒞.IsPointInProof (frameEval true x (ρ σ)) := fun σ =>
    hpts 𝒞 d₀ d' g α p (ResidueGeometry.PrimeFieldClosure p) x (ρ σ) (fun i => hAevalIdentity_6 (Sum.inl (true, i))) hden hΔ
      (oneLeExpExp σ)
  obtain ⟨P, hFrameEval, hPdegInProof_2⟩ := hp₁ p (by omega) (fun σ => frameEval true x (ρ σ)) hy
  have hab' : a * b ≤ p := by omega
  obtain ⟨R, hR⟩ := hp₂ p (by omega) hab' P hFrameEval true
  obtain ⟨R', hR'⟩ := hp₂ p (by omega) hab' P hFrameEval false
  have hKaEqNegMem : ((a' : ℝ) + 2) ≤ k := by exact_mod_cast hka
  refine ⟨R, grpOver p _ _ (X (surjectiveIffValuation 4)) * grpOver p _ _ (X (surjectiveIffValuation 3)) * R' +
    grpOver p _ _ (X (surjectiveIffValuation 5)) * R, ?_, ?_, ?_, ?_, ?_⟩
  · exact depBound (by linarith) hR.1
  · have h4 := depMembership_4 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (surjectiveIffValuation 4 : depthInProof 𝒞 d₀ d')
    have h3 := depMembership_4 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (surjectiveIffValuation 3 : depthInProof 𝒞 d₀ d')
    have h5 := depMembership_4 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (surjectiveIffValuation 5 : depthInProof 𝒞 d₀ d')
    refine Submodule.add_mem _ ?_ ?_
    · exact depBound (by linarith) (mulMemDep (mulMemDep h4 h3) hR'.1)
    · exact depBound (by linarith) (mulMemDep h5 hR.1)
  · rw [mul_comm]
    exact fMemSubmoduleDep_2 hR.1 hR.2.1 hτ isSymmInProof_32
  · exact hp₄ p (by omega) hab' P hFrameEval R hR x ρ hAevalIdentity_6 hunit hρ hPdegInProof_2
  · intro S _ _ y hy'
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
    obtain ⟨heq, hu⟩ := hy'
    have hu' : IsUnit ((aeval y (V.Δ * mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff
        0) := hu
    have hAevalDistinct_25 : aeval y V.Δ ≠ 0 := by
      intro h0
      have := isUnitAeval (dvd_mul_right V.Δ _) y hu'
      rw [h0, WittVector.zero_coeff] at this
      exact not_isUnit_zero this
    have hUy := isUnitAeval (dvd_mul_left _ V.Δ) y hu'
    have hSysIdentity : ∀ j, aeval y (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 := by
      intro j
      have hle : Ideal.span (Set.range V.eqn) ≤ RingHom.ker (aeval y).toRingHom :=
        Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (heq i))
      have h0 : aeval y (V.Δ * mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 :=
        RingHom.mem_ker.mp (hle (hV j))
      rw [map_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hAevalDistinct_25
    have hidImpl := hp₃ p (by omega) hab' P hFrameEval R R' hR hR' S y hSysIdentity hUy
    have h1 := hSysIdentity (Sum.inr (Sum.inr 1))
    have h2 := hSysIdentity (Sum.inr (Sum.inr 2))
    simp only [mvPolynomialInProof_146, mvPolynomialInProof_149, map_sub, map_mul, map_add, aeval_X, map_one] at h1 h2
    have h1Impl : (y (surjectiveIffValuation 0)).coeff 0 = (y (surjectiveIffValuation 2)).coeff 0 * (y (surjectiveIffValuation 3)).coeff 0 := by
      rw [← WittVector.mul_coeff_zero, sub_eq_zero.mp h1]
    have h2' : (y (surjectiveIffValuation 4)).coeff 0 * (y (surjectiveIffValuation 1)).coeff 0 +
        (y (surjectiveIffValuation 5)).coeff 0 * (y (surjectiveIffValuation 2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, ← WittVector.mul_coeff_zero, ← WittVector.add_coeff_zero,
        sub_eq_zero.mp h2, WittVector.one_coeff_zero]
    have isIntegralInProof_184 : ((y (surjectiveIffValuation 4)).coeff 0) ^ p * ((y (surjectiveIffValuation 1)).coeff 0) ^ p +
        ((y (surjectiveIffValuation 5)).coeff 0) ^ p * ((y (surjectiveIffValuation 2)).coeff 0) ^ p = 1 := by
      rw [← mul_pow, ← mul_pow, ← add_pow_char, h2', one_pow]
    have h0p : ((y (surjectiveIffValuation 0)).coeff 0) ^ p =
        ((y (surjectiveIffValuation 2)).coeff 0) ^ p * ((y (surjectiveIffValuation 3)).coeff 0) ^ p := by
      rw [h1Impl, mul_pow]
    simp only [map_mul, map_add, coeffIdentity_8] at hidImpl ⊢
    linear_combination (-(ev (ResidueGeometry.PrimeFieldClosure p) _ y R)) * isIntegralInProof_184 +
      ((y (surjectiveIffValuation 4)).coeff 0) ^ p * hidImpl +
      ((y (surjectiveIffValuation 4)).coeff 0) ^ p * (ev (ResidueGeometry.PrimeFieldClosure p) _ y R') * h0p

private theorem aevalEqEval_30 {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (fun l => (z l : K)) F = ((eval z F : ℤ) : K) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

private theorem valueNonneg_15 (x : ℤ) : 0 ≤ Arithmetic.intLogHeight x := Real.log_nonneg (le_max_left _ _)

private theorem arithmeticEqLog_4 {x : ℤ} (hx : 0 < x) : Arithmetic.intLogHeight x = Real.log ((x : ℤ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  unfold Arithmetic.intLogHeight
  rw [abs_of_pos (by linarith), max_eq_right h1]

private theorem aevalNeLogHeight (hL : EvalEqnCondition) (hS : MvPolynomialIdealCondition_6) (hsplit : ConePrimeCondition)
    (hnorm : ConePrimeCondition_11) (hidImpl : ConePrimeCondition_8) (hnz : ConePrimeCondition_7)
    (hpts : ConePrimeCondition_2) (htow : ConeNumberFieldCondition_8) (hcone : ConeNumberFieldCondition_6)
    (𝒞 : Cone) (g e b : ℕ) (hg : 0 < g) (hsecImpl : 𝒞.PrimeSubfieldCondition_3 g e b) (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (d₀ d' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) :
    ∃ CsImpl : ℝ, ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
      [Algebra L L'], finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.elimAlgebraMap t y) G = 0) → aeval (𝒞.elimAlgebraMap t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      g * logHeight (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) / finrank ℚ L' ≤
        (e + ε) * logHeight t / finrank ℚ L +
          (g * (Real.log |(discr L : ℝ)| / finrank ℚ L) + CsImpl) := by
  classical
  obtain ⟨a₁, ha₁⟩ := htow 𝒞 g e d ε hg hε
  set a : ℕ := max a₁ 1 with mvPowerSeriesSlice
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast le_max_right a₁ 1
  obtain ⟨C₁, hC₁⟩ := hcone 𝒞
  obtain ⟨a', p₂, hp₂⟩ := hnorm 𝒞 d₀ d' g e b a a₀
  obtain ⟨p₃, hp₃⟩ := hidImpl 𝒞 d₀ d' g e b a a' a₀ α
  obtain ⟨p₄, hp₄⟩ := hnz 𝒞 d₀ d' g e b a a' a₀ α
  obtain ⟨p₁, hp₁⟩ := subfieldNeZero_6 hsecImpl d'
  obtain ⟨C, hC⟩ := ha₁ a (le_max_left _ _) d₀ d' a' a₀ α
  obtain ⟨m, V, -, hVmemImpl, hHVmem⟩ := hS (depthInProof 𝒞 d₀ d') (mvPolynomialInProof_491 𝒞 d')
    (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')
  set FrameElimCondition : ℝ := max C 1
  have hLeMaxRightIdentity_45 : 1 ≤ FrameElimCondition := le_max_right _ _
  have hLeMaxLeftIdentity_34 : C ≤ FrameElimCondition := le_max_left _ _
  set V' : Fin m → DependentEqnMvPolynomialDependent (depthInProof 𝒞 d₀ d') :=
    fun s => (V s).dependentEqn_2 (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)
  set k : ℕ := (1 + a * b + (a' + 2) + p₁ + p₂ + p₃ + p₄) + ∑ s, ((V' s).Δ.totalDegree +
    ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊) with hk
  have hk0Impl : 0 < k := by omega
  set η : ℝ := ε * a / (32 * FrameElimCondition) with habInProof
  have hη : 0 < η := by positivity
  have hJ₀ := fun s => hL (depthInProof 𝒞 d₀ d') (V' s) k hk0Impl η hη
  choose J₀ hJ₀ using hJ₀
  set J₁ : ℝ := ∑ s, |J₀ s| + 4 * a' * FrameElimCondition / (ε * a) + 1 with hJ₁
  have hRangeEqSumNonneg : 0 ≤ ∑ s, |J₀ s| := Finset.sum_nonneg fun s _ => abs_nonneg _
  refine ⟨max C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1), ?_⟩
  intro L L' _ _ _ _ _ hL0Impl hHLNonneg hd' t y hadj hrel hα ht
  have hFinrankEqFinrankPos_4 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hJ0Impl : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) hFinrankEqFinrankPos_4.le
  have hdisc : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) hFinrankEqFinrankPos_4.le
    have h := discr_ne_zero L
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs h
    exact_mod_cast this
  by_cases hJImpl : logHeight t / finrank ℚ L ≤ J₁
  · have h1 := hC₁ L L' t y hrel
    rw [mul_div_assoc] at h1
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    have hCastNonnegIdentity_21 : (0 : ℝ) ≤ 𝒞.k₁ := Nat.cast_nonneg _
    have h2 : (g : ℝ) * (logHeight (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) / finrank ℚ L') ≤
        g * (𝒞.k₁ * J₁ + |C₁|) := by
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) hg0
      gcongr
      exact le_abs_self _
    have h3 : 0 ≤ (e + ε) * logHeight t / finrank ℚ L := by
      rw [mul_div_assoc]; exact mul_nonneg (by positivity) hJ0Impl
    have h4 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg0 hdisc
    have h5 := le_max_right C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1)
    rw [mul_div_assoc]
    nlinarith
  · push Not at hJImpl
    by_contra hContradiction
    push Not at hContradiction
    have hvImpl : (e + ε) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) + C <
        g * (logHeight (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) / d') := by
      rw [← hL0Impl, ← hHLNonneg]
      rw [mul_div_assoc, mul_div_assoc] at hContradiction
      linarith [le_max_left C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1)]
    obtain ⟨ζ, hMulRight_5, hMulRight_2, algebraMapAlgebraicNumbers_6, hMulRight_3, hMulRight_6, hMulRight_4⟩ :=
      hC L L' hL0Impl hHLNonneg hd' t y hadj hrel hα ht hvImpl
    rw [hL0Impl] at hJImpl hJ0Impl
    set J : ℝ := logHeight t / d₀ with hJdef
    obtain ⟨s, detIdentity_7, hDetIdentity_35⟩ := hHVmem ℚ (fun l => (ζ l : ℚ)) (by
      intro j; rw [aevalEqEval_30, hMulRight_5 j, Int.cast_zero])
    have hEvalIdentity_46 : ∀ i, eval ζ ((V s).eqn i) = 0 := by
      intro i; have := detIdentity_7 i; rw [aevalEqEval_30] at this; exact_mod_cast this
    have hEvalDistinct_11 : eval ζ (V s).Δ ≠ 0 := by
      intro h; apply hDetIdentity_35; rw [aevalEqEval_30, h, Int.cast_zero]
    set J' : ℝ := 8 * FrameElimCondition * (J + 1) with hJ'
    have hJ1 : 1 ≤ J + 1 := by linarith
    have hMulEqMulLeMulOfNonnegRight : FrameElimCondition ≤ FrameElimCondition * (J + 1) := le_mul_of_one_le_right (by linarith) hJ1
    have hInlIdentity_15 : J + 1 ≤ J' :=
      (one_mul (J + 1)).symm.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have hByIdentity_455 : 8 ≤ J' := by
      have := mul_le_mul_of_nonneg_left hMulEqMulLeMulOfNonnegRight (show (0 : ℝ) ≤ 8 by norm_num)
      rw [hJ']; linarith
    set τ₀ : ℝ := (Arithmetic.intLogHeight (ζ (den true)) + FrameElimCondition) / J' with isSymmInProof_32
    have hMulEqArithmetic : τ₀ * J' = Arithmetic.intLogHeight (ζ (den true)) + FrameElimCondition := div_mul_cancel₀ _ (by linarith)
    have hArithmeticEqLog := valueNonneg_15 (ζ (den true))
    have hValueNonneg_50 : 0 ≤ τ₀ := div_nonneg (by linarith) (by linarith)
    set τ : depthInProof 𝒞 d₀ d' → ℝ := fun l => if inlInProof_9 true l then τ₀ else 1 / 4 with hτ
    have hSizeSumEqHsize : ∀ l, Arithmetic.intLogHeight (ζ l) ≤ FrameElimCondition * (J + 1) := fun l =>
      (hMulRight_3 l).trans (mul_le_mul_of_nonneg_right hLeMaxLeftIdentity_34 (by linarith))
    have hkeyImpl := hJ₀ s J' ζ τ (surjectiveIffValuation 2) (a' * τ₀) (eval ζ (V' s).Δ) ?_ ?_ ?_ algebraMapAlgebraicNumbers_6
      (by positivity) ?_ dvd_rfl ?_ ?_
    · rw [arithmeticEqLog_4 algebraMapAlgebraicNumbers_6] at hkeyImpl
      have hSubIdentity_10 : η * J' = ε * a * (J + 1) / 4 := by
        rw [habInProof, hJ']; field_simp; ring
      have h1 : ((a' : ℝ) * τ₀ + η) * J' = a' * (Arithmetic.intLogHeight (ζ (den true)) + FrameElimCondition) +
          ε * a * (J + 1) / 4 := by
        rw [add_mul, mul_assoc, hMulEqArithmetic, hSubIdentity_10]
      rw [h1] at hkeyImpl
      have hABound_6 : 0 < ε * a := by positivity
      have h2 : 4 * a' * FrameElimCondition / (ε * a) < J - 1 := by linarith
      rw [div_lt_iff₀ hABound_6] at h2
      linarith
    · have : J₀ s ≤ ∑ s, |J₀ s| := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun s => |J₀ s|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ s))
      have : 0 ≤ 4 * a' * FrameElimCondition / (ε * a) := by positivity
      linarith
    · intro l
      by_cases hl : inlInProof_9 true l
      · simp only [hτ, hl, ↓reduceIte]
        refine ⟨?_, hValueNonneg_50, ?_⟩
        · rw [hMulEqArithmetic]; linarith [hMulRight_6 l hl, hLeMaxLeftIdentity_34]
        · rw [div_le_iff₀ (by linarith), hJ']
          linarith [hSizeSumEqHsize (den true)]
      · simp only [hτ, hl, ↓reduceIte]
        refine ⟨?_, by norm_num, le_rfl⟩
        rw [hJ']
        linarith [hSizeSumEqHsize l]
    · intro i; exact hEvalIdentity_46 i
    · change eval ζ ((V s).Δ * mvPolynomialInProof_94 a₀ α) ≠ 0
      rw [eval_mul]; exact mul_ne_zero hEvalDistinct_11 hMulRight_2
    · have hB : 0 ≤ FrameElimCondition * (J + 1) := mul_nonneg (by linarith) (by linarith)
      have hlpImpl := arithmeticLeTotalDegree (V' s).Δ ζ _ hB hSizeSumEqHsize
      have hdegImpl : ((V' s).Δ.totalDegree : ℝ) +
          Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) ≤ k := by
        have h1 := Finset.single_le_sum (f := fun s => (V' s).Δ.totalDegree +
          ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
        have h2 := Nat.le_ceil (Real.log (1 + ∑ n ∈ (V' s).Δ.support,
          |(((V' s).Δ.coeff n : ℤ) : ℝ)|))
        have h3 : (V' s).Δ.totalDegree + ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support,
            |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊ ≤ k := by
          omega
        have h4 : (((V' s).Δ.totalDegree + ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support,
            |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast h3
        push_cast at h4
        linarith
      have hs0 : 0 ≤ ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)| :=
        Finset.sum_nonneg (fun n _ => abs_nonneg _)
      have hLogNonneg : 0 ≤ Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) :=
        Real.log_nonneg (by linarith)
      have hDegreeOfIdentity : (0 : ℝ) ≤ (V' s).Δ.totalDegree := Nat.cast_nonneg _
      have hBLeSubmoduleSystem : FrameElimCondition * (J + 1) ≤ J' := by rw [hJ']; linarith
      have e1 := mul_le_mul_of_nonneg_left hBLeSubmoduleSystem hDegreeOfIdentity
      have e2 : Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) ≤
          Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) * J' :=
        le_mul_of_one_le_right hLogNonneg (by linarith)
      have e3Impl := mul_le_mul_of_nonneg_right hdegImpl (show (0 : ℝ) ≤ J' by linarith)
      linarith
    · intro p _ hkp hPDvdM
      exact idealSpan_34 (V s) (hVmemImpl s) hsplit hpts hp₁ hp₂ hp₃ hp₄ ζ hMulRight_5 τ τ₀
        (fun l hl => by simp only [hτ, hl, ↓reduceIte]) hValueNonneg_50 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) p hkp hPDvdM

theorem hsplitHnorm : ConeConditionCondition_16 := by
  intro hL hS hsplit hnorm hidImpl hnz hpts htow hgen hcone 𝒞 g e b hg hsecImpl d ε hε
  have key := aevalNeLogHeight hL hS hsplit hnorm hidImpl hnz hpts htow hcone 𝒞 g e b hg hsecImpl d ε hε
  choose CsImpl hCs using key
  refine ⟨∑ i : Fin (d + 1) × Fin (d + 1) × 𝒞.θ × 𝒞.A, |CsImpl i.1 i.2.1 i.2.2.1 i.2.2.2|,
    hgen 𝒞 g e d ε _ ?_⟩
  intro L L' _ _ _ _ _ hd' t y hadj hrel hΔ ht
  obtain ⟨α, hα⟩ := hΔ
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, t a₀ ≠ 0 := by
    by_contra h; push Not at h; exact ht (funext h)
  have hd₀ : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have h1 := hCs (finrank ℚ L) (finrank ℚ L') a₀ α L L' rfl rfl hd' t y hadj hrel hα ha₀
  refine h1.trans ?_
  gcongr
  exact (le_abs_self _).trans (Finset.single_le_sum
    (f := fun i : Fin (d + 1) × Fin (d + 1) × 𝒞.θ × 𝒞.A => |CsImpl i.1 i.2.1 i.2.2.1 i.2.2.2|)
    (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (⟨finrank ℚ L, by omega⟩, ⟨finrank ℚ L', by omega⟩, a₀, α)))

end Arithmetic.AbelianHeights
