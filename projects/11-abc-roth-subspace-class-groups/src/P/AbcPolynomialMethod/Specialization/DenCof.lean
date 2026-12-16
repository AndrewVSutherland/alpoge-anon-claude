import P.AbcPolynomialMethod.Specialization.ArithmeticCondition
import P.AbcPolynomialMethod.Specialization.AevalIdentityCof

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial MvPolynomialPolynomialMonicRootData Arithmetic.V.EffectiveForm
open ResidueGeometry (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime]

private lemma powEqElim {γ α R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (f : MvPolynomial (γ ⊕ α) ℤ) :
    AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c (X i ^ e * f) = Sum.elim
        (fun j => C (c j)) X i ^ e * AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c f := by
  simp [AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize]

private lemma monomialLeDegree {γ α R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c (monomial s k)).totalDegree ≤
        s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize, aeval_C, MvPolynomial.algebraMap_apply,
        totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, powEqElim, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)

private lemma totalDegreeBound_8 {γ α R : Type} [CommRing R] (c : γ → R)
    (f : MvPolynomial (γ ⊕ α) ℤ) : (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c f).totalDegree ≤ f.totalDegree := by
  classical
  rw [f.as_sum, AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (monomialLeDegree c s _).trans (le_totalDegree ?_)
  rwa [← f.as_sum]

private lemma addBound_256 {a : ℕ} {G G' : ℕ → ℕ} (hG : MatrixTranslateIsSymmPhaseCases a G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have hcastInProof : ∀ b, (b + 2) ^ 2 ≤ G b := fun b => calc
    (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    _ = arithmeticInProof a b := rfl
    _ ≤ G b := hG.1.2 b
  have hidImpl : id ≤ G := fun b => calc
    b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := hcastInProof b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ G g := hcastInProof g
    _ ≤ G^[8] (G g) := Function.id_le_iterate_of_id_le hidImpl 8 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g

open Classical in
private theorem subfieldIdentity_8 {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕
        AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ) ℤ}
    {num : AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_7 ζ φ → MvPolynomial (Option γ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier (σ ⊕ ν)
        φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : AbcToolkit.AlgOfSizeQuotOfSizeCondition.XIdentityGetCondition 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (PrimeFieldClosure p)}
    {c : γ → WittVector p (PrimeFieldClosure p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {A : Fin m → idealMvPowerSeries (PrimeFieldClosure p) fun _ : σ => n} {R : Fin m → φ → idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ => n}
    {h : MvPolynomial σ (PrimeFieldClosure p)} (he : h.totalDegree ≤ e)
    (hvalImpl : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S] (x : Pt p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → Pt p ζ S),
      let c' := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)
      (mvPolynomialInProof_13 c' x 𝒜.D).coeff 0 ≠ 0 → evalMvPolynomial c' x Θ 𝒜.W = 0 →
      (∀ f i, mvPolynomialInProof_13 c' x 𝒜.D * Z f i = evalMvPolynomial c' x Θ (𝒜.z f i)) →
      (∀ f, mvPolynomialInProof_13 c' x 𝒜.D * β f = evalMvPolynomial c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = mvPolynomialIteratedPreimage (β f) (R i f) (Z f)) ∧
        ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ h) =
          ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * q i)
    (hpullImpl : SharpInequalityReduction.InjectiveSubmoduleDepCondition_2 p (PrimeFieldClosure p) n)
    {R' : Fin m → φ → SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n (Option ζ)} {A' : Fin m →
        SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] (x : Pt p (Option ζ) S) (y : Pt p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PrimeFieldClosure p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PrimeFieldClosure p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] (x : Pt p (Option σ) S) (y : Pt p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PrimeFieldClosure p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PrimeFieldClosure p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S]
    (x : Pt p (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_7 ζ φ) S)
    (h0 : (SharpInequalityReduction.mvPolynomialWittVector p _ (x ∘ Sum.inl) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, SharpInequalityReduction.mvPolynomialWittVector p _ (x ∘ Sum.inl) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c' den) * x (.inr
        l) =
      SharpInequalityReduction.mvPolynomialWittVector p _ (x ∘ Sum.inl) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c' (num l))) :
    (∀ i, ev (PrimeFieldClosure p) _ x (AbcToolkit.AlgOfSizeQuotOfSizeCondition.inlInr_32 p _ n (R' i) -
      AbcToolkit.AlgOfSizeQuotOfSizeCondition.grpOverInr p _ n (.inl (.inr (.inr 0))) * AbcToolkit.AlgOfSizeQuotOfSizeCondition.cexpInr p _ n (R'
          i)) = 0) ∧
    ev (PrimeFieldClosure p) _ x (SharpInequalityReduction.aevalIdentityInl_4 p _ n (β := AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_7 ζ φ)
        (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c' den) *
        grpOver p _ _ (rename
                (fun s => Sum.inl (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.isOfFinOrderEqValuationIdentity s))
                    (AbcToolkit.AlgOfSizeQuotOfSizeCondition.aevalIdentity_19 e h)) -
      ∑ i, SharpInequalityReduction.preimageImpl p _ n Sum.inl (AbcToolkit.AlgOfSizeQuotOfSizeCondition.aevalIdentityCof p _ n c' cof (A' i)) *
          AbcToolkit.AlgOfSizeQuotOfSizeCondition.inlInr_32 p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) S).injective p
  simp only [AbcToolkit.AlgOfSizeQuotOfSizeCondition.derivationIdentity_4] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' g)
    with hcSImpl
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g) with hcc
  have hden : IsUnit (mvPolynomialInProof_13 cS (x ∘ Sum.inl) den) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨hExistsLeftInv, hSubringIdentity_4⟩ := hN.exists_left_inv
  have hInlIdentity_9 : hExistsLeftInv * x (.inl (.inl none)) = 1 := hSubringIdentity_4
  set t : σ ⊕ ν → WittVector p S := fun l => hExistsLeftInv * x (.inl (.inl (some l))) with adicAbvAddLeMax_2
  have hMaxEqLeMaxLeft : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * hInlIdentity_9
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -mvPolynomialInProof_13 cc t (𝒜.W.coeff 0) with wittVectorDerivation
  have hΘ : evalMvPolynomial cc t Θ 𝒜.W = 0 := by
    rw [evalMvPolynomial, 𝒜.monic.eq_X_add_C hW]
    simp [wittVectorDerivation]
  obtain ⟨hunit, hidImpl, hAevalIdentity_6⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hMaxEqLeMaxLeft ht hΘ
  obtain ⟨-, -, hD, hB, hnuImpl, -, -⟩ := hunit.1 hden
  obtain ⟨hz, hE1⟩ := (hAevalIdentity_6 hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz hE1 hidImpl hnuImpl
  obtain ⟨hMvPolynomialSpecialises, hHahnSeriesIdentity_2⟩ := hD.exists_left_inv
  obtain ⟨q, hq, hEvalDerivation⟩ := hvalImpl S t Θ (fun f => hMvPolynomialSpecialises * evalMvPolynomial cc t Θ (𝒜.β f))
    (fun f j => hMvPolynomialSpecialises * evalMvPolynomial cc t Θ (𝒜.z f j))
        (AbcToolkit.AlgOfSizeQuotOfSizeCondition.coeffNeZero hD) hΘ
    (fun f j => AbcToolkit.AlgOfSizeQuotOfSizeCondition.mulEqY hHahnSeriesIdentity_2 _)
        (fun f => AbcToolkit.AlgOfSizeQuotOfSizeCondition.mulEqY hHahnSeriesIdentity_2 _)
  have hQ : ∀ i f, q i = AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (hMvPolynomialSpecialises * evalMvPolynomial cc t Θ (𝒜.β f)) *
      ev (PrimeFieldClosure p) _ (fun j => hMvPolynomialSpecialises * evalMvPolynomial cc t Θ (𝒜.z f j)) (R i f) := fun i f => by
    rw [hq i f, mvPolynomialIteratedPreimage, AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVectorEqCoeff_2]
  have complexInProof_13 : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f b)) * (hMvPolynomialSpecialises * evalMvPolynomial cc t Θ (𝒜.z f
          j)) := fun f b j => by
    linear_combination hMvPolynomialSpecialises * hz f b j - x (.inr (some (f, b, j))) * hHahnSeriesIdentity_2
  have hValueEqZero_16 : ∀ i f b, ev (PrimeFieldClosure p) _ x (SharpInequalityReduction.preimageImpl p _ n (AbcToolkit.AlgOfSizeQuotOfSizeCondition.inlInr_26 b f) (R' i
      f)) =
      AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f b))) ^ (n * k) *
        ev (PrimeFieldClosure p) _ (fun j => hMvPolynomialSpecialises * evalMvPolynomial cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(hpullImpl _ (AbcToolkit.AlgOfSizeQuotOfSizeCondition.injectiveInlInr b f)).2.2.1 S x]
    exact hR' i f S (x ∘ AbcToolkit.AlgOfSizeQuotOfSizeCondition.inlInr_26 b f) _ (AbcToolkit.AlgOfSizeQuotOfSizeCondition.coeffNeZero (hnuImpl f
        b)) (fun j => complexInProof_13 f b j)
  have hd : AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S hMvPolynomialSpecialises * AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (mvPolynomialInProof_13 cc t 𝒜.D)
      = 1 := by
    rw [← map_mul, hHahnSeriesIdentity_2, map_one]
  have hcoordEach : ∀ i f b, ev (PrimeFieldClosure p) _ x (SharpInequalityReduction.preimageImpl p _ n (AbcToolkit.AlgOfSizeQuotOfSizeCondition.inlInr_26 b f) (R' i
      f)) *
      AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (evalMvPolynomial cc t Θ (𝒜.β f)) =
        AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f b))) ^ (n * k) *
          AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (mvPolynomialInProof_13 cc t 𝒜.D) * q i :=
      fun i f b => by
    rw [hValueEqZero_16, hQ i f, map_mul]
    linear_combination -(AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f
        b))) ^ (n * k) *
      AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (evalMvPolynomial cc t Θ (𝒜.β f)) *
      ev (PrimeFieldClosure p) _ (fun j => hMvPolynomialSpecialises * evalMvPolynomial cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (PrimeFieldClosure p) _ x (SharpInequalityReduction.preimageImpl p _ n (AbcToolkit.AlgOfSizeQuotOfSizeCondition.inlInr_26 b f) (R' i f))) *
        ∏ f, AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (evalMvPolynomial cc t Θ (𝒜.β f)) =
      AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (AbcToolkit.AlgOfSizeQuotOfSizeCondition.inrInl_2 (n * k) (x ∘ Sum.inl) (mvPolynomialInProof_13
          cc t 𝒜.D)
          (fun f => evalMvPolynomial cc t Θ (𝒜.β f)) j b) * q i := fun i j b => by
    simp only [AbcToolkit.AlgOfSizeQuotOfSizeCondition.inrInl_2, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (evalMvPolynomial cc t Θ (𝒜.β f')))
          * hcoordEach i f b
  have hprodImpl : ∏ f, AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (evalMvPolynomial cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S)).ne_zero
  have hPowBoundEqZero := congrArg (AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S) hE1
  have hidImpl_2 := congrArg (AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S) hidImpl
  simp only [map_mul, map_add, map_pow, map_prod] at hPowBoundEqZero hidImpl_2
  have hEquivPerm : ∀ i (j : Fin 4) b, ev (PrimeFieldClosure p) _ x (AbcToolkit.AlgOfSizeQuotOfSizeCondition.cexpInProof_3 p _ n (ι := σ ⊕ ν) j b (R'
      i)) =
      ∑ f, AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (PrimeFieldClosure p) _ x (SharpInequalityReduction.preimageImpl p _ n (AbcToolkit.AlgOfSizeQuotOfSizeCondition.inlInr_26 b f) (R' i f)) :=
            fun i j b => by
    simp only [AbcToolkit.AlgOfSizeQuotOfSizeCondition.cexpInProof_3, map_sum, map_mul, AbcToolkit.AlgOfSizeQuotOfSizeCondition.coeffIdentity_9 hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, AbcToolkit.AlgOfSizeQuotOfSizeCondition.inlInr_32, AbcToolkit.AlgOfSizeQuotOfSizeCondition.cexpInr, map_mul, map_add,
      map_mul, hEquivPerm, hEquivPerm,
      AbcToolkit.AlgOfSizeQuotOfSizeCondition.coeffIdentity_9 hn, AbcToolkit.AlgOfSizeQuotOfSizeCondition.coeffIdentity_9 hn, AbcToolkit.AlgOfSizeQuotOfSizeCondition.coeffIdentity_9 hn]
    refine (mul_left_inj' hprodImpl).1 ?_
    rw [zero_mul]
    linear_combination AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inr
          none)) * hL i 2 true +
      q i * hPowBoundEqZero
  ·
    have hSubfieldIdentity_3 : ev (PrimeFieldClosure p) _ x (SharpInequalityReduction.aevalIdentityInl_4 p _ n (β := AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_7 ζ
        φ) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c' den)) =
        AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (mvPolynomialInProof_13 cS (x ∘ Sum.inl) den) := by
      rw [SharpInequalityReduction.aevalIdentityInl_4, map_pow, AbcToolkit.AlgOfSizeQuotOfSizeCondition.aevalIdentityEqCoeff_2 hn Sum.inl,
          AbcToolkit.AlgOfSizeQuotOfSizeCondition.derivationIdentity_4]
      rfl
    have tendstoInProof_16 := AbcToolkit.AlgOfSizeQuotOfSizeCondition.grpOverEqAeval (K := PrimeFieldClosure p) hn (fun l => t (.inl l)) h
    have hSubfieldGt : ev (PrimeFieldClosure p)
        (fun _ : AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_7 ζ φ => n) x
        (grpOver p _ _ (rename
            (fun s => Sum.inl (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.isOfFinOrderEqValuationIdentity s))
                (AbcToolkit.AlgOfSizeQuotOfSizeCondition.aevalIdentity_19 e h))) =
        AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (PrimeFieldClosure p) _
            (fun l => t (.inl l)) (A i) *
          q i := by
      rw [AbcToolkit.AlgOfSizeQuotOfSizeCondition.grpOverEqAeval hn, aeval_rename,
        AbcToolkit.AlgOfSizeQuotOfSizeCondition.aevalIdentity_38 he _
            (fun l => AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (t (.inl l))) (fun l => by
        change AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (.inl (some (.inl l))))) =
          AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (.inl none))) * AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (t (.inl
              l))
        rw [ht', map_mul])]
      rw [← tendstoInProof_16, hEvalDerivation]
      rfl
    have hAv : ∀ i, ev (PrimeFieldClosure p) _ x (SharpInequalityReduction.preimageImpl p _ n Sum.inl (AbcToolkit.AlgOfSizeQuotOfSizeCondition.aevalIdentityCof
        p _ n c' cof (A' i))) =
        AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (mvPolynomialInProof_13 cS (x ∘ Sum.inl) cof) *
          (AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(hpullImpl _ Sum.inl_injective).2.2.1, AbcToolkit.AlgOfSizeQuotOfSizeCondition.aevalIdentityCof, map_mul, map_pow,
        AbcToolkit.AlgOfSizeQuotOfSizeCondition.aevalIdentityEqCoeff_2 hn
            (fun a => a), (hpullImpl _ AbcToolkit.AlgOfSizeQuotOfSizeCondition.injectiveInProof_22).2.2.1,
        AbcToolkit.AlgOfSizeQuotOfSizeCondition.derivationIdentity_4,
        hA' i S ((x ∘ Sum.inl) ∘ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.isOfFinOrderEqValuationIdentity)
            (fun l => t (.inl l)) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.coeffNeZero hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, hSubfieldIdentity_3, hSubfieldGt, map_sum]
    simp only [map_mul, hAv, AbcToolkit.AlgOfSizeQuotOfSizeCondition.inlInr_32, AbcToolkit.AlgOfSizeQuotOfSizeCondition.coeffIdentity_9 hn, hEquivPerm]
    refine (mul_left_inj' hprodImpl).1 ?_
    rw [zero_mul]
    have hs : (∑ i, AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (mvPolynomialInProof_13 cS (x ∘ Sum.inl) cof) *
          (AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (PrimeFieldClosure p) _
              (fun l => t (.inl l)) (A i)) *
                  (AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (PrimeFieldClosure p) _ x (SharpInequalityReduction.preimageImpl p _ n (AbcToolkit.AlgOfSizeQuotOfSizeCondition.inlInr_26 true f) (R' i f))))
                *
          ∏ f, AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (evalMvPolynomial cc t Θ (𝒜.β f)) =
        AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (mvPolynomialInProof_13 cS (x ∘ Sum.inl) cof) * AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p
            n S (x (.inl (.inl none))) ^ (n * k) *
          AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S
              (AbcToolkit.AlgOfSizeQuotOfSizeCondition.inrInl_2 (n * k) (x ∘ Sum.inl)
            (mvPolynomialInProof_13 cc t 𝒜.D) (fun f => evalMvPolynomial cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) * q i := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (mvPolynomialInProof_13 cS (x ∘ Sum.inl) cof) *
        AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) * ev (PrimeFieldClosure p) _
            (fun l => t (.inl l)) (A i) *
        AbcToolkit.AlgOfSizeQuotOfSizeCondition.wittVector_19 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) * q i) * hidImpl_2 - hs

theorem HeightResidueShortCoversData.denCof : IntermediateFieldSubmoduleMatrixData DenCofCondition_2 := by
  intro a G G' hG γ σ ν ζ φ _ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ hValuedStrictBound _
    p _ c' c hc kHk τ s s' hs hτ k'' hk''
  obtain ⟨m, A, R, h, h0, he, supportCoeff_37, hvalImpl⟩ := kHk
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (addBound_256 hG (by omega) (by omega)).trans hk''
  have hpullImpl : SharpInequalityReduction.InjectiveSubmoduleDepCondition_2 p (PrimeFieldClosure p) n := WittVectorCharPTheory.primeCharP_2 p (PrimeFieldClosure p) n
  have hclear : SharpInequalityReduction.MvPolynomialSpecialiseCondition p (PrimeFieldClosure p) n := WittVectorCharPTheory.clear p (PrimeFieldClosure p) n
  choose R' hR' using fun i f => hclear (ζ := ζ) k (R i f) hn ((supportCoeff_37 i).2 f)
  choose A' hA' using fun i => hclear (ζ := σ) k (A i) hn (supportCoeff_37 i).1
  have key := subfieldIdentity_8 hn hW hP hc he hvalImpl hpullImpl
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have inlInr : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPullMembership_2 : ∀ i f b, SharpInequalityReduction.preimageImpl p _ n (AbcToolkit.AlgOfSizeQuotOfSizeCondition.inlInr_26 (ι := σ ⊕ ν) b f) (R'
      i f) ∈
      submoduleDep p (fun _ => n) (PrimeFieldClosure p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hpullImpl _ (AbcToolkit.AlgOfSizeQuotOfSizeCondition.injectiveInlInr b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact SupportMonomialSubsetWeightTheory.qMemSubmoduleDep (hR' i f).1)
  have hInrMembership : ∀ i j b, AbcToolkit.AlgOfSizeQuotOfSizeCondition.cexpInProof_3 p (PrimeFieldClosure p) n (ι := σ ⊕ ν) j b (R' i) ∈
      submoduleDep p (fun _ => n) (PrimeFieldClosure p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mulMemDep (AbcToolkit.AlgOfSizeQuotOfSizeCondition.submoduleDepMembership_2 hn _) (hPullMembership_2 i f b)
  have hPullMembership : ∀ i f, SharpInequalityReduction.preimageImpl p _ n (AbcToolkit.AlgOfSizeQuotOfSizeCondition.inlInr_26 (ι := σ ⊕ ν) true f) (R'
      i f) ∈
      submoduleDep p (fun _ => n) (PrimeFieldClosure p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hpullImpl _ (AbcToolkit.AlgOfSizeQuotOfSizeCondition.injectiveInlInr true f)).1 τ _ _
        (AbcToolkit.AlgOfSizeQuotOfSizeCondition.pMemSubmoduleDep (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m,
      fun i => AbcToolkit.AlgOfSizeQuotOfSizeCondition.inlInr_32 p _ n (R' i), fun i =>
          AbcToolkit.AlgOfSizeQuotOfSizeCondition.cexpInr p _ n (R' i),
    fun i => AbcToolkit.AlgOfSizeQuotOfSizeCondition.aevalIdentityCof p _ n c' cof (A' i), AbcToolkit.AlgOfSizeQuotOfSizeCondition.aevalIdentity_19 e h,
        fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    AbcToolkit.AlgOfSizeQuotOfSizeCondition.aevalIdentityNeZero_2 he h0, AbcToolkit.AlgOfSizeQuotOfSizeCondition.aevalIdentityIsHomogeneous he,
    AbcToolkit.AlgOfSizeQuotOfSizeCondition.evalConditionDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine AbcToolkit.AlgOfSizeQuotOfSizeCondition.qMemDep (mulMemDep (AbcToolkit.AlgOfSizeQuotOfSizeCondition.submoduleDepMembership hn τ _)
        (Submodule.sum_mem _ fun f _ =>
      mulMemDep (AbcToolkit.AlgOfSizeQuotOfSizeCondition.qMemDep (AbcToolkit.AlgOfSizeQuotOfSizeCondition.submoduleDepMembership hn τ _) (hτ f).2.1)
          (hPullMembership i f))) (le_of_eq ?_)
    ring
  · exact AbcToolkit.AlgOfSizeQuotOfSizeCondition.qMemDep (mulMemDep (AbcToolkit.AlgOfSizeQuotOfSizeCondition.submoduleDepMembership_2 hn _) (hInrMembership i 2
      true)) (by linarith)
  · exact add_mem (AbcToolkit.AlgOfSizeQuotOfSizeCondition.qMemDep (hInrMembership i 3 false) (by linarith))
      (AbcToolkit.AlgOfSizeQuotOfSizeCondition.qMemDep (mulMemDep (AbcToolkit.AlgOfSizeQuotOfSizeCondition.submoduleDepMembership_2 hn _) (hInrMembership i 2
          true)) (by linarith))
  · refine AbcToolkit.AlgOfSizeQuotOfSizeCondition.qMemDep (mulMemDep (AbcToolkit.AlgOfSizeQuotOfSizeCondition.aevalIdentityMemTotalDegree hn _)
      ((hpullImpl _ AbcToolkit.AlgOfSizeQuotOfSizeCondition.injectiveInProof_22).1 1 _ _ (by
        rw [Pi.one_comp]; exact SupportMonomialSubsetWeightTheory.qMemSubmoduleDep (hA' i).1))) ?_
    have : ((AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast (totalDegreeBound_8 c' cof).trans hValuedStrictBound.1
    linarith
  · exact AbcToolkit.AlgOfSizeQuotOfSizeCondition.evalConditionDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end ExplicitBounds.NumberFieldAbc.GrowthSteps
