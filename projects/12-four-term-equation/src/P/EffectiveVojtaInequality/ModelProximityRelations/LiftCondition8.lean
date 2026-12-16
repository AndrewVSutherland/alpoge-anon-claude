module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.EffectiveFormLiftCondition
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.Bottom

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V Arithmetic.V.DegreeOneTransfer
open Arithmetic.V.DegreeOneTransfer.DenCofCondition
open ResidueGeometry (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime]

open Classical in
private theorem subfieldIdentity_8 {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ}
    {num : InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : XIdentityGetCondition 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (PrimeFieldClosure p)}
    {c : γ → WittVector p (PrimeFieldClosure p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {Q A : Fin m → MatrixCoeffCarrier (PrimeFieldClosure p) n σ} {R : Fin m → φ → MatrixCoeffCarrier (PrimeFieldClosure p) n ζ}
    {h : MvPolynomial σ (PrimeFieldClosure p)} (he : h.totalDegree ≤ e) (hEqInProof_34 : grpOver p _ _ h = ∑ i, A i * Q i)
    (formHeightImpl : ∀ i f, 𝒜.SubfieldWittVectorCondition p n c f (Q i) (R i f)) (hpullImpl : InjectiveSubmoduleDepCondition p (PrimeFieldClosure p) n)
    {R' : Fin m → φ → MatrixCoeffCarrier (PrimeFieldClosure p) n (Option ζ)} {A' : Fin m → MatrixCoeffCarrier (PrimeFieldClosure p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] (x : Pt p (Option ζ) S) (y : Pt p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PrimeFieldClosure p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PrimeFieldClosure p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] (x : Pt p (Option σ) S) (y : Pt p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PrimeFieldClosure p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PrimeFieldClosure p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S]
    (x : Pt p (LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ) S)
    (h0 : (mvPolynomialWittVector p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, mvPolynomialWittVector p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
      mvPolynomialWittVector p _ (x ∘ Sum.inl) (specialize c' (num l))) :
    (∀ i, ev (PrimeFieldClosure p) _ x (inlInr_32 p _ n (R' i) -
      grpOverInr p _ n (.inl (.inr (.inr 0))) * cexpInr p _ n (R' i)) = 0) ∧
    ev (PrimeFieldClosure p) _ x (aevalIdentityInl p _ n (β := InrInlCarrier ζ φ) (specialize c' den) *
        grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.isOfFinOrderEqValuationIdentity s)) (aevalIdentity_19 e h)) -
      ∑ i, pull p _ n Sum.inl (aevalIdentityCof p _ n c' cof (A' i)) * inlInr_32 p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) S).injective p
  simp only [derivationIdentity_4] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' g)
    with hcSImpl
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g) with hcc
  have hden : IsUnit (derivationInProof_2 cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨hExistsLeftInv, hSubringIdentity_4⟩ := hN.exists_left_inv
  have hInlIdentity_9 : hExistsLeftInv * x (.inl (.inl none)) = 1 := hSubringIdentity_4
  set t : σ ⊕ ν → WittVector p S := fun l => hExistsLeftInv * x (.inl (.inl (some l))) with adicAbvAddLeMax_2
  have hMaxEqLeMaxLeft : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * hInlIdentity_9
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -derivationInProof_2 cc t (𝒜.W.coeff 0) with wittVectorDerivation
  have hΘ : evalDerivation cc t Θ 𝒜.W = 0 := by
    rw [evalDerivation, 𝒜.monic.eq_X_add_C hW]
    simp [wittVectorDerivation]
  obtain ⟨hunit, hidImpl, hAevalIdentity_6⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hMaxEqLeMaxLeft ht hΘ
  obtain ⟨-, -, hD, hB, hnuImpl, -, -⟩ := hunit.1 hden
  obtain ⟨hz, hE1⟩ := (hAevalIdentity_6 hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz hE1 hidImpl hnuImpl
  obtain ⟨hMvPolynomialSpecialises, hHahnSeriesIdentity_2⟩ := hD.exists_left_inv
  have hQ : ∀ i f, ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) =
      wittVector_19 p n S (hMvPolynomialSpecialises * evalDerivation cc t Θ (𝒜.β f)) *
        ev (PrimeFieldClosure p) _ (fun j => hMvPolynomialSpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
    formHeightImpl i f S t Θ _ _ (coeffNeZero hD) hΘ
      (fun j => mulEqY hHahnSeriesIdentity_2 _) (mulEqY hHahnSeriesIdentity_2 _)
  have complexInProof_13 : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f b)) * (hMvPolynomialSpecialises * evalDerivation cc t Θ (𝒜.z f j)) := fun f b j => by
    linear_combination hMvPolynomialSpecialises * hz f b j - x (.inr (some (f, b, j))) * hHahnSeriesIdentity_2
  have hValueEqZero_16 : ∀ i f b, ev (PrimeFieldClosure p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) =
      wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f b))) ^ (n * k) *
        ev (PrimeFieldClosure p) _ (fun j => hMvPolynomialSpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(hpullImpl _ (injectiveInlInr b f)).2.2.1 S x]
    exact hR' i f S (x ∘ inlInr_26 b f) _ (coeffNeZero (hnuImpl f b)) (fun j => complexInProof_13 f b j)
  have hd : wittVector_19 p n S hMvPolynomialSpecialises * wittVector_19 p n S (derivationInProof_2 cc t 𝒜.D) = 1 := by
    rw [← map_mul, hHahnSeriesIdentity_2, map_one]
  have hcoordEach : ∀ i f b, ev (PrimeFieldClosure p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) *
      wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) =
        wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f b))) ^ (n * k) *
          wittVector_19 p n S (derivationInProof_2 cc t 𝒜.D) * ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) :=
      fun i f b => by
    rw [hValueEqZero_16, hQ i f, map_mul]
    linear_combination -(wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f b))) ^ (n * k) *
      wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) *
      ev (PrimeFieldClosure p) _ (fun j => hMvPolynomialSpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (PrimeFieldClosure p) _ x (pull p _ n (inlInr_26 b f) (R' i f))) *
        ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) =
      wittVector_19 p n S (inrInl_2 (n * k) (x ∘ Sum.inl) (derivationInProof_2 cc t 𝒜.D)
          (fun f => evalDerivation cc t Θ (𝒜.β f)) j b) *
        ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
    simp only [inrInl_2, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f'))) * hcoordEach i f b
  have hprodImpl : ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (wittVector_19 p n S)).ne_zero
  have hPowBoundEqZero := congrArg (wittVector_19 p n S) hE1
  have hidImpl_2 := congrArg (wittVector_19 p n S) hidImpl
  simp only [map_mul, map_add, map_pow, map_prod] at hPowBoundEqZero hidImpl_2
  have hEquivPerm : ∀ i (j : Fin 4) b, ev (PrimeFieldClosure p) _ x (cexpInProof_3 p _ n (ι := σ ⊕ ν) j b (R' i)) =
      ∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (PrimeFieldClosure p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) := fun i j b => by
    simp only [cexpInProof_3, map_sum, map_mul, coeffIdentity_9 hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, inlInr_32, cexpInr, map_mul, map_add, map_mul, hEquivPerm, hEquivPerm,
      coeffIdentity_9 hn, coeffIdentity_9 hn, coeffIdentity_9 hn]
    refine (mul_left_inj' hprodImpl).1 ?_
    rw [zero_mul]
    linear_combination wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * wittVector_19 p n S (x (.inr none)) * hL i 2 true +
      ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) * hPowBoundEqZero
  ·
    have hSubfieldIdentity_3 : ev (PrimeFieldClosure p) _ x (aevalIdentityInl p _ n (β := InrInlCarrier ζ φ) (specialize c' den)) =
        wittVector_19 p n S (derivationInProof_2 cS (x ∘ Sum.inl) den) := by
      rw [aevalIdentityInl, map_pow, aevalIdentityEqCoeff_2 hn Sum.inl, derivationIdentity_4]
      rfl
    have tendstoInProof_16 := grpOverEqAeval (K := PrimeFieldClosure p) hn (fun l => t (.inl l)) h
    have hSubfieldGt : ev (PrimeFieldClosure p) (fun _ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ => n) x
        (grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.isOfFinOrderEqValuationIdentity s)) (aevalIdentity_19 e h))) =
        wittVector_19 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
          ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := by
      rw [grpOverEqAeval hn, aeval_rename,
        aevalIdentity_38 he _ (fun l => wittVector_19 p n S (t (.inl l))) (fun l => by
        change wittVector_19 p n S (x (.inl (.inl (some (.inl l))))) =
          wittVector_19 p n S (x (.inl (.inl none))) * wittVector_19 p n S (t (.inl l))
        rw [ht', map_mul])]
      rw [← tendstoInProof_16, hEqInProof_34, map_sum]
      simp only [map_mul]
      rfl
    have hAv : ∀ i, ev (PrimeFieldClosure p) _ x (pull p _ n Sum.inl (aevalIdentityCof p _ n c' cof (A' i))) =
        wittVector_19 p n S (derivationInProof_2 cS (x ∘ Sum.inl) cof) *
          (wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(hpullImpl _ Sum.inl_injective).2.2.1, aevalIdentityCof, map_mul, map_pow,
        aevalIdentityEqCoeff_2 hn (fun a => a), (hpullImpl _ injectiveInProof_22).2.2.1,
        derivationIdentity_4,
        hA' i S ((x ∘ Sum.inl) ∘ LeadInlCarrier.isOfFinOrderEqValuationIdentity) (fun l => t (.inl l)) (coeffNeZero hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, hSubfieldIdentity_3, hSubfieldGt, map_sum]
    simp only [map_mul, hAv, inlInr_32, coeffIdentity_9 hn, hEquivPerm]
    refine (mul_left_inj' hprodImpl).1 ?_
    rw [zero_mul]
    have hs : (∑ i, wittVector_19 p n S (derivationInProof_2 cS (x ∘ Sum.inl) cof) *
          (wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) * (wittVector_19 p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (PrimeFieldClosure p) _ x (pull p _ n (inlInr_26 true f) (R' i f)))) *
          ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) =
        wittVector_19 p n S (derivationInProof_2 cS (x ∘ Sum.inl) cof) * wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
          wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * wittVector_19 p n S (inrInl_2 (n * k) (x ∘ Sum.inl)
            (derivationInProof_2 cc t 𝒜.D) (fun f => evalDerivation cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
            ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (wittVector_19 p n S (derivationInProof_2 cS (x ∘ Sum.inl) cof) *
        wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) * ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
        wittVector_19 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
      ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i)) * hidImpl_2 - hs

private theorem addBound_735 {G G' : ℕ → ℕ} (hG : Lift G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have hidImpl : id ≤ G := fun b => calc
    b ≤ 2 ^ b := Nat.lt_two_pow_self.le
    _ ≤ (b + 2) ^ (b + 2) := (Nat.pow_le_pow_left (by omega) b).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G b := hG.1.2 b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le hidImpl 98 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g

open Classical in
theorem liftCondition_33 : LiftCondition_72 := by
  intro hGGIndepHspanHsize G G' hG bound γ σ ν ζ φ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ hValuedStrictBound _
    p _ c' c hc m Q A R h h0 he hEqInProof_34 supportCoeff_37 τ s s' hs hτ k'' hk''
  have carrierInProof_29 := (bound (Option γ) (LeadInlCarrier (σ ⊕ ν) φ) cof g hValuedStrictBound).1
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (addBound_735 hG (by omega) (by omega)).trans hk''
  obtain ⟨-, -, -, hpullImpl, hclear⟩ := hGGIndepHspanHsize p (PrimeFieldClosure p) n
  choose R' hR' using fun i f => hclear k (R i f) hn ((supportCoeff_37 i).2 f).1
  choose A' hA' using fun i => hclear k (A i) hn (supportCoeff_37 i).1
  have key := subfieldIdentity_8 hn hW hP hc he hEqInProof_34 (fun i f => ((supportCoeff_37 i).2 f).2) hpullImpl
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have inlInr : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPullMembership_2 : ∀ i f b, pull p _ n (inlInr_26 (ι := σ ⊕ ν) b f) (R' i f) ∈
      submoduleDep p (fun _ => n) (PrimeFieldClosure p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hpullImpl _ (injectiveInlInr b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact SupportMonomialSubsetWeightTheory.qMemSubmoduleDep (hR' i f).1)
  have hInrMembership : ∀ i j b, cexpInProof_3 p (PrimeFieldClosure p) n (ι := σ ⊕ ν) j b (R' i) ∈
      submoduleDep p (fun _ => n) (PrimeFieldClosure p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mulMemDep (submoduleDepMembership_2 hn _) (hPullMembership_2 i f b)
  have hPullMembership : ∀ i f, pull p _ n (inlInr_26 (ι := σ ⊕ ν) true f) (R' i f) ∈
      submoduleDep p (fun _ => n) (PrimeFieldClosure p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hpullImpl _ (injectiveInlInr true f)).1 τ _ _ (pMemSubmoduleDep (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m, fun i => inlInr_32 p _ n (R' i), fun i => cexpInr p _ n (R' i),
    fun i => aevalIdentityCof p _ n c' cof (A' i), aevalIdentity_19 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    aevalIdentityNeZero_2 he h0, aevalIdentityIsHomogeneous he,
    evalConditionDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine qMemDep (mulMemDep (submoduleDepMembership hn τ _) (Submodule.sum_mem _ fun f _ =>
      mulMemDep (qMemDep (submoduleDepMembership hn τ _) (hτ f).2.1) (hPullMembership i f))) (le_of_eq ?_)
    ring
  · exact qMemDep (mulMemDep (submoduleDepMembership_2 hn _) (hInrMembership i 2 true)) (by linarith)
  · exact add_mem (qMemDep (hInrMembership i 3 false) (by linarith))
      (qMemDep (mulMemDep (submoduleDepMembership_2 hn _) (hInrMembership i 2 true)) (by linarith))
  · refine qMemDep (mulMemDep (aevalIdentityMemTotalDegree hn _)
      ((hpullImpl _ injectiveInProof_22).1 1 _ _ (by
        rw [Pi.one_comp]; exact SupportMonomialSubsetWeightTheory.qMemSubmoduleDep (hA' i).1))) ?_
    have : ((specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast carrierInProof_29 (WittVector p (PrimeFieldClosure p)) c'
    linarith
  · exact evalConditionDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end Arithmetic.V.EffectiveForm.ModelProximityRelations
