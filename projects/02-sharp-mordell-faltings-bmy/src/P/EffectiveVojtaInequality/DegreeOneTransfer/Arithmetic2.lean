import P.EffectiveVojtaInequality.DegreeOneCharPStep.LiftCondition2
import P.EffectiveVojtaInequality.WittTaylorExpansion.ArithmeticCondition
import P.EffectiveVojtaInequality.DegreeOneCharPStep.Bottom
import P.EffectiveVojtaInequality.DegreeOneCharPStep.LogIdentity
import P.EffectiveVojtaInequality.DegreeOneTransfer.Arithmetic
import P.EffectiveVojtaInequality.DegreeOneCharPStep.BGtMvPolynomial
import P.EffectiveVojtaInequality.DegreeOneTransfer.DescendedBlowupData
import P.EffectiveVojtaInequality.DegreeOneCharPStep.WittVector
import P.EffectiveVojtaInequality.DegreeOneCharPStep.EvalDistinctEval
import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharP

noncomputable section
namespace Arithmetic.LeadInlCarrier.ArithmeticCondition_3
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof Height
open V V.DegreeOneTransfer
open V.DegreeOneTransfer.DenCofCondition V.DegreeOneTransfer.MvPowerSeriesCondition
open V.EffectiveForm V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)


def IsAlgClosedSubfieldCondition_3 {p : ℕ} [Fact p.Prime] {n m : ℕ} {γ σ ν ζ φ : Type}
    (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (c : γ → WittVector p (PrimeFieldClosure p)) (A : Fin m → idealMvPowerSeries (PrimeFieldClosure p) fun _ : σ => n)
    (R : Fin m → φ → idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ => n) (h : MvPolynomial σ (PrimeFieldClosure p)) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S] (x : Pt p (σ ⊕ ν) S)
    (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → Pt p ζ S),
    let c' := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)
    (derivationInProof_2 c' x 𝒜.D).coeff 0 ≠ 0 → evalDerivation c' x Θ 𝒜.W = 0 →
    (∀ f i, derivationInProof_2 c' x 𝒜.D * Z f i = evalDerivation c' x Θ (𝒜.z f i)) →
    (∀ f, derivationInProof_2 c' x 𝒜.D * β f = evalDerivation c' x Θ (𝒜.β f)) →
    ∃ q : Fin m → S, (∀ i f, q i = mvPolynomialIteratedPreimage (β f) (R i f) (Z f)) ∧
      ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ h) =
        ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * q i

section Input

open Classical in
theorem inlBound_12 (hGGIndepHspanHsize : BallEtaleSizedIteratesData) {γ σ ν ζ φ : Type}
    [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (n k e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ DegreeOneTransfer.LeadInlCarrier (σ ⊕ ν) φ) ℤ)
    (num : InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ DegreeOneTransfer.LeadInlCarrier (σ ⊕ ν) φ) ℤ) (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1) (hP : XIdentityGetCondition 𝒜 (n * k) e den cof num) (naturalInProof_78 : ℕ)
    (carrierInProof_29 : ∀ (R : Type) [CommRing R] (c : Option γ → R), (specialize c cof).totalDegree ≤ naturalInProof_78) :
    ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (PrimeFieldClosure p))
      (c : γ → WittVector p (PrimeFieldClosure p)),
      (∀ g, c' (some g) = c' none * c g) → ∀ (m : ℕ) (A : Fin m → idealMvPowerSeries (PrimeFieldClosure p) fun _ : σ => n)
      (R : Fin m → φ → idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ => n) (h : MvPolynomial σ (PrimeFieldClosure p)), h ≠ 0 →
      h.totalDegree ≤ e →
      (∀ i, A i ∈ submoduleDep p _ _ 1 k ∧ ∀ f, R i f ∈ submoduleDep p _ _ 1 k) → IsAlgClosedSubfieldCondition_3 𝒜 c A R h →
      ∀ (τ : DegreeOneTransfer.LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
      (∀ f, τ (.inl (DegreeOneTransfer.LeadInlCarrier.polynomialMvPolynomial_5 f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
      ∀ k'' ≥ n * k + 2 + naturalInProof_78, MvPolynomialDenCondition p _ n (specialize c' den) (fun l => specialize c' (num l))
        DegreeOneTransfer.LeadInlCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'' := by
  intro p _ c' c hc m A R h h0 he supportCoeff_37 hvalImpl τ s s' hs hτ k'' hk''
  obtain ⟨-, -, -, hpullImpl, hclear⟩ := hGGIndepHspanHsize p (ResidueGeometry.PrimeFieldClosure p) n
  choose R' hR' using fun i f => hclear k (R i f) hn ((supportCoeff_37 i).2 f)
  choose A' hA' using fun i => hclear k (A i) hn (supportCoeff_37 i).1
  have hk : ((n * k + 2 + naturalInProof_78 : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have inlInr : (0 : ℝ) ≤ naturalInProof_78 := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPullMembership_2 : ∀ i f b, pull p _ n (inlInr_26 (ι := σ ⊕ ν) b f) (R' i f) ∈
      submoduleDep p (fun _ => n) (ResidueGeometry.PrimeFieldClosure p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hpullImpl _ (injectiveInlInr b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact SupportMonomialSubsetWeightTheory.qMemSubmoduleDep (hR' i f).1)
  have hInrMembership : ∀ i j b, cexpInProof_3 p (ResidueGeometry.PrimeFieldClosure p) n (ι := σ ⊕ ν) j b (R' i) ∈
      submoduleDep p (fun _ => n) (ResidueGeometry.PrimeFieldClosure p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mulMemDep (submoduleDepMembership_2 hn _) (hPullMembership_2 i f b)
  have hPullMembership : ∀ i f, pull p _ n (inlInr_26 (ι := σ ⊕ ν) true f) (R' i f) ∈
      submoduleDep p (fun _ => n) (ResidueGeometry.PrimeFieldClosure p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hpullImpl _ (injectiveInlInr true f)).1 τ _ _ (pMemSubmoduleDep (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S]
      (x : Pt p (LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ) S),
      (mvPolynomialWittVector p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, mvPolynomialWittVector p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        mvPolynomialWittVector p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (ResidueGeometry.PrimeFieldClosure p) _ x (inlInr_32 p _ n (R' i) -
        grpOverInr p _ n (.inl (.inr (.inr 0))) * cexpInr p _ n (R' i)) = 0) ∧
      ev (ResidueGeometry.PrimeFieldClosure p) _ x (aevalIdentityInl p _ n (β := InrInlCarrier ζ φ) (specialize c' den) *
          grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.isOfFinOrderEqValuationIdentity s)) (aevalIdentity_19 e h)) -
        ∑ i, pull p _ n Sum.inl (aevalIdentityCof p _ n c' cof (A' i)) * inlInr_32 p _ n (R' i)) = 0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
    simp only [derivationIdentity_4] at h0 hrel
    set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c' g) with hcSImpl
    set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c g) with hcc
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
    obtain ⟨q, hqv, coeffInProof_59⟩ := hvalImpl S t Θ (fun f => hMvPolynomialSpecialises * evalDerivation cc t Θ (𝒜.β f))
      (fun f j => hMvPolynomialSpecialises * evalDerivation cc t Θ (𝒜.z f j)) (coeffNeZero hD) hΘ
      (fun f j => mulEqY hHahnSeriesIdentity_2 _) (fun f => mulEqY hHahnSeriesIdentity_2 _)
    have hQ : ∀ i f, q i = wittVector_19 p n S (hMvPolynomialSpecialises * evalDerivation cc t Θ (𝒜.β f)) *
        ev (ResidueGeometry.PrimeFieldClosure p) _ (fun j => hMvPolynomialSpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f) := fun i f => hqv i f
    have complexInProof_13 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f b)) * (hMvPolynomialSpecialises * evalDerivation cc t Θ (𝒜.z f j)) := fun f b j => by
      linear_combination hMvPolynomialSpecialises * hz f b j - x (.inr (some (f, b, j))) * hHahnSeriesIdentity_2
    have hValueEqZero_16 : ∀ i f b, ev (ResidueGeometry.PrimeFieldClosure p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) =
        wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f b))) ^ (n * k) *
          ev (ResidueGeometry.PrimeFieldClosure p) _ (fun j => hMvPolynomialSpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
      rw [(hpullImpl _ (injectiveInlInr b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ inlInr_26 b f) _ (coeffNeZero (hnuImpl f b)) (fun j => complexInProof_13 f b j)
    have hd : wittVector_19 p n S hMvPolynomialSpecialises * wittVector_19 p n S (derivationInProof_2 cc t 𝒜.D) = 1 := by
      rw [← map_mul, hHahnSeriesIdentity_2, map_one]
    have hcoordEach : ∀ i f b, ev (ResidueGeometry.PrimeFieldClosure p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) *
        wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) = wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f b))) ^ (n * k) *
          wittVector_19 p n S (derivationInProof_2 cc t 𝒜.D) * q i := fun i f b => by
      rw [hValueEqZero_16, hQ i f, map_mul]
      linear_combination -(wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f b))) ^ (n * k) *
        wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) *
        ev (ResidueGeometry.PrimeFieldClosure p) _ (fun j => hMvPolynomialSpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (ResidueGeometry.PrimeFieldClosure p) _ x (pull p _ n (inlInr_26 b f) (R' i f))) *
          ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) =
        wittVector_19 p n S (inrInl_2 (n * k) (x ∘ Sum.inl) (derivationInProof_2 cc t 𝒜.D) (fun f => evalDerivation cc t Θ (𝒜.β f)) j b) *
          q i := fun i j b => by
      simp only [inrInl_2, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul, Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f'))) * hcoordEach i f b
    have hprodImpl : ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (wittVector_19 p n S)).ne_zero
    have hPowBoundEqZero := congrArg (wittVector_19 p n S) hE1
    have hidImpl_2 := congrArg (wittVector_19 p n S) hidImpl
    simp only [map_mul, map_add, map_pow, map_prod] at hPowBoundEqZero hidImpl_2
    have hEquivPerm : ∀ i (j : Fin 4) b, ev (ResidueGeometry.PrimeFieldClosure p) _ x (cexpInProof_3 p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (ResidueGeometry.PrimeFieldClosure p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) := fun i j b => by
      simp only [cexpInProof_3, map_sum, map_mul, coeffIdentity_9 hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, inlInr_32, cexpInr, map_mul, map_add, map_mul, hEquivPerm, hEquivPerm, coeffIdentity_9 hn,
        coeffIdentity_9 hn, coeffIdentity_9 hn]
      refine (mul_left_inj' hprodImpl).1 ?_
      rw [zero_mul]
      linear_combination wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * wittVector_19 p n S (x (.inr none)) * hL i 2 true +
        q i * hPowBoundEqZero
    ·
      have hSubfieldIdentity_3 : ev (ResidueGeometry.PrimeFieldClosure p) _ x (aevalIdentityInl p _ n (β := InrInlCarrier ζ φ) (specialize c' den)) =
          wittVector_19 p n S (derivationInProof_2 cS (x ∘ Sum.inl) den) := by
        rw [aevalIdentityInl, map_pow, aevalIdentityEqCoeff_2 hn Sum.inl, derivationIdentity_4]
        rfl
      have tendstoInProof_16 := grpOverEqAeval (K := ResidueGeometry.PrimeFieldClosure p) hn (fun l => t (.inl l)) h
      have hSubfieldGt : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ => n) x
          (grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.isOfFinOrderEqValuationIdentity s)) (aevalIdentity_19 e h))) =
          wittVector_19 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
            q i := by
        rw [grpOverEqAeval hn, aeval_rename, aevalIdentity_38 he _ (fun l => wittVector_19 p n S (t (.inl l))) (fun l => by
          change wittVector_19 p n S (x (.inl (.inl (some (.inl l))))) =
            wittVector_19 p n S (x (.inl (.inl none))) * wittVector_19 p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← tendstoInProof_16, coeffInProof_59]
        rfl
      have hAv : ∀ i, ev (ResidueGeometry.PrimeFieldClosure p) _ x (pull p _ n Sum.inl (aevalIdentityCof p _ n c' cof (A' i))) =
          wittVector_19 p n S (derivationInProof_2 cS (x ∘ Sum.inl) cof) * (wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(hpullImpl _ Sum.inl_injective).2.2.1, aevalIdentityCof, map_mul, map_pow,
          aevalIdentityEqCoeff_2 hn (fun a => a), (hpullImpl _ injectiveInProof_22).2.2.1, derivationIdentity_4,
          (hA' i).2.2 S ((x ∘ Sum.inl) ∘ LeadInlCarrier.isOfFinOrderEqValuationIdentity) (fun l => t (.inl l)) (coeffNeZero hN)
            (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, hSubfieldIdentity_3, hSubfieldGt, map_sum]
      simp only [map_mul, hAv, inlInr_32, coeffIdentity_9 hn, hEquivPerm]
      refine (mul_left_inj' hprodImpl).1 ?_
      rw [zero_mul]
      have hs : (∑ i, wittVector_19 p n S (derivationInProof_2 cS (x ∘ Sum.inl) cof) * (wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) * (wittVector_19 p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (ResidueGeometry.PrimeFieldClosure p) _ x (pull p _ n (inlInr_26 true f) (R' i f)))) *
            ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) =
          wittVector_19 p n S (derivationInProof_2 cS (x ∘ Sum.inl) cof) * wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
            wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * wittVector_19 p n S (inrInl_2 (n * k) (x ∘ Sum.inl)
              (derivationInProof_2 cc t 𝒜.D) (fun f => evalDerivation cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) * q i := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (wittVector_19 p n S (derivationInProof_2 cS (x ∘ Sum.inl) cof) * wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) * wittVector_19 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
        q i) * hidImpl_2 - hs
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
      ((hpullImpl _ injectiveInProof_22).1 1 _ _ (by rw [Pi.one_comp]; exact SupportMonomialSubsetWeightTheory.qMemSubmoduleDep (hA' i).1))) ?_
    have := carrierInProof_29 (WittVector p (ResidueGeometry.PrimeFieldClosure p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ naturalInProof_78 := by exact_mod_cast this
    linarith
  · exact evalConditionDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end Input

section HyperbolicUniformPointsCondition
variable {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}

private theorem valueNonneg_123 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem powLeMul_16 (x : F) (m : ℕ) : ht (x ^ m) ≤ m * ht x := by
  induction m with
  | zero => simp [singleIdentity_7]
  | succ m ih =>
    rw [pow_succ]
    have := mulLeAdd_2 (x ^ m) x
    push_cast
    linarith

private theorem sumLeCard_2 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (Real.log 2 + ht (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_19]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := addLeLog_2 (y a) (∑ i ∈ s, y i)
    linarith

private theorem derivationLeCard (hQ : NumberFieldQuotOfSizeCondition G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded g P) (c : γ → F) (x : ι → F) :
    ht (derivationInProof_2 c x P) ≤ G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) := by
  have h1 : Bounded g (1 : MvPolynomial (γ ⊕ ι) ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have h := hQ g F (γ ⊕ ι) (Sum.elim c x) (derivationInProof_2 c x P) ⟨P, 1, hP, h1, by simp, by
    rw [map_one, one_mul]; rfl⟩
  simpa [Fintype.sum_sum_type] using h

private theorem cardBound_98 (hQ : NumberFieldQuotOfSizeCondition G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : NatDegreeBoundedDegreeCondition g P) (c : γ → F) (x : ι → F)
    (ϑ : F) : ht (evalDerivation c x ϑ P) ≤
      (g + 1) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
  unfold evalDerivation
  rw [Polynomial.eval₂_eq_sum_range]
  refine (sumLeCard_2 _ _).trans ?_
  have hValuePos_4 := valueNonneg_123 ϑ
  have hS : 0 ≤ ∑ j, ht (c j) + ∑ l, ht (x l) :=
    add_nonneg (Finset.sum_nonneg fun j _ => valueNonneg_123 _) (Finset.sum_nonneg fun l _ => valueNonneg_123 _)
  have differentiableOnEqExp : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : 0 ≤ Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ := by positivity
  calc ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (derivationInProof_2 c x (P.coeff i) * ϑ ^ i))
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1),
          (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := mulLeAdd_2 (derivationInProof_2 c x (P.coeff i)) (ϑ ^ i)
        have h2 := derivationLeCard hQ (hP.2 i) c x
        have h3 := powLeMul_16 ϑ i
        have hi' : (i : ℝ) ≤ g := by
          have := Finset.mem_range.1 hi
          have := hP.1
          exact_mod_cast (by omega : i ≤ g)
        have h4 : (i : ℝ) * ht ϑ ≤ g * ht ϑ := mul_le_mul_of_nonneg_right hi' hValuePos_4
        linarith
    _ = (P.natDegree + 1 : ℕ) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        have := hP.1
        push_cast
        exact_mod_cast (by omega : P.natDegree + 1 ≤ g + 1)

end HyperbolicUniformPointsCondition

def arithmeticInProof_111 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (1 + g + g * g) + g * g) + G g * (1 + g + g * g)

theorem derivationLeMul {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ} (hQ : NumberFieldQuotOfSizeCondition G)
    {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ} {D : MvPolynomial (γ ⊕ ι) ℤ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hD : Bounded g D) (hP : NatDegreeBoundedDegreeCondition g P)
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (c : γ → F) (x : ι → F) (ϑ : F) (J : ℝ) (hJImpl : 1 ≤ J)
    (hc : ∀ j, ht (c j) ≤ J) (hx : ∀ l, ht (x l) ≤ g * J) (hValuePos_4 : ht ϑ ≤ g * J) :
    ht (evalDerivation c x ϑ P / derivationInProof_2 c x D) ≤ arithmeticInProof_111 G g * J := by
  have hJ0Impl : 0 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hγ' : (card γ : ℝ) ≤ g := by exact_mod_cast hγ
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hSc : ∑ j, ht (c j) ≤ g * J := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * J := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * J := mul_le_mul_of_nonneg_right hγ' hJ0Impl
  have hSLeStep : ∑ l, ht (x l) ≤ g * (g * J) := by
    calc ∑ l, ht (x l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hx l
      _ = card ι * (g * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * J) := mul_le_mul_of_nonneg_right hι' (by positivity)
  have hA : 1 + (∑ j, ht (c j) + ∑ l, ht (x l)) ≤ (1 + g + g * g) * J := by nlinarith
  have hG0Impl : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have encodeInProof_10 := mul_le_mul_of_nonneg_left hA hG0Impl
  have hD' := derivationLeCard hQ hD c x
  have hR := cardBound_98 hQ hP c x ϑ
  have differentiableOnEqExp : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hMulEqMulLeMulOfNonnegLeft_7 : (g : ℝ) * ht ϑ ≤ g * (g * J) := mul_le_mul_of_nonneg_left hValuePos_4 hg0
  have hinImpl : Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ ≤
      (1 + G g * (1 + g + g * g) + g * g) * J := by nlinarith
  have hR' : ht (evalDerivation c x ϑ P) ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) :=
    hR.trans (mul_le_mul_of_nonneg_left hinImpl (by positivity))
  calc ht (evalDerivation c x ϑ P / derivationInProof_2 c x D) ≤ ht (evalDerivation c x ϑ P) + ht (derivationInProof_2 c x D) :=
        logBound_11 _ _
    _ ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) + G g * ((1 + g + g * g) * J) :=
        add_le_add hR' (hD'.trans encodeInProof_10)
    _ = arithmeticInProof_111 G g * J := by unfold arithmeticInProof_111; push_cast; ring

end Arithmetic.LeadInlCarrier.ArithmeticCondition_3
