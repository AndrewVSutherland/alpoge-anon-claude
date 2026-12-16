import P.ArithmeticMiyaokaYau.SearchProcedure.AckBoundAndGt
noncomputable section
namespace Arithmetic.EffectiveFormImpl.ParConstTheory
open Arithmetic.EffectiveFormImpl MvPolynomial
open scoped Classical

def univOfFinite {α : Type} (h : Finite α) : Finset α := @Finset.univ _ (@Fintype.ofFinite _ h)

variable (CharZeroGeneralTypeCondition : V.EffectiveForm.MvPolynomialBoundedDegreeCondition) (D : PureEtaleCoordinatesSubmoduleData) {Γ : EtaleCoordinates}
include CharZeroGeneralTypeCondition D

theorem sumGt_59 {K : Γ.P → Type} (s : ∀ π, Finset (K π)) (hs : lamInProof fun π => (s π).card)
    {φ : ∀ π, Γ.X π → K π → ℂ} (h : ComapDistinctCondition Γ K φ) : SubmoduleAckBoundCondition Γ fun π x => ∑ k ∈ s π, φ π x k :=
  (aevalGt CharZeroGeneralTypeCondition D (fun π => ∑ k ∈ s π, X k) (lamGtPrimrec (g := fun π => 1 + (s π).card) ((lamInProof.const 1).add hs)
    fun π => effectiveFormMembership CharZeroGeneralTypeCondition _ _ fun k _ => mvPolynomialBound_3 CharZeroGeneralTypeCondition k) h).congr fun _ _ => by simp

theorem prodGt_57 {K : Γ.P → Type} (s : ∀ π, Finset (K π)) (hs : lamInProof fun π => (s π).card)
    {φ : ∀ π, Γ.X π → K π → ℂ} (h : ComapDistinctCondition Γ K φ) : SubmoduleAckBoundCondition Γ fun π x => ∏ k ∈ s π, φ π x k :=
  (aevalGt CharZeroGeneralTypeCondition D (fun π => ∏ k ∈ s π, X k) (lamGtPrimrec (g := fun π => (s π).card * 1) (hs.mul (.const 1))
    fun π => effectiveFormMembership_2 CharZeroGeneralTypeCondition _ _ fun k _ => mvPolynomialBound_3 CharZeroGeneralTypeCondition k) h).congr fun _ _ => by simp

theorem sumGt_35 {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} (hs : lamInProof fun π => (s π).card)
    (h : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      SubmoduleAckBoundCondition Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : SubmoduleAckBoundCondition Γ fun π x => ∑ j ∈ s π, φ π x j :=
  (sumGt_59 CharZeroGeneralTypeCondition D (K := fun π => s π) (fun _ => Finset.univ) (hs.lamInProof_2 fun _ => by simp)
    (φ := fun π x k => φ π x k.1) (ComapDistinctCondition.intro fun Γ' ρ k => h Γ' ρ (fun π => (k π).1) fun π => (k π).2)).congr
    fun π x => (Finset.sum_coe_sort (s π) (φ π x)).symm

theorem prodGt_44 {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} (hs : lamInProof fun π => (s π).card)
    (h : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      SubmoduleAckBoundCondition Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : SubmoduleAckBoundCondition Γ fun π x => ∏ j ∈ s π, φ π x j :=
  (prodGt_57 CharZeroGeneralTypeCondition D (K := fun π => s π) (fun _ => Finset.univ) (hs.lamInProof_2 fun _ => by simp)
    (φ := fun π x k => φ π x k.1) (ComapDistinctCondition.intro fun Γ' ρ k => h Γ' ρ (fun π => (k π).1) fun π => (k π).2)).congr
    fun π x => (Finset.prod_coe_sort (s π) (φ π x)).symm

theorem detGt_4 {n : Γ.P → ℕ} {M : ∀ π, Γ.X π → Matrix (Fin (n π)) (Fin (n π)) ℂ} (hn : lamInProof n)
    (h : ComapDistinctCondition Γ (fun π => Fin (n π) × Fin (n π)) fun π x j => M π x j.1 j.2) : SubmoduleAckBoundCondition Γ fun π x => (M π x).det :=
  (aevalGt CharZeroGeneralTypeCondition D (fun π => (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin (n π) × Fin (n π)) ℤ)).det)
    (lamGtPrimrec (g := fun π => n π * (1 + n π)) (hn.mul ((lamInProof.const 1).add hn)) fun π => by
      simpa using effectiveFormBoundedDegree CharZeroGeneralTypeCondition (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin (n π) × Fin (n π)) ℤ))
        fun i j => by simpa using mvPolynomialBound_3 CharZeroGeneralTypeCondition (i, j)) h).congr fun π x => by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp

theorem sumGt_50 {K : Γ.P → Type} (hK : FormsNcardCondition K) {φ : ∀ π, Γ.X π → K π → ℂ} (h : ComapDistinctCondition Γ K φ) :
    SubmoduleAckBoundCondition Γ fun π x => ∑ k ∈ univOfFinite (hK.1 π), φ π x k :=
  sumGt_59 CharZeroGeneralTypeCondition D _ (hK.2.lamInProof_2 fun π => by
    letI := hK.1 π
    letI : Fintype (K π) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact le_of_eq Finset.card_univ) h

theorem submoduleGtLinearIndependent {I J : Γ.P → Type} {a : ∀ π, Γ.X π → I π → J π → ℂ} (hI : FormsNcardCondition I) (hJImpl : FormsNcardCondition J)
    (ha : ComapDistinctCondition Γ (fun π => I π × J π) fun π x j => a π x j.1 j.2) :
    submoduleInProof_43 Γ fun π x => LinearIndependent ℂ (a π x) := by
  refine (D.encodeInProof_3 (W := I)
    (R := fun π x g => (∀ j, ∑ i ∈ univOfFinite (hI.1 π), g i * a π x i j = 0) → ∀ i, g i = 0)
    fun Γ' ρ c hc => D.imp (D.encodeInProof (hJImpl.comp ρ.powDvdIdeal) fun Γ'' ρ' j =>
      submoduleIdentity_70 D (sumGt_50 CharZeroGeneralTypeCondition D (hI.comp (ρ'.trans ρ).powDvdIdeal) (ComapDistinctCondition.intro fun hGt_36 matrixInProof_984 i =>
        mulGt_25 CharZeroGeneralTypeCondition D (hc.denumerableIdentity (matrixInProof_984.trans ρ') i) (ha.denumerableIdentity ((matrixInProof_984.trans ρ').trans ρ) fun π => (i π, j (matrixInProof_984.par π)))))
        (constCastZeroGt CharZeroGeneralTypeCondition D))
      (D.encodeInProof (hI.comp ρ.powDvdIdeal) fun Γ'' ρ' i => submoduleIdentity_70 D (hc.denumerableIdentity ρ' i) (constCastZeroGt CharZeroGeneralTypeCondition D))).congr fun π x => ?_
  letI := hI.1 π
  letI : Fintype (I π) := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  refine forall_congr' fun g => imp_congr ?_ Iff.rfl
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rfl

end Arithmetic.EffectiveFormImpl.ParConstTheory
