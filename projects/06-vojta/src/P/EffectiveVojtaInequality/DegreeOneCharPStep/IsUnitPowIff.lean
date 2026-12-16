module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
public import P.EffectiveVojtaInequality.ModelProximityRelations.ValuationIdentity
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg
public import P.EffectiveVojtaInequality.SizeArithmetic.MonomialIsLt
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.PderivLogHeight

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V.UniformlyEncardCondition Arithmetic.V.FinitePlaceCoreTheory Arithmetic.V.FinitePlaceCoreTheory.EvalNotFalseTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Fintype (card)
open Arithmetic.V.EffectiveForm.SizeCalculus.MvPolynomialPolynomialCondition_7 (boundedDegree boundedDegree_3 boundedDegree_4)
open Arithmetic.V.EffectiveForm.HeightBounds.MvPolynomialIsHomogeneousCondition_11 (boundedDegreeRename)

namespace LiftPrimeCondition_3
open Polynomial

variable {σ : Type}

theorem boundedDegreeMvPolynomial_3 (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded]

theorem boundedDegreeMvPolynomial_2 : Bounded 0 (1 : MvPolynomial σ ℤ) := by
  simp [Bounded, MvPolynomial.support_one]

theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  simp [Bounded, MvPolynomial.support_X, MvPolynomial.totalDegree_X]

theorem boundedDegree_7 {a b : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (h : a ≤ b) (hP : NatDegreeBoundedDegreeCondition a P) :
    NatDegreeBoundedDegreeCondition b P :=
  ⟨hP.1.trans h, fun k => boundedDegree h (hP.2 k)⟩

theorem boundedDegreeMemRange_2 {a c N : ℕ} (f : ℕ → MvPolynomial σ ℤ) (hf : ∀ i, Bounded a (f i)) (hN : N + 1 ≤ 2 ^ c) :
    Bounded (a + c) (∑ i ∈ Finset.range (N + 1), f i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (hf i).1.trans (by omega)), ?_⟩
  refine (Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeffBound _ f).trans ?_
  calc ∑ i ∈ Finset.range (N + 1), Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff (f i) ≤ ∑ _i ∈ Finset.range (N + 1), 2 ^ a :=
        Finset.sum_le_sum fun i _ => (hf i).2
    _ = (N + 1) * 2 ^ a := by simp
    _ ≤ 2 ^ c * 2 ^ a := Nat.mul_le_mul_right _ hN
    _ = 2 ^ (a + c) := by rw [pow_add, mul_comm]

theorem mvPolynomialOptionEquivLeft {a b : ℕ} {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : NatDegreeBoundedDegreeCondition a P)
    (hQ : NatDegreeBoundedDegreeCondition b Q) : NatDegreeBoundedDegreeCondition (2 * a + b) (P * Q) := by
  refine ⟨(natDegree_mul_le).trans (by have := hP.1; have := hQ.1; omega), fun k => ?_⟩
  have hsum : (P * Q).coeff k = ∑ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i * (if i ≤ k then Q.coeff (k - i) else 0) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rw [hsum]
  refine boundedDegree (by omega) (boundedDegreeMemRange_2 (a := a + b) (c := a) _ (fun i => ?_) ?_)
  · split_ifs
    · exact boundedDegree_3 (hP.2 i) (hQ.2 _)
    · rw [mul_zero]; exact boundedDegreeMvPolynomial_3 _
  · exact (Nat.succ_le_succ hP.1).trans (Nat.lt_two_pow_self)

theorem powZeroPolynomial {a : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (hP : NatDegreeBoundedDegreeCondition a P) (k : ℕ) :
    NatDegreeBoundedDegreeCondition (k * (2 * a)) (P ^ k) := by
  induction k with
  | zero =>
    refine ⟨by simp, fun j => ?_⟩
    rw [pow_zero, coeff_one]
    split_ifs
    · exact boundedDegree (Nat.zero_le _) boundedDegreeMvPolynomial_2
    · exact boundedDegreeMvPolynomial_3 _
  | succ k ih =>
    rw [pow_succ']
    exact boundedDegree_7 (le_of_eq (by ring)) (mvPolynomialOptionEquivLeft hP ih)

theorem polynomialInProof_31 {a b : ℕ} {c : MvPolynomial σ ℤ} {P : Polynomial (MvPolynomial σ ℤ)} (hc : Bounded a c)
    (hP : NatDegreeBoundedDegreeCondition b P) : NatDegreeBoundedDegreeCondition (a + b) (C c * P) :=
  ⟨natDegree_C_mul_le c P |>.trans (hP.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [coeff_C_mul]; exact boundedDegree_3 hc (hP.2 k)⟩


variable {γ Φ B : Type} {s : ℕ}

theorem boundedDegreeMvPolynomial_95 {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (h : Bounded g q) : Bounded g (mvPolynomialInProof_162 q) :=
  boundedDegreeRename _ h

theorem mvPolynomialInProof_968 {g : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h : NatDegreeBoundedDegreeCondition g q) :
    NatDegreeBoundedDegreeCondition g (q.map mvPolynomialInProof_162) :=
  ⟨natDegree_map_le.trans h.1, fun k => by rw [coeff_map]; exact boundedDegreeMvPolynomial_95 (h.2 k)⟩

theorem boundedDegreeMvPolynomial_113 (j : Bool) : Bounded 1 (mvPolynomialInProof_398 (γ := γ) (s := s) j) :=
  boundedDegreeMvPolynomial _

theorem boundedDegreeCard_19 {g : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ} (hdl : Bounded g dl) (a b : ℕ) :
    Bounded (a * g + 2 * (b + 1)) (valuationEqSubring dl a b) :=
  boundedDegree (le_of_eq (by ring))
    (boundedDegree_3 (boundedDegree_4 (boundedDegreeMvPolynomial_95 hdl) a) (boundedDegree_4 (boundedDegree_3 (boundedDegreeMvPolynomial_113 false) (boundedDegreeMvPolynomial_113 true)) (b + 1)))

theorem boundedDegreeToNat {g p t : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ} (hdl : Bounded g dl) {a b k : ℕ} (j : Bool)
    {z : ℤ} {P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)} (hP : NatDegreeBoundedDegreeCondition p P)
    (ht : ((b : ℤ) + 1 + z).toNat ≤ t) : NatDegreeBoundedDegreeCondition (a * g + (b + 1) + t + p) (polynomialMvPolynomial_4 dl a b k j z P) := by
  have hc : Bounded ((a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1)
      (mvPolynomialInProof_162 dl ^ (a - k) * mvPolynomialInProof_398 (!j) ^ (b + 1) * mvPolynomialInProof_398 j ^ ((b : ℤ) + 1 + z).toNat) :=
    boundedDegree_3 (boundedDegree_3 (boundedDegree_4 (boundedDegreeMvPolynomial_95 hdl) (a - k)) (boundedDegree_4 (boundedDegreeMvPolynomial_113 _) (b + 1)))
      (boundedDegree_4 (boundedDegreeMvPolynomial_113 j) _)
  have hak : (a - k) * g ≤ a * g := Nat.mul_le_mul_right _ (Nat.sub_le a k)
  exact boundedDegree_7 (by omega) (polynomialInProof_31 hc hP)

theorem polynomialMvPolynomial_65 : NatDegreeBoundedDegreeCondition 0 (1 : Polynomial (MvPolynomial σ ℤ)) := by
  simpa using powZeroPolynomial (a := 0) (P := (1 : Polynomial (MvPolynomial σ ℤ))) ⟨by simp, fun k => by
    rw [coeff_one]; split_ifs
    · exact boundedDegreeMvPolynomial_2
    · exact boundedDegreeMvPolynomial_3 _⟩ 0


theorem mvPolynomialInProof_732 [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : ModelInProof γ s Φ B} (hM : CardBoundedDegreeCondition g 𝓜)
    (f : Φ) : NatDegreeBoundedDegreeCondition g (polynomialMvPolynomial_41 𝓜 f) :=
  mvPolynomialInProof_968 (hM.2.2.2.1 f)

theorem boundedDegreeMvPolynomial_96 [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : ModelInProof γ s Φ B}
    (hM : CardBoundedDegreeCondition g 𝓜) {κ : FrameTopSideSideData Φ B s} (hκ : NatAbsCondition g κ) (a b : ℕ) (i : TowerConstantsImpl Φ s) :
    NatDegreeBoundedDegreeCondition (a * g + (b + 1) + (b + 2 + 2 * g) + 3 * g) (towerConstantsPolynomial 𝓜 a b κ i) := by
  rcases i with (_ | f) | (_ | i) | i
  · exact boundedDegreeToNat hM.2.1 _ (boundedDegree_7 (by omega) (mvPolynomialInProof_732 hM _)) (by omega)
  · exact boundedDegreeToNat hM.2.1 _ (boundedDegree_7 (by omega)
      (mvPolynomialOptionEquivLeft (mvPolynomialInProof_732 hM f) (mvPolynomialInProof_732 hM _))) (by omega)
  · exact boundedDegreeToNat hM.2.1 _ (boundedDegree_7 (Nat.zero_le _) polynomialMvPolynomial_65) (by omega)
  · have := hκ.1 i
    exact boundedDegreeToNat hM.2.1 _ (boundedDegree_7 (by omega) (mvPolynomialInProof_732 hM _)) (by omega)
  · have := hκ.1 i
    have := hκ.2
    exact boundedDegreeToNat hM.2.1 _ (boundedDegree_7 (by omega) (mvPolynomialInProof_732 hM _)) (by omega)

theorem mvPolynomialFrame_3 [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : ModelInProof γ s Φ B}
    (hM : CardBoundedDegreeCondition g 𝓜) (κ : FrameTopSideSideData Φ B s) {l D : ℕ} (hl : l ≤ g) (hD : D ≤ g) (a b : ℕ) :
    NatDegreeBoundedDegreeCondition (a * g + (b + 1) + (b + 2 + 2 * g) + 6 * g * g) (polynomialMvPolynomial_45 𝓜 l D a b κ) := by
  have hP := mvPolynomialOptionEquivLeft (powZeroPolynomial (mvPolynomialInProof_732 hM (𝓜.primrecGtUnpair_2 κ.frame)) l)
    (powZeroPolynomial (mvPolynomialInProof_732 hM κ.top) D)
  have hlg := Nat.mul_le_mul_right (2 * g) hl
  have hCastSuccIdentity := Nat.mul_le_mul_right (2 * g) hD
  exact boundedDegreeToNat hM.2.1 _ (boundedDegree_7 (by nlinarith) hP) (by omega)

theorem addBound_369 {φ : Type} [Fintype φ] {κ : φ → FrameTopSideSideData Φ B s} {g : ℕ} (hs : s ≤ g) (hφ : card φ ≤ g)
    (hκ : ∀ f, NatAbsCondition g (κ f)) : succMaxLe κ ≤ g * (g * g + g) := by
  have hf : ∀ f, ∑ i, ((κ f).e i).natAbs + (κ f).N ≤ g * g + g := fun f => by
    have h1 : ∑ i, ((κ f).e i).natAbs ≤ ∑ _i : Fin s, g := Finset.sum_le_sum fun i _ => (hκ f).1 i
    have h2 : s * g ≤ g * g := Nat.mul_le_mul_right _ hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have := (hκ f).2
    omega
  calc succMaxLe κ ≤ ∑ _f : φ, (g * g + g) := Finset.sum_le_sum fun f _ => hf f
    _ = card φ * (g * g + g) := by simp
    _ ≤ g * (g * g + g) := Nat.mul_le_mul_right _ hφ

def isUnitPowIff (g a b : ℕ) : ℕ := a * g + 2 * (b + 1) + (b + 2 + 2 * g) + 6 * g * g + 3 * g

theorem valuationIdentity_114 [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : ModelInProof γ s Φ B} (hM : CardBoundedDegreeCondition g 𝓜)
    {φ : Type} [Fintype φ] (κ : φ → FrameTopSideSideData Φ B s) {l D : ℕ} (hl : l ≤ g) (hD : D ≤ g) (hκ : ∀ f, NatAbsCondition g (κ f)) :
    BoundedDegreeCondition_2 (isUnitPowIff g (l + D + 2) (succMaxLe κ)) (valuationIdentity_6 𝓜 κ l D) := by
  unfold isUnitPowIff
  refine ⟨boundedDegree (by nlinarith) (boundedDegreeCard_19 hM.2.1 _ _),
    boundedDegree_7 (by nlinarith) (mvPolynomialInProof_968 hM.2.2.1),
    fun f i => boundedDegree_7 (by nlinarith) (boundedDegreeMvPolynomial_96 hM (hκ f) _ _ i),
    fun f => boundedDegree_7 (by nlinarith) (mvPolynomialFrame_3 hM (κ f) hl hD _ _)⟩

theorem powLePowRightMulLeMulRightLe {G : ℕ → ℕ} (hG : ValuationCondition G) {g a b : ℕ} (ha : a ≤ g + 2) (hb : b ≤ g * (g * g + g)) :
    isUnitPowIff g a b ≤ G (G g) := by
  have h1 : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 := hG.2 (G g)
  have hagImpl := Nat.mul_le_mul_right g ha
  have h3 : isUnitPowIff g a b ≤ 4 * ((g + 2) ^ 2 * (g + 2)) := by unfold isUnitPowIff; nlinarith
  have h4 : (g + 2) ^ 2 * (g + 2) ≤ G g * G g := Nat.mul_le_mul h1 (by nlinarith)
  have h5 : G g + 2 ≤ (G g + 2) ^ G g := Nat.le_self_pow (by nlinarith) _
  have h6Impl : G g * G g ≤ (G g + 2) ^ 2 := by nlinarith
  rw [pow_add] at h2
  calc isUnitPowIff g a b ≤ 4 * (G g * G g) := h3.trans (Nat.mul_le_mul_left _ h4)
    _ ≤ (G g + 2) ^ G g * (G g + 2) ^ 2 := Nat.mul_le_mul (by nlinarith) h6Impl
    _ ≤ G (G g) := h2


end LiftPrimeCondition_3

open LiftPrimeCondition_3 in
theorem valuationIdentity_33 : LiftPrimeCondition_3 := by
  intro G G' hL γ Φ B _ _ _ s 𝓜 φ _ κ l D g hM hg hκ
  refine ⟨valuationIdentity_6 𝓜 κ l D, ?_, ?_, ?_, ?_⟩
  · have hb : succMaxLe κ ≤ g * (g * g + g) := addBound_369 (by have := hM.1; omega) (by omega) hκ
    have hle : isUnitPowIff g (l + D + 2) (succMaxLe κ) ≤ G' g :=
      Lift.le hL (i := 2) (powLePowRightMulLeMulRightLe hL.1 (by omega) hb) (by norm_num)
    obtain ⟨h1, h2, h3, h4⟩ := valuationIdentity_114 hM κ (l := l) (D := D) (by omega) (by omega) hκ
    exact ⟨boundedDegree hle h1, boundedDegree_7 hle h2, fun f i => boundedDegree_7 hle (h3 f i),
      fun f => boundedDegree_7 hle (h4 f)⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : derivationInProof_2 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      show derivationInProof_2 c x (valuationEqSubring _ _ _) = 0
      rw [derivationIdentity_27, h, zero_pow (by omega), zero_mul])
    have hW' : evalDerivation c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← mvPolynomialEqInl]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ (fun f => (derivationInProof_2 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * evalDerivation c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    show evalDerivation c x Θ (Polynomial.derivative (𝓜.W.map mvPolynomialInProof_162)) ≠ 0
    rw [Polynomial.derivative_map, mvPolynomialEqInl]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW hZImpl hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
    have hValuationEqOne : IsUnit (derivationInProof_2 c' x (valuationIdentity_6 𝓜 κ l D).D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have hIsUnitIdentity := hValuationEqOne
    change IsUnit (derivationInProof_2 c' x (valuationEqSubring _ _ _)) at hIsUnitIdentity
    rw [derivationIdentity_27, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega), IsUnit.mul_iff] at hIsUnitIdentity
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := hIsUnitIdentity
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * evalDerivation c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have hvImpl : ∀ f, derivationInProof_2 c' (x ∘ Sum.inl) 𝓜.dl * v f = evalDerivation c' (x ∘ Sum.inl) Θ (𝓜.el f) := fun f => by
      rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : evalDerivation c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← mvPolynomialEqInl]; exact hW
    have hZ' : Z = (κ f).towerImpl 𝓜 v u := funext fun i => hValuationEqOne.mul_left_cancel ((hZImpl i).trans
      (derivationIdentity_17 𝓜 hvImpl u hx (κ f) (by omega) (natAbsBound_6 κ f) i))
    have hβ' : β = (κ f).mvPolynomialInProof_4 𝓜 l D v u := hValuationEqOne.mul_left_cancel (hβ.trans
      (derivationIdentity_15 𝓜 hvImpl u hx (κ f) (by omega) (leAddLeftSingleLeSumLe κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' hvImpl
  · intro F _ c t ϑ v u hdl hW hvImpl x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, derivationInProof_2 c (x ∘ Sum.inl) 𝓜.dl * v f = evalDerivation c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact hvImpl
    have hD : derivationInProof_2 c x (valuationIdentity_6 𝓜 κ l D).D ≠ 0 := by
      show derivationInProof_2 c x (valuationEqSubring _ _ _) ≠ 0
      rw [derivationIdentity_27, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · show evalDerivation c x ϑ (𝓜.W.map mvPolynomialInProof_162) = 0
      rw [mvPolynomialEqInl]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact derivationIdentity_17 𝓜 hv' u hx (κ f) (by omega) (natAbsBound_6 κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact derivationIdentity_15 𝓜 hv' u hx (κ f) (by omega) (leAddLeftSingleLeSumLe κ f)

end Arithmetic.V.EffectiveForm.ModelProximityRelations
