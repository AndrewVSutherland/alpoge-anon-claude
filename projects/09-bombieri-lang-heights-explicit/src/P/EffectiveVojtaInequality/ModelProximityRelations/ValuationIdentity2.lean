module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
public import P.EffectiveVojtaInequality.ModelProximityRelations.ValuationIdentity
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg

public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework Arithmetic.V.FinitePlaceCoreTheory Arithmetic.V.FinitePlaceCoreTheory.EvalNotFalseTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Fintype (card)

section PairFilterLogUpdateCommData
open MvPolynomial Arithmetic.WittVectorMethod.NumberFieldSide
variable {σ τ : Type}

private def supportSupportCoeff (q : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  ∑ k ∈ q.support, supportCoeff (q.coeff k)

private def NatDegreeCoeffCondition_23 (n : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ n ∧ (∀ k, (q.coeff k).totalDegree ≤ n) ∧ supportSupportCoeff q ≤ 2 ^ n

private theorem supportCoeffIdentity_11 {q : Polynomial (MvPolynomial σ ℤ)} {S : Finset ℕ}
    (h : q.support ⊆ S) : supportSupportCoeff q = ∑ k ∈ S, supportCoeff (q.coeff k) :=
  Finset.sum_subset h fun k _ hk => by rw [Polynomial.notMem_support_iff.1 hk, supportCoeffEqZero]

private theorem addBound_490 (p q : Polynomial (MvPolynomial σ ℤ)) :
    supportSupportCoeff (p + q) ≤ supportSupportCoeff p + supportSupportCoeff q := by
  classical
  rw [supportCoeffIdentity_11 (Polynomial.support_add (p := p) (q := q)),
    supportCoeffIdentity_11 (Finset.subset_union_left (s₂ := q.support)),
    supportCoeffIdentity_11 (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact supportCoeffBound_3 _ _

private theorem sumBound_196 {ι : Type} (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    supportSupportCoeff (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportSupportCoeff (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportSupportCoeff]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (addBound_490 _ _).trans (Nat.add_le_add_left ih _)

private theorem polynomialEqSupportCoeff (k : ℕ) (c : MvPolynomial σ ℤ) :
    supportSupportCoeff (Polynomial.monomial k c) = supportCoeff c := by
  rw [supportCoeffIdentity_11 (Polynomial.support_monomial_subset k c), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]

private theorem mulBoundInProof_477 (p q : Polynomial (MvPolynomial σ ℤ)) :
    supportSupportCoeff (p * q) ≤ supportSupportCoeff p * supportSupportCoeff q := by
  calc supportSupportCoeff (p * q)
      = supportSupportCoeff (∑ i ∈ p.support, ∑ j ∈ q.support,
          Polynomial.monomial (i + j) (p.coeff i * q.coeff j)) := by
        congr 1
        conv_lhs => rw [p.as_sum_support, q.as_sum_support]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Polynomial.monomial_mul_monomial]
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, supportCoeff (p.coeff i) * supportCoeff (q.coeff j) :=
        (sumBound_196 _ _).trans <| Finset.sum_le_sum fun i _ =>
          (sumBound_196 _ _).trans <| Finset.sum_le_sum fun j _ =>
            (polynomialEqSupportCoeff _ _).trans_le (supportCoeffBound_2 _ _)
    _ = supportSupportCoeff p * supportSupportCoeff q := by rw [supportSupportCoeff, supportSupportCoeff, Finset.sum_mul_sum]

private theorem supportCoeffBound_9 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    supportCoeff (rename f P) ≤ supportCoeff P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [rename_monomial, supportCoeffLeNatAbs]

private theorem boundedDegree {m n : ℕ} {P : MvPolynomial σ ℤ} (h : m ≤ n)
    (hP : Bounded m P) :
    Bounded n P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem boundedDegree_3 {m n : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded m P)
    (hQ : Bounded n Q) :
    Bounded (m + n) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (supportCoeffBound_2 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem boundedDegree_4 {n : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded n P) (k : ℕ) :
    Bounded (k * n) (P ^ k) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact boundedDegree_3 ih hP

private theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, (supportCoeffLeNatAbs (Finsupp.single i 1) 1).trans_le (by norm_num)⟩

private theorem boundedDegreeRename {n : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ}
    (hP : Bounded n P) :
    Bounded n (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (supportCoeffBound_9 f P).trans hP.2⟩

private theorem powLePowRightTwoPos_5 {m n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : m ≤ n)
    (hq : NatDegreeCoeffCondition_23 m q) : NatDegreeCoeffCondition_23 n q :=
  ⟨hq.1.trans h, fun k => (hq.2.1 k).trans h, hq.2.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem polynomialNatDegreeMulLe {m n : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)}
    (hp : NatDegreeCoeffCondition_23 m p) (hq : NatDegreeCoeffCondition_23 n q) : NatDegreeCoeffCondition_23 (m + n) (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), fun k => ?_,
    (mulBoundInProof_477 p q).trans (by rw [pow_add]; exact Nat.mul_le_mul hp.2.2 hq.2.2)⟩
  rw [Polynomial.coeff_mul]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp.2.1 _) (hq.2.1 _)))

private theorem polynomialMvPolynomial_99 : NatDegreeCoeffCondition_23 0 (1 : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_one]; split_ifs <;> simp
  · rw [← Polynomial.monomial_zero_one, polynomialEqSupportCoeff, supportCoeffEqOne]; simp

private theorem powZeroZeroMul {n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (hq : NatDegreeCoeffCondition_23 n q)
    (k : ℕ) :
    NatDegreeCoeffCondition_23 (k * n) (q ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact polynomialMvPolynomial_99
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact polynomialNatDegreeMulLe ih hq

private theorem polynomialInProof_109 {n : ℕ} {c : MvPolynomial σ ℤ} (hc : Bounded n c) :
    NatDegreeCoeffCondition_23 n (Polynomial.C c) := by
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hc.1
    · simp
  · rw [← Polynomial.monomial_zero_left, polynomialEqSupportCoeff]; exact hc.2

private theorem renameToRingHom_5 {n : ℕ} (f : σ → τ)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : NatDegreeCoeffCondition_23 n q) :
    NatDegreeCoeffCondition_23 n (q.map (rename f).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans hq.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact (totalDegree_rename_le f _).trans (hq.2.1 k)
  · rw [supportCoeffIdentity_11 (Polynomial.support_map_subset _ q)]
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hq.2.2
    rw [Polynomial.coeff_map]; exact supportCoeffBound_9 f _

private theorem polynomialSuppSubsetRangeNatDegree {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : NatDegreeBoundedDegreeCondition g q) :
    NatDegreeCoeffCondition_23 (2 * g) q := by
  refine ⟨hq.1.trans (by omega), fun k => (hq.2 k).1.trans (by omega), ?_⟩
  rw [supportCoeffIdentity_11 (Polynomial.supp_subset_range_natDegree_succ.trans
    (Finset.range_subset_range.2 (Nat.succ_le_succ hq.1)))]
  calc ∑ k ∈ Finset.range (g + 1), supportCoeff (q.coeff k)
      ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (hq.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

private theorem leTransSupport {n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : NatDegreeCoeffCondition_23 n q) :
    NatDegreeBoundedDegreeCondition n q := by
  refine ⟨hq.1, fun k => ⟨hq.2.1 k, le_trans ?_ hq.2.2⟩⟩
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => supportCoeff (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk]
    exact (le_of_eq supportCoeffEqZero).trans (Nat.zero_le _)

end PairFilterLogUpdateCommData

section Cover
open MvPolynomial Arithmetic.WittVectorMethod.NumberFieldSide
variable {γ Φ B : Type} {s : ℕ}

private theorem arithmeticEffectiveForm_49 {g : ℕ} (𝓜 : ModelInProof γ s Φ B) (hOneIdentity_13 : ∀ f, NatDegreeBoundedDegreeCondition g (𝓜.el f))
    (f : Φ) :
    NatDegreeCoeffCondition_23 (2 * g) (polynomialMvPolynomial_41 𝓜 f) :=
  renameToRingHom_5 _ (polynomialSuppSubsetRangeNatDegree (hOneIdentity_13 f))

private theorem toNatInProof_16 {g m : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hdl : Bounded g dl) (a b k : ℕ) (j : Bool) (z : ℤ)
    {P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)}
    (hP : NatDegreeCoeffCondition_23 m P) :
    NatDegreeCoeffCondition_23 ((a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1 + m)
      (polynomialMvPolynomial_4 dl a b k j z P) :=
  polynomialNatDegreeMulLe (polynomialInProof_109 (boundedDegree_3 (boundedDegree_3 (boundedDegree_4 (boundedDegreeRename _ hdl) _)
    (boundedDegree_4 (boundedDegreeMvPolynomial _) _)) (boundedDegree_4 (boundedDegreeMvPolynomial _) _))) hP

private theorem toNatLePow {g a b k m : ℕ} {z : ℤ} (ha : a ≤ g + 2)
    (hb : b ≤ g * (g * g + g)) (hz : z ≤ 2 * g + 1) (hm : m ≤ 2 * g * g + 4 * g) :
    (a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1 + m ≤ 8 * (g + 2) ^ 3 := by
  have h1 : (a - k) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have h2 : ((b : ℤ) + 1 + z).toNat ≤ b + 2 * g + 2 := by omega
  nlinarith

private theorem addBound_369 {φ : Type} [Fintype φ] (κ : φ → FrameTopSideSideData Φ B s) {g : ℕ}
    (hs : s ≤ g) (hφ : card φ ≤ g) (hκ : ∀ f, NatAbsCondition g (κ f)) : succMaxLe κ ≤ g * (g * g + g) :=
  calc succMaxLe κ ≤ ∑ _f : φ, (s * g + g) := Finset.sum_le_sum fun f _ => Nat.add_le_add
        ((Finset.sum_le_sum fun i _ => (hκ f).1 i).trans (by simp))
        ((Nat.le_add_left _ _).trans (hκ f).2)
    _ = card φ * (s * g + g) := by simp
    _ ≤ g * (g * g + g) := Nat.mul_le_mul hφ (by gcongr)

private theorem powBoundInProof_1219 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    8 * (g + 2) ^ 3 ≤ G' g := by
  obtain ⟨⟨hmono, hpowImpl⟩, hitImpl⟩ := hG
  have hself : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hpowImpl b))
  have hx : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hpowImpl g)
  have hx2 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hc : (g + 2) ^ 3 ≤ (G g + 2) ^ 3 := Nat.pow_le_pow_left (by nlinarith) 3
  have h8Impl : 8 ≤ (G g + 2) ^ 3 :=
    (Nat.pow_le_pow_left (show 2 ≤ G g + 2 by omega) 3).trans' (by norm_num)
  calc 8 * (g + 2) ^ 3 ≤ (G g + 2) ^ 3 * (G g + 2) ^ 3 := Nat.mul_le_mul h8Impl hc
    _ = (G g + 2) ^ 6 := by ring
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[2] g := hpowImpl _
    _ ≤ G^[99] g := hmono.monotone_iterate_of_le_map (hself g) (by norm_num)
    _ ≤ G' g := hitImpl g

private theorem valuationIdentity_114 {G G' : ℕ → ℕ} (hG : Lift G G') {γ Φ B : Type} [Fintype γ]
    [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : ModelInProof γ s Φ B) {φ : Type} [Fintype φ]
    (κ : φ → FrameTopSideSideData Φ B s) {l D g : ℕ}
    (constructionInProof : CardBoundedDegreeCondition g 𝓜) (hg : l + D + card φ ≤ g) (hκ : ∀ f, NatAbsCondition g (κ f)) :
    BoundedDegreeCondition_2 (G' g) (valuationIdentity_6 𝓜 κ l D) := by
  obtain ⟨hcard, hdl, hW, hOneIdentity_13, -⟩ := constructionInProof
  have hb := addBound_369 κ (by omega) (by omega) hκ
  have hM := powBoundInProof_1219 hG g
  have hsize : ∀ {q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)},
      NatDegreeCoeffCondition_23 (8 * (g + 2) ^ 3) q → NatDegreeBoundedDegreeCondition (G' g) q := fun hq =>
    leTransSupport (powLePowRightTwoPos_5 hM hq)
  have hElimIdentity_8 := arithmeticEffectiveForm_49 𝓜 hOneIdentity_13
  refine ⟨?_, ?_, fun f i => hsize ?_, fun f => hsize ?_⟩
  · refine boundedDegree ?_ (boundedDegree_3 (boundedDegree_4 (boundedDegreeRename _ hdl) _)
      (boundedDegree_4 (boundedDegree_3 (boundedDegreeMvPolynomial _) (boundedDegreeMvPolynomial _)) _))
    have : (l + D + 2) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · exact leTransSupport (powLePowRightTwoPos_5 (by nlinarith)
      (renameToRingHom_5 _ (polynomialSuppSubsetRangeNatDegree hW)))
  · have he := (hκ f).1
    have hε := (hκ f).2
    rcases i with (_ | g') | (_ | i) | i
    · exact powLePowRightTwoPos_5 (toNatLePow (by omega) hb (by omega) (by nlinarith))
        (toNatInProof_16 hdl _ _ 1 _ 0 (hElimIdentity_8 _))
    · exact powLePowRightTwoPos_5 (toNatLePow (by omega) hb (by omega) (by nlinarith))
        (toNatInProof_16 hdl _ _ 2 _ 0 (polynomialNatDegreeMulLe (hElimIdentity_8 _) (hElimIdentity_8 _)))
    · exact powLePowRightTwoPos_5 (toNatLePow (by omega) hb (by omega) (by nlinarith))
        (toNatInProof_16 hdl _ _ 0 _ 1 polynomialMvPolynomial_99)
    · have := he i
      exact powLePowRightTwoPos_5 (toNatLePow (by omega) hb (by omega) (by nlinarith))
        (toNatInProof_16 hdl _ _ 1 _ (-(κ f).e i) (hElimIdentity_8 _))
    · have := he i
      exact powLePowRightTwoPos_5 (toNatLePow (by omega) hb (by omega) (by nlinarith))
        (toNatInProof_16 hdl _ _ 1 _ ((κ f).e i + (κ f).ε) (hElimIdentity_8 _))
  · have hm : l * (2 * g) + D * (2 * g) ≤ 2 * g * g + 4 * g := by nlinarith
    exact powLePowRightTwoPos_5 (toNatLePow (by omega) hb (by omega) hm)
      (toNatInProof_16 hdl _ _ (l + D) _ (-((κ f).N : ℤ))
        (polynomialNatDegreeMulLe (powZeroZeroMul (hElimIdentity_8 _) l) (powZeroZeroMul (hElimIdentity_8         _) D)))

end Cover

section Properties
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
variable {γ Φ B : Type} {s : ℕ}

private theorem valuationIdentityPrime (𝓜 : ModelInProof γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → FrameTopSideSideData Φ B s)
    (l D : ℕ) :
    (∀ I, AevalConditionIsUnitCondition 𝓜 I → (valuationIdentity_6 𝓜 κ l D).CharZeroMvPolynomialCondition_2 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (f : φ) Q R,
      (κ f).SubfieldWittVectorCondition 𝓜 l D p n c Q R → (valuationIdentity_6 𝓜 κ l D).SubfieldWittVectorCondition p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F)
      (u : Bool → Fˣ), derivationInProof_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 →
      (∀ f, derivationInProof_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      derivationInProof_2 c x (valuationIdentity_6 𝓜 κ l D).D ≠ 0 ∧ evalDerivation c x ϑ (valuationIdentity_6 𝓜 κ l D).W = 0 ∧
        (∀ f i, evalDerivation c x ϑ ((valuationIdentity_6 𝓜 κ l D).z f i) / derivationInProof_2 c x (valuationIdentity_6 𝓜 κ l D).D =
          (κ f).towerImpl 𝓜 v u i) ∧
        ∀ f, evalDerivation c x ϑ ((valuationIdentity_6 𝓜 κ l D).β f) / derivationInProof_2 c x (valuationIdentity_6 𝓜 κ l D).D =
          (κ f).mvPolynomialInProof_4 𝓜 l D v u := by
  refine ⟨?_, ?_, ?_⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : derivationInProof_2 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      change derivationInProof_2 c x (valuationEqSubring _ _ _) = 0
      rw [derivationIdentity_27, h, zero_pow (by omega), zero_mul])
    have hW' : evalDerivation c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by
      rw [← mvPolynomialEqInl]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ
      (fun f => (derivationInProof_2 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * evalDerivation c (x ∘ Sum.inl) Θ (𝓜.el f)) hc
      (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    change evalDerivation c x Θ (Polynomial.derivative (𝓜.W.map mvPolynomialInProof_162)) ≠ 0
    rw [Polynomial.derivative_map, mvPolynomialEqInl]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW hZImpl hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
    have hValuationEqOne : IsUnit (derivationInProof_2 c' x (valuationIdentity_6 𝓜 κ l D).D) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have hIsUnitIdentity := hValuationEqOne
    change IsUnit (derivationInProof_2 c' x (valuationEqSubring _ _ _)) at hIsUnitIdentity
    rw [derivationIdentity_27, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega),
      IsUnit.mul_iff] at hIsUnitIdentity
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := hIsUnitIdentity
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * evalDerivation c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have hvImpl : ∀ f, derivationInProof_2 c' (x ∘ Sum.inl) 𝓜.dl * v f = evalDerivation c' (x ∘ Sum.inl) Θ (𝓜.el f) :=
      fun f => by rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : evalDerivation c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by
      rw [← mvPolynomialEqInl]; exact hW
    have hZ' : Z = (κ f).towerImpl 𝓜 v u := funext fun i => hValuationEqOne.mul_left_cancel ((hZImpl i).trans
      (derivationIdentity_17 𝓜 hvImpl u hx (κ f) (by omega) (natAbsBound_6 κ f) i))
    have hβ' : β = (κ f).mvPolynomialInProof_4 𝓜 l D v u := hValuationEqOne.mul_left_cancel (hβ.trans
      (derivationIdentity_15 𝓜 hvImpl u hx (κ f) (by omega) (leAddLeftSingleLeSumLe κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' hvImpl
  · intro F _ c t ϑ v u hdl hW hvImpl x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, derivationInProof_2 c (x ∘ Sum.inl) 𝓜.dl * v f =
        evalDerivation c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact hvImpl
    have hD : derivationInProof_2 c x (valuationIdentity_6 𝓜 κ l D).D ≠ 0 := by
      change derivationInProof_2 c x (valuationEqSubring _ _ _) ≠ 0
      rw [derivationIdentity_27, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · change evalDerivation c x ϑ (𝓜.W.map mvPolynomialInProof_162) = 0
      rw [mvPolynomialEqInl]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact derivationIdentity_17 𝓜 hv' u hx (κ f) (by omega) (natAbsBound_6 κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact derivationIdentity_15 𝓜 hv' u hx (κ f) (by omega) (leAddLeftSingleLeSumLe κ f)

end Properties

theorem valuationIdentity_33 : LiftPrimeCondition_3 := by
  intro G G' hG γ Φ B _ _ _ s 𝓜 φ _ κ l D g constructionInProof hg hκ
  exact ⟨valuationIdentity_6 𝓜 κ l D, valuationIdentity_114 hG 𝓜 κ constructionInProof hg hκ, valuationIdentityPrime 𝓜 κ l D⟩

end Arithmetic.V.EffectiveForm.ModelProximityRelations
