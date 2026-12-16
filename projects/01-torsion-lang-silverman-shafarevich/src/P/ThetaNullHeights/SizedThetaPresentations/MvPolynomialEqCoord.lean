module
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SizedThetaPresentations

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Arithmetic.AbelianHeights Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

private theorem boundedDegree_122 {σ : Type} {b b' : ℕ} (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : Bounded b P) :
    Bounded b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem boundedDegreeMvPolynomial_25 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (l : σ) : Bounded b (X l : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X l).le.trans hb, ?_⟩
  simp [support_X, Nat.one_le_two_pow]

private theorem boundedDegreeMvPolynomial_40 {σ : Type} (b : ℕ) : Bounded b (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, support_C]
  simp [Nat.one_le_two_pow]

private theorem boundedDegree_83 {σ : Type} {b b' : ℕ} (N : ℕ) {P : MvPolynomial σ ℤ} (hP : Bounded b P)
    (hb : b ≤ b') (hN : N * 2 ^ b ≤ 2 ^ b') : Bounded b' (C (N : ℤ) * P) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hP.1.trans hb), ?_⟩
  calc ∑ a ∈ (C (N : ℤ) * P).support, ((C (N : ℤ) * P).coeff a).natAbs
      = ∑ a ∈ P.support, ((C (N : ℤ) * P).coeff a).natAbs := by
        refine Finset.sum_subset (fun a ha => ?_) (fun a _ ha => ?_)
        · rw [mem_support_iff, coeff_C_mul] at ha
          rw [mem_support_iff]
          exact right_ne_zero_of_mul ha
        · rw [notMem_support_iff.1 ha, Int.natAbs_zero]
    _ = N * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ N * 2 ^ b := Nat.mul_le_mul_left _ hP.2
    _ ≤ 2 ^ b' := hN

private theorem algOfSize_4 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {b b' : ℕ} (h : b ≤ b')
    (hx : AlgOfSize b y x) : AlgOfSize b' y x := by
  obtain ⟨H, hH, boundedDegree_138, hAevalIdentity_5⟩ := hx
  exact ⟨H, hH, boundedDegree_122 h boundedDegree_138, hAevalIdentity_5⟩

private theorem factorialLePow_3 (n : ℕ) : n ! ≤ 2 ^ n ^ 2 :=
  calc n ! ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    _ = 2 ^ n ^ 2 := by rw [← pow_mul, sq]

private theorem algebraMapEqAeval_23 (T : ConeConeFrameData g M) (P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 P) = aeval (fun l => encodeBound T (.inl l)) P := by
  rw [T.algebraMapIdentity_151]
  refine DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (coneInProof_33 g).comp T.ρ)
    (g := (aeval (fun l => encodeBound T (.inl l)) : MvPolynomial _ ℤ →ₐ[ℤ] SubalgebraOpensCarrier g).toRingHom)
    (fun n => ?_) (fun l => ?_)) P
  · simp
  · show coneInProof_33 g (T.ρ (X l)) = aeval (fun l => encodeBound T (.inl l)) (X l)
    rw [aeval_X]
    rfl

theorem mvPolynomialEqCoord {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : ArithmeticAbelianHeightsCondition_8 G) {s : ℕ} (T : ConeConeFrameData g M)
    (hs : LevelCardFrameConeData T s) {N : ℕ} (hN : 0 < N) (hNsImpl : N ∣ (G s)!)
    {F : OpenFrameMemberRedData T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) g} (hF : T.AddSubmonoidIsOpenIsOpenAnalyticOn N F)
    (hcoord : ∀ a, ∃ c, F.coord a = algebraMapSubalgebraOpens M c) (hcard : card F.carrierInProof_3 ≤ s) (i : F.Open)
    (c : F.carrierInProof_3) :
    ∃ (τ : Type) (_ : Fintype τ) (y : τ → SubalgebraOpensCarrier g) (hy : AlgebraicIndependent ℚ y) (ι : Type) (_ : Fintype ι)
      (w : ι → SubalgebraOpensCarrier g) (π : MvPolynomial ι ℤ →+* chartImpl (localizationAwayMap (SubalgebraOpensCarrier g) (F.den i)) F.coord c),
      (FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ y hy).FamImpl (G (2 * G s ^ 2)) w ∧ Function.Surjective π ∧
      RingHom.ker π = evalEqZero_4 w ∧
      ∀ a, ∃ l, (π (X l) : SubalgebraOpensCarrier g) = F.coord a / F.coord c ∧ w l ≠ 0 := by
  classical
  obtain ⟨τ, _, y, hy, hτ, hEncodeBoundEqBy, hsize⟩ := hs.sized
  have hCone_2 := hT.1.1.2.1
  have hsG : s < G s := (Nat.lt_pow_self (by omega : 1 < s + 2)).trans_le (hG.2 s) |>.trans_le' (by omega)
  have hPowEqLeSelfPow_24 : G s ≤ G s ^ 2 := Nat.le_self_pow two_ne_zero _
  have hsbImpl : s ≤ 2 * G s ^ 2 := by omega
  have hb1 : 1 ≤ 2 * G s ^ 2 := by omega
  have hbG : 2 * G s ^ 2 ≤ G (2 * G s ^ 2) :=
    ((Nat.lt_pow_self (by omega : 1 < 2 * G s ^ 2 + 2)).trans_le (hG.2 _)).le.trans' (by omega)
  have hN' : N * 2 ^ s ≤ 2 ^ (2 * G s ^ 2) :=
    calc N * 2 ^ s ≤ 2 ^ G s ^ 2 * 2 ^ s :=
          Nat.mul_le_mul_right _ ((Nat.le_of_dvd (Nat.factorial_pos _) hNsImpl).trans (factorialLePow_3 _))
      _ = 2 ^ (G s ^ 2 + s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * G s ^ 2) := Nat.pow_le_pow_right two_pos (by omega)
  let E : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ y hy
  let u : T.cone.θ ⊕ T.cone.η → SubalgebraOpensCarrier g := fun l => encodeBound T (.inl l)
  let A := localizationAwayMap (SubalgebraOpensCarrier g) (F.den i)
  let w : (T.cone.θ ⊕ T.cone.η) ⊕ Option F.carrierInProof_3 → SubalgebraOpensCarrier g :=
    Sum.elim u fun o => o.elim (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (F.den i))⁻¹
      fun a => F.coord a / F.coord c
  have hu : ∀ l, AlgOfSize (2 * G s ^ 2) y (u l) := fun l => algOfSize_4 hsbImpl (hsize (.inl l))
  have hfc : ∀ a, AlgOfSize (2 * G s ^ 2) y (algebraMapSubalgebraOpens M a) := fun a =>
    algOfSize_4 hsbImpl (hsize (.inr a))
  have hden : algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (F.den i) ≠ 0 :=
    (map_ne_zero_iff _ T.injectiveAlgebraMap_2).2 (hF.den_eq i ▸ T.valueNeZero_68 hN _)
  have hAlgOfSizeEqBy_44 : AlgOfSize (G (2 * G s ^ 2)) y (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (F.den i))⁻¹ := by
    refine (hCone_2 E (2 * G s ^ 2) _).1 u _ hu ?_
    refine ⟨1, C (N : ℤ) * T.ch (hF.hOpenEquiv i), boundedDegreeMvPolynomial_40 _,
      boundedDegree_83 N (hs.formsImpl.2.2.1 _) hsbImpl hN', ?_, ?_⟩
    · rw [← algebraMapEqAeval_23, ← ConeConeFrameData.polynomialMvPolynomial_5, ← hF.den_eq]
      exact hden
    · rw [← algebraMapEqAeval_23, ← ConeConeFrameData.polynomialMvPolynomial_5, ← hF.den_eq, map_one]
      exact mul_inv_cancel₀ hden
  have hAlgOfSizeIdentity_68 : ∀ a, AlgOfSize (G (2 * G s ^ 2)) y (F.coord a / F.coord c) := fun a => by
    obtain ⟨caImpl, hca⟩ := hcoord a
    obtain ⟨cc, hcc⟩ := hcoord c
    refine (hCone_2 E (2 * G s ^ 2) _).1 (algebraMapSubalgebraOpens M) _ hfc ?_
    refine ⟨X caImpl, X cc, boundedDegreeMvPolynomial_25 hb1 _, boundedDegreeMvPolynomial_25 hb1 _, ?_, ?_⟩
    · rw [aeval_X, ← hcc]
      exact F.valueNeZero_16 c
    · rw [aeval_X, aeval_X, ← hca, ← hcc]
      exact mul_div_cancel₀ _ (F.valueNeZero_16 c)
  have hR : ∀ r : T.cone.subalgebraInProof_17, algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) r ∈ chartImpl A F.coord c := fun r =>
    (chartImpl A F.coord c).algebraMap_mem (algebraMap T.cone.subalgebraInProof_17 A r)
  have hinv : (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (F.den i))⁻¹ ∈ chartImpl A F.coord c :=
    (chartImpl A F.coord c).algebraMap_mem (⟨_, Algebra.subset_adjoin rfl⟩ : A)
  have hw : ∀ l, w l ∈ chartImpl A F.coord c := by
    rintro (l | _ | a)
    · exact hR (T.cone.zMod_22 (X l))
    · exact hinv
    · exact Algebra.subset_adjoin ⟨a, rfl⟩
  have hmem : ∀ p : MvPolynomial _ ℤ, aeval w p ∈ chartImpl A F.coord c := fun p => by
    induction p using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p l hp => simpa using mul_mem hp (hw l)
  have sqrtInProof_24 : ∀ r : T.cone.subalgebraInProof_17, algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) r ∈
      (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] SubalgebraOpensCarrier g).range := fun r => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (AlgHom.mem_range _).2 ⟨rename Sum.inl P, by rw [aeval_rename]; exact (algebraMapEqAeval_23 T P).symm⟩
  have hA : ∀ x : A, (x : SubalgebraOpensCarrier g) ∈ (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] SubalgebraOpensCarrier g).range := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      exact (AlgHom.mem_range _).2 ⟨X (.inr none), by rw [aeval_X]; exact hx.symm⟩
    | algebraMap r => exact sqrtInProof_24 r
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  have hsurj : ∀ x ∈ chartImpl A F.coord c, x ∈ (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] SubalgebraOpensCarrier g).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact (AlgHom.mem_range _).2 ⟨X (.inr (some a)), by rw [aeval_X]; rfl⟩
    | algebraMap a => exact hA a
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  refine ⟨τ, inferInstance, y, hy, _, inferInstance, w,
    (aeval w : MvPolynomial _ ℤ →ₐ[ℤ] SubalgebraOpensCarrier g).toRingHom.codRestrict (chartImpl A F.coord c) hmem,
    ⟨hτ.trans (hsG.le.trans (hG.1 hsbImpl)), ?_, ?_⟩, ?_, ?_, fun a => ⟨.inr (some a), ?_, ?_⟩⟩
  · have realInProof_115 : card (T.cone.θ ⊕ T.cone.η) ≤ s := by
      refine le_trans ?_ hEncodeBoundEqBy
      rw [card_sum (α := T.cone.θ ⊕ T.cone.η)]
      exact Nat.le_add_right _ _
    rw [card_sum, card_option]
    omega
  · rintro (l | _ | a)
    · exact algOfSize_4 (hsG.le.trans (hG.1 hsbImpl)) (hsize (.inl l))
    · exact hAlgOfSizeEqBy_44
    · exact hAlgOfSizeIdentity_68 a
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp⟩ := hsurj x hx
    exact ⟨p, Subtype.ext hp⟩
  · ext p
    rw [RingHom.mem_ker, RingHom.mem_ker, ← Subtype.coe_inj]
    rfl
  · show aeval w (X _) = _
    rw [aeval_X]
    rfl
  · exact div_ne_zero (F.valueNeZero_16 a) (F.valueNeZero_16 c)

end Arithmetic.AbelianHeights.SizedThetaPresentations
