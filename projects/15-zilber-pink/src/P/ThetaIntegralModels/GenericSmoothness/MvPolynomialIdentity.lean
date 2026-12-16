module
public import P.ThetaIntegralModels.GenericSmoothness.MvPolynomial
public import P.ThetaIntegralModels.GenericSmoothness.AlgebraMapEqF

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

theorem GenRootAlgebraMapWeightedData.mvPolynomialIdentity_10 (P : GenRootAlgebraMapWeightedData g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) : ∃ v : P.η → ℂ, ∀ (G : MvPolynomial P.CardCarrier ℤ) (F : subalgebraOpens g),
      aeval P.cardCarrier G = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F → ∀ x : opensInProof g, x.1 none = 1 →
        matrixInProof_68 x.1 = τ → aeval (Sum.elim (expInProof M τ) v) G = F.1 x := by
  classical
  have hC : ∀ {σ S : Type} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ), f (C n) = f' (C n) :=
    fun f f' n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n
  obtain ⟨x₀, hMatrixIdentity_238, hMatrixIdentity_237⟩ := matrixIdentity_48 hτ 1
  let j := algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
  have hj : Function.Injective j := IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
  let ι : MvPolynomial P.CardCarrier ℤ ⧸ P.idealIdentity_3 →+* FractionRingSubalgebraOpensCarrier g :=
    Ideal.Quotient.lift P.idealIdentity_3 (aeval P.cardCarrier).toRingHom fun a ha => ha
  have hι : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have hIdealEqAeval_2 : ∀ G, ι (Ideal.Quotient.mk P.idealIdentity_3 G) = aeval P.cardCarrier G := fun G => rfl
  let e : subalgebraOpens g ≃+* j.range :=
    RingEquiv.ofBijective j.rangeRestrict
      ⟨fun a b h => hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let A : Subring (MvPolynomial P.CardCarrier ℤ ⧸ P.idealIdentity_3) := j.range.comap ι
  let φ : A →+* ℂ := (Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x₀).toRingHom.comp
    (e.symm.toRingHom.comp ((ι.comp A.subtype).codRestrict j.range fun a => a.2))
  have hφ : ∀ (r : A) (F : subalgebraOpens g), ι r = j F → φ r = F.1 x₀ := by
    intro r F h
    have he : e.symm ⟨ι r, r.2⟩ = F := e.symm_apply_eq.mpr (Subtype.ext h)
    change Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x₀ (e.symm ⟨ι r, r.2⟩) = F.1 x₀
    rw [he]
    rfl
  have isAlgebraicInProof_2 : ∀ a, Ideal.Quotient.mk P.idealIdentity_3 (X (Sum.inl a)) ∈ A := fun a =>
    ⟨expInProof_5 M a, by simp [hIdealEqAeval_2, GenRootAlgebraMapWeightedData.cardCarrier, algebraMapExp, j]⟩
  let mapNegY : MvPolynomial (CharZeroDerivationRankGermData g M) ℤ →+* A :=
    eval₂Hom (Int.castRingHom A) fun a => ⟨_, isAlgebraicInProof_2 a⟩
  have hLamMembership_3 : ι.comp ((algebraMap A (MvPolynomial P.CardCarrier ℤ ⧸ P.idealIdentity_3)).comp mapNegY) =
      eval₂Hom (Int.castRingHom (FractionRingSubalgebraOpensCarrier g)) (algebraMapExp M) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun a => ?_)
    · exact hC _ _ n
    · simp only [RingHom.comp_apply, mapNegY, eval₂Hom_X']
      exact (hIdealEqAeval_2 (X (Sum.inl a))).trans (by simp [GenRootAlgebraMapWeightedData.cardCarrier])
  have hX : ∀ i, Ideal.Quotient.mk P.idealIdentity_3 (X i) ∈
      integralClosure A (MvPolynomial P.CardCarrier ℤ ⧸ P.idealIdentity_3) := by
    rintro (a | y)
    · exact (integralClosure A _).algebraMap_mem ⟨_, isAlgebraicInProof_2 a⟩
    · obtain ⟨q, hq, hq0Impl⟩ := P.integral y
      refine ⟨q.map mapNegY, hq.map mapNegY, hι ?_⟩
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, hLamMembership_3, map_zero, hIdealEqAeval_2]
      simpa [GenRootAlgebraMapWeightedData.cardCarrier] using hq0Impl
  have : Algebra.IsIntegral A (MvPolynomial P.CardCarrier ℤ ⧸ P.idealIdentity_3) := by
    refine ⟨fun r => ?_⟩
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.Quotient.mk P.idealIdentity_3 G ∈ integralClosure A _
    induction G using MvPolynomial.induction_on with
    | C n =>
      rw [show Ideal.Quotient.mk P.idealIdentity_3 (C n) = (n : MvPolynomial P.CardCarrier ℤ ⧸ P.idealIdentity_3) from
        eq_intCast ((Ideal.Quotient.mk P.idealIdentity_3).comp C) n]
      exact intCast_mem _ n
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (hX i)
  obtain ⟨ψ, hψ⟩ := Arithmetic.MatrixConditionSubmonoidSingleData.algebraMapEqF
    (B := MvPolynomial P.CardCarrier ℤ ⧸ P.idealIdentity_3) φ (by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [show a = 0 from Subtype.ext ha, map_zero])
  refine ⟨fun y => ψ (Ideal.Quotient.mk P.idealIdentity_3 (X (Sum.inr y))), ?_⟩
  intro G F errInProof_15 x hx1 hMulNonnegIdentity_3
  have hx : x = x₀ := by
    refine Subtype.ext (funext fun o => ?_)
    rcases o with _ | p
    · exact hx1.trans hMatrixIdentity_237.symm
    · exact congrFun (injectiveMatrix_12 (hMulNonnegIdentity_3.trans hMatrixIdentity_238.symm)) p
  subst hx
  have hpEq : ∀ r : A, ψ r = φ r := fun r => RingHom.congr_fun hψ r
  have key : (aeval (Sum.elim (expInProof M τ) fun y =>
      ψ (Ideal.Quotient.mk P.idealIdentity_3 (X (Sum.inr y))))).toRingHom =
      ψ.comp (Ideal.Quotient.mk P.idealIdentity_3) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
    · exact hC _ _ n
    · rcases i with a | y
      · have h := hpEq ⟨_, isAlgebraicInProof_2 a⟩
        rw [hφ _ (expInProof_5 M a) (by simp [hIdealEqAeval_2, GenRootAlgebraMapWeightedData.cardCarrier, algebraMapExp, j]),
          expEqMatrix, hx1, hMulNonnegIdentity_3, one_mul] at h
        simpa using h.symm
      · simp
  have hmem : Ideal.Quotient.mk P.idealIdentity_3 G ∈ A := ⟨F, by rw [hIdealEqAeval_2, errInProof_15]⟩
  exact (RingHom.congr_fun key G).trans ((hpEq ⟨_, hmem⟩).trans (hφ _ F (by rw [hIdealEqAeval_2, errInProof_15])))

end Arithmetic.AbelianHeights
