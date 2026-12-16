import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial Arithmetic.V.EffectiveForm TupleHeightInequality

private theorem aevalEqOptionEquivLeft_7 {σ S : Type} [CommRing S] (t : σ → S) (x : S)
    (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x t) R = (optionEquivLeft ℤ σ R).eval₂ (aeval t).toRingHom x := by
  have h : (aeval (fun o : Option σ => o.elim x t)).toRingHom =
      (Polynomial.eval₂RingHom (aeval t).toRingHom x).comp
        (optionEquivLeft ℤ σ).toAlgHom.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (_ | i) <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  simpa using RingHom.congr_fun h R

private theorem optionEquivLeftEqPolynomial_2 {σ : Type} (R : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none R) = Polynomial.derivative (optionEquivLeft ℤ σ R) := by
  induction R using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with _ | i <;>
      simp [Derivation.leibniz, hp, optionEquivLeft_X_none, optionEquivLeft_X_some,
        Polynomial.derivative_mul] <;> ring

private theorem addBound_28 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem monotoneGtPow_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']
    have := addBound_28 hG (G^[k] b)
    omega

private theorem addLePow_200 (a : ℕ) : 2 * (2 * a + 1) ≤ (a + 2) ^ (a + 2) :=
  calc 2 * (2 * a + 1) ≤ (a + 2) ^ 2 := by nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem liftCondition_144 : LiftCondition_188 := by
  intro oneLeExpExp G G' hlift hsize hgen hvalImpl s n X F E _ _ _ _ z v hoverImpl lamInProof_121 hint
  obtain ⟨hgood, hG'⟩ := hlift
  obtain ⟨hnS, hFixingSubgroupEqIntermediateField, r, w, hfam, hEvalEqZero, hadj⟩ := hoverImpl
  have mono : ∀ {g g' : ℕ} {x : X.K}, g ≤ g' → AlgOfSize g X.τ x → AlgOfSize g' X.τ x := by
    rintro g g' x hg ⟨H, hH, hb, he⟩
    exact ⟨H, hH, (boundedDegree_2 (Option (Fin n)) (Option (Fin n)) g g' H 0).1 hg hb, he⟩
  have specIdentity : ∀ {e : ℕ}, e ≤ G' s → X.FilterCondition z e := fun he f hf => lamInProof_121 f (mono he hf)
  set a := G s with ha
  have hsa : s + 2 ≤ a := addBound_28 hgood s
  have hagImpl : 2 * (2 * a + 1) ≤ G a := (addLePow_200 a).trans (hgood.2 a)
  have subgroupInProof_13 : G (G (G a)) ≤ G' s := by
    have h := monotoneGtPow_2 hgood s (show 4 ≤ 99 by norm_num)
    exact h.trans (hG' s)
  have hG3 : G (G (2 * (2 * a + 1))) ≤ G' s := (hgood.1 (hgood.1 hagImpl)).trans subgroupInProof_13
  have hPolynomialEqZero_2 : G a ≤ G' s := (hgood.1 ((by have := addBound_28 hgood a; omega : a ≤ G a).trans
    (by have := addBound_28 hgood (G a); omega))).trans subgroupInProof_13
  set S := G (2 * (2 * a + 1)) with hS
  have hSLeSubmoduleCompletion : S ≤ G' s := (by have := addBound_28 hgood S; omega : S ≤ G S).trans hG3
  have haS : a ≤ S := by have := addBound_28 hgood (2 * (2 * a + 1)); omega
  let B : FieldCharZeroCharZeroQuotData := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hτ : ∀ l, AlgOfSize 2 X.τ (X.τ l) := by
    intro l
    have hL := boundedDegree_2 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none) (-MvPolynomial.X (some l))
    have hL' := boundedDegree_2 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0
    refine ⟨MvPolynomial.X none - MvPolynomial.X (some l),
      sub_ne_zero.mpr fun h => by simpa using MvPolynomial.X_injective (σ := Option (Fin n)) (R := ℤ) h, ?_, by simp⟩
    rw [sub_eq_add_neg]
    exact hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL'.2.2.2.2.1 (hL.2.2.1 (some l)))
  have hB1 : ∀ (σ : Type) (g : ℕ), Bounded g (1 : MvPolynomial σ ℤ) := fun σ g => by
    simpa using (boundedDegree_2 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  obtain ⟨y, W, ⟨maximalIdealValuation_2, hWyImpl, hWEqPolynomial, hyg⟩, hsizeInProof_2, hysImpl⟩ :=
    hgen s X.K n X.τ ⟨X.basis.1, hnS, r, hfam.1, w, hfam.2, hEvalEqZero⟩
  choose b hb using fun l => RingHom.mem_range.mp (hFixingSubgroupEqIntermediateField l)
  obtain ⟨-, hinv, hframesInProof⟩ := hvalImpl S n X E z (by omega) (specIdentity hG3)
  have hAlgOfSizeEqBy_24 : ∀ o, AlgOfSize S X.τ ((fun o : Option (Fin n) => o.elim y X.τ) o) := by
    rintro (_ | l)
    · exact mono haS hysImpl
    · exact mono (by omega) (hτ l)
  obtain ⟨aevalEqEvalEval, hclImpl⟩ := hframesInProof (Option (Fin n)) (fun o => o.elim y X.τ) hAlgOfSizeEqBy_24
  obtain ⟨hMonoInProof_12, -⟩ := hframesInProof (Fin n) X.τ fun l => mono (by omega) (hτ l)
  have hElimIdentity_36 : (z.val ∘ fun o : Option (Fin n) => o.elim y X.τ) =
      fun o : Option (Fin n) => o.elim (z.val y) (z.val ∘ X.τ) := by
    funext o; cases o <;> rfl
  have hspec : ∀ Q : MvPolynomial (Option (Fin n)) ℤ,
      z.val ((optionEquivLeft ℤ (Fin n) Q).eval₂ (aeval X.τ).toRingHom y) =
        ((optionEquivLeft ℤ (Fin n) Q).map (aeval (z.val ∘ X.τ)).toRingHom).eval (z.val y) := by
    intro Q
    rw [Polynomial.eval_map, ← aevalEqOptionEquivLeft_7, ← aevalEqOptionEquivLeft_7, (aevalEqEvalEval Q).1, hElimIdentity_36]
  have hz0Impl : z.val 0 = 0 := by
    have h0 : (0 : X.K) ∈ z.A := z.A.zero_mem
    simp only [FieldPointAbsoluteValueStrictData.val, h0, ↓reduceDIte]
    exact map_zero z.φ
  set R := (optionEquivLeft ℤ (Fin n)).symm W with hR
  have schemeInProof_21 : optionEquivLeft ℤ (Fin n) R = W := by simp [hR]
  have hOptionEquivLeftEqDerivative : optionEquivLeft ℤ (Fin n) (pderiv none R) = W.derivative := by
    rw [optionEquivLeftEqPolynomial_2, schemeInProof_21]
  have integerInProof_17 : Bounded (2 * a + 1) R :=
    (boundedDegree_2 (Fin n) (Fin n) a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R (schemeInProof_21 ▸ hsizeInProof_2)
  have hBoundedDegreeIdentity_28 : Bounded (2 * (2 * a + 1)) (pderiv none R) :=
    (boundedDegree_2 (Option (Fin n)) (Fin n) (2 * a + 1) 0 R 0).2.2.2.2.2.2.2.2.1 integerInProof_17 none
  have hd : aeval (fun o : Option (Fin n) => o.elim y X.τ) (pderiv none R) =
      subalgebraMetric X.τ y W.derivative := by
    rw [aevalEqOptionEquivLeft_7, hOptionEquivLeftEqDerivative]; rfl
  have hAlgOfSizeEqBy_35 : ∀ o, AlgOfSize (2 * (2 * a + 1)) X.τ ((fun o : Option (Fin n) => o.elim y X.τ) o) := by
    rintro (_ | l)
    · exact mono (by omega) hysImpl
    · exact mono (by omega) (hτ l)
  have hdSImpl : AlgOfSize S X.τ (subalgebraMetric X.τ y W.derivative) :=
    (hsize.2.1 B (2 * (2 * a + 1)) (Option (Fin n))).1 _ _ hAlgOfSizeEqBy_35
      ⟨pderiv none R, 1, hBoundedDegreeIdentity_28, hB1 _ _, by simp, by rw [hd, map_one, one_mul]⟩
  have hdS' : AlgOfSize S X.τ (subalgebraMetric X.τ y W.derivative)⁻¹ :=
    (hsize.2.1 B (2 * (2 * a + 1)) (Option (Fin n))).1 _ _ hAlgOfSizeEqBy_35
      ⟨1, pderiv none R, hB1 _ _, hBoundedDegreeIdentity_28, by rw [hd]; exact hWEqPolynomial, by rw [hd, mul_inv_cancel₀ hWEqPolynomial, map_one]⟩
  obtain ⟨hOptionEquivLeft_8, hOptionEquivLeft_5⟩ := hinv _ hWEqPolynomial hdSImpl
  have hValuationPolynomial : v (z.val (subalgebraMetric X.τ y W.derivative)) = 1 := by
    have h1 := hint _ (mono hSLeSubmoduleCompletion hdSImpl)
    have h2 := hint _ (mono hSLeSubmoduleCompletion hdS')
    rw [hOptionEquivLeft_5, map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (NumberField.FinitePlace.pos_iff.mpr hOptionEquivLeft_8)).mp h2)
  have hcoeff : ∀ i, (W.map (aeval (z.val ∘ X.τ)).toRingHom).coeff i ∈ IntermediateField.adjoin F (∅ : Set E) ∧
      v ((W.map (aeval (z.val ∘ X.τ)).toRingHom).coeff i) ≤ 1 := by
    intro i
    rw [Polynomial.coeff_map]
    refine ⟨?_, ?_⟩
    · have hInjectiveEqRingHom : z.val ∘ X.τ = algebraMap F E ∘ b := funext fun l => (hb l).symm
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hInjectiveEqRingHom, MvPolynomial.aeval_algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ _
    · have hc : AlgOfSize (G a) X.τ (aeval X.τ (W.coeff i)) :=
        (hsize.2.1 B a (Fin n)).1 _ _ (fun l => mono (by omega) (hτ l))
          ⟨W.coeff i, 1, hsizeInProof_2.2 i, hB1 _ _, by simp, by simp⟩
      have := hint _ (mono hPolynomialEqZero_2 hc)
      simpa [(hMonoInProof_12 (W.coeff i)).1] using this
  have heval : (W.map (aeval (z.val ∘ X.τ)).toRingHom).eval (z.val y) = 0 := by
    rw [← schemeInProof_21, ← hspec R, schemeInProof_21]
    exact (congrArg z.val hWyImpl).trans hz0Impl
  have hderiv : v ((W.map (aeval (z.val ∘ X.τ)).toRingHom).derivative.eval (z.val y)) = 1 := by
    rw [Polynomial.derivative_map, ← hOptionEquivLeftEqDerivative, ← hspec, hOptionEquivLeftEqDerivative]
    exact hValuationPolynomial
  have hEmptyEqBy_2 : IntermediateFieldAdjoinCondition_14 F v (∅ : Set E) := by
    intro x hx
    rw [IntermediateField.adjoin_empty] at hx
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨c, rfl⟩
  have hSV := oneLeExpExp F E v ∅ (z.val y) _ hEmptyEqBy_2 (maximalIdealValuation_2.map _) hcoeff heval hderiv
  rw [LawfulSingleton.insert_empty_eq] at hSV
  have htop : IntermediateField.adjoin F {z.val y} = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hmem := hclImpl (by simp; omega) (w j) (by rw [hyg]; trivial) (mono (by omega) (hfam.2 j))
    refine (Subfield.closure_le (t := (IntermediateField.adjoin F {z.val y}).toSubfield)).mpr ?_ hmem
    rintro _ ⟨(_ | l), rfl⟩
    · exact IntermediateField.subset_adjoin F _ rfl
    · show z.val (X.τ l) ∈ _
      rw [← hb l]
      exact IntermediateField.algebraMap_mem _ (b l)
  intro x _
  exact hSV x (htop ▸ trivial)

end Arithmetic.MilnorWood.Cone
