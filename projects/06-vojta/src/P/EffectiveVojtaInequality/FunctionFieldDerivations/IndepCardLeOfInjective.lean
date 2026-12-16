import P.EffectiveVojtaInequality.FunctionFieldDerivations.VojtaBound
import P.EffectiveVojtaInequality.SizeArithmetic.AlgebraMapIdentity

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open NumberField Height MvPolynomial Module AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field
open Arithmetic.V.EffectiveForm.HeightBounds.PairCardCondition
open Fintype (card)

namespace LiftDualConditionCondition_2

theorem addBound_401 (hT : NumberFieldLogCondition) {G G' : ℕ → ℕ} (liftInProof_38 : Lift G G') (F : Type) [Field F]
    [NumberField F] (g : ℕ) : 1 + sizeMvPolynomial (G (G (G (G g)))) F ≤ sizeMvPolynomial (G' g) F := by
  obtain ⟨-, hmono, hgeImpl, -, hmul⟩ := hT F
  have hG : ValuationCondition G := liftInProof_38.1
  have hb : 1 ≤ G (G (G (G g))) := le_trans (by omega) (addBound_28 hG (G (G (G g))))
  have h1 : (1 : ℝ) ≤ sizeMvPolynomial (G (G (G (G g)))) F :=
    le_trans (by exact_mod_cast hb) (hgeImpl _)
  have h2 : ((2 : ℕ) : ℝ) * sizeMvPolynomial (G (G (G (G g)))) F ≤ sizeMvPolynomial (2 * G (G (G (G g)))) F := hmul _ 2
  have h3 : 2 * G (G (G (G g))) ≤ G' g :=
    (mulBoundInProof_35 hG _).trans (powBoundInProof_95 liftInProof_38 (by norm_num : 5 ≤ 99) g)
  have h4 := hmono _ _ h3
  push_cast at h2
  linarith

end LiftDualConditionCondition_2

open LiftDualConditionCondition_2 in
theorem indepCardLeOfInjective : LiftDualConditionCondition_2 := by
  intro cardUnionLe_2 G G' liftInProof_38 hL hR hF g P T B _ u logHeightInProof_8 finrankInProof_22 hB hu hJImpl
  classical
  obtain ⟨hCol_6, hCone_2, -, -, -, -, hCompInProof_10, wittVector_118, -⟩ := hL
  have hG : ValuationCondition G := liftInProof_38.1
  let E : FieldCharZeroCharZeroQuotData := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := logHeightInProof_8.2.1 }
  have hx : ∀ b, AlgOfSize g E.y (P.x b) := logHeightInProof_8.2.2.1
  have hT : Function.Injective T := logHeightInProof_8.2.1.injective.of_comp
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T hT
    have h2 := logHeightInProof_8.1
    simp only [Fintype.card_fin] at h1
    omega
  have hM : P.M ≤ g := by have := logHeightInProof_8.1; omega
  have hg2 : g + 2 ≤ G g := addBound_28 hG g
  have hPowBound_78 : G g + 2 ≤ G (G g) := addBound_28 hG (G g)
  have hGcdEqLeOfDvd : G (G g) + 2 ≤ G (G (G g)) := addBound_28 hG (G (G g))
  have hSubDepLtOne : G (G (G g)) + 2 ≤ G (G (G (G g))) := addBound_28 hG (G (G (G g)))
  have hPMemS : ∀ β i, AlgOfSize (G g) E.y (u β i) := fun β i =>
    (hCone_2 E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 =>
    hJImpl β (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  choose Q hQb hAevalGtElim hQ1Impl using fun p : B × Fin P.n => hCompInProof_10 E (G g) (u p.1 p.2) (hPMemS p.1 p.2)
  let ξ : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t => P.x (T t)) fun p => u p.1 p.2
  have hInlIdentity_6 : ∀ p, ξ ∘ algebraMapIdentity_9 p = fun o : Option (Fin P.n) => o.elim (u p.1 p.2) E.y := fun p => by
    funext o
    cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p => rename (algebraMapIdentity_9 p) (Q p)
  have hρ : ∀ p, aeval ξ (ρ p) = 0 := fun p => by
    simp only [ρ, aeval_rename, hInlIdentity_6]
    exact hAevalGtElim p
  have hN : card (Fin P.n ⊕ B × Fin P.n) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc P.n + card B * P.n = P.n * (1 + card B) := by ring
      _ ≤ G g := addBound_40 hG (by omega) (by omega)
  have hN' : card B * P.n ≤ G g := by
    have h := hN
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have hIntermediateFieldIdentity_5 : ∀ l, AlgOfSize (G g) E.y (ξ l) := by
    rintro (t | p)
    · exact algOfSize (mulLePow_3 hG g) (hx (T t))
    · exact hPMemS p.1 p.2
  obtain ⟨hUnivImage_5, hUnivImage_4, hFinrankIdentity⟩ := hR E (G g) (Fin (P.M + 1)) P.x (Finset.univ.image ξ)
    ⟨show card (Fin P.n) ≤ G g by simp only [Fintype.card_fin]; omega, show card (Fin (P.M + 1)) ≤ G g by simp only [Fintype.card_fin]; omega,
      fun l => algOfSize (mulLePow_3 hG g) (hx l)⟩
    ⟨Finset.card_image_le.trans (by simpa using hN), fun f hf => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hf
      exact hIntermediateFieldIdentity_5 l⟩
    (fun f _ => by
      rw [show gen P.x = ⊤ from P.hIntermediateFieldEqTop]
      exact IntermediateField.mem_top)

  have hL3 : ∀ {k : ℕ} {f : P.K}, k ≤ 99 → AlgOfSize (G^[k] g) E.y f → AlgOfSize (G' g) E.y f :=
    fun hk hf => algOfSize (powBoundInProof_95 liftInProof_38 hk g) hf
  have hInv : ∀ {k : ℕ} {f : P.K}, AlgOfSize k E.y f → AlgOfSize (G k) E.y f⁻¹ :=
    fun hf => (hCol_6 E _ _ _ hf hf).2.2.2.1
  have ofSymmApply : ∀ s (p : B × Fin P.n), AlgOfSize (G (G (G g))) E.y (P.aevalEqPolynomial s (u p.1 p.2)) := by
    intro s p
    have hc : ∀ m : ℤ, m.natAbs ≤ 1 → AlgOfSize (G (G g)) E.y (m : P.K) := fun m hm =>
      (hCol_6 E _ _ _ (hPMemS p.1 p.2) (hPMemS p.1 p.2)).2.2.2.2.2 m (hm.trans (Nat.one_le_two_pow))
    refine wittVector_118 E (G (G g)) (P.aevalEqPolynomial s) (u p.1 p.2) ⟨show card (Fin P.n) ≤ G (G g) by
      simp only [Fintype.card_fin]; omega, show card (Fin P.n) ≤ G (G g) by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩ (algOfSize (mulLePow_3 hG _) (hPMemS p.1 p.2))
    show AlgOfSize (G (G g)) E.y (P.aevalEqPolynomial s (P.x (T l)))
    rw [finrankInProof_22 l s]
    split_ifs
    · simpa using hc 1 (by norm_num)
    · simpa using hc 0 (by norm_num)
  have reflInProof_10 : ∀ β, AlgOfSize (G^[6] g) E.y (P.matrixDet (u β))⁻¹ := by
    intro β
    have hNormLeX : ∀ i j, AlgOfSize (G (G (G (G g)))) E.y (P.aevalEqPolynomial j (u β i) / u β i) := fun i j => by
      rw [div_eq_mul_inv]
      exact (hCol_6 E _ _ _ (ofSymmApply j (β, i))
        (algOfSize (mulLePow_3 hG _) (hInv (hPMemS β i)))).2.1
    have hdetImpl := (hCone_2 E (G (G (G (G g)))) (Fin P.n)).2 (Matrix.of fun i j => P.aevalEqPolynomial j (u β i) / u β i)
      (by simp only [Fintype.card_fin]; omega) hNormLeX
    exact hInv hdetImpl
  have hAddLeS : ∀ p : B × Fin P.n, AlgOfSize (G^[5] g) E.y (aeval (ξ ∘ algebraMapIdentity_9 p) (pderiv none (Q p)))⁻¹ := by
    intro p
    refine hInv ((hCone_2 E (G (G (G g))) (Option (Fin P.n))).1 (ξ ∘ algebraMapIdentity_9 p) _ (fun o => ?_)
      ⟨pderiv none (Q p), 1, boundedDegree (mulBoundInProof_35 hG _) (boundedDegreeMvPolynomial_5 (hQb p) none),
        boundedDegreeMvPolynomial_2 _, by simp, by simp⟩)
    rw [hInlIdentity_6]
    cases o with
    | none => exact algOfSize ((mulLePow_3 hG _).trans (mulLePow_3 hG _)) (hPMemS p.1 p.2)
    | some t => exact algOfSize (powBoundInProof_6 hG (Nat.zero_le 3) le_rfl) (hx (T t))
  let E3 := Finset.univ.image fun p : B × Fin P.n => (u p.1 p.2)⁻¹
  let SubPairwiseCondition := Finset.univ.image fun q : Fin P.n × (B × Fin P.n) => P.aevalEqPolynomial q.1 (u q.2.1 q.2.2)
  let FullCondition := Finset.univ.image fun β => (P.matrixDet (u β))⁻¹
  let E6 := Finset.univ.image fun p : B × Fin P.n => (aeval (ξ ∘ algebraMapIdentity_9 p) (pderiv none (Q p)))⁻¹
  refine ⟨hUnivImage_5 ∪ Finset.univ.image ξ ∪ E3 ∪ SubPairwiseCondition ∪ FullCondition ∪ E6, ⟨?_, ?_⟩, ?_⟩
  · have c1 := hUnivImage_4.1
    have c2 : (Finset.univ.image ξ).card ≤ G g := Finset.card_image_le.trans (by simpa using hN)
    have c3Impl : E3.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have ofNatCond : SubPairwiseCondition.card ≤ G (G g) := Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact addBound_40 hG (by omega) (by omega))
    have ofNatCond_2 : FullCondition.card ≤ g := Finset.card_image_le.trans (by simpa using hB)
    have dvdRflAlg : E6.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have hsum : (hUnivImage_5 ∪ Finset.univ.image ξ ∪ E3 ∪ SubPairwiseCondition ∪ FullCondition ∪ E6).card ≤
        hUnivImage_5.card + (Finset.univ.image ξ).card + E3.card + SubPairwiseCondition.card + FullCondition.card + E6.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    have h6Impl : 6 * G (G g) ≤ G (G (G g)) := addBound_40 hG (by omega) (by omega)
    have hfin : G (G (G g)) ≤ G' g := powBoundInProof_95 liftInProof_38 (by norm_num : 3 ≤ 99) g
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, E3, SubPairwiseCondition, FullCondition, E6] at hf
    rcases hf with ((((hf | ⟨l, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨β, rfl⟩) | ⟨p, rfl⟩
    · exact hL3 (k := 2) (by norm_num) (hUnivImage_4.2 f hf)
    · exact hL3 (k := 1) (by norm_num) (hIntermediateFieldIdentity_5 l)
    · exact hL3 (k := 2) (by norm_num) (hInv (hPMemS p.1 p.2))
    · exact hL3 (k := 3) (by norm_num) (ofSymmApply q.1 q.2)
    · exact hL3 (by norm_num) (reflInProof_10 β)
    · exact hL3 (by norm_num) (hAddLeS p)

  intro F _ _ z hz
  have hmem : ∀ f, (f ∈ hUnivImage_5 ∨ f ∈ Finset.univ.image ξ ∨ f ∈ E3 ∨ f ∈ SubPairwiseCondition ∨ f ∈ FullCondition ∨ f ∈ E6) → f ∈ z.A := by
    intro f hf
    apply hz
    simp only [Finset.mem_union]
    tauto
  have hAMembership_2 : ∀ l, ξ l ∈ z.A := fun l =>
    hmem _ (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hMulEqMatrix : ∀ p : B × Fin P.n, (u p.1 p.2)⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))
  have hLInProof_2 : ∀ s l, P.aevalEqPolynomial s (ξ l) ∈ z.A := by
    rintro s (t | p)
    · show P.aevalEqPolynomial s (P.x (T t)) ∈ z.A
      rw [finrankInProof_22 t s]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (s, p)))))))
  have hMvPolynomialLeMax : ∀ β, (P.matrixDet (u β))⁻¹ ∈ z.A := fun β =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have hOneLeMul_3 : ∀ p, (aeval (ξ ∘ algebraMapIdentity_9 p) (pderiv none (Q p)))⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))))
  have comapAlgebraMap_11 : ∀ p, z.val (aeval (ξ ∘ algebraMapIdentity_9 p) (pderiv none (Q p))) ≠ 0 := fun p =>
    (eqOrNeInvZeroEq z (mvPolynomialIdentity_3 z (ξ ∘ algebraMapIdentity_9 p) (fun o => hAMembership_2 _) _).1 (hOneLeMul_3 p) (by rw [hInlIdentity_6]; exact hQ1Impl p)).1
  have htan := tangentGt (fun s => P.aevalEqPolynomial s) ξ ρ hρ (fun s t => finrankInProof_22 t s) z hAMembership_2 hLInProof_2
    (matrixNeZero_8 ξ Q z hAMembership_2 comapAlgebraMap_11)
  have hbdImpl : ∀ p, Bounded (G (G (G g))) (ρ p) := fun p =>
    boundedDegreeRename (injectiveLead p) (boundedDegree (mulLePow_3 hG _) (hQb p))
  rcases hF (G (G (G g))) (Fin P.n) (B × Fin P.n) ρ (by omega) hbdImpl F _ _ htan with hex | hineq
  · exact Or.inl (exceptionalInProof (powBoundInProof_95 liftInProof_38 (by norm_num : 4 ≤ 99) g) hex)
  right
  intro a b
  let I : B → Fin P.n → Fin P.n ⊕ B × Fin P.n := fun β t => Sum.inr (β, t)
  have hfr : ∀ β, (P.matrixDet (u β)) ∈ z.A ∧ matrixDet_3 (fun l => z.val (ξ l))
      (fun s l => z.val (P.aevalEqPolynomial s (ξ l))) (I β) = z.val (P.matrixDet (u β)) := fun β =>
    matrixIdentity_196 (fun s => P.aevalEqPolynomial s) ξ z (I β) (fun t => hu0 β t) (fun t => hAMembership_2 _) (fun t => hMulEqMatrix (β, t))
      (fun s t => hLInProof_2 s _)
  have hNeInProof : ∀ β, matrixDet_3 (fun l => z.val (ξ l)) (fun s l => z.val (P.aevalEqPolynomial s (ξ l))) (I β) ≠ 0 := fun β => by
    rw [(hfr β).2]
    exact (eqOrNeInvZeroEq z (hfr β).1 (hMvPolynomialLeMax β) (hJImpl β)).1
  have key := hineq (I ∘ a) (I ∘ b) (fun w => hNeInProof (a w)) (fun w => hNeInProof (b w))
  have heq : infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b =
      infinitePlaceMult (matrixDet_3 (fun l => z.val (ξ l)) (fun s l => z.val (P.aevalEqPolynomial s (ξ l))))
        (fun J s => z.val (ξ (J s))) (I ∘ a) (I ∘ b) := by
    have : (fun β => z.val (P.matrixDet (u β))) =
        fun β => matrixDet_3 (fun l => z.val (ξ l)) (fun s l => z.val (P.aevalEqPolynomial s (ξ l))) (I β) :=
      funext fun β => ((hfr β).2).symm
    rw [this]
    rfl
  rw [heq]
  refine key.trans ?_
  have hc : (g + 1) * card (Fin P.n ⊕ B × Fin P.n) * G (G g) * (P.M + 1) ≤ G (G (G g)) + 1 :=
    (mulBoundInProof_77 hG (by omega) (by omega) le_rfl (by omega)).trans (Nat.le_succ _)
  have hhx := logHeightBound_6 (fun l => z.val (ξ l)) (fun i => z.val (P.x i))
    (by simp only [P.x_zero, valuationEqOne]) (G (G g)) g (G (G (G g)))
    (fun l => hFinrankIdentity F z (fun f hf => hmem f (Or.inl hf)) (ξ l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))) hc
  have intermediateFieldAdjoin_53 := addBound_401 cardUnionLe_2 liftInProof_38 F g
  have hd0Impl : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hdt := mul_le_mul_of_nonneg_left intermediateFieldAdjoin_53 hd0Impl
  rw [mul_add, mul_one] at hdt
  linarith

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
