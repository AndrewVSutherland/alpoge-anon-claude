import P.TranscendenceValuations.AckermannDegreeBounds.UncurryTotalDegree
import P.TranscendenceValuations.DescentDegreeBounds.IsAlgebraicIntCastIsAlgebraicNatCast
import P.TranscendenceValuations.DescentWindows.AevalRenameCardEqFintypeCard
import P.TranscendenceValuations.DescentDegreeBounds.IsTranscendenceBasisEqTrdeg
import P.TranscendenceValuations.DescentDegreeBounds.BoundedDegreeSumAlgEquiv
set_option autoImplicit false

namespace SmallPointsDescent.CastLeTopUniqueTheory
open MvPolynomial EffectiveElimination EffectiveElimination.B EffectiveElimination.B.Z Arithmetic.V.EffectiveForm Arithmetic.PolynomialElimination NumberField
open Fintype (card)
open Module (finrank)
attribute [local irreducible] EffectiveElimination.iteratedTower
variable {L τ κ Λ E : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype Λ] {g : ℕ}
theorem aevalIdentity_3 {w : κ → L} {S : τ → κ} (F : FamImpl g (w ∘ S) w) (c : card Λ ≤ g) {P} (b : Bounded g P) :
    ∃ W : MvPolynomial (Option (τ ⊕ Λ)) ℤ, Bounded (T 16 g) W ∧
      (∀ (Ω : Type) [Field Ω] (φ : L →+* Ω) (u : Λ → Ω), aeval (Sum.elim (φ ∘ w) u) (constantCoeffEqAdd S P W) = 0) ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] (a : Ω) (t : τ → Ω) (lam : Λ → ℚ), AlgebraicIndependent ℤ t →
        aeval (fun o : Option _ => o.elim a (Sum.elim t fun l => (lam l : Ω))) W = 0 → (a = 0 ↔ aeval (Sum.elim w fun l => (lam l : L)) P = 0) := by
  obtain ⟨K, _, _, -, φ, i⟩ := existsAlgClosedCharZeroEmbedding (MvPolynomial Λ L)
  have I := CastLeTopUniqueTheory.gen (aEqZero_3.1 F.1) i
  have n := F.2.1
  have a : ∀ l, AlgOfSize g (φ.comp C ∘ w ∘ S) (φ (C (w l))) := fun l => (F.2.2 l).imp fun H h => ⟨h.1, h.2.1, by
    have := polynomialIdentity_3 (φ.comp C) (fun o : Option τ => o.elim (w l) (w ∘ S)) H
    rw [h.2.2, map_zero, elimIdentity_14] at this
    exact this.symm⟩
  obtain ⟨H, o, s, e⟩ := B.vanishingIdealIff K _ _ (3 * g + 2) _ (Sum.elim (φ ∘ C ∘ w) (φ ∘ X)) _ ⟨aEqZero_3.2 I, by simp only [Fintype.card_sum]; omega, by
    rintro (l | l)
    · refine evalInProof_2 (f := Option.map .inl) (g := g) (Option.map_injective Sum.inl_injective) ?_ (by omega)
      exact (a l).imp fun H h => ⟨h.1, h.2.1, (congrArg (aeval · H) (_root_.funext (by rintro (_ | _) <;> rfl))).trans h.2.2⟩
    · exact ⟨X none - X (some (.inr l)), sub_ne_zero.2 (X_injective.ne (by simp)), boundedDegree_10 (boundedDegree_17 (mvPolynomialBound_3 _) (mvPolynomialBound_3 _)), by simp⟩⟩
    ⟨P, 1, boundedDegree_10 b, b1Impl, by simp, by rw [map_one, one_mul]⟩
  obtain ⟨W, p, d, z⟩ := adjoinMembership_2 o e
  have x : ∀ {j}, Le j (T 0 g) g := .subInProof_2 (xBound_2 0 g)
  have l : 3 * g + 2 ≤ T 2 g := cMFieldProperties 2 0 (.add (.mul .ackBound x) .ackBound)
  replace s : Bounded (T 11 g) H := boundedDegree_10 s (addBound_16 l)
  refine ⟨W, boundedDegree_10 (g := 3 * (T 11 g + 1) ^ Nat.card (Option (τ ⊕ Λ)) + T 11 g) ⟨((totalDegree_le_of_dvd_of_isDomain d o).trans s.1).trans
    (Nat.le_add_left _ _), (supportLeCard o d s.1).trans (by rw [pow_add 2]; exact Nat.mul_le_mul_left _ s.2)⟩ (cMFieldProperties 5 11 (.add (.mul .ackBound (.pow
      (.add (.subInProof_2 le_rfl) .ackBound) (.subInProof_2 (boxInProof (le_trans ?_ l))))) (.subInProof_2 le_rfl))), fun Ω _ ψ u => ?_, fun Ω _ _ b t lam j h => ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sum]; omega
  · have : aeval (Sum.elim (C ∘ w) (X : Λ → MvPolynomial Λ L)) (constantCoeffEqAdd S P W) = 0 :=
      i ((hom φ _ (fun _ => rfl) fun _ => rfl).trans (((aevalIdentity_365 (φ ∘ C ∘ w) (φ ∘ X) S P W).trans z).trans (map_zero φ).symm))
    exact (hom (eval₂Hom ψ u) _ (by simp) (by simp)).symm.trans ((congrArg _ this).trans (map_zero _))
  refine (pNeNatDegree (y := φ.comp C ∘ w ∘ S) (w := φ ∘ C ∘ w) (lm := φ ∘ X) (fun l => let ⟨_, o, _, e⟩ := a l; rangeInProof_17 e (lead (algebraicIndependent_6 _ F.1) o))
    P lam j fun Q q => ?_).trans ?_
  · obtain ⟨R, rfl⟩ := natDegreeBound I p z q
    rw [map_mul, h, zero_mul]
  · rw [← hom (φ.comp C) (c := w) (d := fun l => lam l) (c' := φ ∘ C ∘ w) P (fun _ => rfl) fun _ => map_ratCast _ _, map_eq_zero]
omit [Fintype τ] in
theorem analyticAtIdentity {k : ℕ} (h : 4 ≤ k) : arithmeticInProof_13 (g + 1) (T k g) ≤ T (k + 4) g := by
  have x : ∀ {j}, Le j (T 0 g) g := .subInProof_2 (xBound_2 0 g)
  have a : 4 * (g + 3) ^ 3 ≤ T 4 g := cMFieldProperties 4 0 (.mul .ackBound (.pow (.add x .ackBound) .ackBound))
  have b : g + 1 ≤ T 1 g := cMFieldProperties 1 0 (.add x .ackBound)
  exact cMFieldProperties 4 k (.pow (.add (.add (.subInProof_2 le_rfl) (.subInProof_2 (boxInProof b))) .ackBound) (.subInProof_2 (boxInProof a)))
theorem aevalIff_12 (lam : Λ → ℚ) (c : card Λ ≤ g) : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E), MatrixSymCondition (T 31 g) mu ∧
    ∀ Q, Bounded g Q → (aeval lam Q = 0 ↔ aeval mu Q = 0) := by
  classical
  have n := LtRootMultiplicityIffIsRootIterateTheory.isTranscendenceBasisEqTrdeg Λ g
  have f := Set.finite_of_encard_le_coe n
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le] at n
  have x : ∀ {j k}, Le j (T k g) g := .subInProof_2 (xBound_2 _ g)
  replace n := n.trans (addBound_16 (cMFieldProperties 1 0 (n := 1) (.add x (x.lamInProof_2 c))))
  have m := fun Q => f.mem_toFinset (a := Q)
  generalize f.toFinset = U at n m
  obtain ⟨μ, b, o, c'⟩ : ∃ μ, Bounded (T 11 g) μ ∧ aeval lam μ ≠ 0 ∧ ∀ Q ∈ U.filter (aeval lam · ≠ 0), Q ∣ μ :=
    ⟨_, boundedDegree_10 ((fromBlocksIdentity Λ _ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (U.filter (aeval lam · ≠ 0)) id fun Q h => (m Q).1 (Finset.mem_filter.1 h).1).2
      (cMFieldProperties 1 10 (.mul (.subInProof_2 ((U.card_filter_le _).trans n)) x)),
      by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun Q h => (Finset.mem_filter.1 h).2, fun Q => Finset.dvd_prod_of_mem id⟩
  obtain ⟨E, _, _, A, y, d, h, v⟩ := small Empty (Option Λ) (Option (U.filter (aeval lam · = 0))) ℚ (g + 1) (T 13 g) (fun o => o.elim
    (X (.inr none) * rename (.inr ∘ some) μ - 1) fun Q => rename (.inr ∘ some) Q.1) Empty.elim
    (by rwa [Fintype.card_option, Nat.add_le_add_iff_right]) (by
      rintro (_ | Q)
      · exact boundedDegree_10 (boundedDegree_17 (boundedDegree_11 (mvPolynomialBound_3 _) (boundedDegreeRename_3 b _)) b1Impl) (cMFieldProperties 2 11 (.add (.add .ackBound (.subInProof_2 le_rfl)) .ackBound))
      · exact boundedDegree_10 (boundedDegreeRename_3 ((m _).1 (Finset.mem_filter.1 Q.2).1) _) (xBound_2 _ _))
    ⟨algebraMap ℚ _ ∘ fun o => o.elim (aeval lam μ)⁻¹ lam, fun i => by
      rw [← Sum.comp_elim, ← polynomialIdentity_3, map_eq_zero]
      obtain _ | Q := i
      · simp only [Option.elim_none, map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero]
        exact (inv_mul_cancel₀ o :)
      · exact (aeval_rename _ _ _).trans (Finset.mem_filter.1 Q.2).2⟩
  obtain rfl : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have e : _ ≤ T 17 g := analyticAtIdentity (k := 13) (by omega)
  generalize arithmeticInProof_13 (g + 1) (T 13 g) = r at d h e
  replace d : finrank ℚ E ≤ T 19 g := d.trans (cMFieldProperties 2 17 (.pow (.subInProof_2 e) (.subInProof_2 (cMFieldProperties 1 0 (.add x .ackBound)))))
  obtain ⟨K, _, _, mu, j, hj, k, D, s⟩ := cardDistinct (y ∘ some) (B := T 22 g) fun l => (heightLeExp (r := (r ^ 3 : ℕ)) ((h (some l)).trans_eq (by simp))).trans
    (xLeAdd 3 19 (.exp (.mul (.ofRealIdentity_3 (.subInProof_2 (cMFieldProperties 2 17 (.pow (.subInProof_2 e) .ackBound)))) (.ofRealIdentity_3 (.subInProof_2 d)))))
  have N : (T 22 g).factorial ≤ T 24 g := cMFieldProperties 2 22 (.primrecGtFactorial (.subInProof_2 le_rfl))
  replace k : ∀ j, Le j (T 24 g) (finrank ℚ K) := fun _ => .subInProof_2 (boxInProof (k.trans d))
  have t : ∀ Q : MvPolynomial Λ ℤ, aeval (y ∘ some) Q = 0 ↔ aeval mu Q = 0 := fun Q => by rw [← hj, ← polynomialIdentity_3 j mu, map_eq_zero]
  refine ⟨K, inferInstance, inferInstance, mu, ⟨cMFieldProperties 0 24 (k 0), (Real.log_le_self (abs_nonneg _)).trans (D.trans (Nat.cast_le.2 ?_)), _,
    Nat.factorial_pos _, boxInProof N, fun l => ⟨(s l).1, fun v => (v.norm_embedding_eq _).ge.trans ((s l).2 _)⟩⟩, fun Q q => Iff.trans
      ⟨fun z => ?_, fun z => by_contra fun o => ?_⟩ (t Q)⟩
  · have := (k 3).primrecGtFactorial.mul (((Le.mul (j := 0) (.subInProof_2 N) (.subInProof_2 N)).pow (k 1)).pow (k 3))
    rw [sq]
    exact cMFieldProperties 7 24 (this.mul this)
  · exact ((aeval_rename _ _ _).symm.trans (v (some ⟨Q, Finset.mem_filter.2 ⟨(m Q).2 q, z⟩⟩)) :)
  · obtain ⟨R, rfl⟩ := c' Q (Finset.mem_filter.2 ⟨(m Q).2 q, o⟩)
    have := v none
    simp only [Option.elim_none, map_sub, map_mul, aeval_rename, map_one, sub_eq_zero] at this
    exact left_ne_zero_of_mul (right_ne_zero_of_mul_eq_one this) z
theorem fin [Field E] [NumberField E] {mu : Λ → E} (s : MatrixSymCondition g mu) (c : card Λ ≤ g) {ρ} (b : Bounded g ρ) {a}
    (o : aeval mu ((sumAlgEquiv ℤ τ Λ ρ).coeff a) ≠ 0) (j : E →+* L) {t : τ → L} (z : aeval (Sum.elim t (j ∘ mu)) ρ = 0) : Exceptional (T 9 g) t := by
  obtain ⟨d, -, N, inlInr_2, n, s⟩ := s
  choose m m0 toSubmoduleInProof_2 minpolyIdentity matrixInProof_8 using fun l => mNePolynomial (B := N * N) (s l).1 fun φ => by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((s l).2 (.mk φ)) N.cast_nonneg
  have x : ∀ {a j}, a ≤ g → Le j (T 0 g) a := fun h => .subInProof_2 (h.trans (xBound_2 0 g))
  let Y : Option (Option Λ) → MvPolynomial (τ ⊕ Option Λ) ℤ := fun o => o.elim (rename (Sum.map id some) ρ) fun o => o.elim
    (X (.inr none) * rename (.inr ∘ some) ((sumAlgEquiv ℤ τ Λ ρ).coeff a) - 1) fun l => Polynomial.aeval (C (N : ℤ) * X (.inr (some l))) (m l)
  have k : ∀ (Ω : Type) [Field Ω] (t : τ → Ω) (u : Option Λ → Ω), (∀ i, aeval (Sum.elim t u) (Y i) = 0) ↔ aeval (Sum.elim t (u ∘ some)) ρ = 0 ∧
      u none * aeval (u ∘ some) ((sumAlgEquiv ℤ τ Λ ρ).coeff a) = 1 ∧ ∀ l, Polynomial.aeval (N * u (some l)) (m l) = 0 := fun Ω _ t u => by
    simp only [Option.forall, Y, Option.elim, aeval_rename, Sum.elim_comp_map, map_sub, map_mul, aeval_X, map_one, sub_eq_zero,
      ← Polynomial.aeval_algHom_apply, map_natCast]
    rfl
  obtain ⟨μ, p, q, r⟩ := B.rel τ _ _ (g + 1) (T 5 g) Y (by rwa [Fintype.card_option, Nat.add_le_add_iff_right]) (by
    rintro (_ | _ | l)
    · exact boundedDegree_10 (boundedDegreeRename_3 b _) (xBound_2 _ _)
    · exact boundedDegree_10 (boundedDegree_17 (boundedDegree_11 (mvPolynomialBound_3 _) (boundedDegreeRename_3 (C.SumAlgEquivSumAssocTheory.boundedDegreeSumAlgEquiv_3 b a) _)) b1Impl) (cMFieldProperties 2 0 (.add (.add .ackBound (x le_rfl)) .ackBound))
    show Bounded _ (Polynomial.aeval _ _)
    rw [Polynomial.aeval_eq_sum_range]
    refine boundedDegree_10 ((fromBlocksIdentity _ _ ((N * N + 1) * finrank ℚ E + g * (N + 1)) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun i h => ?_).1 (cMFieldProperties 5 0 (.add (.add (.mul (.add
      (.mul (x n) (x n)) .ackBound) (x d)) (.mul (x le_rfl) (.add (x n) .ackBound))) (Finset.card_range _ ▸ .add (x ((minpolyIdentity l).trans d)) .ackBound)))
    rw [smul_eq_C_mul]
    exact boundedDegree_11 (boundedDegreeMvPolynomial_6 (matrixInProof_8 l i)) (boundedDegree_10 (C.SumAlgEquivSumAssocTheory.boundedDegree_20 (boundedDegree_11 (boundedDegreeMvPolynomial_6 (g := N) Nat.lt_two_pow_self.le) (mvPolynomialBound_3 _)) i)
      (Nat.mul_le_mul_right _ ((Finset.mem_range_succ_iff.1 h).trans ((minpolyIdentity l).trans d))))) fun Ω _ _ t ⟨u, h⟩ i => by
    obtain ⟨h, h', e⟩ := (k Ω t u).1 h
    exact right_ne_zero_of_mul_eq_one h' (aevalEqZero_4 (adjoinEqTop (aEqZero_3.1 i) fun l => CastLeTopUniqueTheory.vanishingIdealIff inlInr_2 ⟨_, m0 l, e l⟩) h a)
  refine ⟨μ, p, boundedDegree_10 q (analyticAtIdentity (by omega)), r L t
    ⟨fun o => o.elim (j (aeval mu ((sumAlgEquiv ℤ τ Λ ρ).coeff a)))⁻¹ (j ∘ mu), (k L _ _).2 ⟨z, ?_, fun l => ?_⟩⟩⟩
  · exact (congrArg _ (polynomialIdentity_3 j mu _).symm).trans (inv_mul_cancel₀ ((map_ne_zero j).2 o))
  · have := Polynomial.aeval_algHom_apply j.toIntAlgHom (N * mu l) (m l)
    rwa [toSubmoduleInProof_2, map_zero, map_mul, map_natCast] at this

theorem mvPolynomialEqAeval_2 : SubringCharZeroCondition_3 := by
  intro L τ κ Λ ι _ _ _ _ _ _ g w S lam F f c b h
  choose W rootsInProof_2 z r using fun a => aevalIdentity_3 f c (b a)
  obtain ⟨E, _, _, mu, s, p⟩ := aevalIff_12 lam (c.trans (xBound_2 16 g))
  obtain ⟨K, _, _, _, ψ, -⟩ := existsAlgClosedCharZeroEmbedding L
  have I := aEqZero_3.1 (algebraicIndependent_6 ψ f.1)
  have l : T 31 (T 16 g) ≤ T 48 g := addBound_16 le_rfl
  replace p : ∀ a i m, aeval (fun l => (lam l : K)) ((sumAlgEquiv ℤ τ Λ ((optionEquivLeft ℤ _ (W a)).coeff i)).coeff m) = 0 ↔ aeval mu _ = 0 :=
    fun a i m => (polynomialIdentity_3 (Rat.castHom K) lam _ ▸ map_eq_zero _ :).trans (p _ (C.SumAlgEquivSumAssocTheory.boundedDegreeSumAlgEquiv_3 (boundedDegreeOptionEquivLeft_2 (rootsInProof_2 a) i) m))
  refine ⟨E, inferInstance, inferInstance, mu, ⟨boxInProof (s.1.trans l), s.2.1.trans (Nat.cast_le.2 (boxInProof l)), s.2.2.imp fun N n =>
    ⟨n.1, boxInProof (n.2.1.trans l), n.2.2⟩⟩, fun Ω _ j x e => ⟨fun a => aevalEqZero_2 (fun Ω _ φ j => ?_) j e, fun o => ?_⟩⟩
  all_goals have := charZero_of_injective_ringHom j.injective
  · obtain ⟨k, q⟩ := optionEquivLeftEqZero fun c e => (r (some a) K c _ lam I ((optionEquivLeftEqAeval_5 _ _ _).symm.trans ((Polynomial.eval_map _ _).symm.trans e))).2
      ((h _).2 (Option.some_ne_none a))
    refine aEqZero_10 (fun i => Iff.trans ?_ (q i)) ((Polynomial.eval_map _ _).trans ((optionEquivLeftEqAeval_5 _ _ _).trans ((aevalIdentity_365 _ _ _ _ _).symm.trans (z _ Ω φ _))))
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    obtain ⟨N, inlInr_2, -, n⟩ := s.2.2
    exact ⟨fun u => co fun m => (p _ i m).2 ((map_eq_zero j).1 ((polynomialIdentity_3 j _ _).trans (aevalEqZero_4 (adjoinEqTop (aEqZero_3.1 (algebraicIndependent_6 φ f.1)) fun l =>
      (CastLeTopUniqueTheory.vanishingIdealIff inlInr_2 (n l).1.isAlgebraic).algHom j.toIntAlgHom) u m))), fun u => co fun m => (polynomialIdentity_3 j _ _).symm.trans ((map_eq_zero j).2 ((p _ i m).1
        (aevalEqZero_4 (adjoinEqTop I fun l => isAlgebraicInProof_16 _) u m)))⟩
  · obtain ⟨m, q⟩ := not_forall.1 fun u => (h none).1 ((r none K 0 _ lam I ((optionEquivLeftEqAeval_5 _ _ _).symm.trans ((Polynomial.eval₂_at_zero _).trans
      (co fun m => (p none 0 m).2 (u m))))).1 rfl) rfl
    have v := aevalEqZero_2 (fun Ω _ φ j => z none Ω φ (j ∘ mu)) j e
    rw [aevalIdentity_365, o, ← optionEquivLeftEqAeval_5, Polynomial.eval₂_at_zero] at v
    exact exceptionalInProof_2 (fin s (c.trans ((xBound_2 16 g).trans (xBound_2 _ _))) (boundedDegree_10 (boundedDegreeOptionEquivLeft_2 (rootsInProof_2 none) 0) (xBound_2 _ _)) q j v) (boxInProof (addBound_16 l))
end SmallPointsDescent.CastLeTopUniqueTheory
