import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.FiniteDimensionalFinrankCondition
import P.TranscendenceValuations.BoundedComplexityLifts.AevalRenameCardEqFintypeCard
set_option autoImplicit false

namespace GrpLeadingCoeffNeZeroTheory
open MvPolynomial EffectiveEliminationInputs.EffectiveForm EffectiveEliminationInputs.PolynomialElimination EffectiveElimination EffectiveElimination.B.Z
open Fintype (card)
namespace AlgImpl
theorem analyticAtIdentity {j R M k : ℕ} (hM : Le j R M) (hk : Le j R k) : Le (j + 4 + 2) R (arithmeticInProof_13 M k) := by
  unfold arithmeticInProof_13
  exact .pow (Le.mono (.add (.add hk hM) .ackBound) (by omega)) (.mul .ackBound (.pow (.add hM .ackBound) .ackBound))
theorem boundedDegreeMvPolynomial_42 {σ : Type} (a b : σ) : Bounded 1 (X a - X b : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp), (Finset.sum_le_card_nsmul _ _ 1 fun a _ => ?_).trans ?_⟩
  · simp only [coeff_sub, X, coeff_monomial]
    split_ifs <;> simp
  · simpa using (Finset.card_le_card (support_sub ..)).trans ((Finset.card_union_le _ _).trans (by simp [support_X]) : _ ≤ 2)
theorem exceptionalInProof_7 {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {t : σ → A} (h : Exceptional g t) : Exceptional g (φ ∘ t) :=
  let ⟨H, a, b, c⟩ := h; ⟨H, a, b, (polynomialIdentity_3 φ t H).symm.trans (by rw [c, map_zero])⟩

variable {L τ κ : Type} [Field L] [CharZero L]
noncomputable def subIsSymm (H : κ → MvPolynomial (Option τ) ℤ) (R : MvPolynomial (Option κ) ℤ) (j : ℕ) :
    Option κ ⊕ Option κ → MvPolynomial (Option τ ⊕ κ ⊕ Option κ) ℤ
  | .inl (some l) => rename (fun o : Option τ => o.elim (.inr (.inl l)) fun t => .inl (some t)) (H l)
  | .inl none => rename (fun o : Option κ => o.elim (.inl none) fun l => .inr (.inl l)) R
  | .inr (some l) => rename (.inl ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff * X (.inr (.inr (some l))) - 1
  | .inr none => rename (.inr ∘ .inl) ((optionEquivLeft ℤ κ R).coeff j) * X (.inr (.inr none)) - 1
variable {H : κ → MvPolynomial (Option τ) ℤ} {R : MvPolynomial (Option κ) ℤ} {j : ℕ}
omit [CharZero L] in
theorem aevalIdentity_348 {c : Option τ → L} : (∃ z, ∀ i, aeval (Sum.elim c z) (subIsSymm H R j i) = 0) ↔ ∃ w : κ → L,
    (∀ l, aeval (fun o : Option τ => o.elim (w l) (c ∘ some)) (H l) = 0 ∧ aeval (c ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff ≠ 0) ∧
      aeval (fun o : Option κ => o.elim (c none) w) R = 0 ∧ aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0 := by
  have E : ∀ (z : κ ⊕ Option κ → L) l, (Sum.elim c z ∘ fun o : Option τ => o.elim (.inr (.inl l)) fun t => .inl (some t)) =
    fun o => o.elim (z (.inl l)) (c ∘ some) := fun z l => funext (by rintro (_ | _) <;> rfl)
  have E' : ∀ z : κ ⊕ Option κ → L, (Sum.elim c z ∘ fun o : Option κ => o.elim (.inl none) fun l => .inr (.inl l)) =
    fun o => o.elim (c none) (z ∘ .inl) := fun z => funext (by rintro (_ | _) <;> rfl)
  simp only [Sum.forall, Option.forall, subIsSymm, Sum.elim_inr, map_sub, map_mul, aeval_rename, aeval_X, map_one, sub_eq_zero, E, E']
  exact ⟨fun ⟨z, s⟩ => ⟨z ∘ .inl, fun l => ⟨s.1.2 l, left_ne_zero_of_mul_eq_one (s.2.2 l)⟩, s.1.1, left_ne_zero_of_mul_eq_one s.2.1⟩,
    fun ⟨w, p, q⟩ => ⟨Sum.elim w fun o => o.elim (aeval w ((optionEquivLeft ℤ κ R).coeff j))⁻¹
      fun l => (aeval (c ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff)⁻¹, ⟨q.1, fun l => (p l).1⟩, mul_inv_cancel₀ q.2,
        fun l => mul_inv_cancel₀ (p l).2⟩⟩
theorem pNeNatDegree [Fintype τ] [Fintype κ] {y : τ → L} {w : κ → L} {a : L} {k M : ℕ} (i : AlgebraicIndependent ℚ y) (h : ∀ l, AlgOfSize k y (w l))
    (b : Bounded k R) (e : aeval (fun o : Option κ => o.elim a w) R = 0) (n : aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0)
    (hM : card κ + (card κ + 1) ≤ M) : AlgOfSize (arithmeticInProof_13 M (k + 2)) y a := by
  choose H H0 CoeffWeightedHomogeneousComponent expSym_6 using h
  obtain ⟨μ, o, m, h⟩ := B.rel (Option τ) _ _ M (k + 2) (subIsSymm H R j) (by simpa only [Fintype.card_sum, Fintype.card_option] using hM) (by
    rintro ((_ | l) | (_ | l))
    · exact boundedDegree_10 (boundedDegreeRename_3 b _)
    · exact boundedDegree_10 (boundedDegreeRename_3 (CoeffWeightedHomogeneousComponent l) _)
    · exact boundedDegree_17 (boundedDegree_11 (boundedDegreeRename_3 (boundedDegreeOptionEquivLeft_2 b _) _) (mvPolynomialBound_3 _)) b1Impl
    · exact boundedDegree_17 (boundedDegree_11 (boundedDegreeRename_3 (boundedDegreeOptionEquivLeft_2 (CoeffWeightedHomogeneousComponent l) _) _) (mvPolynomialBound_3 _)) b1Impl)
    fun Ω _ _ c s i => by
      obtain ⟨w, p, q, r⟩ := aevalIdentity_348.1 s
      have := logLeFinrank (u := c ∘ some) (aEqZero_3.1 i) (by
        rintro (_ | t)
        exacts [matroidClosureSubsetClosureOf (by rintro _ ⟨l, rfl⟩; exact rangeInProof_17 (p l).1 (p l).2) (rangeInProof_17 q r), isAlgebraicAlgebraMapSubsetAdjoin ⟨t, rfl⟩])
      simp at this
  exact ⟨μ, o, m, h L _ (aevalIdentity_348.2 ⟨w, fun l => ⟨expSym_6 l, lead i (H0 l)⟩, e, n⟩)⟩
end AlgImpl

theorem vanishingIdealIff : CharZeroFamCondition := fun L τ κ _ _ _ _ g y w i cardEqD hCardLeR_2 h => by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap GrpAlgebraicClosureTheory.AlgebraicNumbersImpl L).injective
  have : Algebra.IsAlgebraic ℤ GrpAlgebraicClosureTheory.AlgebraicNumbersImpl := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 (AlgebraicClosure.isAlgebraic ℚ)
  have totalDegreeIffEval : ∀ {σ : Type} {u : σ → L}, AlgebraicIndependent GrpAlgebraicClosureTheory.AlgebraicNumbersImpl u → AlgebraicIndependent ℚ u := fun i =>
    aEqZero_3.2 (i.restrictScalars (algebraMap ℤ GrpAlgebraicClosureTheory.AlgebraicNumbersImpl).injective_int)
  have x : ∀ {j}, Le j (T 0 g) g := .subInProof_2 (xBound_2 0 g)
  have powBoundInProof_2 : Le 3 (T 0 g) (2 * g + 1 + 2) := .add (.add (.mul .ackBound x) .ackBound) .ackBound
  have F : B.FamImpl (2 * g) y w := ⟨totalDegreeIffEval i, by omega, fun l => exceptionalInProof_2 (h l).2 (by omega)⟩
  have rtImpl : ∀ (R : MvPolynomial (Option κ) ℤ) (a : L) (j : ℕ), Bounded (2 * g + 1) R → aeval (fun o : Option κ => o.elim a w) R = 0 →
      aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0 → TotalDegreeCondition y (T 20 g) a := fun R a j b e n =>
    ⟨cardEqD.trans (xBound_2 _ _), exceptionalInProof_2 (AlgImpl.pNeNatDegree (M := 2 * g + 1) (totalDegreeIffEval i) (fun l => exceptionalInProof_2 (h l).2 (by omega)) b e n (by omega))
      (cMFieldProperties (3 + 4 + 2) 0 (AlgImpl.analyticAtIdentity (powBoundInProof_2.lamInProof_2 (by omega)) powBoundInProof_2))⟩
  refine ⟨fun P a b n e => ?_, fun a q => ⟨cardEqD.trans (xBound_2 _ _), exceptionalInProof_2 (B.vanishingIdealIff L τ κ _ y w a F (quotOfSize_7 (t := w) id q (by omega)))
      (cMFieldProperties (8 + (3 + 1)) 0 (Le.T 8 (powBoundInProof_2.lamInProof_2 (by omega))))⟩,
    fun a submoduleInProof_59 ⟨_, H, H0, b, e⟩ => rtImpl H a (optionEquivLeft ℤ κ H).natDegree (boundedDegree_10 b) e (lead (totalDegreeIffEval submoduleInProof_59) H0),
    fun n => exceptionalInProof_2 (F.mvPolynomialEqZero (u := w) (k := 2 * g + 1) (fun l => quotOfSize_6 l (by omega)) (by omega) (by omega) fun i => n (i.extendScalars GrpAlgebraicClosureTheory.AlgebraicNumbersImpl))
      (cMFieldProperties (3 + 4 + 2) 0 (AlgImpl.analyticAtIdentity (.mul .ackBound (.mul .ackBound x)) powBoundInProof_2)),
    fun g1 t => ⟨cardEqD, X none - X (some t), sub_ne_zero.2 (X_injective.ne nofun), boundedDegree_10 (AlgImpl.boundedDegreeMvPolynomial_42 _ _), by simp⟩,
    fun c e => ⟨cardEqD, evalInProof_2 (f := fun _ : Unit => none) (fun _ _ _ => rfl) (AlgImpl.exceptionalInProof_7 (algebraMap GrpAlgebraicClosureTheory.AlgebraicNumbersImpl L) e) le_rfl⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, aeval w (P.coeff j) ≠ 0 := not_forall.1 fun z => n (Polynomial.ext fun j => by rw [Polynomial.coeff_map]; exact z j)
  obtain ⟨R, rfl⟩ := (optionEquivLeft ℤ κ).surjective P
  exact rtImpl R a j ((fromBlocksIdentity κ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R b) ((optionEquivLeftEqAeval_5 a w R).symm.trans e) hj
end GrpLeadingCoeffNeZeroTheory
