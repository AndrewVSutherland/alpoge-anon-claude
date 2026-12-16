import P.TranscendenceValuations.ProjectiveEndomorphisms.TotalDegreeEvalCondition
import P.TranscendenceValuations.AckermannDegreeBounds.MinimalPrimesPowLePowRight
import P.TranscendenceValuations.AckermannDegreeBounds.IntCard
import P.TranscendenceValuations.AckermannDegreeBounds.IntCard2
import P.TranscendenceValuations.ProjectiveEndomorphisms.HomogeneousSubmoduleSetHasMinimal
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveElimination.submoduleMatrix_10
theorem aBound_29 {a x : ℕ} (k : ℕ) (hk : 2 ≤ k) (h : a ≤ 65536 * ((x + 65536) * (x + 65536))) : a ≤ Q.T k x :=
  h.trans (Q.cMFieldProperties 2 0 (Q.Le.mul .ackBound ((Q.Le.subInProof_2 (Q.xBound 0 _)).mul (.subInProof_2 (Q.xBound 0 _)))))
end EffectiveElimination.submoduleMatrix_10

namespace ProjectiveDynamics.K.submoduleMatrix_10
open MvPolynomial Module
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)
noncomputable section

def CardMvPolynomialCondition_30 (B : ℕ → ℕ) : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι AlgebraicClosureCarrier)), 2 ≤ T → TotalDegreeTopCondition S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι AlgebraicClosureCarrier)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (z : ι → Ω), Top S z → colLeSpan AlgebraicClosureCarrier z ∈ Ps) ∧ ∀ a : ι → AlgebraicClosureCarrier, subringInProof_3 S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicClosureCarrier Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ colLeSpan AlgebraicClosureCarrier z ≤ colLeSpan AlgebraicClosureCarrier a
def CardMvPolynomialCondition_26 (B : ℕ → ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι AlgebraicClosureCarrier)) (Ω : Type) [Field Ω]
  [Algebra AlgebraicClosureCarrier Ω] (z : ι → Ω) (q : κ → MvPolynomial ι AlgebraicClosureCarrier), 2 ≤ T → TotalDegreeTopCondition S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ AlgebraicIndependentIntermediate (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ AlgebraicClosureCarrier, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def CardMvPolynomialCondition_5 (B : ℕ → ℕ) : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι AlgebraicClosureCarrier)) (Ω : Type) [Field Ω]
  [Algebra AlgebraicClosureCarrier Ω] (z : ι → Ω), 2 ≤ T → TotalDegreeTopCondition S T → Top S z → ∃ r : MvPolynomial ι AlgebraicClosureCarrier, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → AlgebraicClosureCarrier, subringInProof_3 S a → eval a r ≠ 0 → colLeSpan AlgebraicClosureCarrier z ≤ colLeSpan AlgebraicClosureCarrier a
def CardMvPolynomialCondition_31 (B : ℕ → ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι AlgebraicClosureCarrier)) (Ω : Type) [Field Ω]
  [Algebra AlgebraicClosureCarrier Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι AlgebraicClosureCarrier), 2 ≤ T → TotalDegreeTopCondition S T → Top S z →
  (∀ i, AlgImpl AlgebraicClosureCarrier (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ AlgebraicClosureCarrier, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, HsImpl AlgebraicClosureCarrier (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      HsImpl AlgebraicClosureCarrier (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def BinaryPolynomialTopCondition_6 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (BinaryPolynomialImpl N)) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (ξ : Fin N → Ω), 2 ≤ T →
  TotalDegreeTopCondition S T → AlgebraicIndependentIntermediate ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, AlgImpl AlgebraicClosureCarrier ξ (η l)}.encard ≤ (T ^ c : ℕ)
def BinaryPolynomialTotalDegreeCondition_12 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (BinaryPolynomialImpl N)), 2 ≤ T → TotalDegreeTopCondition S T → ∃ q q' : colIdentityMemValuationSubring N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → AlgebraicClosureCarrier, subringInProof_3 S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicClosureCarrier Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), AlgebraicIndependentIntermediate ξ ∧ AlgebraicIndependentIntermediate η ∧
      subringInProof_3 S (Sum.elim ξ η) ∧ colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim a b)
def BinaryPolynomialIsAlgClosedCondition_3 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (BinaryPolynomialImpl N)) (Φ : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField AlgebraicClosureCarrier Ω), 2 ≤ T → TotalDegreeTopCondition S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (arithmeticActionImpl Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, AlgImpl AlgebraicClosureCarrier ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (arithmeticActionImpl Φ η))) → (∃ l, ¬ AlgImpl AlgebraicClosureCarrier ξ (arithmeticActionImpl Φ η l)) → Φ.d ≤ T ^ c
def BinaryPolynomialTopCondition_7 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (BinaryPolynomialImpl N)) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  TotalDegreeTopCondition S T → Top S (Sum.elim ξ η) → AlgebraicIndependentIntermediate ξ → (∀ l, AlgImpl AlgebraicClosureCarrier ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank AlgebraicClosureCarrier (submoduleInProof_39 AlgebraicClosureCarrier ξ η p a) ∧
      finrank AlgebraicClosureCarrier (submoduleInProof_39 AlgebraicClosureCarrier ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def CharZeroMvPolynomialCondition_80 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i

section
open MvPolynomial Module Set
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)
open IntermediateField (adjoin)
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']
variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}
theorem addGt_6 : CardMvPolynomialCondition_5 (fun x => 2 * x + 2 * x) := fun ι _ => ⟨2 * Fintype.card ι + 2 * Fintype.card ι, le_rfl, fun T S Ω _ _ z hT hS hz => by
  obtain ⟨s, r, s1, s2, s3Impl, s4Impl⟩ := existsMonicEvalEval (topIffIdeal.1 hz) (fun r => r.totalDegree ≤ T ^ (2 * Fintype.card ι)) fun Q hQ hn => by
    obtain ⟨L, _, _, _, z', rfl⟩ := ValuationHeightToolkit.D.valuationIdentity_4 hQ.1.1
    rw [← ValuationHeightToolkit.aLeCard.comapIdentity_7 (IsScalarTower.toAlgHom AlgebraicClosureCarrier Ω (AlgebraicClosure Ω)) z] at hn ⊢
    exact aevalEqRange hT hS (topIffIdeal.2 hQ) hn
  refine ⟨_, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ s2).trans ?_), mt aevalIff_15.2 s3Impl,
    fun a ha h => s4Impl _ (RingHom.ker_isPrime _) (Ideal.span_le.2 ha) (mt aevalIff_15.1 h)⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (cardBound_70 hT hS s s1)⟩
theorem mulGt_44 : CardMvPolynomialCondition_26 (fun x => 2 * x) := fun ι κ _ _ => ⟨2 * Fintype.card ι, le_rfl, fun T S Ω _ _ z q hT hS hz hq hn => by
  classical
  obtain ⟨J, -, j1Impl, j2Impl⟩ := submoduleEqLinearMap (k := AlgebraicClosureCarrier) (fun i => aeval z (q i)) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨l, hl⟩ : ∃ l, l ∉ J := by
    by_contra! h
    exact hn (j1Impl.comp (fun a => ⟨a, h a⟩) fun _ _ e => congrArg Subtype.val e)
  obtain ⟨I, i0, i1Impl, i2Impl⟩ := submoduleEqLinearMap (k := AlgebraicClosureCarrier) (fun a : J ⊕ ι => aeval z (Sum.elim (fun j : J => q j) X a))
    (J := Finset.univ.map .inl) (aEqZero_3.2 (le_trans (by rw [Fintype.card_coe, Finset.card_map, Finset.card_univ]) ((aEqZero_3.1 j1Impl).trans (finrankBound_2 fun a => algInProof
      (fun b : Finset.univ.map (Function.Embedding.inl : J ↪ J ⊕ ι) => aeval z (Sum.elim (fun j : J => q j) X b.1))
        ⟨.inl a, by simp⟩))))
  obtain ⟨R, r1, r2, addBound⟩ := irreducibleIff (by omega) hS (fun o : Option I => o.elim (q l) fun b => Sum.elim (fun j : J => q j) X b.1)
    (by
      rintro (_ | ⟨b | b, _⟩)
      exacts [hq _, hq _, (totalDegree_X b).trans_le (by omega)]) hz i1Impl fun i => by simpa using i2Impl (.inr i)
  let f : Option J → Option I := Option.map fun j => ⟨.inl j, i0 (by simp)⟩
  have singleMembership : Function.Injective f := Option.map_injective fun _ _ e => Sum.inl_injective (congrArg Subtype.val e)
  obtain ⟨P, p1, p0⟩ : ∃ P : MvPolynomial (Option J) AlgebraicClosureCarrier,
      aeval (fun o : Option J => o.elim (aeval z (q l)) fun j => aeval z (q j)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 h)).2 (j2Impl l)
  obtain ⟨R', rfl⟩ := exists_rename_eq_of_vars_subset_range R f singleMembership fun a ha => by_contra fun n =>
    mem_vars_iff_degreeOf_ne_zero.1 ha (Nat.le_zero.1 ((degreeOfBound ((addBound (rename f P)).1 (by
      rw [aeval_rename, ← p1]; congr 2; funext o; cases o <;> rfl)) (fun e => p0 (rename_injective _ singleMembership
        (e.trans (map_zero _).symm))) a).trans_eq (renameEqZero_2 _ _ fun b e => n ⟨b, e⟩)))
  refine ⟨rename (fun o : Option I => o.elim l fun b => Sum.elim (↑) (fun _ => l) b.1) (rename f R'), fun e => r1.ne_zero ?_,
    (totalDegree_rename_le _ _).trans (r2.trans (derivIdealSheafIterate_pow_le hT _)), ?_⟩
  · rw [rename_rename] at e
    rw [rename_injective _ ?_ (e.trans (map_zero _).symm), map_zero]
    rintro (_ | a) (_ | b) h
    exacts [rfl, (hl ((show l = b from h) ▸ b.2)).elim, (hl ((show a = l from h) ▸ a.2)).elim, congrArg some (Subtype.ext h)]
  · rw [← (addBound _).2 dvd_rfl, aeval_rename, aeval_rename, aeval_rename]
    congr 2; funext o; cases o <;> rfl⟩
theorem mulGt_90 : CardMvPolynomialCondition_30 (fun x => 2 * x) := fun ι _ => ⟨2 * Fintype.card ι, le_rfl, fun T S hT hS =>
  ⟨((Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _).toFinset, cardBound_70 hT hS _ (by simp),
    fun Ω _ _ z hz => (Finite.mem_toFinset _).2 (topIffIdeal.1 hz), fun a ha => by
      haveI : (colLeSpan AlgebraicClosureCarrier a).IsPrime := RingHom.ker_isPrime _
      obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := colLeSpan AlgebraicClosureCarrier a) (Ideal.span_le.2 ha)
      obtain ⟨L, _, _, _, z, rfl⟩ := ValuationHeightToolkit.D.valuationIdentity_4 hQ.1.1
      exact ⟨L, _, _, ‹_›, z, topIffIdeal.2 hQ, le⟩⟩⟩
theorem addGt_72 : CardMvPolynomialCondition_31 (fun x => 2 * (2 * (x + 1))) := fun ι κ _ _ => ⟨2 * (2 * (Fintype.card ι + 1)), le_rfl, fun T S Ω _ _ z e q hT hS hz ha hq _ => by
  classical
  choose r r1 r2 addBound using fun o : Option ι => finitePlaceEqAlgebraMap hT hS hz e ha (g := o.elim q X) (a := o.elim (aeval z q)⁻¹ z)
    (by cases o; exacts [hq, (totalDegree_X _).trans_le (by omega)]) (by cases o <;> simp)
  have d : ∀ s : Finset (Option ι), (∏ o ∈ s, r o).totalDegree + T ^ (2 * Fintype.card ι) ≤ T ^ (2 * (2 * (Fintype.card ι + 1))) :=
    fun s => (Nat.add_le_add_right ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun o _ => r1 o)) _).trans (by
      have := s.card_le_univ
      rw [Fintype.card_option] at this
      rw [smul_eq_mul, ← Nat.succ_mul]
      exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))).trans (derivIdealSheafIterate_pow_le hT _))
  have h : ∀ o : Option ι, HsImpl AlgebraicClosureCarrier (z ∘ e) _ (aeval (z ∘ e) (∏ o, r o) * o.elim (aeval z q)⁻¹ z) := fun o => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ o), map_mul, mul_assoc]
    exact ((aevalInProof_13 _ le_rfl).mul (addBound o)).mono (d _)
  exact ⟨∏ o, r o, (Nat.le_add_right _ _).trans (d _), by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => r2 o,
    fun i => h (some i), by rw [div_eq_mul_inv]; exact h none⟩⟩
theorem addGt_120 : BinaryPolynomialTopCondition_6 (fun N => N + N) := fun N => ⟨Fintype.card (Fin N ⊕ Fin N), (by simp), fun T S Ω _ _ ξ hT hS _ => by
  refine le_trans (encard_le_encard_of_injOn (f := Sum.elim ξ) (fun _ h => ?_) fun _ _ _ _ h => funext fun l => congrFun h (.inr l))
    (topEqAlg (by omega) hS (fun a => X (.inl a)) (fun a => (totalDegree_X _).trans_le (by omega)) ξ)
  exact ⟨h.1, by simp only [aeval_X, Sum.elim_inl], Sum.forall.2 ⟨algInProof ξ, h.2⟩⟩⟩
theorem addGt_144 : BinaryPolynomialTotalDegreeCondition_12 (fun N => 4 * (N + N)) := fun N => by
  obtain ⟨c, hcb, hc⟩ := mulGt_44 (Fin N ⊕ Fin N) (Fin N)
  refine ⟨2 * Fintype.card (Fin N ⊕ Fin N) + c, (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; omega), fun T S hT hS => ?_⟩
  have key : ∀ e : Fin N → Fin N ⊕ Fin N, ∃ q : colIdentityMemValuationSubring N, q ≠ 0 ∧ q.totalDegree ≤ T ^ (2 * Fintype.card (Fin N ⊕ Fin N) + c) ∧
      ∀ Q ∈ (Ideal.span S).minimalPrimes, rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0 := fun e => by
    have : ∀ Q ∈ (Ideal.span S).minimalPrimes, ∃ q : colIdentityMemValuationSubring N, q ≠ 0 ∧ q.totalDegree ≤ T ^ c ∧
        (rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0) := fun Q hQ => by
      obtain ⟨L, _, _, _, z, rfl⟩ := ValuationHeightToolkit.D.valuationIdentity_4 hQ.1.1
      simp only [aevalIff_15, aeval_rename]
      by_cases i : AlgebraicIndependentIntermediate (z ∘ e)
      · exact ⟨1, one_ne_zero, by simp, fun _ => algebraicIndependent_iff.1 i⟩
      · obtain ⟨q, a, b, d⟩ := hc T S L z (fun a => X (e a)) hT hS (topIffIdeal.2 hQ)
          (fun a => (totalDegree_X _).trans_le (by omega)) (by simp only [aeval_X]; exact i)
        simp only [aeval_X] at d
        exact ⟨q, a, b, fun n => (n d).elim⟩
    choose! q q1Impl q2Impl q3Impl using this
    have f := (Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _
    refine ⟨∏ Q ∈ f.toFinset, q Q, Finset.prod_ne_zero_iff.2 fun Q hQ => q1Impl Q (f.mem_toFinset.1 hQ), (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun Q hQ => q2Impl Q (f.mem_toFinset.1 hQ)).trans ?_), fun Q hQ n => q3Impl Q hQ fun m => n ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ (cardBound_70 hT hS _ (by simp))
    · rw [map_prod]; exact Ideal.prod_mem _ (f.mem_toFinset.2 hQ) m
  obtain ⟨q, q1Impl, q2Impl, q3Impl⟩ := key .inl
  obtain ⟨q', hIdealSpanIdentity, hMulIdentity_31, hAddIdentity_87⟩ := key .inr
  refine ⟨q, q', q1Impl, hIdealSpanIdentity, q2Impl, hMulIdentity_31, fun a b h ha hb => ?_⟩
  haveI : (colLeSpan AlgebraicClosureCarrier (Sum.elim a b)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := colLeSpan AlgebraicClosureCarrier (Sum.elim a b)) (Ideal.span_le.2 h)
  obtain ⟨L, _, _, _, z, rfl⟩ := ValuationHeightToolkit.D.valuationIdentity_4 hQ.1.1
  refine ⟨L, _, _, ‹_›, z ∘ .inl, z ∘ .inr, algebraicIndependent_iff.2 fun P hP => q3Impl _ hQ (fun m => ha ?_) P ?_,
    algebraicIndependent_iff.2 fun P hP => hAddIdentity_87 _ hQ (fun m => hb ?_) P ?_, ?_⟩
  · have := aevalIff_15.1 (le m)
    rwa [aeval_rename] at this
  · rwa [aevalIff_15, aeval_rename]
  · have := aevalIff_15.1 (le m)
    rwa [aeval_rename] at this
  · rwa [aevalIff_15, aeval_rename]
  · rw [Sum.elim_comp_inl_inr]; exact ⟨(topIffIdeal.2 hQ).1, le⟩
end

section
open MvPolynomial Module
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)
open ValuationHeightToolkit.D ValuationHeightToolkit.aLeCard Set
open IntermediateField (adjoin subset_adjoin)
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω]
theorem addGt_158 : BinaryPolynomialIsAlgClosedCondition_3 (fun N => (2 * (2 * (N + N + 1)) + 1) * (N + N)) := fun N => by
  classical
  obtain ⟨c, hcb, int⟩ := addGt_72 (Fin N ⊕ Fin N) (Fin N ⊕ Fin N)
  refine ⟨(c + 1) * Fintype.card (Fin N ⊕ Fin N), (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; exact Nat.mul_le_mul_right _ (by omega)), fun T S Φ Ω _ _ _ ξ η E h d n t m al toSubmoduleInProof_2 ⟨l₀, h₀⟩ => ?_⟩
  have fr : ∀ i, Φ.eNNRealIdentity (mvPolynomialIsHomogeneous_2 η) i = mvPolynomialIsHomogeneous_2 (arithmeticActionImpl Φ η) i * den Φ η := fun i => by
    cases i using Fin.cases
    exacts [(one_mul _).symm, (div_mul_cancel₀ _ n).symm]
  have idealMvPolynomial : range (arithmeticActionImpl Φ η) ⊆ isAlgClosedIsLocalRing (range η) := range_subset_iff.2 fun l => intermediateFieldSubsetClosure
    (fMembership_7 (a := η) (fun s => subset_adjoin _ _ (mem_range_self s)) (fun _ => Φ) 0 1 l)
  generalize arithmeticActionImpl Φ η = ζ at t toSubmoduleInProof_2 h₀ fr idealMvPolynomial
  obtain ⟨A, -, hA⟩ := (toFinite {A : Set (Fin N) | ¬ range ζ ⊆ isAlgClosedIsLocalRing (range ξ ∪ ζ '' A)}).exists_le_maximal (a := ∅)
    fun k => h₀ (closureIffIsAlgebraic.1 (by simpa using k (mem_range_self l₀)))
  obtain ⟨l, hl⟩ := not_forall.1 (mt range_subset_iff.2 hA.1)
  have h1 : range ζ ⊆ isAlgClosedIsLocalRing (range ξ ∪ ζ '' insert l A) := by_contra fun k =>
    hl (sInclusion _ (.inr ⟨l, hA.2 k (subset_insert _ _) (mem_insert _ _), rfl⟩))
  obtain ⟨s, hs⟩ : ∃ s, η s ∉ isAlgClosedIsLocalRing (E ∪ ζ '' A) := not_forall.1 fun k => hl (matroidClosureSubsetClosureOfSubset (union_subset
    (fun x hx => impMonoSubset subset_union_left (closureIffIsAlgebraic.2 (al x hx))) (subset_union_right.trans (sInclusion _)))
      (matroidClosureSubsetClosureOfSubset (range_subset_iff.2 k) (idealMvPolynomial (mem_range_self l))))
  have hx : Transcendental (adjoin AlgebraicClosureCarrier (E ∪ ζ '' A)) (η s) := fun k =>
    hs (closureIffIsAlgebraic.2 (IntermediateField.isAlgebraic_adjoin_iff.1 k))
  have matrixSumApply : E ≤ adjoin AlgebraicClosureCarrier (E ∪ ζ '' A) := fun x hx => subset_adjoin _ _ (.inl hx)
  obtain ⟨e, e1, e2⟩ : ∃ e : Fin N ⊕ Fin N → Fin N ⊕ Fin N, range (Sum.elim ξ ζ) ⊆ isAlgClosedIsLocalRing (range (Sum.elim ξ ζ ∘ e)) ∧
      ∀ i, Sum.elim ξ ζ (e i) ∈ adjoin AlgebraicClosureCarrier (E ∪ ζ '' A) ∨ Sum.elim ξ ζ (e i) = ζ l := by
    refine ⟨Sum.map id fun i => if i ∈ A then i else l, ?_, ?_⟩
    · rw [Sum.elim_comp_map, Sum.elim_range, Sum.elim_range]
      refine union_subset (subset_union_left.trans (sInclusion _)) (h1.trans (impMonoSubset (union_subset_union_right _ ?_)))
      rintro _ ⟨i, rfl | hi, rfl⟩
      · exact ⟨i, by simp⟩
      · exact ⟨i, by simp [hi]⟩
    · rintro (i | i)
      · exact .inl (matrixSumApply (m i))
      · by_cases k : i ∈ A
        · exact .inl (subset_adjoin _ _ (.inr ⟨i, k, by simp [k]⟩))
        · exact .inr (by simp [k])
  generalize adjoin AlgebraicClosureCarrier (E ∪ ζ '' A) = κ at hx matrixSumApply e2
  obtain ⟨r, -, r2, addBound, zMod_4⟩ := int T S Ω _ e 1 h d t (fun i => closureIffIsAlgebraic.1 (e1 ⟨i, rfl⟩)) (by simp) (by simp)
  have D0Impl : 0 < T ^ (c + 1) := by positivity
  have D1 : T ^ c ≤ T ^ (c + 1) := powBoundInProof_11 h (by omega)
  have D2 : T ≤ T ^ (c + 1) := Nat.le_self_pow (by omega) T
  rw [pow_mul]
  generalize T ^ (c + 1) = D at D0Impl D1 D2
  haveI : IsScalarTower AlgebraicClosureCarrier (adjoin κ (range ![ζ l ^ D])) Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨f1, f2⟩ := finiteDimensionalLeCard_2 D0Impl (fun q a => (d q a).trans D2) (fun i => X (e i) ^ D) (fun i => (totalDegree_X_pow _ _).le) t
    (fun i => closureIffIsAlgebraic.1 (matroidClosureSubsetClosureOfSubset (range_subset_iff.2 fun a => closureIffIsAlgebraic.2 (IsAlgebraic.of_pow D0Impl (closureIffIsAlgebraic.1
      (sInclusion _ (mem_range.2 ⟨a, by simp⟩))))) (e1 ⟨i, rfl⟩))) (adjoin κ (range ![ζ l ^ D])) fun a => by
      rw [map_pow, aeval_X]
      rcases e2 a with k | k
      · exact ⟨⟨_, IntermediateField.algebraMap_mem _ (⟨_, pow_mem k D⟩ : κ)⟩, rfl⟩
      · exact ⟨⟨_, subset_adjoin _ _ (mem_range_self (f := ![ζ l ^ D]) 0)⟩, by rw [k]; rfl⟩
  refine (dLeAdjoin (u := ζ l ^ D) hx (div_ne_zero r2 n) fun O hO j hj => ?_).trans (le_trans ?_ f2)
  · have o : Over AlgebraicClosureCarrier O := fun a => hO (algebraMap AlgebraicClosureCarrier κ a)
    have v1 : max 1 (valueGroupInProof O (Sum.elim ξ ζ ∘ e)) ^ T ^ c ≤ max 1 (O.valuation (ζ l ^ D)) := by
      refine (pow_le_pow_left' (b := max 1 (O.valuation (ζ l))) (max_le (le_max_left _ _) (Finset.sup_le fun a _ => ?_)) _).trans
        ((pow_le_pow_right' (le_max_left _ _) D1).trans ?_)
      · rcases e2 a with k | k
        · exact le_max_of_le_left ((O.valuation_le_one_iff _).2 (hO ⟨_, k⟩))
        · exact le_max_of_le_right (congrArg O.valuation k).le
      · rcases le_total 1 (O.valuation (ζ l)) with k | k <;> simp [k]
    refine natAbsBound_2 Φ η O o _ _ (fun i => le_trans ?_ v1) s hj
    rw [fr, mul_comm (mvPolynomialIsHomogeneous_2 ζ i), ← mul_assoc, div_mul_cancel₀ _ n]
    cases i using Fin.cases
    · simpa [mvPolynomialIsHomogeneous_2] using zMod_4 O o
    · exact addBound (.inr _) O o
  · rw [IntermediateField.relfinrank_eq_finrank_of_le (IntermediateField.adjoin.mono _ _ _ subset_union_left)]
    refine IntermediateField.finrank_le_of_le_right ?_
    have idealMvPolynomial : ∀ i, Sum.elim ξ ζ i ∈ ((adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ))).restrictScalars
      κ).restrictScalars AlgebraicClosureCarrier := fun i => (IntermediateField.mem_restrictScalars AlgebraicClosureCarrier).2
        ((IntermediateField.mem_restrictScalars κ).2 (subset_adjoin _ _ (mem_range_self i)))
    generalize adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ)) = G at idealMvPolynomial
    have hHMembership : ∀ i, η i ∈ (G.restrictScalars κ).restrictScalars AlgebraicClosureCarrier := fun i => sup_le (fun x hx =>
      (G.restrictScalars κ).algebraMap_mem ⟨x, matrixSumApply hx⟩) (IntermediateField.adjoin_le_iff.2
        (range_subset_iff.2 fun a => idealMvPolynomial (.inr a))) (toSubmoduleInProof_2 i)
    exact fun x hx => (IntermediateField.adjoin_le_iff (T := G.restrictScalars κ)).2 (union_subset
      (fun y hy => G.algebraMap_mem ⟨y, subset_adjoin _ _ hy⟩) (range_subset_iff.2 fun j => mul_mem (S := IntermediateField AlgebraicClosureCarrier Ω)
        (div_mem (aevalMemAdjoin_3 (fun a => idealMvPolynomial (e a)) r) (by rw [den, ← evalIdentity_41]; exact aevalMemAdjoin_3 hHMembership _)) (pow_mem (hHMembership s) _))) hx
theorem addGt_142 : BinaryPolynomialTopCondition_7 (fun N => 2 * (2 * (N + N + 1)) + (N + N)) := fun N => by
  obtain ⟨c, hcb, int⟩ := addGt_72 (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + Fintype.card (Fin N ⊕ Fin N), (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; omega), fun T S Ω' _ _ finiteIndexInProof η' h d t i al => ?_⟩
  obtain ⟨Ω, _, _, _, φ⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicClosureCarrier Ω) (_ : IsAlgClosed Ω), Nonempty (Ω' →ₐ[AlgebraicClosureCarrier] Ω) :=
    ⟨AlgebraicClosure Ω', _, _, inferInstance, ⟨IsScalarTower.toAlgHom _ _ _⟩⟩
  obtain ⟨φ⟩ := φ
  have e : ∀ p q, finrank AlgebraicClosureCarrier (submoduleInProof_39 AlgebraicClosureCarrier finiteIndexInProof η' p q) = finrank AlgebraicClosureCarrier (submoduleInProof_39 AlgebraicClosureCarrier (φ ∘ finiteIndexInProof) (φ ∘ η') p q) := fun p q => by
    refine (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).finrank_eq.trans (congrArg
      (fun U : Submodule AlgebraicClosureCarrier Ω => finrank AlgebraicClosureCarrier U) ((Submodule.map_span _ _).trans (congrArg _ (Set.ext fun x => ?_))))
    simp only [aevalIdentity_27, ← map_mul]
    exact ⟨fun ⟨_, ⟨A, B, a, b, c⟩, k⟩ => ⟨A, B, a, b, c ▸ k.symm⟩, fun ⟨A, B, a, b, c⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, c.symm⟩⟩
  simp only [e]
  replace t := t.map φ
  rw [Sum.comp_elim] at t
  replace i := i.map' φ.injective
  replace al : ∀ l, AlgImpl AlgebraicClosureCarrier (φ ∘ finiteIndexInProof) ((φ ∘ η') l) := fun l => (al l).map φ
  generalize φ ∘ finiteIndexInProof = ξ at t i al
  generalize φ ∘ η' = η at t al
  have hIsAlgebraicIdentity : ∀ s, AlgImpl AlgebraicClosureCarrier ξ (Sum.elim ξ η s) := by rintro (l | l); exacts [algInProof ξ l, al l]
  obtain ⟨r, r1, r2, addBound, -⟩ := int T S Ω _ Sum.inl 1 h d t hIsAlgebraicIdentity (by simp) (by simp)
  obtain ⟨f1, f2⟩ := finiteDimensionalLeCard_2 (by omega) d (fun l => X (.inl l)) (fun l => (totalDegree_X _).trans_le (by omega)) t
    (by simp only [aeval_X]; exact hIsAlgebraicIdentity) (adjoin AlgebraicClosureCarrier (range ξ)) fun l => ⟨⟨_, subset_adjoin _ _ (mem_range_self l)⟩,
      (aeval_X (Sum.elim ξ η) (.inl l)).symm⟩
  have le : adjoin (adjoin AlgebraicClosureCarrier (range ξ)) (range η) ≤ _ := IntermediateField.adjoin.mono _ _ _ (rangeInclusion ξ η)
  haveI := Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have a1 := (IntermediateField.finrank_le_of_le_right le).trans f2
  have k := addLeRank (η := η) i r1 r2 (fun l => addBound (.inr l)) rfl
  refine ⟨_, finrank_pos, a1.trans (powBoundInProof_11 h (by omega)), fun p q => ⟨?_, (finrank_le_of_rank_le (k p q).2).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ ?_))⟩⟩
  · exact (Cardinal.toNat_natCast _).ge.trans (Cardinal.toNat_le_toNat (k p 0).1 ((k p _).2.trans_lt Cardinal.natCast_lt_aleph0))
  · have := ofIsomorphicEquiv h (le_refl (T ^ c)) a1 le_rfl
    have := Nat.mul_le_mul_right q (powBoundInProof_11 h (c.le_add_right (Fintype.card (Fin N ⊕ Fin N))))
    nlinarith
end
end
end ProjectiveDynamics.K.submoduleMatrix_10

namespace ProjectiveDynamics.X.submoduleMatrix_10
open MvPolynomial Module Finset
open NumberField Height ProjectiveDynamics.K
variable {K : Type} [Field K] {N s : ℕ}
noncomputable section
theorem addGt_179 : ProjectiveDynamics.K.submoduleMatrix_10.CharZeroMvPolynomialCondition_80 (fun N => 3 * (N + 1)) := fun N => ⟨3 * (N + 1), le_rfl, fun K _ _ s F hs h1 h2 m G hm hG => matrixInProof_125 ⟨F, h1, h2⟩ (by omega) (by
  have := (Nat.lt_pow_self (n := N + 1) hs).le
  refine le_add_right (le_trans ?_ hm)
  rw [submoduleInProof_8, mul_comm 3, pow_mul, mul_left_comm s, ← pow_succ', pow_three]
  gcongr) hG⟩
end
end ProjectiveDynamics.X.submoduleMatrix_10

namespace ProjectiveDynamics.K.submoduleMatrix_10
open ProjectiveDynamics.X.submoduleMatrix_10
theorem addGtImp : CardMvPolynomialCondition_24 := fun ι _ =>
  (addGt_6 ι).imp fun c h => ⟨h.1.trans (EffectiveElimination.submoduleMatrix_10.aBound_29 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem mulGtImp_2 : CardMvPolynomialCondition_21 := fun ι κ _ _ =>
  (mulGt_44 ι κ).imp fun c h => ⟨h.1.trans (EffectiveElimination.submoduleMatrix_10.aBound_29 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem mulGtImp : CardMvPolynomialCondition_22 := fun ι _ =>
  (mulGt_90 ι).imp fun c h => ⟨h.1.trans (EffectiveElimination.submoduleMatrix_10.aBound_29 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem addGtImp_3 : CardMvPolynomialCondition_23 := fun ι κ _ _ =>
  (addGt_72 ι κ).imp fun c h => ⟨h.1.trans (EffectiveElimination.submoduleMatrix_10.aBound_29 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem addGtImp_2 : BinaryPolynomialTopCondition_2 := fun N =>
  (addGt_120 N).imp fun c h => ⟨h.1.trans (EffectiveElimination.submoduleMatrix_10.aBound_29 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem addGtImp_5 : BinaryPolynomialTotalDegreeCondition_6 := fun N =>
  (addGt_144 N).imp fun c h => ⟨h.1.trans (EffectiveElimination.submoduleMatrix_10.aBound_29 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem addGtImp_4 : BinaryPolynomialIsAlgClosedCondition_2 := fun N =>
  (addGt_158 N).imp fun c h => ⟨h.1.trans (EffectiveElimination.submoduleMatrix_10.aBound_29 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem addGtImp_6 : BinaryPolynomialTopCondition_3 := fun N =>
  (addGt_142 N).imp fun c h => ⟨h.1.trans (EffectiveElimination.submoduleMatrix_10.aBound_29 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem addGtImp_7 : CharZeroMvPolynomialCondition_56 := fun N =>
  (addGt_179 N).imp fun c h => ⟨h.1.trans (EffectiveElimination.submoduleMatrix_10.aBound_29 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
end ProjectiveDynamics.K.submoduleMatrix_10
