import P.TranscendenceValuations.AckermannDegreeBounds.MatroidMatroid
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.K
open MvPolynomial Module
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)
open ValuationHeightToolkit.D ValuationHeightToolkit.aLeCard Set
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω]
theorem rangeInclusion_9 (dom : IsAlgClosedDenCondition) [IsAlgClosed Ω] {f : ℕ → FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N} {j n : ℕ} {a : Fin N → Ω} (h : SubringLamCondition f j n a) :
    range a ⊆ isAlgClosedIsLocalRing (range (fixedFieldMemIcc f j a n)) := by
  rintro _ ⟨l, rfl⟩; exact closureIffIsAlgebraic.2 (h.valuationBound_10.2 ▸ dom N _ Ω a h.valuationBound_10.1 l)
theorem rangeInclusion_8 {ξ η finiteIndexInProof η' : Fin N → Ω} (a : range ξ ⊆ isAlgClosedIsLocalRing (range finiteIndexInProof)) (b : range η ⊆ isAlgClosedIsLocalRing (range η')) :
    range (Sum.elim ξ η) ⊆ isAlgClosedIsLocalRing (range (Sum.elim finiteIndexInProof η')) := by
  rw [Sum.elim_range, Sum.elim_range]
  exact union_subset (a.trans (impMonoSubset subset_union_left)) (b.trans (impMonoSubset subset_union_right))
theorem fMembership_37 (fix : CharZeroIsAlgClosedCondition) [IsAlgClosed Ω] (F : IntermediateField AlgebraicClosureCarrier Ω) {g : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N} {x y : Fin N → Ω}
    (H : ∀ y', y' ≠ y → colLeSpan AlgebraicClosureCarrier (Sum.elim x y') = colLeSpan AlgebraicClosureCarrier (Sum.elim x y) → arithmeticActionImpl g y' ≠ arithmeticActionImpl g y) (m1 : ∀ l, x l ∈ F)
    (prodEqMul : ∀ l, arithmeticActionImpl g y l ∈ F) {l} (al : IsAlgebraic F (y l)) : y l ∈ F := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier F).injective
  obtain ⟨u, hu⟩ := fix F Ω _ al fun τ => by_contra fun n => by
    obtain ⟨φ, hφ⟩ : ∃ φ : Ω →ₐ[AlgebraicClosureCarrier] Ω, ∀ a, φ a = τ a := ⟨(τ.restrictScalars AlgebraicClosureCarrier).toAlgHom, fun _ => rfl⟩
    have e : ∀ a ∈ F, φ a = a := fun a ha => (hφ a).trans (τ.commutes ⟨a, ha⟩)
    refine H (φ ∘ y) (fun k => n ((hφ _).symm.trans (congrFun k l))) ?_ (funext fun s => .trans ?_ (e _ (prodEqMul s)))
    · rw [← comapIdentity_7 φ (Sum.elim x y), Sum.comp_elim, show φ ∘ x = x from funext fun s => e _ (m1 s)]
    · simp only [arithmeticActionImpl, den, ← evalIdentity_41, aevalIdentity_27, map_div₀]
  exact hu ▸ u.2
theorem elimDistinct_4 (deg : BinaryPolynomialIsAlgClosedCondition) (dom : IsAlgClosedDenCondition) (fix : CharZeroIsAlgClosedCondition) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomialImpl N)) (f f' : ℕ → FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N)
    (j a : ℕ) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω] (ξ η : Fin N → Ω), 2 ≤ T → TotalDegreeTopCondition S T → SubringLamCondition f j a ξ →
    SubringLamCondition f' j a η → Top S (Sum.elim (fixedFieldMemIcc f j ξ a) (fixedFieldMemIcc f' j η a)) → N < finrankLeMinpoly AlgebraicClosureCarrier (Sum.elim (fixedFieldMemIcc f j ξ a) (fixedFieldMemIcc f' j η a)) →
    T ^ c < (valuationBound_10 f' j a).d → ∃ i < a, ∃ η' : Fin N → Ω, η' ≠ fixedFieldMemIcc f' j η i ∧
      colLeSpan AlgebraicClosureCarrier (Sum.elim (fixedFieldMemIcc f j ξ i) η') = colLeSpan AlgebraicClosureCarrier (Sum.elim (fixedFieldMemIcc f j ξ i) (fixedFieldMemIcc f' j η i)) ∧
      arithmeticActionImpl (f' (j + i)) η' = arithmeticActionImpl (f' (j + i)) (fixedFieldMemIcc f' j η i) := (deg N).imp fun c deg T S f f' j a Ω _ _ _ ξ η h d o o' t r lt => by
  by_contra! H
  have valuationBound : ∀ {x : Fin N → Ω} l, x l ∈ IntermediateField.adjoin AlgebraicClosureCarrier (range ξ ∪ range x) := fun l =>
    IntermediateField.subset_adjoin _ _ (.inr ⟨l, rfl⟩)
  have hIntermediateFieldIdentity_43 : ∀ {x : Fin N → Ω} l, ξ l ∈ IntermediateField.adjoin AlgebraicClosureCarrier (range ξ ∪ range x) := fun l =>
    IntermediateField.subset_adjoin _ _ (.inl ⟨l, rfl⟩)
  have step : ∀ i < a, ∀ l, fixedFieldMemIcc f' j η i l ∈ IntermediateField.adjoin AlgebraicClosureCarrier (range ξ ∪ range (fixedFieldMemIcc f' j η (i + 1))) := by
    exact fun i hi l => fMembership_37 fix _ (H i hi) (fMembership_7 hIntermediateFieldIdentity_43 f j i) valuationBound (IntermediateField.isAlgebraic_adjoin_iff.2
      (closureIffIsAlgebraic.1 (impMonoSubset subset_union_right (closureIffIsAlgebraic.2 (dom N _ Ω _ (o' i hi) l)))))
  have all : ∀ t ≤ a, ∀ l, η l ∈ IntermediateField.adjoin AlgebraicClosureCarrier (range ξ ∪ range (fixedFieldMemIcc f' j η t)) := fun t => by
    induction t with
    | zero => exact fun _ => valuationBound
    | succ t ih => exact fun ht l => IntermediateField.adjoin_le_iff.2 (union_subset (range_subset_iff.2 hIntermediateFieldIdentity_43)
        (range_subset_iff.2 (step t ht))) (ih (by omega) l)
  refine lt.not_ge (deg T S _ Ω (fixedFieldMemIcc f j ξ a) η (IntermediateField.adjoin AlgebraicClosureCarrier (range ξ)) h d o'.valuationBound_10.1 (o'.valuationBound_10.2 ▸ t)
    (fMembership_7 (fun l => IntermediateField.subset_adjoin _ _ (mem_range_self l)) f j a)
    (fun x hx => closureIffIsAlgebraic.1 (matroidClosureSubsetClosureOfSubset (rangeInclusion_9 dom o) (intermediateFieldSubsetClosure hx))) ?_ ?_)
  · rw [o'.valuationBound_10.2, ← IntermediateField.adjoin_union]; exact all a le_rfl
  · rw [o'.valuationBound_10.2]
    by_contra! k
    refine r.not_ge ((matroidERkMonoLe (z' := fixedFieldMemIcc f j ξ a) ?_).trans (by simpa using cardBound_26 (fixedFieldMemIcc f j ξ a)))
    rw [Sum.elim_range]
    exact union_subset (sInclusion _) (range_subset_iff.2 fun l => closureIffIsAlgebraic.2 (k l))
def rel (g : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (l : Fin N) : MvPolynomial ((Fin N ⊕ Fin N) ⊕ Fin N) AlgebraicClosureCarrier :=
  rename (Sum.inl ∘ Sum.inr) (detIsHomogeneous g l.succ) * rename Sum.inr (detIsHomogeneous g 0) -
    rename (Sum.inl ∘ Sum.inr) (detIsHomogeneous g 0) * rename Sum.inr (detIsHomogeneous g l.succ)
theorem aevalIffArithmeticAction {g : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N} {z : (Fin N ⊕ Fin N) ⊕ Fin N → Ω} (a : den g (z ∘ Sum.inl ∘ Sum.inr) ≠ 0)
    (b : den g (z ∘ Sum.inr) ≠ 0) : (∀ l, aeval z (rel g l) = 0) ↔ arithmeticActionImpl g (z ∘ Sum.inl ∘ Sum.inr) = arithmeticActionImpl g (z ∘ Sum.inr) := by
  simp only [rel, map_sub, map_mul, aeval_rename, evalIdentity_41, funext_iff, arithmeticActionImpl, div_eq_div_iff a b, sub_eq_zero]
  exact forall_congr' fun l => Eq.congr_right (mul_comm _ _)
theorem denNeZero_6 {ι Ω' : Type} [Field Ω'] [Algebra AlgebraicClosureCarrier Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : colLeSpan AlgebraicClosureCarrier z' ≤ colLeSpan AlgebraicClosureCarrier z)
    (e : Fin N → ι) {g : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N} (k : den g (z ∘ e) ≠ 0) : den g (z' ∘ e) ≠ 0 := by
  rw [den, ← evalIdentity_41, ← aeval_rename] at k ⊢
  exact fun n => k (h n)
theorem aevalRenameDomLe {ι κ Ω' : Type} [Field Ω'] [Algebra AlgebraicClosureCarrier Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : colLeSpan AlgebraicClosureCarrier z' ≤ colLeSpan AlgebraicClosureCarrier z)
    (e : κ → ι) : colLeSpan AlgebraicClosureCarrier (z' ∘ e) ≤ colLeSpan AlgebraicClosureCarrier (z ∘ e) := fun q hq =>
  (aeval_rename e z q).symm.trans (h ((aeval_rename e z' q).trans hq))
theorem rangeInclusion_15 (dom : IsAlgClosedDenCondition) [IsAlgClosed Ω] {g : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N} {z : (Fin N ⊕ Fin N) ⊕ Fin N → Ω} (b : den g (z ∘ Sum.inr) ≠ 0)
    (e : arithmeticActionImpl g (z ∘ Sum.inl ∘ Sum.inr) = arithmeticActionImpl g (z ∘ Sum.inr)) : range z ⊆ isAlgClosedIsLocalRing (range (z ∘ Sum.inl)) := by
  rintro _ ⟨i | l, rfl⟩
  · exact sInclusion _ ⟨i, rfl⟩
  · exact matroidClosureSubsetClosureOfSubset (range_subset_iff.2 fun s => intermediateFieldSubsetClosure (e ▸ fMembership_7 (a := z ∘ Sum.inl ∘ Sum.inr)
      (fun s => IntermediateField.subset_adjoin _ _ (mem_range_self (f := z ∘ Sum.inl) (.inr s))) (fun _ => g) 0 1 s)) (closureIffIsAlgebraic.2 (dom N g Ω _ b l))
theorem denNeZero_3 (int : MvPolynomialTopCondition_49) (dom : IsAlgClosedDenCondition) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomialImpl N)) (g : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (Ω : Type)
    [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω] (ξ η η' : Fin N → Ω) (q : BinaryPolynomialImpl N), 2 ≤ T → TotalDegreeTopCondition S T →
    q.totalDegree + 2 * g.d ≤ T → Top S (Sum.elim ξ η) → den g η ≠ 0 → η' ≠ η →
    colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η') = colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) → arithmeticActionImpl g η' = arithmeticActionImpl g η → aeval (Sum.elim ξ η) q ≠ 0 → ∃ ρ : BinaryPolynomialImpl N,
      ρ.totalDegree ≤ T ^ c ∧ aeval (Sum.elim ξ η) ρ ≠ 0 ∧ ∀ a b, colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim a b) →
        eval (Sum.elim a b) ρ ≠ 0 → den g b ≠ 0 → ∃ b', b' ≠ b ∧ colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim a b') ∧
          eval (Sum.elim a b') q ≠ 0 ∧ den g b' ≠ 0 ∧ arithmeticActionImpl g b = arithmeticActionImpl g b' :=
  (int ((Fin N ⊕ Fin N) ⊕ Fin N) (Fin N ⊕ Fin N)).imp fun c int T S g Ω _ _ _ ξ η η' q h d dq t y ne i e n => by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  have y' : den g η' ≠ 0 := denNeZero_6 i.le Sum.inr y
  have ev : ∀ (K : Type) [Field K] [Algebra AlgebraicClosureCarrier K] (x y y' : Fin N → K), aeval (Sum.elim (Sum.elim x y) y')
      (rename (Sum.map Sum.inl id) q * rename Sum.inr (detIsHomogeneous g 0) * (X (.inr l) - X (.inl (.inr l)))) =
        aeval (Sum.elim x y') q * den g y' * (y' l - y l) := fun K _ _ x y y' => by
    simp [aeval_rename, Sum.elim_comp_map, evalIdentity_41, den]
  have tendstoGtAtTop := (aevalIffArithmeticAction (z := Sum.elim (Sum.elim ξ η) η') y y').2 e.symm
  obtain ⟨ρ, r1, r2, addBound⟩ := int T (rename Sum.inl '' S ∪ range (rel g)) Ω (Sum.elim (Sum.elim ξ η) η') Sum.inl _ h (by
      rintro _ (⟨p, hp, rfl⟩ | ⟨s, rfl⟩)
      · exact (totalDegree_rename_le _ _).trans (d p hp)
      · exact (totalDegree_sub _ _).trans ((max_le (renameLeMul (aevalLeP _ _) (aevalLeP _ _) _ _)
          (renameLeMul (aevalLeP _ _) (aevalLeP _ _) _ _)).trans (by omega)))
    ⟨by rintro _ (⟨p, hp, rfl⟩ | ⟨s, rfl⟩); exacts [(aeval_rename _ _ _).trans (t.1 p hp), tendstoGtAtTop s], fun Ω' _ _ _ z o k =>
      (matroidERkMonoLe (rangeInclusion_15 dom (denNeZero_6 k Sum.inr y') ((aevalIffArithmeticAction (denNeZero_6 k (Sum.inl ∘ Sum.inr) y) (denNeZero_6 k Sum.inr y')).1
        fun s => o _ (.inr ⟨s, rfl⟩)))).trans ((t.2 Ω' _ (fun p hp => (aeval_rename _ _ _).symm.trans
          (o _ (.inl ⟨p, hp, rfl⟩))) (aevalRenameDomLe k Sum.inl)).trans (matroidERkMonoLe ((range_comp_subset_range Sum.inl (Sum.elim (Sum.elim ξ η) η')).trans (sInclusion _))))⟩
    (rangeInclusion_15 dom (z := Sum.elim (Sum.elim ξ η) η') y' e.symm) (le_trans ((totalDegree_mul _ _).trans (add_le_add
      ((totalDegree_mul _ _).trans (add_le_add (totalDegree_rename_le _ q) ((totalDegree_rename_le _ _).trans (aevalLeP g 0))))
      ((totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)))) (by have := g.d_pos; omega))
    ((ev Ω ξ η η').trans_ne (mul_ne_zero (mul_ne_zero (fun k => n (i.le k)) y') (sub_ne_zero.2 hl)))
  refine ⟨ρ, r1, r2, fun a b j k dbImpl => ?_⟩
  obtain ⟨O, r, P, m, e'⟩ := valuationSubringEqA j
  obtain ⟨z1Impl, z2Impl⟩ := addBound O r P m (by rwa [← e'] at k)
  have powMemAddSubmonoid := P.colLeSpan z1Impl
  have singleIdentity : r ∘ ξ = a := congrArg (· ∘ Sum.inl) e'
  rw [Sum.comp_elim, e'] at z2Impl powMemAddSubmonoid
  have finCasesExacts := (ev AlgebraicClosureCarrier a b (r ∘ η')).symm.trans_ne z2Impl
  have connInProof := right_ne_zero_of_mul (left_ne_zero_of_mul finCasesExacts)
  exact ⟨r ∘ η', fun k => right_ne_zero_of_mul finCasesExacts (by rw [k, sub_self]), i ▸ singleIdentity ▸ P.elimBound_7 (fun s => m (.inl s)) fun s => z1Impl (.inr s),
    left_ne_zero_of_mul (left_ne_zero_of_mul finCasesExacts), connInProof, (aevalIffArithmeticAction (z := Sum.elim (Sum.elim a b) (r ∘ η')) dbImpl connInProof).1 fun s => powMemAddSubmonoid (tendstoGtAtTop s)⟩

end ProjectiveDynamics.K
