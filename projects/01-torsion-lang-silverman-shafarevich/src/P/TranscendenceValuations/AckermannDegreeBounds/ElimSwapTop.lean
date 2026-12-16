import P.TranscendenceValuations.AckermannDegreeBounds.DomDeg
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.K
open MvPolynomial Module
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)
open ValuationHeightToolkit.D ValuationHeightToolkit.aLeCard Set
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] {ξ η : Fin N → Ω} {P P' : subalgebraInProof_9 N} {k k' : ℕ} {S : Set (BinaryPolynomialImpl N)}
def mvPowerSeries_2 (ξ η : Fin N → Ω) (k : ℕ) (P : subalgebraInProof_9 N) : Prop := ∃ q : BinaryPolynomialImpl N, q.totalDegree ≤ k ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧
  ∀ a b, colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → P a b
theorem mvPowerSeries_2.mono (h : mvPowerSeries_2 ξ η k P) (m : ∀ a b, P a b → P' a b) (l : k ≤ k') : mvPowerSeries_2 ξ η k' P' :=
  h.imp fun _ h => ⟨h.1.trans l, h.2.1, fun a b i n => m a b (h.2.2 a b i n)⟩
theorem mvPowerSeries_2.depGt (h : mvPowerSeries_2 ξ η k P) (h' : mvPowerSeries_2 ξ η k' P') : mvPowerSeries_2 ξ η (k + k') fun a b => P a b ∧ P' a b := by
  obtain ⟨q, a, b, c⟩ := h
  obtain ⟨q', a', b', c'⟩ := h'
  refine ⟨q * q', (totalDegree_mul _ _).trans (add_le_add a a'), (map_mul _ _ _).trans_ne (mul_ne_zero b b'),
    fun x y i n => ?_⟩
  rw [map_mul] at n
  exact ⟨c x y i (left_ne_zero_of_mul n), c' x y i (right_ne_zero_of_mul n)⟩
theorem aevalIdentity_798 (x y : Fin N → Ω) (q : BinaryPolynomialImpl N) : aeval (Sum.elim x y) (rename Sum.swap q) = aeval (Sum.elim y x) q := by
  rw [aeval_rename, Sum.elim_swap]
theorem elimBound_20 {Ω' : Type} [Field Ω'] [Algebra AlgebraicClosureCarrier Ω'] {a b : Fin N → Ω'}
    (h : colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim a b)) : colLeSpan AlgebraicClosureCarrier (Sum.elim η ξ) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim b a) :=
  fun q hq => (aevalIdentity_798 a b q).symm.trans (h ((aevalIdentity_798 ξ η q).trans hq))
theorem mvPowerSeries_2.swap (h : mvPowerSeries_2 ξ η k P) : mvPowerSeries_2 η ξ k fun a b => P b a :=
  let ⟨q, a, b, c⟩ := h
  ⟨rename Sum.swap q, (totalDegree_rename_le _ _).trans a, (aevalIdentity_798 _ _ q).trans_ne b,
    fun x y i n => c y x (elimBound_20 i) ((aevalIdentity_798 x y q).symm.trans_ne n)⟩
theorem BinaryPolynomialTotalDegreeCondition_2.swap (h : BinaryPolynomialTotalDegreeCondition_2 ξ η k P) : BinaryPolynomialTotalDegreeCondition_2 η ξ k fun a b => P b a := fun q d n =>
  let ⟨a, b, p, i, r⟩ := h (rename Sum.swap q) ((totalDegree_rename_le _ _).trans d) ((aevalIdentity_798 _ _ q).trans_ne n)
  ⟨b, a, p, elimBound_20 i, (aevalIdentity_798 a b q).symm.trans_ne r⟩
theorem evalNeZero_62 {B : colIdentityMemValuationSubring N} (h : aeval η B ≠ 0) (d : B.totalDegree ≤ k) : mvPowerSeries_2 ξ η k fun _ b => eval b B ≠ 0 :=
  ⟨rename Sum.inr B, (totalDegree_rename_le _ _).trans d, (aeval_rename _ _ _).trans_ne h,
    fun a b _ n => (eval_rename Sum.inr (Sum.elim a b) B).symm.trans_ne n⟩
theorem Top.swap (t : Top S (Sum.elim ξ η)) : Top (rename Sum.swap '' S) (Sum.elim η ξ) :=
  ⟨by rintro _ ⟨q, hq, rfl⟩; exact (aevalIdentity_798 _ _ q).trans (t.1 q hq), fun Ω' _ _ _ z o l => by
    have := t.2 Ω' (z ∘ Sum.swap) (fun q hq => (aeval_rename _ _ _).symm.trans (o _ ⟨q, hq, rfl⟩))
      (Sum.elim_swap (f := η) (g := ξ) ▸ aevalRenameDomLe l Sum.swap)
    rwa [finrankLeMinpoly, Sum.swap_rightInverse.surjective.range_comp z, finrankLeMinpoly, Sum.elim_range, union_comm, ← Sum.elim_range] at this⟩
theorem pderivGt (x y : Fin N → Ω) : range x ⊆ range (Sum.elim x y) := range_comp_subset_range Sum.inl (Sum.elim x y)
theorem rangeInclusion (x y : Fin N → Ω) : range y ⊆ range (Sum.elim x y) := range_comp_subset_range Sum.inr (Sum.elim x y)
theorem matrixCardIdentity.topElim (h : matrixCardIdentity S N) (i : AlgebraicIndependentIntermediate ξ) (o : subringInProof_3 S (Sum.elim ξ η)) : Top S (Sum.elim ξ η) :=
  h.top i o ((iffAlgebraicIndependentMatroidIndep.1 i).trans (matroidERkMonoLe ((pderivGt ξ η).trans (sInclusion _))))
theorem matrixCardIdentity.eq [IsAlgClosed Ω] (h : matrixCardIdentity S N) (i : AlgebraicIndependentIntermediate ξ) (j : AlgebraicIndependentIntermediate η) (o : subringInProof_3 S (Sum.elim ξ η)) :
    isAlgClosedIsLocalRing (range η) = isAlgClosedIsLocalRing (range ξ) :=
  (matroidClosureSubsetClosureOfSubset ((rangeInclusion ξ η).trans (rangeInclusion_7 i (pderivGt ξ η) (h Ω ξ η i o)))).antisymm
    (matroidClosureSubsetClosureOfSubset ((pderivGt ξ η).trans (rangeInclusion_7 j (rangeInclusion ξ η) (h Ω ξ η i o))))
def degreeOfEqMinpoly (i j : Fin 4) : Fin N ⊕ Fin N → Fin 4 × Fin N := Sum.elim (Prod.mk i) (Prod.mk j)
theorem aevalIdentity_869 (z : Fin 4 × Fin N → Ω) (i j) (q : BinaryPolynomialImpl N) :
    aeval z (rename (degreeOfEqMinpoly i j) q) = aeval (Sum.elim (z ∘ Prod.mk i) (z ∘ Prod.mk j)) q := by
  rw [aeval_rename, degreeOfEqMinpoly, Sum.comp_elim]
def mvPolynomialInProof_18 (S : Set (BinaryPolynomialImpl N)) : Set (MvPolynomial (Fin 4 × Fin N) AlgebraicClosureCarrier) :=
  rename (degreeOfEqMinpoly 0 1) '' S ∪ (rename (degreeOfEqMinpoly 2 1) '' S ∪ rename (degreeOfEqMinpoly 2 3) '' S)
theorem subringIff_25 {z : Fin 4 × Fin N → Ω} : subringInProof_3 (mvPolynomialInProof_18 S) z ↔ subringInProof_3 S (Sum.elim (z ∘ Prod.mk 0) (z ∘ Prod.mk 1)) ∧
    subringInProof_3 S (Sum.elim (z ∘ Prod.mk 2) (z ∘ Prod.mk 1)) ∧ subringInProof_3 S (Sum.elim (z ∘ Prod.mk 2) (z ∘ Prod.mk 3)) := by
  simp only [subringInProof_3, mvPolynomialInProof_18, mem_union, or_imp, forall_and, forall_mem_image, aevalIdentity_869]
theorem mvPolynomialInProof_498 {T : ℕ} (d : TotalDegreeTopCondition S T) : TotalDegreeTopCondition (mvPolynomialInProof_18 S) T := by
  rintro _ (⟨q, h, rfl⟩ | ⟨q, h, rfl⟩ | ⟨q, h, rfl⟩) <;> exact (totalDegree_rename_le _ _).trans (d q h)
theorem rangeInclusion_4 [IsAlgClosed Ω] (h : matrixCardIdentity S N) {z : Fin 4 × Fin N → Ω} (i : ∀ s, AlgebraicIndependentIntermediate (z ∘ Prod.mk s)) (o : subringInProof_3 (mvPolynomialInProof_18 S) z) (t : Fin 4) :
    range z ⊆ isAlgClosedIsLocalRing (range (z ∘ Prod.mk t)) := by
  obtain ⟨a, b, c⟩ := subringIff_25.1 o
  have a := h.eq (i 0) (i 1) a
  have b := h.eq (i 2) (i 1) b
  have c := h.eq (i 2) (i 3) c
  have e : ∀ s, isAlgClosedIsLocalRing (range (z ∘ Prod.mk s)) = isAlgClosedIsLocalRing (range (z ∘ Prod.mk 1)) := fun s => by
    fin_cases s
    exacts [a.symm, rfl, b.symm, c.trans b.symm]
  rintro _ ⟨⟨s, l⟩, rfl⟩
  rw [e t, ← e s]
  exact sInclusion _ ⟨l, rfl⟩
theorem topMvPolynomial (h : matrixCardIdentity S N) {z : Fin 4 × Fin N → Ω} (i : ∀ s, AlgebraicIndependentIntermediate (z ∘ Prod.mk s)) (o : subringInProof_3 (mvPolynomialInProof_18 S) z) : Top (mvPolynomialInProof_18 S) z :=
  ⟨o, fun _ _ _ _ z' o' l => (matroidERkMonoLe (rangeInclusion_4 h (fun s => algebraicIndependentIffAevalRename l _ (i s)) o' 0)).trans ((cardBound_26 _).trans
    ((by simpa using iffAlgebraicIndependentMatroidIndep.1 (i 0) : _ ≤ finrankLeMinpoly AlgebraicClosureCarrier (z ∘ Prod.mk 0)).trans
      (matroidERkMonoLe ((range_comp_subset_range _ _).trans (sInclusion _)))))⟩
def finCasesExacts (x y x' y' : Fin N → Ω) (p : Fin 4 × Fin N) : Ω := ![x, y, x', y'] p.1 p.2
theorem finCasesExacts_5 {x y x' y' : Fin N → Ω} (a : AlgebraicIndependentIntermediate x) (b : AlgebraicIndependentIntermediate y) (c : AlgebraicIndependentIntermediate x') (d : AlgebraicIndependentIntermediate y') (s) : AlgebraicIndependentIntermediate (finCasesExacts x y x' y' ∘ Prod.mk s) := by
  fin_cases s
  exacts [a, b, c, d]
theorem algebraicIndependentIffZeroMemLe {ι : Type} {z : ι → Ω} (h : AlgebraicIndependentIntermediate z) (a : ι → AlgebraicClosureCarrier) : colLeSpan AlgebraicClosureCarrier z ≤ colLeSpan AlgebraicClosureCarrier a := fun q hq => by
  rw [algebraicIndependent_iff.1 h q hq]; exact zero_mem _
theorem qNeZero {ι : Type} {z : ι → Ω} {q : MvPolynomial ι AlgebraicClosureCarrier} (h : aeval z q ≠ 0) : q ≠ 0 := fun e => h (by simp [e])
theorem existsValuationSubringSubring (int : MvPolynomialTopCondition_49) (N : ℕ) : ∃ c : ℕ, ∀ (T K k : ℕ) (S : Set (BinaryPolynomialImpl N)) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω]
    (x y x' y' : Fin N → Ω) (A : (Fin N → AlgebraicClosureCarrier) → Prop) (P₁ P₂ P₃ : subalgebraInProof_9 N), 2 ≤ T → TotalDegreeTopCondition S T → K + K + K + k ≤ T → matrixCardIdentity S N →
    AlgebraicIndependentIntermediate x → AlgebraicIndependentIntermediate y → AlgebraicIndependentIntermediate x' → AlgebraicIndependentIntermediate y' → subringInProof_3 S (Sum.elim x y) → subringInProof_3 S (Sum.elim x' y) → subringInProof_3 S (Sum.elim x' y') → mvPowerSeries_2 x y K P₁ →
    mvPowerSeries_2 x' y K P₂ → mvPowerSeries_2 x' y' K P₃ → (∀ ρ : colIdentityMemValuationSubring N, ρ ≠ 0 → ρ.totalDegree ≤ T ^ c → ∃ a, A a ∧ eval a ρ ≠ 0) →
      BinaryPolynomialTotalDegreeCondition_2 x y' k fun a b' => A a ∧ ∃ b a', P₁ a b ∧ P₂ a' b ∧ P₃ a' b' := (int (Fin 4 × Fin N) (Fin N)).imp
  fun c int T K k S Ω _ _ _ x y x' y' A P₁ P₂ P₃ h d l hvImpl i1Impl i2Impl i3Impl i4Impl oneMemPow powBoundInProof oneBound ⟨q₁, a1, b1Impl, c1⟩ ⟨q₂, a2, b2Impl, c2⟩
      ⟨q₃, a3, b3Impl, c3Impl⟩ gen q a4Impl b4Impl => by
  have o : subringInProof_3 (mvPolynomialInProof_18 S) (finCasesExacts x y x' y') := subringIff_25.2 ⟨oneMemPow, powBoundInProof, oneBound⟩
  have i := finCasesExacts_5 i1Impl i2Impl i3Impl i4Impl
  have aevalLeMul := fun s t (q : BinaryPolynomialImpl N) => totalDegree_rename_le (degreeOfEqMinpoly s t) q
  obtain ⟨ρ, r1, r2, addBound⟩ := int T _ Ω _ (Prod.mk 0)
    (rename (degreeOfEqMinpoly 0 1) q₁ * rename (degreeOfEqMinpoly 2 1) q₂ * rename (degreeOfEqMinpoly 2 3) q₃ * rename (degreeOfEqMinpoly 0 3) q) h (mvPolynomialInProof_498 d) (topMvPolynomial hvImpl i o) (rangeInclusion_4 hvImpl i o 0)
    (((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add ((aevalLeMul _ _ _).trans a1) ((aevalLeMul _ _ _).trans a2))) ((aevalLeMul _ _ _).trans a3))) ((aevalLeMul _ _ _).trans a4Impl))).trans l)
    (by simp only [map_mul, aevalIdentity_869]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero b1Impl b2Impl) b3Impl) b4Impl)
  obtain ⟨a, ha, n⟩ := gen ρ (qNeZero r2) r1
  obtain ⟨O, r, P, m, rfl⟩ := valuationSubringEqA (algebraicIndependentIffZeroMemLe i1Impl a)
  obtain ⟨z1Impl, z2Impl⟩ := addBound O r P m n
  change aeval _ _ ≠ 0 at z2Impl
  simp only [map_mul, aevalIdentity_869, mul_ne_zero_iff] at z2Impl
  have j := fun s t => P.elimBound_7 (ξ := finCasesExacts x y x' y' ∘ Prod.mk s) (η := finCasesExacts x y x' y' ∘ Prod.mk t) (fun _ => z1Impl _) fun _ => z1Impl _
  exact ⟨_, r ∘ y', ⟨ha, r ∘ y, r ∘ x', c1 _ _ (j 0 1) z2Impl.1.1.1, c2 _ _ (j 2 1) z2Impl.1.1.2, c3Impl _ _ (j 2 3) z2Impl.1.2⟩, j 0 3, z2Impl.2⟩
theorem rangeGt_9 (cardDistinct : PlaceGenusCondition) (N : ℕ) : ∃ c : ℕ, ∀ (S : Set (BinaryPolynomialImpl N)) (f f' : ℕ → FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (L W i ρ : ℕ) (U h₀ : ℝ) (Ω : Type)
    [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (ξ η : Fin N → Ω), mvPowerSeries_3 f L W U → mvPowerSeries_3 f' L W U → (valuationBound_10 f' 0 i).d = (valuationBound_10 f 0 i).d → i ≤ L → 1 ≤ ρ →
    ρ * c ≤ i → 0 ≤ h₀ → TotalDegreeTopCondition S (W ^ ρ) → Top S (Sum.elim ξ η) → AlgebraicIndependentIntermediate ξ → range η ⊆ isAlgClosedIsLocalRing (range ξ) →
    BinaryPolynomialTotalDegreeCondition_2 ξ η (W ^ (2 * i * c)) (fun a b => SubringLamCondition f 0 i a ∧ SubringLamCondition f' 0 i b ∧ computableGt_8 (fixedFieldMemIcc f 0 a i) ≤ U ∧ ∀ l, affineHeightEqLogHeight (fixedFieldMemIcc f' 0 b i l) ≤ h₀) →
      mvPowerSeries_2 ξ η (W ^ (2 * i * c + 3 * i + 2)) fun a b => SubringLamCondition f 0 i a ∧ SubringLamCondition f' 0 i b ∧
        ∀ l, affineHeightEqLogHeight (fixedFieldMemIcc f' 0 b i l) ≤ (1 + 1 / (W ^ ρ : ℕ)) * h₀ + W ^ (ρ * c) * (U + computableGt_8 (fixedFieldMemIcc f 0 a i)) :=
  (cardDistinct N).imp fun c cardDistinct S f f' L W i ρ U h₀ Ω _ _ ξ η s s' e l r1 r2 h0 d t i' al g => by
  have h := s.two
  have l' : 0 + i ≤ L := by omega
  have d' := univIdentitySupIdentityEq h (s.powLeValuationBound l').2 (b := c) le_rfl
  obtain ⟨o, o'⟩ := g.subalgebraSubring fun _ _ p => ⟨p.1, p.2.1⟩
  refine (((evalNeZero_62 (aevalIff_35.1 o) (s.totalDegreeLePow_2 l')).swap.depGt (evalNeZero_62 (aevalIff_35.1 o') (s'.totalDegreeLePow_2 l'))).depGt
    (cardDistinct S _ _ Ω ξ η (W ^ ρ) U h₀ (powBoundInProof_461 h r1) ((univIdentitySupIdentityEq h le_rfl r2).trans (s.powLeValuationBound l').1) e s.one h0 d t i'
      (fun l => closureIffIsAlgebraic.1 (al ⟨l, rfl⟩)) (g.mono (fun a b p => ⟨s.matrixGtEval l' p.1, s'.matrixGtEval l' p.2.1, by
        rw [p.1.valuationBound_10.2, p.2.1.valuationBound_10.2]; exact p.2.2⟩) d'))).mono (fun a b ⟨⟨p, p'⟩, q⟩ => ?_)
    (singleEqMul h (singleEqMul h le_rfl le_rfl (c := 3 * i + 1) (by omega)) d' (by omega))
  have p := aevalIff_35.2 p
  have p' := aevalIff_35.2 p'
  have := q (s.matrixGtEval l' p) (s'.matrixGtEval l' p')
  rw [p.valuationBound_10.2, p'.valuationBound_10.2, ← Nat.cast_pow, ← pow_mul, Nat.cast_pow W (ρ * c)] at this
  exact ⟨p, p', this⟩
section
variable {α : Type} (T : α → α → Prop)
def recInl (n : ℕ) : α → α → Prop := Nat.rec Eq (fun _ R a c => a = c ∨ ∃ b, T a b ∧ R b c) n
variable {T}
theorem recInl.up {n : ℕ} : ∀ {a b}, recInl T n a b → recInl T (n + 1) a b ∧ ∀ c, T b c → recInl T (n + 1) a c := by
  induction n with
  | zero => rintro a _ rfl; exact ⟨.inl rfl, fun c h => .inr ⟨c, h, rfl⟩⟩
  | succ n ih =>
    rintro a b (rfl | ⟨d, h, k⟩)
    · exact ⟨.inl rfl, fun c h => .inr ⟨c, h, .inl rfl⟩⟩
    · exact ⟨.inr ⟨d, h, (ih k).1⟩, fun c l => .inr ⟨d, h, (ih k).2 c l⟩⟩
theorem tailGt {a : α} {n : ℕ} (h : {c | recInl T n a c}.encard ≤ n) : ∃ m < n, ∀ c, Relation.ReflTransGen T a c → recInl T m a c := by
  by_contra! H
  have : ∀ m ≤ n, ((m + 1 : ℕ) : ℕ∞) ≤ {c | recInl T m a c}.encard := fun m => by
    induction m with
    | zero => exact fun _ => one_le_encard_iff_nonempty.2 ⟨a, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, p, q⟩ : ∃ c, recInl T (m + 1) a c ∧ ¬ recInl T m a c := by
        by_contra! K
        obtain ⟨c, p, q⟩ := H m hm
        refine q ?_
        clear q
        induction p with
        | refl => exact K a (.inl rfl)
        | tail _ t i => exact K _ (i.up.2 _ t)
      rw [Nat.cast_succ]
      exact (add_le_add (ih (by omega)) le_rfl).trans ((encard_insert_of_notMem q).ge.trans
        (encard_le_encard (insert_subset p fun _ k => (recInl.up k).1)))
  have := (this n le_rfl).trans h
  norm_cast at this; omega
end

end ProjectiveDynamics.K
