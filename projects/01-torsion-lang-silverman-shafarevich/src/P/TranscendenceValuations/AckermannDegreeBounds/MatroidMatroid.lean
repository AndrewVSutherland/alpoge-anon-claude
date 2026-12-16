import P.TranscendenceValuations.ProjectiveEndomorphisms.DenBind
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.K
open MvPolynomial Module
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)
open ValuationHeightToolkit.D ValuationHeightToolkit.aLeCard Set
variable {N : ℕ} {ι κ Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] {E : IntermediateField ℚ AlgebraicClosureCarrier}
def isAlgClosedIsLocalRing (s : Set Ω) : Set Ω := (AlgebraicIndependent.matroid AlgebraicClosureCarrier Ω).closure s
theorem closureIffIsAlgebraic {s : Set Ω} {a : Ω} : a ∈ isAlgClosedIsLocalRing s ↔ IsAlgebraic (Algebra.adjoin AlgebraicClosureCarrier s) a := by
  rw [isAlgClosedIsLocalRing, AlgebraicIndependent.matroid_closure_eq]; rfl
theorem sInclusion (s : Set Ω) : s ⊆ isAlgClosedIsLocalRing s := Matroid.subset_closure _ _ (subset_univ _)
theorem matroidClosureSubsetClosureOfSubset {s t : Set Ω} (h : s ⊆ isAlgClosedIsLocalRing t) : isAlgClosedIsLocalRing s ⊆ isAlgClosedIsLocalRing t := Matroid.closure_subset_closure_of_subset_closure h
theorem impMonoSubset {s t : Set Ω} (h : s ⊆ t) : isAlgClosedIsLocalRing s ⊆ isAlgClosedIsLocalRing t := matroidClosureSubsetClosureOfSubset (h.trans (sInclusion t))
theorem intermediateFieldSubsetClosure {s : Set Ω} {a : Ω} (h : a ∈ IntermediateField.adjoin AlgebraicClosureCarrier s) : a ∈ isAlgClosedIsLocalRing s :=
  closureIffIsAlgebraic.2 (IntermediateField.isAlgebraic_adjoin_iff.1
    (isAlgebraic_algebraMap (⟨a, h⟩ : IntermediateField.adjoin AlgebraicClosureCarrier s)))
theorem matroidERkMonoLe {z : ι → Ω} {z' : κ → Ω} (h : range z ⊆ isAlgClosedIsLocalRing (range z')) : finrankLeMinpoly AlgebraicClosureCarrier z ≤ finrankLeMinpoly AlgebraicClosureCarrier z' :=
  (Matroid.eRk_mono _ h).trans_eq (Matroid.eRk_closure_eq _ _)
theorem rangeLeCard_5 [Fintype ι] (z : ι → Ω) : (range z).encard ≤ Fintype.card ι := by
  rw [← image_univ]; exact (encard_image_le _ _).trans (by simp)
theorem cardBound_26 [Fintype ι] (z : ι → Ω) : finrankLeMinpoly AlgebraicClosureCarrier z ≤ Fintype.card ι := (Matroid.eRk_le_encard _ _).trans (rangeLeCard_5 z)
theorem iffAlgebraicIndependentMatroidIndep {ξ : Fin N → Ω} : AlgebraicIndependentIntermediate ξ ↔ (N : ℕ∞) ≤ finrankLeMinpoly AlgebraicClosureCarrier ξ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [finrankLeMinpoly, (AlgebraicIndependent.matroid_indep_iff.2 h.to_subtype_range).eRk_eq_encard, ← image_univ,
      h.injective.encard_image]; simp
  · have a := rangeLeCard_5 ξ
    have b := Matroid.eRk_le_encard (AlgebraicIndependent.matroid AlgebraicClosureCarrier Ω) (range ξ)
    rw [Fintype.card_fin] at a
    refine .of_subtype_range (injOn_univ.1 (finite_univ.injOn_of_encard_image_eq ?_))
      (AlgebraicIndependent.matroid_indep_iff.1
        ((Matroid.indep_iff_eRk_eq_encard_of_finite (finite_range ξ)).2 (b.antisymm (a.trans h))))
    rw [image_univ, a.antisymm (h.trans b)]; simp
theorem rangeInclusion_7 {ξ : Fin N → Ω} (h : AlgebraicIndependentIntermediate ξ) {z : ι → Ω} (k : range ξ ⊆ range z) (r : finrankLeMinpoly AlgebraicClosureCarrier z ≤ N) :
    range z ⊆ isAlgClosedIsLocalRing (range ξ) := fun a ha => by_contra fun n => by
  have := (Matroid.eRk_insert_eq_add_one (M := AlgebraicIndependent.matroid AlgebraicClosureCarrier Ω) ⟨trivial, n⟩).ge.trans
    ((Matroid.eRk_mono _ (insert_subset ha k)).trans r)
  have := (add_le_add (iffAlgebraicIndependentMatroidIndep.1 h) le_rfl).trans this
  norm_cast at this; omega
theorem algebraicIndependentIffAevalRename {Ω' : Type} [Field Ω'] [Algebra AlgebraicClosureCarrier Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : colLeSpan AlgebraicClosureCarrier z' ≤ colLeSpan AlgebraicClosureCarrier z) (e : κ → ι)
    (k : AlgebraicIndependentIntermediate (z ∘ e)) : AlgebraicIndependentIntermediate (z' ∘ e) := algebraicIndependent_iff.2 fun p hp => algebraicIndependent_iff.1 k p
  ((aeval_rename e z p).symm.trans (h ((aeval_rename e z' p).trans hp)))
theorem aevalMemAdjoin_3 {F : IntermediateField AlgebraicClosureCarrier Ω} {a : ι → Ω} (h : ∀ i, a i ∈ F) (p : MvPolynomial ι AlgebraicClosureCarrier) : aeval a p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (h i)
theorem fMembership_7 {F : IntermediateField AlgebraicClosureCarrier Ω} {a : Fin N → Ω} (h : ∀ i, a i ∈ F) (f j n) : ∀ l, fixedFieldMemIcc f j a n l ∈ F := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun l => div_mem (by rw [← evalIdentity_41]; exact aevalMemAdjoin_3 ih _) (by rw [den, ← evalIdentity_41]; exact aevalMemAdjoin_3 ih _)
theorem aevalNeZero_15 {z : ι → Ω} {a : ι → AlgebraicClosureCarrier} (h : colLeSpan AlgebraicClosureCarrier z ≤ colLeSpan AlgebraicClosureCarrier a) {q : MvPolynomial ι AlgebraicClosureCarrier} (k : eval a q ≠ 0) :
    aeval z q ≠ 0 := fun e => k (h e)
theorem totalDegreeLeCard {J : Type} (s : Finset J) {q : J → MvPolynomial ι AlgebraicClosureCarrier} {d : ℕ} (h : ∀ j ∈ s, (q j).totalDegree ≤ d) :
    (∏ j ∈ s, q j).totalDegree ≤ s.card * d := (totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ h)

structure valuationSubringInProof (O : ValuationSubring Ω) (r : Ω → AlgebraicClosureCarrier) : Prop where
  pMemIdeal : Over AlgebraicClosureCarrier O
  red : ResCondition AlgebraicClosureCarrier O r
theorem valuationSubringEqA {z : ι → Ω} {a : ι → AlgebraicClosureCarrier} (h : colLeSpan AlgebraicClosureCarrier z ≤ colLeSpan AlgebraicClosureCarrier a) : ∃ O r, valuationSubringInProof O r ∧ (∀ i, z i ∈ O) ∧ r ∘ z = a := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial ι AlgebraicClosureCarrier →+* Ω, ∀ p, φ p = aeval z p :=
    ⟨(aeval z : MvPolynomial ι AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] Ω).toRingHom, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : φ.range →+* AlgebraicClosureCarrier, ∀ p, g (φ.rangeRestrict p) = eval a p :=
    ⟨φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨eval a, fun p hp =>
      h ((hφ p).symm.trans (congrArg Subtype.val hp))⟩, fun p => RingHom.liftOfRightInverse_comp_apply _ _ _ _ p⟩
  obtain ⟨O, hO, ρ, h1, h2⟩ := ValuationHeightToolkit.valuationIff_8 φ.range g
  have k : ∀ p x, aeval z p = x → ∃ hx : x ∈ O, ρ ⟨x, hx⟩ = eval a p := fun p x e => by
    rw [← hφ] at e; subst e
    exact ⟨hO ⟨p, rfl⟩, (h1 (φ.rangeRestrict p)).trans (hg p)⟩
  choose pMemIdeal k1Impl using fun c => k (C c) _ (aeval_C z c)
  choose m k2Impl using fun i => k (X i) _ (aeval_X z i)
  refine ⟨O, fun x => if hx : x ∈ O then ρ ⟨x, hx⟩ else 0, ⟨pMemIdeal, resCondition pMemIdeal ρ
    (fun c => (k1Impl c).trans (eval_C c)) h2 fun _ hx => dif_pos hx⟩, m, funext fun i => ?_⟩
  rw [Function.comp_apply, dif_pos (m i), k2Impl, eval_X]
namespace valuationSubringInProof
variable {O : ValuationSubring Ω} {r : Ω → AlgebraicClosureCarrier} (P : valuationSubringInProof O r) {z : ι → Ω}
include P
theorem ev (h : ∀ i, z i ∈ O) (q : MvPolynomial ι AlgebraicClosureCarrier) : eval (r ∘ z) q = r (aeval z q) := P.red.aeval P.pMemIdeal h q
theorem aevalIff : r 0 = 0 := by simpa using P.red.const 0
theorem colLeSpan (h : ∀ i, z i ∈ O) : colLeSpan AlgebraicClosureCarrier z ≤ colLeSpan AlgebraicClosureCarrier (r ∘ z) := fun q hq =>
  (P.ev h q).trans (by rw [show aeval z q = 0 from hq, P.aevalIff])
theorem elimBound_7 {ξ η : Fin N → Ω} (h : ∀ i, ξ i ∈ O) (k : ∀ i, η i ∈ O) :
    ValuationHeightToolkit.colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) ≤ ValuationHeightToolkit.colLeSpan AlgebraicClosureCarrier (Sum.elim (r ∘ ξ) (r ∘ η)) :=
  Sum.comp_elim r ξ η ▸ P.colLeSpan (by rintro (i | i); exacts [h i, k i])
theorem mvPowerSeriesDvdDiagonal [Fintype ι] (h : ∀ i, z i ∈ O) {D : ℕ} {a : Ω} (k : HsImpl AlgebraicClosureCarrier z D a) : a ∈ O := by
  have := k O P.pMemIdeal
  rwa [max_eq_left (show valueGroupInProof O z ≤ 1 from Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (h i)), one_pow,
    O.valuation_le_one_iff] at this
theorem mvPolynomialIdentity {a b : Ω} (h : a ∈ O) (k : r a ≠ 0) (m : a * b ∈ O) : b ∈ O := by
  rw [← O.valuation_le_one_iff] at m ⊢
  rwa [map_mul, ((O.valuation_le_one_iff a).2 h).antisymm (not_lt.1 (mt (P.red.zero a h).2 k)), one_mul] at m
end valuationSubringInProof
def MvPolynomialTopCondition_49 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι AlgebraicClosureCarrier)) (Ω : Type)
  [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι AlgebraicClosureCarrier), 2 ≤ T → TotalDegreeTopCondition S T → Top S z →
  range z ⊆ isAlgClosedIsLocalRing (range (z ∘ e)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ ρ : MvPolynomial κ AlgebraicClosureCarrier, ρ.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) ρ ≠ 0 ∧ ∀ O r, valuationSubringInProof O r → (∀ i, z (e i) ∈ O) → eval (r ∘ z ∘ e) ρ ≠ 0 → (∀ i, z i ∈ O) ∧ eval (r ∘ z) q ≠ 0
theorem isIntegralIff (h : MvPolynomialTopCondition) : MvPolynomialTopCondition_49 := fun ι κ _ _ => (h ι κ).imp fun c h T S Ω _ _ z e q a b t al d n =>
  (h T S Ω z e q a b t (fun i => closureIffIsAlgebraic.1 (al ⟨i, rfl⟩)) d n).imp fun ρ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun O r P m k => by
    rw [P.ev (z := z ∘ e) m] at k
    have z1Impl := fun i => P.mvPolynomialIdentity (aevalMemAdjoin P.pMemIdeal (y := z ∘ e) m ρ) k (P.mvPowerSeriesDvdDiagonal (z := z ∘ e) m (h3 i))
    refine ⟨z1Impl, fun q0 => k ?_⟩
    rw [← div_mul_cancel₀ (aeval (z ∘ e) ρ) n, P.red.mul _ (P.mvPowerSeriesDvdDiagonal (z := z ∘ e) m h4) _ (aevalMemAdjoin P.pMemIdeal z1Impl q), ← P.ev z1Impl, q0,
      mul_zero]⟩

abbrev subalgebraInProof_9 (N : ℕ) := (Fin N → AlgebraicClosureCarrier) → (Fin N → AlgebraicClosureCarrier) → Prop
def AevalNormCondition (P : subalgebraInProof_9 N) (k : ℕ) : Set (BinaryPolynomialImpl N) := {q | q.totalDegree ≤ k ∧ ∀ a b, P a b → eval (Sum.elim a b) q = 0}
variable {P P' : subalgebraInProof_9 N} {k k' : ℕ} {ξ η : Fin N → Ω}
theorem subringInProof_3.valuationBound_4 (h : subringInProof_3 (AevalNormCondition P k) (Sum.elim ξ η)) (m : ∀ a b, P a b → P' a b) (l : k' ≤ k) : subringInProof_3 (AevalNormCondition P' k') (Sum.elim ξ η) :=
  fun q hq => h q ⟨hq.1.trans l, fun a b p => hq.2 a b (m a b p)⟩
theorem BinaryPolynomialTotalDegreeCondition_2.mono (h : BinaryPolynomialTotalDegreeCondition_2 ξ η k P) (m : ∀ a b, P a b → P' a b) (l : k' ≤ k) : BinaryPolynomialTotalDegreeCondition_2 ξ η k' P' := fun q d n =>
  let ⟨a, b, p, r⟩ := h q (d.trans l) n
  ⟨a, b, m a b p, r⟩
theorem BinaryPolynomialTotalDegreeCondition_2.on (h : BinaryPolynomialTotalDegreeCondition_2 ξ η k P) : subringInProof_3 (AevalNormCondition P k) (Sum.elim ξ η) := fun q hq => by_contra fun n =>
  let ⟨a, b, p, _, r⟩ := h q hq.1 n
  r (hq.2 a b p)
theorem BinaryPolynomialTotalDegreeCondition_2.subalgebraSubring {f f' : ℕ → FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N} {j n : ℕ} (h : BinaryPolynomialTotalDegreeCondition_2 ξ η k P) (m : ∀ a b, P a b → SubringLamCondition f j n a ∧ SubringLamCondition f' j n b) :
    SubringLamCondition f j n ξ ∧ SubringLamCondition f' j n η := by
  obtain ⟨a, b, p, i, -⟩ := h 1 (by simp) (by simp)
  refine ⟨aevalIff_35.2 ?_, aevalIff_35.2 ?_⟩
  · simpa [aeval_rename] using aevalNeZero_15 i (q := rename Sum.inl (derivationMvPolynomial f j n)) (by simpa [eval_rename] using aevalIff_35.1 (m a b p).1)
  · simpa [aeval_rename] using aevalNeZero_15 i (q := rename Sum.inr (derivationMvPolynomial f' j n)) (by simpa [eval_rename] using aevalIff_35.1 (m a b p).2)
theorem BinaryPolynomialTotalDegreeCondition_2.push {Φ Φ' : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N} (e : Φ'.d = Φ.d) (h : BinaryPolynomialTotalDegreeCondition_2 ξ η (k * (2 * Φ.d)) P) (x : den Φ ξ ≠ 0)
    (y : den Φ' η ≠ 0) (m : ∀ a b, P a b → den Φ a ≠ 0 ∧ den Φ' b ≠ 0 ∧ P' (arithmeticActionImpl Φ a) (arithmeticActionImpl Φ' b)) :
    BinaryPolynomialTotalDegreeCondition_2 (arithmeticActionImpl Φ ξ) (arithmeticActionImpl Φ' η) k P' := fun q d n => by
  choose p p1 p2 using denNeAeval e
  obtain ⟨a, b, h1, h2, h3⟩ := h (p q) ((p1 q).trans (Nat.mul_le_mul_right _ d)) (mt (p2 q Ω ξ η x y).1 n)
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap⟩ := m a b h1
  exact ⟨_, _, maxLeMaxRightMap, fun Q hQ => (p2 Q _ a b m1 prodEqMul).1 (h2 ((p2 Q Ω ξ η x y).2 hQ)), mt (p2 q _ a b m1 prodEqMul).2 h3⟩
theorem existsSubalgebraTop (g : submonoidInProof) (N : ℕ) : ∃ c : ℕ, ∀ (T k : ℕ) (P P' : subalgebraInProof_9 N) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (ξ η : Fin N → Ω),
    2 ≤ T → Top (AevalNormCondition P' T) (Sum.elim ξ η) → (∀ a b, P a b → P' a b) → subringInProof_3 (AevalNormCondition P (k + T ^ c)) (Sum.elim ξ η) →
      BinaryPolynomialTotalDegreeCondition_2 ξ η k P := (g (Fin N ⊕ Fin N)).imp fun c g T k P P' Ω _ _ ξ η h t m o q d n => by
  obtain ⟨r, r1, r2, addBound⟩ := g T _ Ω _ h (fun _ h => h.1) t
  by_contra! H
  refine mul_ne_zero n r2 ((map_mul _ _ _).symm.trans (o (q * r) ⟨(totalDegree_mul _ _).trans (add_le_add d r1),
    fun a b p => ?_⟩))
  rw [map_mul, mul_eq_zero, or_iff_not_imp_right]
  exact fun h => H a b p (addBound _ (fun q hq => hq.2 a b (m a b p)) h)
def matrixCardIdentity (S : Set (BinaryPolynomialImpl N)) (m : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω] (ξ η : Fin N → Ω), AlgebraicIndependentIntermediate ξ →
  subringInProof_3 S (Sum.elim ξ η) → finrankLeMinpoly AlgebraicClosureCarrier (Sum.elim ξ η) ≤ m
theorem matrixCardIdentity.top {S : Set (BinaryPolynomialImpl N)} {m : ℕ} (h : matrixCardIdentity S m) (i : AlgebraicIndependentIntermediate ξ) (o : subringInProof_3 S (Sum.elim ξ η)) (r : m ≤ finrankLeMinpoly AlgebraicClosureCarrier (Sum.elim ξ η)) :
    Top S (Sum.elim ξ η) := ⟨o, fun Ω' _ _ _ z' o' l => by
  have := h Ω' (z' ∘ Sum.inl) (z' ∘ Sum.inr) (algebraicIndependentIffAevalRename l Sum.inl i)
  rw [Sum.elim_comp_inl_inr] at this
  exact (this o').trans r⟩
theorem totalDegreeDistinct (h : MatrixDetCondition_7) (N : ℕ) : ∃ c : ℕ, ∀ E p₀ D θ (μ : CastMatrixCondition E p₀ D θ) [FiniteDimensional ℚ E] (Φ Φ' : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N)
    (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (J : Type) [Fintype J] (cc : J → μ.X → AlgebraicClosureCarrier)
    (ψ : J → _), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → AlgebraicIndependentIntermediate ξ →
    (∀ j, ∃ B, ExpExpSymCondition E R (ψ j) B ∧ aeval η B ≠ 0) →
    BinaryPolynomialTotalDegreeCondition_2 ξ η (Φ.d ^ c) (fun a b => subringInProof_5 Φ H a ∧ subringInProof_5 Φ' H b ∧ ∀ j, μ.equivPerm_2 (cc j) (ψ j) a b ≤ β₀) → ∃ q : BinaryPolynomialImpl N,
      q.totalDegree ≤ Fintype.card J * Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
        colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → subringInProof_5 Φ H a → subringInProof_5 Φ' H b →
          ∀ j, μ.equivPerm_2 (cc j) (ψ j) a b ≤ β₀ + 1 / R := (h N).imp
  fun c h E p₀ D θ μ _ Φ Φ' Ω _ _ ξ η R H β₀ J _ cc ψ a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 t g => by
    choose B t1 t2 using t
    choose q q1Impl q2Impl q3Impl using fun j => h E p₀ D θ μ Φ Φ' Ω ξ η R H β₀ (cc j) (ψ j) (B j) a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 (t1 j) (t2 j)
      (g.mono (fun _ _ p => ⟨p.1, p.2.1, p.2.2 j⟩) le_rfl)
    refine ⟨∏ j, q j, totalDegreeLeCard _ fun j _ => q1Impl j, ?_, fun a b i n s s' j => q3Impl j a b i ?_ s s'⟩
    · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => q2Impl j
    · rw [map_prod] at n; exact Finset.prod_ne_zero_iff.1 n j (Finset.mem_univ j)
def polynomialInProof_3 {p₀ D : ℕ} {θ : ℝ} (μ : CastMatrixCondition E p₀ D θ) (P : ℕ) {I : Type} (c : I → μ.X → AlgebraicClosureCarrier) : Prop := ∀ (J : Type) (s : Finset J)
  (ψ : J → (Fin N → AlgebraicClosureCarrier) → AlgebraicClosureCarrier) (a b : Fin N → AlgebraicClosureCarrier) (y : J → Fin N → AlgebraicClosureCarrier), s.card ≤ P → (∀ x, μ.τ x ∘ a = b) →
  (∀ j ∈ s, ψ j b ∈ E ∧ ψ j b ≠ 0 ∧ affineHeightEqLogHeight (ψ j b) ≤ θ * P ∧ ∀ i, μ.equivPerm_2 (c i) (ψ j) a (y j) ≤ 1 / P ^ 7) →
    ∃ x, ∀ j ∈ s, μ.v x (ψ j (y j) - ψ j b) < μ.v x (ψ j b)
theorem transcendentalEqDetLog (h : ExceptionalGeneralPositionCondition) (d : DistIdentityFiniteDimensional) {p₀ D : ℕ} {θ : ℝ} (μ : CastMatrixCondition E p₀ D θ) [FiniteDimensional ℚ E] (hE : finrank ℚ E ^ 2 ≤ D)
    (N : ℕ) {P : ℕ} (hP : 4 ≤ P) (hθ : 1 ≤ θ * P) :
    ∃ c : Fin (2 * P ^ 4 + 1) → μ.X → AlgebraicClosureCarrier, (∀ i x, c i x ∈ E) ∧ polynomialInProof_3 (N := N) μ P c := by
  have p : (4 : ℝ) ≤ P := by exact_mod_cast hP
  have t : 0 < θ := pos_of_mul_pos_left (one_pos.trans_le hθ) (by linarith)
  obtain ⟨c, c1, c2⟩ := h E p₀ D θ μ (P ^ 4) t (Nat.one_le_pow _ _ (by omega)) ((Nat.le_self_pow two_ne_zero _).trans hE)
  obtain ⟨d1, d2, d3⟩ := d E p₀ D θ μ
  refine ⟨c, c1, fun J s ψ a b y k e m => c2 J s (fun j => ψ j b) (fun j => ψ j (y j)) (θ * P) (1 / P ^ 7) (fun j hj => ?_) ?_⟩
  · obtain ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := m j hj
    refine ⟨m1, prodEqMul, maxLeMaxRightMap, fun i => (d2 _ (fun x => (μ.τ x).symm (c i x * ψ j b)) _).trans ?_⟩
    have := modelInProof i
    simp only [CastMatrixCondition.equivPerm_2, e] at this
    rwa [d1, d3 hE _ fun x => mul_mem (c1 i x) m1, zero_add]
  · have k' : (s.card : ℝ) ≤ P := by exact_mod_cast k
    have primrecGtPair : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ (by linarith)
    push_cast
    calc _ ≤ P * (3 * (P : ℝ) ^ 4 * (1 / P ^ 7) + 6 * (θ * P) / (θ * P ^ 4)) := by gcongr <;> linarith
      _ = 9 / P ^ 2 := by field_simp; ring
      _ < 1 := (div_lt_one (by positivity)).2 (by nlinarith)

end ProjectiveDynamics.K
