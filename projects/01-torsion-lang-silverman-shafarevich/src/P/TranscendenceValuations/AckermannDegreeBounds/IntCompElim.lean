import P.TranscendenceValuations.AckermannDegreeBounds.ExsPath
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.K
open MvPolynomial Module
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)
open ValuationHeightToolkit.D ValuationHeightToolkit.aLeCard Set
variable {N : ℕ} {ι Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] {E : IntermediateField ℚ AlgebraicClosureCarrier}
def subgroupRingAut (E : IntermediateField ℚ AlgebraicClosureCarrier) (g : Ω ≃+* Ω) : Prop := ∀ c ∈ E, g (algebraMap AlgebraicClosureCarrier Ω c) = algebraMap AlgebraicClosureCarrier Ω c
theorem R1Impl.subgroupEquiv_2 {P : subalgebraInProof_9 N} {k : ℕ} {ξ η : Fin N → Ω} (hP : ∀ a b, P a b → ∀ l, a l ∈ E ∧ b l ∈ E) {g : Ω ≃+* Ω} (hg : subgroupRingAut E g)
    (h : R1Impl P k ξ η) : R1Impl P k (g ∘ ξ) (g ∘ η) := by
  obtain ⟨g₀, e⟩ : ∃ g₀ : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier, ∀ c, algebraMap AlgebraicClosureCarrier Ω (g₀ c) = g.symm (algebraMap AlgebraicClosureCarrier Ω c) := by
    haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier Ω).injective
    haveI : IsScalarTower ℚ AlgebraicClosureCarrier Ω := .of_algebraMap_eq' (RingHom.ext_rat _ _)
    let g' : Ω ≃ₐ[ℚ] Ω := { g.symm with commutes' := fun q => by simp }
    exact ⟨g'.restrictNormal AlgebraicClosureCarrier, g'.restrictNormal_commutes AlgebraicClosureCarrier⟩
  have ev : ∀ {ι : Type} (z : ι → Ω) (q : MvPolynomial ι AlgebraicClosureCarrier), aeval (g ∘ z) q = g (aeval z (map g₀ q)) := fun z q => by
    induction q using MvPolynomial.induction_on with
    | C c => simp [e]
    | add p q a b => simp [a, b]
    | mul_X p i a => simp [a]
  have i : ∀ x : Fin N → Ω, AlgebraicIndependentIntermediate x → AlgebraicIndependentIntermediate (g ∘ x) := fun x h => algebraicIndependent_iff.2 fun q hq =>
    map_injective g₀ g₀.injective ((algebraicIndependent_iff.1 h _ (by simpa [ev] using hq)).trans (map_zero _).symm)
  refine ⟨i _ h.1, i _ h.2.1, fun q hq => ?_⟩
  rw [← Sum.comp_elim, ev, h.2.2 _ ⟨(Finset.sup_mono (support_map_subset _ _)).trans hq.1, fun a b p => ?_⟩, map_zero]
  have : g₀ ∘ Sum.elim a b = Sum.elim a b := funext fun s => (algebraMap AlgebraicClosureCarrier Ω).injective
    ((e _).trans (g.symm_apply_eq.2 (hg _ (by rcases s with l | l; exacts [(hP a b p l).1, (hP a b p l).2])).symm))
  rw [← this, eval_map, ← eval₂_comp, hq.2 a b p, map_zero]
theorem sMemIntermediateField (fix : CharZeroIsAlgClosedCondition) [IsAlgClosed Ω] {x : ι → Ω} {s : Ω} (al : IsAlgebraic (IntermediateField.adjoin AlgebraicClosureCarrier (range x)) s)
    (h : ∀ g : Ω ≃+* Ω, subgroupRingAut E g → g ∘ x = x → g s = s) : s ∈ IntermediateField.adjoin AlgebraicClosureCarrier (range x) := by
  haveI := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier (IntermediateField.adjoin AlgebraicClosureCarrier (range x))).injective
  obtain ⟨u, hu⟩ := fix _ Ω _ al fun τ => h τ.toRingEquiv (fun c _ => τ.commutes (algebraMap AlgebraicClosureCarrier _ c))
    (funext fun l => τ.commutes ⟨_, IntermediateField.subset_adjoin _ _ (mem_range_self l)⟩)
  exact hu ▸ u.2
theorem aevalInProof_15 [Fintype ι] (z : ι → Ω) {p : MvPolynomial ι AlgebraicClosureCarrier} {D : ℕ} (h : p.totalDegree ≤ D) :
    HsImpl AlgebraicClosureCarrier z D (aeval z p) := fun O hO => by
  rw [aeval_def, eval₂_eq]
  refine O.valuation.map_sum_le fun m hm => ?_
  rw [map_mul, map_prod]
  refine (mul_le_mul' ((O.valuation_le_one_iff _).2 (hO _)) (Finset.prod_le_prod' fun i _ => (map_pow _ _ _).trans_le
    (pow_le_pow_left' (b := max 1 (valueGroupInProof O z)) (le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i))
      (Finset.mem_univ i))) _))).trans ?_
  rw [one_mul, Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right' (le_max_left _ _) ((le_totalDegree hm).trans h)
theorem existsMatrixTrace (int : MvPolynomialTopCondition) (fix : CharZeroIsAlgClosedCondition) (valuationBound_5 : IntermediateFieldIsAlgClosed) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (BinaryPolynomialImpl N)) (E : IntermediateField ℚ AlgebraicClosureCarrier)
    (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω] (ξ specCommRingCat_9 : Fin N → Ω) (C : Finset (Fin N → Ω)) (l : Fin N), 2 ≤ T →
    TotalDegreeTopCondition S T → matrixCardIdentity S N → AlgebraicIndependentIntermediate ξ → specCommRingCat_9 ∈ C → C.card ≤ T → (∀ η ∈ C, AlgebraicIndependentIntermediate η ∧ subringInProof_3 S (Sum.elim ξ η)) →
    (∀ g : Ω ≃+* Ω, subgroupRingAut E g → g ∘ specCommRingCat_9 ∈ C → ∀ η ∈ C, g ∘ η ∈ C) → ∃ A B : colIdentityMemValuationSubring N, subringMvPolynomial_3 E A ∧ subringMvPolynomial_3 E B ∧ B ≠ 0 ∧
      A.totalDegree ≤ T ^ c ∧ B.totalDegree ≤ T ^ c ∧ ∀ η₁ ∈ C, aeval η₁ B * ∑ η ∈ C, (η₁ l - η l) = aeval η₁ A := by
  classical
  obtain ⟨c, int⟩ := int (Fin 4 × Fin N) (Fin N)
  refine ⟨c + 2, fun T S E Ω _ _ _ ξ specCommRingCat_9 C l h d hvImpl i m cd hC st => ?_⟩
  obtain ⟨i0, starIdentitySubEqAddNeg⟩ := hC _ m
  have eq : ∀ g : Ω ≃+* Ω, subgroupRingAut E g → g ∘ specCommRingCat_9 ∈ C → g (∑ η ∈ C, (specCommRingCat_9 l - η l)) = ∑ η ∈ C, (g (specCommRingCat_9 l) - η l) := fun g a b => by
    have j : Function.Injective fun η : Fin N → Ω => g ∘ η := g.injective.comp_left
    have := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (st g a b)) (Finset.card_image_of_injective C j).ge
    conv_rhs => rw [← this, Finset.sum_image j.injOn]
    simp
  have fx : ∀ g : Ω ≃+* Ω, subgroupRingAut E g → g ∘ specCommRingCat_9 = specCommRingCat_9 → g (∑ η ∈ C, (specCommRingCat_9 l - η l)) = ∑ η ∈ C, (specCommRingCat_9 l - η l) := fun g a b => by
    rw [eq g a (b.symm ▸ m), show g (specCommRingCat_9 l) = specCommRingCat_9 l from congrFun b l]
  have : ∀ η ∈ C, ∃ r : colIdentityMemValuationSubring N, r.totalDegree ≤ T ^ c ∧ aeval specCommRingCat_9 r ≠ 0 ∧ HsImpl AlgebraicClosureCarrier specCommRingCat_9 (T ^ c) (aeval specCommRingCat_9 r * (specCommRingCat_9 l - η l)) := by
    intro η hη
    have o : subringInProof_3 (mvPolynomialInProof_18 S) (finCasesExacts ξ specCommRingCat_9 ξ η) := subringIff_25.2 ⟨starIdentitySubEqAddNeg, starIdentitySubEqAddNeg, (hC η hη).2⟩
    have j := finCasesExacts_5 i i0 i (hC η hη).1
    obtain ⟨r, r1, r2, addBound, -⟩ := int T _ Ω _ (Prod.mk 1) 1 h (mvPolynomialInProof_498 d) (topMvPolynomial hvImpl j o)
      (fun s => closureIffIsAlgebraic.1 (rangeInclusion_4 hvImpl j o 1 ⟨s, rfl⟩)) (by simp) (by simp)
    exact ⟨r, r1, r2, fun O hO => by rw [mul_sub]; exact O.valuation.map_sub_le (addBound (1, l) O hO) (addBound (3, l) O hO)⟩
  choose! r r1 r2 addBound using this
  have al : ∀ η ∈ C, IsIntegral (IntermediateField.adjoin AlgebraicClosureCarrier (range specCommRingCat_9)) (η l) := fun η hη =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (closureIffIsAlgebraic.1 (((hvImpl.eq i (hC η hη).1 (hC η hη).2).trans
      (hvImpl.eq i i0 starIdentitySubEqAddNeg).symm).le (sInclusion _ ⟨l, rfl⟩)))).isIntegral
  have dp : ∀ s ⊆ C, (∏ η ∈ s, r η).totalDegree ≤ T ^ (c + 1) := fun s hs => (totalDegreeLeCard s fun η hη => r1 η (hs hη)).trans
    (ofIsomorphicEquiv h ((Finset.card_le_card hs).trans (cd.trans (pow_one T).ge)) le_rfl (by omega))
  obtain ⟨A, a1, a2⟩ := totalDegreeEqX i0 (e := T ^ (c + 1) + T ^ c) (mul_mem (aevalMemAdjoin_3 (fun l =>
    IntermediateField.subset_adjoin _ _ (mem_range_self l)) (∏ η ∈ C, r η)) (sMemIntermediateField fix
      (IsIntegral.sum _ fun η hη => (al _ m).sub (al η hη)).isAlgebraic fx)) fun O hO => by
    rw [Finset.mul_sum]
    refine O.valuation.map_sum_le fun η hη => ?_
    rw [← Finset.prod_erase_mul C r hη, map_mul (aeval specCommRingCat_9), mul_assoc, map_mul, pow_add]
    exact mul_le_mul' (aevalInProof_15 specCommRingCat_9 (dp _ (C.erase_subset η)) O hO) (addBound η hη O hO)
  obtain ⟨A', B', b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩ := valuationBound_5 N E Ω specCommRingCat_9 _ A _ (T ^ (c + 2)) i0
    (Finset.prod_ne_zero_iff.2 fun η hη => qNeZero (r2 η hη)) (a1.trans (singleEqMul h le_rfl le_rfl (by omega)))
    ((dp C subset_rfl).trans (powBoundInProof_11 h (by omega))) a2.symm fun g a b => fx g a (funext b)
  refine ⟨A', B', b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, fun η₁ hη => ?_⟩
  have z : ∀ x : Fin N → Ω, AlgebraicIndependentIntermediate x → colLeSpan AlgebraicClosureCarrier x = ⊥ := fun x k => (RingHom.injective_iff_ker_eq_bot _).1 k
  obtain ⟨τ, rfl⟩ := subgroupEquiv_2 ((z _ i0).trans (z _ (hC _ hη).1).symm)
  have := congrArg τ phiInProof
  rw [map_mul, show τ (∑ η ∈ C, (specCommRingCat_9 l - η l)) = _ from eq τ.toRingEquiv (fun c _ => τ.commutes c) hη] at this
  exact (congrArg (· * _) (aevalIdentity_27 τ.toAlgHom specCommRingCat_9 B')).trans (this.trans (aevalIdentity_27 τ.toAlgHom specCommRingCat_9 A').symm)
theorem valuationSubringInProof.mprInProof {O : ValuationSubring Ω} {r : Ω → AlgebraicClosureCarrier} (P : valuationSubringInProof O r) {J : Type} (s : Finset J) {u : Ω} {t : J → Ω} (h : u ∈ O)
    (k : ∀ j ∈ s, t j ∈ O) : r (∑ j ∈ s, (u - t j)) = ∑ j ∈ s, (r u - r (t j)) := by
  induction s using Finset.cons_induction with
  | empty => exact P.aevalIff
  | cons j s _ ih =>
    rw [Finset.forall_mem_cons] at k
    have := P.red.add _ (sub_mem h k.1) _ k.1
    rw [sub_add_cancel] at this
    rw [Finset.sum_cons, Finset.sum_cons, P.red.add _ (sub_mem h k.1) _ (sum_mem fun j m => sub_mem h (k.2 j m)), ih k.2,
      eq_sub_of_add_eq this.symm]
theorem fin (int : MvPolynomialTopCondition_49) (hq : NumberFieldCondition_11) (N : ℕ) : ∃ c : ℕ, ∀ E p₀ D θ (μ : CastMatrixCondition E p₀ D θ) (P T : ℕ) (I : Type) (cc : I → μ.X → AlgebraicClosureCarrier)
    (S : Set (BinaryPolynomialImpl N)) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω] (ξ specCommRingCat_9 : Fin N → Ω) (C : Finset (Fin N → Ω))
    (l : Fin N) (A B : colIdentityMemValuationSubring N) (Dg : subalgebraInProof_9 N) (H : ℝ), 2 ≤ T → TotalDegreeTopCondition S T → matrixCardIdentity S N → AlgebraicIndependentIntermediate ξ → specCommRingCat_9 ∈ C → C.card ≤ T → C.card ≤ P →
    C.card ≤ p₀ → C.card * (2 * H + 2) ≤ θ * P → polynomialInProof_3 (N := N) μ P cc → subringMvPolynomial_3 E A → subringMvPolynomial_3 E B → A.totalDegree ≤ T →
    (∀ a b, Dg a b → (∀ x, μ.τ x ∘ a = b) ∧ ∀ l, b l ∈ E) → BinaryPolynomialTotalDegreeCondition_2 ξ specCommRingCat_9 (T ^ c) Dg →
    (∀ η₁ ∈ C, aeval η₁ B * ∑ η ∈ C, (η₁ l - η l) = aeval η₁ A) → (∀ η ∈ C, AlgebraicIndependentIntermediate η ∧ subringInProof_3 S (Sum.elim ξ η) ∧
      mvPowerSeries_2 ξ η T fun a b => eval b B ≠ 0 ∧ ((∃ b₀, Dg a b₀) → computableGt_8 b ≤ H ∧
        ∀ i, μ.equivPerm_2 (cc i) (fun y => eval y A / eval y B) a b ≤ 1 / P ^ 7)) → A = 0 := by
  obtain ⟨c, int⟩ := int (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + 2, fun E p₀ D θ μ P T I cc S Ω _ _ _ ξ specCommRingCat_9 C l A B Dg H h d hvImpl i m c1 c2 c3Impl ofNatCond mulIdentity_5 smulVecMul isOpenInProof_35 dA dg g e hC =>
    by_contra fun n => ?_⟩
  have : ∀ η ∈ C, ∃ ρ : colIdentityMemValuationSubring N, ρ.totalDegree ≤ T ^ c ∧ aeval ξ ρ ≠ 0 ∧ ∀ O r, valuationSubringInProof O r → (∀ l, ξ l ∈ O) → eval (r ∘ ξ) ρ ≠ 0 →
      (∀ l, η l ∈ O) ∧ eval (r ∘ η) B ≠ 0 ∧ ((∃ b₀, Dg (r ∘ ξ) b₀) → computableGt_8 (r ∘ η) ≤ H ∧
        ∀ i, μ.equivPerm_2 (cc i) (fun y => eval y A / eval y B) (r ∘ ξ) (r ∘ η) ≤ 1 / P ^ 7) := fun η hη => by
    obtain ⟨-, o, q, q1Impl, q2Impl, q3Impl⟩ := hC η hη
    obtain ⟨ρ, r1, r2, addBound⟩ := int T S Ω _ Sum.inl q h d (hvImpl.topElim i o) (rangeInclusion_7 i (pderivGt ξ η) (hvImpl Ω ξ η i o)) q1Impl q2Impl
    refine ⟨ρ, r1, r2, fun O r P a b => ?_⟩
    obtain ⟨z1Impl, z2Impl⟩ := addBound O r P a b
    rw [Sum.comp_elim] at z2Impl
    exact ⟨fun l => z1Impl (.inr l), q3Impl _ _ (P.elimBound_7 a fun l => z1Impl (.inr l)) z2Impl⟩
  choose! ρ r1 r2 addBound using this
  obtain ⟨a, b, p, j, k⟩ := g (rename Sum.inl (∏ η ∈ C, ρ η) * rename Sum.inr A) ((totalDegree_mul _ _).trans (singleEqMul h
    ((totalDegree_rename_le _ _).trans ((totalDegreeLeCard C r1).trans (ofIsomorphicEquiv h (c1.trans (pow_one T).ge) le_rfl le_rfl)))
    ((totalDegree_rename_le _ _).trans (dA.trans (pow_one T).ge)) (by omega))) (by
      rw [map_mul, aeval_rename, aeval_rename, map_prod]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 r2) (mt (algebraicIndependent_iff.1 (hC _ m).1 A) n))
  obtain ⟨O, r, Q, z, e'⟩ := valuationSubringEqA j
  obtain rfl : r ∘ ξ = a := congrArg (· ∘ Sum.inl) e'
  obtain rfl : r ∘ specCommRingCat_9 = b := congrArg (· ∘ Sum.inr) e'
  rw [map_mul, eval_rename, eval_rename, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at k
  have y := fun η hη => addBound η hη O r Q (fun l => z (.inl l)) (k.1 η hη)
  have psImpl : ∀ η₁ ∈ C, eval (r ∘ η₁) A / eval (r ∘ η₁) B = ∑ η ∈ C, (r (η₁ l) - r (η l)) := fun η₁ hη => by
    rw [div_eq_iff (y _ hη).2.1, Q.ev (y _ hη).1, Q.ev (y _ hη).1, ← e _ hη, Q.red.mul _ (aevalMemAdjoin Q.pMemIdeal (y _ hη).1 B) _
      (sum_mem fun η a => sub_mem ((y _ hη).1 l) ((y η a).1 l)), Q.mprInProof C ((y _ hη).1 l) fun η a => (y η a).1 l, mul_comm]
  have hh : ∀ η ∈ C, affineHeightEqLogHeight (r (η l)) ≤ H := fun η a => ((hq.2.1 N _).2.1 l).trans ((y η a).2.2 ⟨_, p⟩).1
  obtain ⟨x, hx⟩ := mulIdentity_5 _ C (fun _ y => eval y A / eval y B) _ _ (fun η => r ∘ η) c2 (dg _ _ p).1 fun η a =>
    ⟨div_mem (evalMemE smulVecMul (dg _ _ p).2) (evalMemE isOpenInProof_35 (dg _ _ p).2), div_ne_zero k.2 (y _ m).2.1,
      ((congrArg affineHeightEqLogHeight (psImpl _ m)).trans_le (hq.2.2 _ C _ _ H (hh _ m) hh)).trans ofNatCond, ((y η a).2.2 ⟨_, p⟩).2⟩
  obtain ⟨η, a, b⟩ := (μ.sumLeMul x).finset_image_add_of_nonempty
    (fun η => eval (r ∘ η) A / eval (r ∘ η) B - eval (r ∘ specCommRingCat_9) A / eval (r ∘ specCommRingCat_9) B) ⟨_, m⟩
  refine (b.trans_lt (hx η a)).ne ?_
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl psImpl]
  simp [← Finset.mul_sum, μ.int x _ (Finset.card_pos.2 ⟨_, m⟩) c3Impl]
theorem powNeZero_17 {f : ℕ → FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N} {L W i t : ℕ} {U : ℝ} (s : mvPowerSeries_3 f L W U) (hi : i ≤ L)
    (pMemIdeal : ∀ j < L, ∀ l, subringMvPolynomial_3 E ((f j).F l)) {ψ} {B : colIdentityMemValuationSubring N} (h : ExpExpSymCondition E (W ^ t) ψ B) {b : Fin N → AlgebraicClosureCarrier} (o : SubringLamCondition f 0 i b)
    (n : eval (fixedFieldMemIcc f 0 b i) B ≠ 0) : ∃ B', ExpExpSymCondition E (W ^ (t + 3 * i + 1)) (fun y => ψ (fixedFieldMemIcc f 0 y i)) B' ∧ B' ≠ 0 := by
  obtain ⟨A, a1, a2, a3, a4Impl, ackBound_2⟩ := h
  obtain ⟨p, p1, p2, p3Impl⟩ := denNeAeval_2 (valuationBound_10 f 0 i) A a3
  obtain ⟨q, q1Impl, q2Impl, q3Impl⟩ := denNeAeval_2 (valuationBound_10 f 0 i) B a4Impl
  have v : ∀ j < i, ∀ l, subringMvPolynomial_3 E ((f (0 + j)).F l) := fun j _ => pMemIdeal _ (by omega)
  have d : ∀ p : colIdentityMemValuationSubring N, p.totalDegree ≤ W ^ t * (valuationBound_10 f 0 i).d → (p * derivationMvPolynomial f 0 i).totalDegree ≤ W ^ (t + 3 * i + 1) := fun p k =>
    (totalDegree_mul _ _).trans (singleEqMul s.two (k.trans (ofIsomorphicEquiv s.two le_rfl (s.powLeValuationBound (by omega)).2 le_rfl))
      (s.totalDegreeLePow_2 (by omega)) (by omega))
  refine ⟨q * derivationMvPolynomial f 0 i, ⟨p * derivationMvPolynomial f 0 i, (subringMvPolynomial_6 E _).mul_mem (p2 E a1 (valuationBound_79 v)) (prodMemBindExacts v),
    (subringMvPolynomial_6 E _).mul_mem (q2Impl E a2 (valuationBound_79 v)) (prodMemBindExacts v), d p p1, d q q1Impl, fun y k => ?_⟩,
    mul_ne_zero (qNeZero ((q3Impl _ b o.valuationBound_10.1).trans_ne (mul_ne_zero (pow_ne_zero _ o.valuationBound_10.1) (o.valuationBound_10.2 ▸ n)))) (qNeZero (aevalIff_35.1 o))⟩
  rw [map_mul, mul_ne_zero_iff] at k
  have o := (aevalIff_35.2 k.2).valuationBound_10
  have e1 : eval y p = _ * eval _ A := p3Impl _ y o.1
  have e2 : eval y q = _ * eval _ B := q3Impl _ y o.1
  rw [map_mul, map_mul, mul_div_mul_right _ _ k.2, e1, e2, mul_div_mul_left _ _ (pow_ne_zero _ o.1), o.2]
  exact ackBound_2 _ (o.2 ▸ right_ne_zero_of_mul (e2 ▸ k.1))

end ProjectiveDynamics.K
