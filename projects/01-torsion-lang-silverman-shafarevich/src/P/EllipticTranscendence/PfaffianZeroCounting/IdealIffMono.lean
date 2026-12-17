import Mathlib
import P.SiegelModularVarieties.ThetaSeriesAnalysis.ExtFderiv
import P.EllipticTranscendence.PfaffianZeroCounting.ComplIsComplStepRevData
import P.EllipticTranscendence.PfaffianZeroCounting.HasFDerivAtApplyContDiffOn
import P.EllipticTranscendence.PfaffianZeroCounting.SzpiroCount

set_option autoImplicit false

namespace SiegelOptimalBounds.BallEvalCondition_2

open ModularRelationBounds.K ModularRelationBounds.K.FderivProdMkDivImTheory ModularRelationBounds.K.ContDiffFstContinuousInvFunTheory ModularRelationBounds.K.OfIsUnitDetFinrankEqOneIffTheory ModularRelationBounds.K.CompContDiffOnImCLMTheory ModularRelationBounds.K.SqLtOneIffAbsLtOneCompContDiffOnTheory Set Module Function
open MaxSynthPendingDepthDifferentiableTheory (submoduleInProof_4 W pull pderivEqTotalDegree subringInProof_5 SubringPullCondition_3 MvPolynomialReflMoveIntegerCases)

variable {I κ : Type} {n d : ℕ} {L : List (submoduleInProof_4 I)}

theorem pullIff_3 {e : Fin n × I ↪ κ} {f : submoduleInProof_4 κ} : f ∈ isRelPrimeBind e L ↔ ∃ i, ∃ h ∈ L, pull (fun j => e (i, j)) h = f := by
  simp [isRelPrimeBind]

theorem addSubmonoidGt_5 (e : Fin n × I ↪ κ) (i : Fin n) {f : submoduleInProof_4 I} (h : f ∈ W L ^ d) :
    addSubmonoidInProof (idealInProof_7 (isRelPrimeBind e L)) d fun x => f (x ∘ fun j => e (i, j)) :=
  addSubmonoidGt (C := idealInProof_7 L) (D := idealInProof_7 (isRelPrimeBind e L)) _ (fun _ _ => trivial) (by
    rintro _ (⟨j, rfl⟩ | u)
    exacts [Or.inl ⟨e (i, j), rfl⟩, Or.inr (pullIff_3.2 ⟨i, _, u, rfl⟩)]) (addSubmonoidIdeal d f h)

theorem lieSub_3 {L' : List (submoduleInProof_4 I)} (h : ∀ u ∈ L, u ∈ L') {f : submoduleInProof_4 I} (hf : f ∈ W L ^ d) : f ∈ W L' ^ d :=
  fMemPow (polynomialLePow (C := idealInProof_7 L) (C' := idealInProof_7 L') subset_rfl (union_subset_union_right _ h) (addSubmonoidIdeal d f hf))

theorem idealIff_5 {f : submoduleExt I} : StdElimCondition L d f ↔ AddSubmonoidNormedAddCommGroup (idealInProof_7 L) d f :=
  ⟨fun h => (addSubmonoidIff d f).2 ⟨addSubmonoidIdeal d _ h.1, addSubmonoidIdeal d _ h.2⟩,
    fun h => ((addSubmonoidIff d f).1 h).imp fMemPow fMemPow⟩

theorem idealGt_2 (e : Fin n × I ↪ κ) (i : Fin n) {f : submoduleExt I} (h : StdElimCondition L d f) :
    AddSubmonoidNormedAddCommGroup (idealInProof_7 (isRelPrimeBind e L)) d fun x => f (x ∘ fun j => e (i, j)) := (addSubmonoidIff d _).2 ⟨addSubmonoidGt_5 e i h.1, addSubmonoidGt_5 e i h.2⟩

variable [Fintype I] [Fintype κ]

theorem addSubmonoidIdeal_2 (L : List (submoduleInProof_4 κ)) (l : (κ → ℝ) →L[ℝ] ℝ) : addSubmonoidInProof (idealInProof_7 L) 1 l :=
  toLinearMapPiApplyEqSumUniv (C := idealInProof_7 L) (F := id) (fun i => .gen (Or.inl ⟨i, rfl⟩)) l

theorem smoothIdeal {L : List (submoduleInProof_4 κ)} (h : ∀ f ∈ L, subringInProof_5 f) : SmoothImpl (idealInProof_7 L) := ⟨isOpen_univ, by
  rintro g (⟨i, rfl⟩ | hg)
  exacts [(contDiff_apply ℝ ℝ i).contDiffOn, (h g hg 1).contDiffOn]⟩

theorem subringInProof_202 (e : Fin n × I ↪ κ) (h : ∀ f ∈ L, subringInProof_5 f) : ∀ f ∈ isRelPrimeBind e L, subringInProof_5 f := fun f hf k => by
  obtain ⟨i, g, hg, rfl⟩ := pullIff_3.1 hf
  exact (h g hg k).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)

theorem hasFDerivAtGtContinuousLinearMap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (I → ℝ) → V} (h : ContDiff ℝ 1 f) (ε : I → κ)
    (x ζ : κ → ℝ) : fderiv ℝ (fun x => f (x ∘ ε)) x ζ = fderiv ℝ f (x ∘ ε) (ζ ∘ ε) := by
  rw [HasFDerivAt.fderiv (f := fun x => f (x ∘ ε)) ((h.differentiable one_ne_zero _).hasFDerivAt.comp x
    (ContinuousLinearMap.pi fun j => (.proj (ε j) : (κ → ℝ) →L[ℝ] ℝ)).hasFDerivAt)]
  rfl

variable [DecidableEq I] [DecidableEq κ]

theorem singleIdentity_85 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : (I → ℝ) →L[ℝ] V) (η : I → ℝ) :
    l η = ∑ k, η k • l (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' η]
  simp only [map_sum, map_smul]

theorem subringPullIff (e : Fin n × I ↪ κ) (h : SubringPullCondition_3 d L) : SubringPullCondition_3 d (isRelPrimeBind e L) := fun f hf =>
  ⟨subringInProof_202 e (fun g hg => (h g hg).1) f hf, fun j => by
    obtain ⟨i, g, hg, rfl⟩ := pullIff_3.1 hf
    exact fMemPow (.congr (fun x _ => (hasFDerivAtGtContinuousLinearMap ((h g hg).1 1) _ x _).trans (singleIdentity_85 _ _))
      (coeffIdentity_14 Finset.univ fun k => addSubmonoidGtMul (addSubmonoidGt_5 e i ((h g hg).2 k)) _))⟩

theorem idealGtContinuousLinearMap (h : SubringPullCondition_3 d L) (h2 : 2 ≤ d) : SmoothSmoothBijContDiffOnData (idealInProof_7 L) d fun _ => ContinuousLinearMap.id ℝ _ := by
  refine ⟨smoothIdeal fun g hg => (h g hg).1, fun _ _ => bijective_id, ?_, ?_, fun x _ ζ u => ?_⟩
  · rintro _ (⟨i, rfl⟩ | hg) e
    · exact .congr (fun x _ => by rw [(hasFDerivAt_apply i x).fderiv]; rfl) (.mono d.zero_le (.const (e i)))
    · exact .congr (fun x _ => singleIdentity_85 _ e) (coeffIdentity_14 Finset.univ fun k => addSubmonoidGtMul (addSubmonoidIdeal d _ ((h _ hg).2 k)) _)
  · obtain ⟨ρ, a, b⟩ := (continuousLinearMapGt_2 (Y := I → ℝ) h2).mvPolynomialIffAeval
    obtain ⟨f, u, v⟩ := addSubmonoidIdentity (C := idealInProof_7 L) id 1 (by rintro _ ⟨l, rfl⟩; exact ⟨l, addSubmonoidIdeal_2 L l, fun _ _ => rfl⟩) a
    exact ⟨ρ, .congr v (one_mul d ▸ u), b⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 u
    exact ⟨_, Or.inl ⟨i, rfl⟩, by rw [(hasFDerivAt_apply i x).fderiv]; exact hi⟩

omit [DecidableEq κ] in
theorem injectiveIff {L : List (submoduleInProof_4 κ)} (hL : SmoothImpl (idealInProof_7 L)) {H : κ → submoduleInProof_4 κ} (h : ∀ i, addSubmonoidInProof (idealInProof_7 L) d (H i)) (p : κ → ℝ) :
    MaxSynthPendingDepthDifferentiableTheory.CoeffEvalCondition H p ↔ Injective (fderiv ℝ (fun x i => H i x) p) := by
  rw [fderiv_pi fun i => differentiableAtInProof_2 hL (h i) (mem_univ p), injective_iff_map_eq_zero]
  exact forall_congr' fun ζ => imp_congr_left funext_iff.symm

theorem idealGtMax {c b S : ℕ} (h : SubmoduleCardCondition_3 L c b) (hL : ∀ f ∈ L, subringInProof_5 f) (e : Fin n × I ↪ κ) (h1 : b ≤ S) (h2 : n ≤ S) :
    NormedAddCommGroupNormedSpace_4 (idealInProof_7 (isRelPrimeBind e L)) fun M => MaxSynthPendingDepthDifferentiableTheory.iteratedTower c (max M S) := by
  intro M V _ _ _ hM
  let g := (Module.finBasis ℝ V).equivFunL
  let φ := ((ContinuousLinearEquiv.refl ℝ (κ → ℝ)).prodCongr g).trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ κ (Fin (finrank ℝ V)) fun _ => ℝ).symm
  have smImpl := smoothIdeal (subringInProof_202 (e.trans (Embedding.inl (β := Fin (finrank ℝ V)))) hL)
  refine hFMulIdentity φ 1 M _ smImpl (isOpen_univ.prod isOpen_univ) (fun _ _ => trivial) φ.injective.injOn
    (fun y _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact φ.bijective⟩) ?_ fun V' _ _ _ F hF Z hZImpl => ?_
  · rintro _ (⟨_, ⟨i, rfl⟩ | u, rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨_, .gen (Or.inl ⟨.inl i, rfl⟩), fun _ _ => rfl⟩
    · obtain ⟨i, f, hf, rfl⟩ := pullIff_3.1 u
      exact ⟨_, .gen (Or.inr (pullIff_3.2 ⟨i, f, hf, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, addSubmonoidIdeal_2 _ ((l.comp (.snd ℝ _ _)).comp φ.symm.toContinuousLinearMap), fun y _ =>
        congrArg (fun p : _ × V => l p.2) (φ.symm_apply_apply y).symm⟩
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact Nat.zero_le _
  obtain ⟨u⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap (hZImpl z hz).2.2).finrank_eq.symm
  have pu := fun i => hF ((ContinuousLinearMap.proj (φ := fun _ => ℝ) i).comp u.toContinuousLinearMap)
  refine h _ n _ (max M S) (fun i x => u (F x) i) Z (le_max_of_le_right h1) (le_max_of_le_left (by simpa using hM))
    (le_max_of_le_right h2) (fun i => fMemPow ((pu i).mono (by omega))) fun p hp =>
      ⟨fun i => by rw [(hZImpl p hp).2.1, map_zero]; rfl, (injectiveIff smImpl pu p).2 ?_⟩
  show Injective (fderiv ℝ (u ∘ F) p)
  rw [u.comp_fderiv]
  exact u.injective.comp (hZImpl p hp).2.2.1

theorem ackBound_9 {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : MaxSynthPendingDepthDifferentiableTheory.iteratedTower a x ≤ MaxSynthPendingDepthDifferentiableTheory.iteratedTower b y := (MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.2.2 a b x y).2.1 h h'
theorem addIdentity_15 (a b x : ℕ) : MaxSynthPendingDepthDifferentiableTheory.iteratedTower a (MaxSynthPendingDepthDifferentiableTheory.iteratedTower b x) = MaxSynthPendingDepthDifferentiableTheory.iteratedTower (a + b) x := (MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.2.2 a b x x).1
theorem primrecGtPair {x : ℕ} (h : 16 ≤ x) : x ^ 4 ≤ 2 ^ x := (MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.2.2 0 0 x x).2.2 h

theorem flatMapPull : SubmoduleSubmoduleExtCondition_2 := by
  intro I _ _ L b hb hl hL κ _ _ n e S H P h1 h2 h3 hH hP
  have a := primrecGtPair (hb.trans h1)
  have c : ∀ T : List (Fin n), MvPolynomialReflMoveIntegerCases b (T.flatMap fun i => L.map (pull fun j => e (i, j))) := fun T => by
    induction T with
    | nil => trivial
    | cons i T ih => exact ((MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.1 κ _ b 0).2.2.2.2.2.2.1
        (((MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.1 I L b 0).2.2.2.2.2.2.1 hL).2.2.2 κ _)).2.2.1 _ ih
  have l : (isRelPrimeBind e L).length ≤ S * S := by simpa [isRelPrimeBind] using Nat.mul_le_mul h3 (hl.trans h1)
  have s : S * S + S ≤ S ^ 4 := by nlinarith [show S ^ 4 = S * S * (S * S) by ring, show 16 * 16 ≤ S * S by nlinarith]
  exact (MaxSynthPendingDepthDifferentiableTheory.ArithmeticCondition_6.pfaffianZeroCountBounds.1 κ (2 ^ S) (isRelPrimeBind e L) H P ⟨by omega, by omega, ((MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.1 κ _ b 0).2.2.2.2.2.2.1 (c _)).2.1 _
    (by omega)⟩ (fun i => monotoneInProof_12 _ (by omega) (hH i)) hP).trans_eq (addIdentity_15 3 1 S)

theorem cardEquiv : SubringNumberFieldCondition := by
  intro I _ _ L c b hb hc hL h
  refine ⟨⟨fun {κ} _ _ S L₁ => b ≤ S ∧ Fintype.card κ ≤ S ∧ ∃ n ≤ S, ∃ e : Fin n × I ↪ κ, ∀ f, f ∈ L₁ ↔ f ∈ isRelPrimeBind e L,
    hc, ?_⟩, fun κ _ _ e S h1 h2 => ⟨h1, h2, 1, by omega, (Equiv.uniqueProd I (Fin 1)).toEmbedding.trans e,
      fun f => by simp [pullIff_3]⟩⟩
  rintro κ _ _ S L₁ ⟨h1, h2, n, h3, e, he⟩
  refine ⟨by omega, h2, fun f hf => (subringPullIff e hL f ((he f).1 hf)).imp_right fun u j =>
    monotoneInProof_12 _ h1 (lieSub_3 (fun g hg => (he g).2 hg) (u j)), fun S' u => ⟨by omega, by omega, n, by omega, e, he⟩,
    ⟨by omega, by simp only [Fintype.card_option, Fintype.card_sum]; omega, n + n, by omega,
      (((finSumFinEquiv.symm.prodCongr (Equiv.refl I)).trans (Equiv.sumProdDistrib _ _ _)).toEmbedding.trans
        (e.sumMap e)).trans Embedding.some, fun f => ?_⟩,
    fun H P hH => h κ n e S H P h1 h2 h3 fun i => lieSub_3 (fun g hg => (he g).1 hg) (hH i)⟩
  simp only [List.mem_append, List.mem_map, he, pullIff_3]
  rw [finSumFinEquiv.surjective.exists, Sum.exists]
  simp only [Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply]
  exact or_congr ⟨fun ⟨_, ⟨i, g, u, v⟩, w⟩ => ⟨i, g, u, w ▸ v ▸ rfl⟩, fun ⟨i, g, u, w⟩ => ⟨_, ⟨i, g, u, rfl⟩, w⟩⟩
    ⟨fun ⟨_, ⟨i, g, u, v⟩, w⟩ => ⟨i, g, u, w ▸ v ▸ rfl⟩, fun ⟨i, g, u, w⟩ => ⟨_, ⟨i, g, u, rfl⟩, w⟩⟩

theorem hasFDerivAtFderivGt (l : ℂ →L[ℝ] ℝ) {f : submoduleExt I} (h : ContDiffSubmoduleExtCondition f) (j : I) : pderivEqTotalDegree j (fun x => l (f x)) = fun x => l (submoduleExt_4 j f x) :=
  funext fun x => by
    rw [pderivEqTotalDegree, HasFDerivAt.fderiv (f := fun x => l (f x))
      (l.hasFDerivAt.comp x ((h 1).differentiable (by simp) x).hasFDerivAt)]; rfl

theorem idealIffMono : SubmoduleSubmoduleExtCondition := by
  intro I _ _ L D D' f f'
  have coeffEqSupport : ∀ (d : ℕ) (z : ℂ), StdElimCondition L d fun _ => z := fun d z => idealIff_5.2 fun l => .mono d.zero_le (.const _)
  have mono : ∀ {d d' g}, StdElimCondition L d g → d ≤ d' → StdElimCondition L d' g := fun h u => h.imp (monotoneInProof_12 L u) (monotoneInProof_12 L u)
  have add : ∀ {d g g'}, StdElimCondition L d g → StdElimCondition L d g' → StdElimCondition L d (g + g') := fun h u => ⟨add_mem h.1 u.1, add_mem h.2 u.2⟩
  have mul : ∀ {d d' g g'}, StdElimCondition L d g → StdElimCondition L d' g' → StdElimCondition L (d + d') (g * g') := fun h u =>
    idealIff_5.2 ((submoduleMatrix_46 _ _).2.2.2.2.2.2 _ _ _ _ (idealIff_5.1 h) (idealIff_5.1 u))
  refine ⟨coeffEqSupport D, fun u hu => ⟨hu, zero_mem _⟩, fun h => ⟨mono h, add h, mul h, ?_, fun L' u => h.imp (lieSub_3 u) (lieSub_3 u),
    fun α hα => ?_⟩, fun ν F P hF hP => ?_, fun ν _ F => ?_⟩
  · rw [two_mul, pow_add, funext fun x => Complex.sq_norm (f x)]
    exact add_mem (Submodule.mul_mem_mul h.1 h.1) (Submodule.mul_mem_mul h.2 h.2)
  · have a := ((MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.1 I L α D).2.2.2.2.2.2.2 hα).1
    have s : ContDiffSubmoduleExtCondition f := fun k => Complex.equivRealProdCLM.comp_contDiff_iff.1 (((a _ h.1).1 k).prodMk ((a _ h.2).1 k))
    exact ⟨s, fun j => ⟨hasFDerivAtFderivGt Complex.reCLM s j ▸ (a _ h.1).2 j, hasFDerivAtFderivGt Complex.imCLM s j ▸ (a _ h.2).2 j⟩⟩
  · classical
    have finrankEqSubmodule : ∀ a k, StdElimCondition L (k * D) (F a ^ k) := fun a k => by
      induction k with
      | zero => exact coeffEqSupport _ 1
      | succ k ih => rw [pow_succ, add_one_mul]; exact mul ih (hF a)
    have pr : ∀ (s : Finset ν) (m : ν →₀ ℕ), StdElimCondition L ((∑ a ∈ s, m a) * D) (∏ a ∈ s, F a ^ m a) := fun s m => by
      induction s using Finset.induction_on with
      | empty => exact coeffEqSupport _ 1
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, add_mul]; exact mul (finrankEqSubmodule a _) ih
    rw [show (fun x => MvPolynomial.eval (fun a => F a x) P) = ∑ m ∈ P.support, (fun _ => P.coeff m) *
      ∏ a ∈ m.support, F a ^ m a from funext fun x => by simp [MvPolynomial.eval_eq]]
    exact Finset.sum_induction _ _ (fun _ _ => add) (coeffEqSupport _ 0) fun m hm => mono (mul (coeffEqSupport 0 _) (pr _ m))
      ((zero_add _).le.trans (Nat.mul_le_mul_right D ((MvPolynomial.le_totalDegree hm).trans hP)))
  obtain ⟨L', hL⟩ : ∃ L' : List (submoduleInProof_4 I), ∀ g, g ∈ L' ↔ g ∈ L ∨ ∃ a, g = (fun x => (F a x).re) ∨ g = fun x => (F a x).im :=
    ⟨L ++ Finset.univ.toList.flatMap fun a => [fun x => (F a x).re, fun x => (F a x).im], fun g => by simp⟩
  have sub := fun u (h : u ∈ L) => (hL u).2 (Or.inl h)
  refine ⟨L', fun g => (hL g).1, sub, fun a => ⟨fMemPow (.gen (Or.inr ((hL _).2 (Or.inr ⟨a, Or.inl rfl⟩)))),
    fMemPow (.gen (Or.inr ((hL _).2 (Or.inr ⟨a, Or.inr rfl⟩))))⟩, fun h hF g hg => ?_⟩
  rcases (hL g).1 hg with u | ⟨a, rfl | rfl⟩
  · exact (h g u).imp_right fun v j => lieSub_3 sub (v j)
  · exact ⟨fun k => Complex.reCLM.contDiff.comp ((hF a).1 k), fun j => (hasFDerivAtFderivGt Complex.reCLM (hF a).1 j).symm ▸ ((hF a).2 j).1⟩
  · exact ⟨fun k => Complex.imCLM.contDiff.comp ((hF a).1 k), fun j => (hasFDerivAtFderivGt Complex.imCLM (hF a).1 j).symm ▸ ((hF a).2 j).2⟩

end SiegelOptimalBounds.BallEvalCondition_2
