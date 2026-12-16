module
public import P.Framework.GaussianModels.StepRankIntegrals.ApproxDivLeDivRight
public import P.Framework.GaussianModels.StepRankIntegrals.IoiIicInterIoi

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace ArithmeticProofFramework.ClassDefReducibilityWarnTheory
open PartitionPath ContinuousDifferentiableCondition
set_option warn.classDefReducibility false

section General
variable {N N' : Type} [CoordinateAlphabet N] [DecidableEq N] [CoordinateAlphabet N'] [DecidableEq N'] {I : Finset N}
  {J : Finset N'} {x : PartitionPath N} {A A' : SampleSpace N' → SampleSpace N}

def setoidComap (A : SampleSpace N' → SampleSpace N) (x : PartitionPath N) : PartitionPath N' := aevalEqRange fun t => Setoid.comap A (x t)

omit [DecidableEq N] [DecidableEq N'] in
theorem monotoneSetoid (A : SampleSpace N' → SampleSpace N) : Monotone (Setoid.comap A : SamplePartition N → SamplePartition N') :=
  fun _ _ h _ _ hab => h hab

private theorem valuationBoundIff_7 {M : Type} [CoordinateAlphabet M] {K : Finset M} {u v : SampleSpace M} :
    coordinatePartition K u v ↔ (fun n : K => u n) = fun n : K => v n := Iff.rfl

omit [DecidableEq N] [DecidableEq N'] in
private theorem setoidEqTop (A : SampleSpace N' → SampleSpace N) : Setoid.comap A (⊤ : SamplePartition N) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => trivial

omit [DecidableEq N] [DecidableEq N'] in
private theorem setoidComapEqSetoid {t : ℝ} (ht : 0 < t) : setoidComap A x t = Setoid.comap A (x t) :=
  iteEqRightNotGeEq _ ht

omit [DecidableEq N] in
theorem setoidComap_3 (h : x.IsFiltrationOn I) (hA : coordinatePartition J ≤ Setoid.comap A (coordinatePartition I)) :
    (setoidComap A x).IsNonnegativeFiltration ∧ (setoidComap A x).IsFiltrationOn J :=
  negIteEqLeft ((monotoneSetoid A).comp h.mono)
    ((h.finite.image _).subset (Set.range_comp (Setoid.comap A) x).le)
    (fun t => (h.left t).imp fun _ ⟨hε, hs⟩ =>
      ⟨hε, fun s hs' => congrArg (Setoid.comap A) (hs s hs')⟩)
    (h.high.imp fun _ ht => (congrArg _ ht).trans (setoidEqTop A))
    fun t ht => hA.trans (monotoneSetoid A (h.pos t ht))

theorem restrictEqA (I : Finset N) (b : (n : I) → Fin (CoordinateAlphabet.size (n : N))) :
    (fun n : I => extendByZero I b n) = b := by
  funext n
  simp [extendByZero]

theorem valuationBoundIff_4 {ω : SampleSpace N} {b : (n : I) → Fin (CoordinateAlphabet.size (n : N))} :
    coordinatePartition I ω (extendByZero I b) ↔ (fun n : I => ω n) = b := by
  rw [valuationBoundIff_7, restrictEqA]

theorem valuationBoundGt (I : Finset N) (ω : SampleSpace N) : coordinatePartition I ω (extendByZero I fun n => ω n) :=
  valuationBoundIff_4.2 rfl

omit [DecidableEq N] in
theorem setoidEqQuotient_2 (J : Finset N') (A : SampleSpace N' → SampleSpace N) (Y : SamplePartition N) :
    partitionEntropy J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (extendByZero J a)) :=
  (sizeGtQuotient J _).trans (leAntisymmUnfoldEq fun _ _ => by
    simp only [Quotient.eq]
    rfl)

omit [DecidableEq N] in
theorem setoidEqQuotient (J : Finset N') (A A' : SampleSpace N' → SampleSpace N) (Y : SamplePartition N) :
    partitionEntropy J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - partitionEntropy J (Setoid.comap A' Y) =
      negMulLogInProof_2 (fun a => Quotient.mk Y (A (extendByZero J a))) fun a => Quotient.mk Y (A' (extendByZero J a)) := by
  rw [setoidEqQuotient_2 J A' Y, sizeGtQuotient, negMulLogInProof_2]
  congr 1
  exact leAntisymmUnfoldEq fun _ _ => by
    simp only [Prod.ext_iff, Quotient.eq]
    rfl

theorem sizeLeCompletionIdentity (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : SampleSpace N' → SampleSpace N) (Y : SamplePartition N), Y.IsSupportedOn I → sizeInProof_3 J (fun ω => ¬ coordinatePartition I (A ω) (A' ω)) ≤ δ →
      completionIdentity J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hF⟩ := existsContContinuous (Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : N))))
    (pow_pos (half_pos hε) 2)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have key : ∀ B B' : SampleSpace N' → SampleSpace N, sizeInProof_3 J (fun ω => ¬ coordinatePartition I (B ω) (B' ω)) ≤ δ →
      √(partitionEntropy J (Setoid.comap B Y ⊓ Setoid.comap B' Y) - partitionEntropy J (Setoid.comap B' Y)) ≤ ε / 2 := by
    intro B B' hB
    rw [setoidEqQuotient, Real.sqrt_le_left (half_pos hε).le]
    exact (hF _ _ (Finset.univ.image fun b => Quotient.mk Y (extendByZero I b))
      (Finset.card_image_le.trans_eq Finset.card_univ)
      (fun a => Finset.mem_image.2 ⟨fun n : I => B (extendByZero J a) n, Finset.mem_univ _,
        (Quotient.sound (hY (valuationBoundGt I _))).symm⟩)
      ((measureRealMonoSubmoduleLe fun _ h hf => h (Quotient.sound (hY hf))).trans hB))
  have h2 := key A' A ((propextSubmoduleEq fun _ => not_congr ⟨(coordinatePartition I).symm, (coordinatePartition I).symm⟩).trans_le hp)
  rw [inf_comm] at h2
  unfold completionIdentity
  linarith [key A A' hp]

theorem distBound_82 (m : GaussianSeedModel N') (h : x.IsFiltrationOn I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J : Finset N') (A A' : SampleSpace N' → SampleSpace N),
      coordinatePartition J ≤ Setoid.comap A (coordinatePartition I) → coordinatePartition J ≤ Setoid.comap A' (coordinatePartition I) →
      sizeInProof_3 J (fun ω => ¬ coordinatePartition I (A ω) (A' ω)) ≤ δ →
      dist (m.F (setoidComap A x)) (m.F (setoidComap A' x)) ≤ ε := by
  obtain ⟨t₀, ht₀⟩ := h.high
  have hT : (0 : ℝ) < max t₀ 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, hg⟩ := sizeLeCompletionIdentity (N' := N') I (div_pos hε hT)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  obtain ⟨c, o⟩ := setoidComap_3 h hA
  obtain ⟨c', o'⟩ := setoidComap_3 h hA'
  refine (distLeMul_28 m (T := max t₀ 1) (ε := ε / max t₀ 1) c c' o o' hT.le (fun t ht => ?_)
    fun t ht => ?_).trans_eq (by field_simp)
  · simp only [setoidComapEqSetoid (hT.trans ht), setoidEqTop,
      top_unique (ht₀.symm.trans_le (h.mono ((le_max_left _ _).trans ht.le)))]
  · simp only [setoidComapEqSetoid ht]
    exact hg J A A' (x t) (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem setoidComapIdentity (A : SampleSpace N' → SampleSpace N) (g : Equiv.Perm (SampleSpace N')) (x : PartitionPath N) :
    (setoidComap A x).move g = setoidComap (A ∘ g.symm) x := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [PartitionPath.move, setoidComap, aevalEqRange, ite_eq_left ht]
    exact eq_bot_iff.2 fun a b h => g.symm.injective h
  · simp only [PartitionPath.move, setoidComap, aevalEqRange, ite_eq_right ht]
    rfl

theorem setoidComap_2 (J : Finset N') (A : SampleSpace N' → SampleSpace N) {Y : SamplePartition N} (hY : Y.IsSupportedOn I) :
    partitionEntropy J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : N)))) := by
  rw [setoidEqQuotient_2]
  exact (leAntisymmLe (Z := fun a => fun n : I => A (extendByZero J a) n)
    fun a a' h => Quotient.sound (hY h)).trans (logBound_3 _)

theorem valuationBoundEqIoc (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) {x' : PartitionPath N} (hx' : x'.IsNonnegativeFiltration) (h' : x'.IsFiltrationOn I)
    {L : ℝ} (hL : ∀ t, 0 < t → partitionEntropy I (x t) ≤ L) :
    entropyProfilePairing I x x' = ∫ r in Set.Ioc 0 L, sSup (aevalEqZero_3 I x r) * sSup (aevalEqZero_3 I x' r) := by
  have off : ∀ M, ∀ r ∈ Set.Ioc 0 M \ Set.Ioc 0 (min L (partitionEntropy I (coordinatePartition I))),
      sSup (aevalEqZero_3 I x r) * sSup (aevalEqZero_3 I x' r) = 0 := fun M r hr => by
    rw [Set.eq_empty_of_forall_notMem (s := aevalEqZero_3 I x r) fun t ⟨ht, hrtImpl⟩ => hr.2 ⟨hr.1.1,
      le_min (hrtImpl.trans (hL t ht)) (hrtImpl.trans (quotientSoundLe I (h.pos t ht)))⟩, Real.sSup_empty, zero_mul]
  rw [entropyProfilePairing, intervalIntegral.integral_of_le (valueNonneg_43 _ _)]
  calc _ = ∫ r in Set.Ioc 0 (partitionEntropy I (coordinatePartition I)), sSup (aevalEqZero_3 I x r) * sSup (aevalEqZero_3 I x' r) :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr => by
          simp only [submoduleIdentity_20 hx h hr.1, submoduleIdentity_20 hx' h' hr.1]
    _ = _ := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right (min_le_right _ _)) (off _),
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right (min_le_left _ _)) (off _)]

theorem antitoneOnGtSSup (h : x.IsFiltrationOn I) :
    AntitoneOn (fun r => sSup (aevalEqZero_3 I x r)) (Set.Ioi 0) := by
  intro r hr r' _ hrr'
  dsimp only
  rcases (aevalEqZero_3 I x r').eq_empty_or_nonempty with e | e
  · rw [e, Real.sSup_empty]
    exact sSupNonneg r
  · exact csSup_le_csSup (bddAboveInProof h hr) e fun t ht => ⟨ht.1, hrr'.trans ht.2⟩

theorem sSupLeT (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (aevalEqZero_3 I x r) ≤ T :=
  Real.sSup_le (fun _ ht => tBound_6 h hT hr ht) h₀

private def equivPerm_22 (J : Finset N') (e : Equiv.Perm ((n : J) → Fin (CoordinateAlphabet.size (n : N')))) :
    Equiv.Perm (SampleSpace N') where
  toFun ω n := if hn : n ∈ J then e (fun m : J => ω m) ⟨n, hn⟩ else ω n
  invFun ω n := if hn : n ∈ J then e.symm (fun m : J => ω m) ⟨n, hn⟩ else ω n
  left_inv ω := funext fun n => by by_cases hn : n ∈ J <;> simp [hn]
  right_inv ω := funext fun n => by by_cases hn : n ∈ J <;> simp [hn]

private theorem equivPermIdentity_53 (e : Equiv.Perm ((n : J) → Fin (CoordinateAlphabet.size (n : N'))))
    (ω : SampleSpace N') :
    (fun m : J => equivPerm_22 J e ω m) = e fun m : J => ω m := funext fun m => dite_eq_left m.2

theorem sizeIdentity_11 (A : SampleSpace N' → SampleSpace N) (hA' : coordinatePartition J ≤ Setoid.comap A' (coordinatePartition I)) :
    ∃ h, Renaming h J ∧ sizeInProof_3 J (fun ω => ¬ coordinatePartition I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (CoordinateAlphabet.size (n : N)),
        |degreeOfEqMinpoly (fun a => (fun n : I => A (extendByZero J a) n) = b) -
          degreeOfEqMinpoly fun a => (fun n : I => A' (extendByZero J a) n) = b| := by
  obtain ⟨e, he⟩ := sumIdentity_118 (fun a => fun n : I => A (extendByZero J a) n)
    fun a => fun n : I => A' (extendByZero J a) n
  refine ⟨equivPerm_22 J e.symm, ⟨fun ω => ElimCondition.iffElimCondition.2 fun n hn => dite_eq_right hn, fun ω ω' hω =>
    valuationBoundIff_7.2 (by rw [equivPermIdentity_53, equivPermIdentity_53, valuationBoundIff_7.1 hω])⟩,
    (propextSubmoduleEq fun a => ?_).trans_le he⟩
  have h1 : coordinatePartition I (A' ((equivPerm_22 J e.symm).symm (extendByZero J a))) (A' (extendByZero J (e a))) :=
    hA' (valuationBoundIff_4.2 ((equivPermIdentity_53 e _).trans (congrArg e (restrictEqA J a))))
  dsimp only
  rw [valuationBoundIff_7, valuationBoundIff_7.1 h1, eq_comm]

private theorem iffKeySizeCarrier {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (u : SampleSpace N)
    (b : (n : I) → Fin (CoordinateAlphabet.size (n : N))) :
    (fun n : I => g.symm u n) = b ↔ (fun n : I => u n) = fun n : I => g (extendByZero I b) n := by
  have key : ∀ v : SampleSpace N, (fun n : I => v n) = fun n : I => g (extendByZero I fun n : I => g.symm v n) n :=
    fun v => by
      have := hg.2 _ _ (valuationBoundGt I (g.symm v))
      rwa [Equiv.apply_symm_apply] at this
  have inj : Function.Injective fun c => fun n : I => g (extendByZero I c) n :=
    Finite.injective_iff_surjective.2 fun d => ⟨_, (key _).symm.trans (restrictEqA I d)⟩
  exact ⟨fun hb => hb ▸ key u, fun hu => inj ((key u).symm.trans hu)⟩
end General

variable {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}

theorem pullEqApprox (k : ℕ) (x : PartitionPath MixedAlphabetIndex) : x.pull k = setoidComap (MixedAlphabetIndex.approx k) x := rfl

theorem pullSubmoduleCard (k : ℕ) (h : x.IsFiltrationOn I) : (x.pull k).IsNonnegativeFiltration ∧ (x.pull k).IsFiltrationOn (MixedAlphabetIndex.submoduleCard_2 k I) :=
  setoidComap_3 h (valuationBoundLeSetoid subset_rfl)

theorem tendstoApprox (I : Finset MixedAlphabetIndex) (b : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) :
    Tendsto (fun k => degreeOfEqMinpoly fun a => (fun n : I => MixedAlphabetIndex.approx k (extendByZero (MixedAlphabetIndex.submoduleCard_2 k I) a) n) = b)
      atTop (𝓝 (1 / Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))))) := by
  simpa only [sizeInProof_3, valuationBoundIff_4] using tendstoSize I (extendByZero I b)

theorem tendstoApprox_2 {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} (hg : Renaming g I)
    (b : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) :
    Tendsto (fun k => degreeOfEqMinpoly fun a =>
        (fun n : I => g.symm (MixedAlphabetIndex.approx k (extendByZero (MixedAlphabetIndex.submoduleCard_2 k I) a)) n) = b)
      atTop (𝓝 (1 / Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))))) :=
  (tendstoApprox I fun n : I => g (extendByZero I b) n).congr fun _ =>
    propextSubmoduleEq fun _ => (iffKeySizeCarrier hg _ b).symm

theorem tendstoGtSubmoduleCard_2 {Y : SamplePartition MixedAlphabetIndex} (hY : Y.IsSupportedOn I) :
    Tendsto (fun k => partitionEntropy (MixedAlphabetIndex.submoduleCard_2 k I) (Setoid.comap (MixedAlphabetIndex.approx k) Y)) atTop
      (𝓝 (partitionEntropy I Y)) := by
  rw [sizeGtQuotient]
  refine (tendstoGtAtTop_18 (fun k (a : (n : MixedAlphabetIndex.submoduleCard_2 k I) → Fin (CoordinateAlphabet.size (n : BinaryIndex))) =>
    fun n : I => MixedAlphabetIndex.approx k (extendByZero (MixedAlphabetIndex.submoduleCard_2 k I) a) n) (tendstoApprox I)
    fun b => Quotient.mk Y (extendByZero I b)).congr fun k => ?_
  rw [setoidEqQuotient_2]
  exact congrArg H <| funext fun _ => (Quotient.sound (hY (valuationBoundGt I _))).symm

theorem submoduleCardIdentity (h : x.IsFiltrationOn I) {r : ℝ} (hr : r ∉ partitionEntropy I '' Set.range x) :
    ∀ᶠ k in atTop, aevalEqZero_3 (MixedAlphabetIndex.submoduleCard_2 k I) (x.pull k) r = aevalEqZero_3 I x r := by
  have logHeightLeFinrank : ∀ Y ∈ Set.range x ∩ {Y | SamplePartition.IsSupportedOn Y I}, ∀ᶠ k in atTop,
      (r ≤ partitionEntropy (MixedAlphabetIndex.submoduleCard_2 k I) (Setoid.comap (MixedAlphabetIndex.approx k) Y) ↔ r ≤ partitionEntropy I Y) := by
    rintro Y ⟨⟨t, rfl⟩, hY⟩
    rcases lt_or_gt_of_ne (fun e => hr ⟨x t, ⟨t, rfl⟩, e.symm⟩ : r ≠ partitionEntropy I (x t)) with hl | hl
    · exact ((tendstoGtSubmoduleCard_2 hY).eventually (lt_mem_nhds hl)).mono fun k hk =>
        iff_of_true hk.le hl.le
    · exact ((tendstoGtSubmoduleCard_2 hY).eventually (gt_mem_nhds hl)).mono fun k hk =>
        iff_of_false hk.not_ge hl.not_ge
  refine ((Filter.eventually_all_finite (h.finite.inter_of_left _)).2 logHeightLeFinrank).mono fun k hk =>
    Set.ext fun t => ?_
  simp only [aevalEqZero_3, Set.mem_ofPred_eq]
  refine and_congr_right fun ht => ?_
  rw [pullEqApprox, setoidComapEqSetoid ht]
  exact hk _ ⟨⟨t, rfl⟩, h.pos t ht⟩

theorem coeffDistinct (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩ := And.intro h.high h'.high
  exact ⟨max (max t t') 1, lt_max_of_lt_right one_pos,
    top_unique (ht.symm.trans_le (h.mono (by simp))),
    top_unique (ht'.symm.trans_le (h'.mono (by simp)))⟩

theorem tendstoGtSubmoduleCard (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) :
    Tendsto (fun k => entropyProfilePairing (MixedAlphabetIndex.submoduleCard_2 k I) (x.pull k) (x'.pull k)) atTop
      (𝓝 (entropyProfilePairing I x x')) := by
  obtain ⟨T, hT, hxTImpl, hHx⟩ := coeffDistinct h h'
  set L := Real.log (Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))))
  have top : ∀ {y : PartitionPath MixedAlphabetIndex}, y.IsFiltrationOn I → y T = ⊤ → ∀ k r, 0 < r →
      ‖sSup (aevalEqZero_3 (MixedAlphabetIndex.submoduleCard_2 k I) (y.pull k) r)‖ ≤ T := fun hy hyT k r hr => by
    rw [Real.norm_of_nonneg (sSupNonneg r)]
    exact sSupLeT (pullSubmoduleCard k hy).2.mono hT.le
      (by rw [pullEqApprox, setoidComapEqSetoid hT, hyT, setoidEqTop]) hr
  have measurableGtENNReal : ∀ {y : PartitionPath BinaryIndex} {J : Finset BinaryIndex}, y.IsFiltrationOn J →
      AEMeasurable (fun r => sSup (aevalEqZero_3 J y r)) (volume.restrict (Set.Ioc 0 L)) := fun hy =>
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((antitoneOnGtSSup hy).mono Set.Ioc_subset_Ioi_self)
  rw [valuationBoundEqIoc hx h hx' h' (L := L) fun t ht => setoidComap_2 I id (h.pos t ht)]
  refine Tendsto.congr (fun k => (valuationBoundEqIoc (pullSubmoduleCard k h).1 (pullSubmoduleCard k h).2
    (pullSubmoduleCard k h').1 (pullSubmoduleCard k h').2 (L := L) fun t ht => ?_).symm) ?_
  · rw [pullEqApprox, setoidComapEqSetoid ht]
    exact setoidComap_2 _ _ (h.pos t ht)
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T)
    (fun k => ((measurableGtENNReal (pullSubmoduleCard k h).2).mul (measurableGtENNReal (pullSubmoduleCard k h').2)).aestronglyMeasurable)
    (integrable_const _) (fun k => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_mul]
    exact mul_le_mul (top h hxTImpl k r hr.1) (top h' hHx k r hr.1) (norm_nonneg _) hT.le
  · filter_upwards [ae_restrict_of_ae (((h.finite.image (partitionEntropy I)).union
      (h'.finite.image (partitionEntropy I))).countable.ae_notMem volume)] with r hr
    exact tendsto_const_nhds.congr' (((submoduleCardIdentity h fun e => hr (Or.inl e)).and
      (submoduleCardIdentity h' fun e => hr (Or.inr e))).mono fun k hk => by
        simp only [hk.1, hk.2])

theorem equivGtSize {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (SampleSpace BinaryIndex), (∀ k, Renaming (h k) (MixedAlphabetIndex.submoduleCard_2 k I)) ∧
      Tendsto (fun k => sizeInProof_3 (MixedAlphabetIndex.submoduleCard_2 k I) fun ω =>
        ¬ coordinatePartition I (g.symm (MixedAlphabetIndex.approx k ω)) (MixedAlphabetIndex.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h hh hb using fun k => sizeIdentity_11 (J := MixedAlphabetIndex.submoduleCard_2 k I) (I := I)
    (fun ω => g.symm (MixedAlphabetIndex.approx k ω)) (valuationBoundLeSetoid (k := k) subset_rfl)
  refine ⟨h, hh, squeeze_zero (fun k => valueNonneg_6 _) hb ?_⟩
  simpa only [sub_self, abs_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun b _ =>
    ((tendstoApprox_2 hg b).sub (tendstoApprox I b)).abs

end ArithmeticProofFramework.ClassDefReducibilityWarnTheory
