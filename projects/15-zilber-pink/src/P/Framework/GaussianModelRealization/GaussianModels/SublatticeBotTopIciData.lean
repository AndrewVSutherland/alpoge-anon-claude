module
public import P.Framework.SubmoduleSystems.L2Filtrations.WithBotSupImage
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction RealValuedLattice L2Filtration

private theorem addIff_51 {a : ℝ} : (∀ n : ℕ, a ≤ 1 / ((n : ℝ) + 1)) ↔ a ≤ 0 := by
  refine ⟨fun h => le_of_not_gt fun ha => ?_, fun h n => h.trans Nat.one_div_pos_of_nat.le⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ha
  linarith [h N]

private theorem addBound_701 {u v c : ℝ} (h : c < u + v) :
    ∃ a b : ℚ, (a : ℝ) ≤ u ∧ (b : ℝ) ≤ v ∧ c < a + b := by
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show u - (u + v - c) / 2 < u by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show v - (u + v - c) / 2 < v by linarith)
  exact ⟨a, b, ha'.le, hb'.le, by linarith⟩

private theorem measureEqStep_7 {L : Type*} [CompleteRankLattice L] (x y : L2Filtration L) (a b : ℝ) :
    (jointRankMeasure x y).real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b) = val (x.step a ⊔ y.step b) := by
  have e := measureReal_union_add_inter (μ := jointRankMeasure x y) (s := Ici a ×ˢ univ)
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, jointRankMeasure_Ici_prod_Ici, measureEqStep_2, measureEqStep_3] at e
  linarith [RealValuedLattice.val_sup_add_val_inf (x.step a) (y.step b)]

private theorem relBound_76 {L : Type*} [CompleteRankLattice L] (a b c : L) : rel (a ⊓ b) c + rel a (c ⊔ b) ≤ rel a c := by
  have m := RealValuedLattice.val_sup_add_val_inf (a ⊓ b) (a ⊓ c)
  have le : a ⊓ b ⊔ a ⊓ c ≤ a ⊓ (c ⊔ b) :=
    sup_le (inf_le_inf_left _ le_sup_right) (inf_le_inf_left _ le_sup_left)
  rw [← inf_inf_distrib_left] at m
  simp only [RealValuedLattice.rel, inf_assoc]
  linarith [RealValuedLattice.strictMonotoneLe le]

theorem realBound_6 {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (measurableGtENNReal : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (measurableGtENNReal n).nullMeasurableSet) anti
        ⟨0, measure_ne_top μ _⟩)) h

theorem realLeC {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop fun _ _ h => biUnion_subset_biUnion_left h)) h

theorem posOneDivPosOfNatEq {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map Prod.fst = ν.map Prod.fst) (snd : μ.map Prod.snd = ν.map Prod.snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  have m1 (a : ℝ) : μ.real (Ici a ×ˢ univ) = ν.real (Ici a ×ˢ univ) := by
    rw [prod_univ, ← map_measureReal_apply measurable_fst measurableSet_Ici, fst,
      map_measureReal_apply measurable_fst measurableSet_Ici]
  have prodEqMul (b : ℝ) : μ.real (univ ×ˢ Ici b) = ν.real (univ ×ˢ Ici b) := by
    rw [univ_prod, ← map_measureReal_apply measurable_snd measurableSet_Ici, snd,
      map_measureReal_apply measurable_snd measurableSet_Ici]
  have sh (a : ℝ) {m n : ℕ} (hmn : m ≤ n) : Ici (a - 1 / ((n : ℝ) + 1)) ⊆ Ici (a - 1 / ((m : ℝ) + 1)) :=
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have low (a : ℝ) (n : ℕ) : Ici a ⊆ Ioi (a - 1 / ((n : ℝ) + 1)) :=
    Ici_subset_Ioi.2 (sub_lt_self a Nat.one_div_pos_of_nat)
  refine L2Filtration.genMeasurableSpaceEq fun c c' => le_antisymm ?_ ?_
  · have U : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
      convert realBound_6 (μ := μ)
        (C := fun n : ℕ => Ici (c - 1 / ((n : ℝ) + 1)) ×ˢ univ ∪ univ ×ˢ Ici (c' - 1 / ((n : ℝ) + 1)))
        (fun m n hmn => union_subset_union (prod_mono (sh c hmn) subset_rfl) (prod_mono subset_rfl (sh c' hmn)))
        (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
        fun n => (measureReal_mono (union_subset_union (prod_mono (low c n) subset_rfl)
          (prod_mono subset_rfl (low c' n)))).trans (hs _ _) using 2
      ext p
      simp_rw [mem_iInter, mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, sub_le_iff_le_add,
        ← sub_le_iff_le_add', ← min_le_iff, addIff_51, min_le_iff, sub_nonpos]
    have hB : MeasurableSet (univ ×ˢ Ici c' : Set (ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Ici
    have specOfHom := measureReal_union_add_inter (μ := μ) (s := Ici c ×ˢ univ) hB
    have hEquiv_2 := measureReal_union_add_inter (μ := ν) (s := Ici c ×ˢ univ) hB
    rw [prod_inter_prod, inter_univ, univ_inter] at specOfHom hEquiv_2
    linarith [m1 c, prodEqMul c']
  · convert realBound_6 (μ := μ)
      (C := fun n : ℕ => Ici (c - 1 / ((n : ℝ) + 1)) ×ˢ Ici (c' - 1 / ((n : ℝ) + 1)))
      (fun m n hmn => prod_mono (sh c hmn) (sh c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (low c n) (low c' n))).trans (hi _ _) using 2
    ext p
    simp_rw [mem_iInter, mem_prod, mem_Ici, forall_and, sub_le_iff_le_add, ← sub_le_iff_le_add',
      addIff_51, sub_nonpos]

structure SublatticeBotTopIciData {L : Type*} [CompleteRankLattice L] (𝒜 ℬ : Sublattice L) : Prop where
  bot : ⊥ ∈ 𝒜
  top : ⊤ ∈ 𝒜
  bot' : ⊥ ∈ ℬ
  top' : ⊤ ∈ ℬ
  mul : ∀ U ∈ 𝒜, ∀ V ∈ ℬ, val (U ⊓ V) = val U * val V

namespace SublatticeBotTopIciData
variable {L : Type*} [CompleteRankLattice L] {𝒜 ℬ : Sublattice L} (h : SublatticeBotTopIciData 𝒜 ℬ)
include h

theorem supLeInfLeInfRightLe {U U' V : L} (hU : U ∈ 𝒜) (hU' : U' ∈ 𝒜) (hV : V ∈ ℬ) : (U ⊔ U') ⊓ V ≤ U ⊓ V ⊔ U' ⊓ V := by
  refine (RealValuedLattice.aEqB_3 (sup_le (inf_le_inf_right _ le_sup_left)
      (inf_le_inf_right _ le_sup_right)) ?_).ge
  have m1 := RealValuedLattice.val_sup_add_val_inf (U ⊓ V) (U' ⊓ V)
  have prodEqMul := RealValuedLattice.val_sup_add_val_inf U U'
  rw [← inf_inf_distrib_right, h.mul _ (𝒜.inf_mem hU hU') _ hV, h.mul _ hU _ hV, h.mul _ hU' _
      hV] at m1
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV]
  linear_combination val V * prodEqMul - m1

variable {y y' z z' : L2Filtration L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

theorem prodIdentity_14 : jointRankMeasure y z = y.rankMeasure.prod z.rankMeasure :=
  measureIdentity y z (μ := y.rankMeasure.prod z.rankMeasure) fun a b => by
    rw [measureReal_prod_prod, rankMeasure_Ici_eq_val_step, rankMeasure_Ici_eq_val_step, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

theorem prodLeRel {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, DepTauCardDepData y y' (U j) (A j))
    (hV : ∀ j, DepTauCardDepData z z' (V j) (B j)) {W : L} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ mvPolynomialInProof_274 transLeExpLeExpLe : L}
    {A₀ Bp matrixInProof_20 : Set (ℝ × ℝ)} (h₀ : DepTauCardDepData y y' U₀ A₀) (hp : DepTauCardDepData z z' mvPolynomialInProof_274 Bp) (hm : DepTauCardDepData z z' transLeExpLeExpLe matrixInProof_20)
    (monicInProof_36 : U₀ ⊓ mvPolynomialInProof_274 ≤ W) :
    ((jointRankMeasure y y').prod (jointRankMeasure z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (Bp \ matrixInProof_20)) ≤
      rel (W ⊓ mvPolynomialInProof_274) transLeExpLeExpLe := by
  classical
  induction s using Finset.induction_on generalizing U₀ mvPolynomialInProof_274 transLeExpLeExpLe A₀ Bp matrixInProof_20 with
  | empty =>
    have hU₀ := h₀.zModIff h.bot h.top hy hy'
    have d : (jointRankMeasure z z').real (Bp \ matrixInProof_20) = val mvPolynomialInProof_274 - val (mvPolynomialInProof_274 ⊓ transLeExpLeExpLe) := by
      rw [hp.aevalEqC, (hp.degreeOfLeN hm).aevalEqC]
      linarith [measureReal_inter_add_sdiff (μ := jointRankMeasure z z') (s := Bp) hm.measurableSetInProof_10]
    have r := RealValuedLattice.relBound_3 (le_inf monicInProof_36 inf_le_right : U₀ ⊓ mvPolynomialInProof_274 ≤ W ⊓ mvPolynomialInProof_274) transLeExpLeExpLe
    rw [RealValuedLattice.rel, inf_assoc, h.mul _ hU₀ _ (hp.zModIff h.bot' h.top' hz hz'),
      h.mul _ hU₀ _ ((hp.degreeOfLeN hm).zModIff h.bot' h.top' hz hz')] at r
    rw [show (⋃ j ∈ (∅ : Finset J), A j ×ˢ B j) = ∅ by simp, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod, d, ← h₀.aevalEqC, mul_sub]
    exact r
  | insert k s hk ih =>
    have hs : ∀ j ∈ s, U j ⊓ V j ≤ W := fun j hj => hW j (Finset.mem_insert_of_mem hj)
    have i1Impl := ih (hW := hs) (h₀ := h₀.submoduleEqTop (hU k)) (hp := hp.degreeOfLeN (hV k)) (hm := hm)
      (monicInProof_36 := (h.supLeInfLeInfRightLe (h₀.zModIff h.bot h.top hy hy') ((hU k).zModIff h.bot h.top hy hy')
        ((hp.degreeOfLeN (hV k)).zModIff h.bot' h.top' hz hz')).trans (sup_le
            ((inf_le_inf_left _ inf_le_left).trans monicInProof_36)
        ((inf_le_inf_left _ inf_le_right).trans (hW k (Finset.mem_insert_self k s)))))
    have i2Impl := ih (hW := hs) (h₀ := h₀) (hp := hp) (hm := hm.submoduleEqTop (hV k)) (monicInProof_36 := monicInProof_36)
    rw [← inf_assoc] at i1Impl
    refine le_of_eq_of_le (measureReal_inter_add_sdiff (t := univ ×ˢ B k)
      (MeasurableSet.univ.prod (hV k).measurableSetInProof_10) (measure_ne_top _ _)).symm
      ((add_le_add (le_of_eq_of_le ?_ i1Impl) (le_of_eq_of_le ?_ i2Impl)).trans (relBound_76 _ _ _))
    all_goals
      congr 1
      ext ⟨u, v⟩
      simp
      tauto

theorem prodBound_17 {J : Type*} [Countable J] (p q : J → DepDistCondition) {W : L}
    (hW : ∀ j, distBound_6 y y' (p j) ⊓ distBound_6 z z' (q j) ≤ W) :
    ((jointRankMeasure y y').prod (jointRankMeasure z z')).real (⋃ j, distBound_4 (p j) ×ˢ distBound_4 (q j)) ≤ val W := by
  refine realLeC fun s => ?_
  have := h.prodLeRel hy hz hy' hz' s (A := fun j => distBound_4 (p j)) (B := fun j => distBound_4 (q j))
    (hU := fun j => DepTauCardDepData.distBound_144 (p j)) (hV := fun j => DepTauCardDepData.distBound_144 (q j))
        (hW := fun j _ => hW j)
    (h₀ := DepTauCardDepData.numberFieldEqOne) (hp := DepTauCardDepData.top) (hm := DepTauCardDepData.numberFieldEqOne) (monicInProof_36 := inf_le_left.trans bot_le)
  simpa [RealValuedLattice.rel, CompleteRankLattice.val_bot] using this

theorem prodLeStep (c c' : ℝ) :
    ((jointRankMeasure y y').prod (jointRankMeasure z z')).real ((fun r => r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine (measureReal_mono ?_).trans (h.prodBound_17 hy hz hy' hz'
    (J := {r : ℚ × ℚ × ℚ × ℚ // c < r.1 + r.2.2.1 ∧ c' < r.2.1 + r.2.2.2})
    (fun j => (((j.1.1 : ℝ) : WithBot ℝ), ((j.1.2.1 : ℝ) : WithBot ℝ)))
    (fun j => (((j.1.2.2.1 : ℝ) : WithBot ℝ), ((j.1.2.2.2 : ℝ) : WithBot ℝ))) fun j => ?_)
  · intro r hr
    simp at hr
    obtain ⟨a, b, ha, hb, hab⟩ := addBound_701 hr.1
    obtain ⟨a', b', ha', hb', hab'⟩ := addBound_701 hr.2
    exact mem_iUnion.2 ⟨⟨(a, a', b, b'), by exact_mod_cast hab, by exact_mod_cast hab'⟩,
      by simp [distBound_4, Prod.le_def, ha, ha', hb, hb']⟩
  · obtain ⟨⟨a, a', b, b'⟩, hab, hab'⟩ := j
    simp only [distBound_6, stepIdentity_49]
    exact le_inf ((inf_le_inf inf_le_left inf_le_left).trans
        ((stepBoundInProof_3 y z _ _).trans ((y ⊞₂ z).anti (by exact_mod_cast hab.le))))
      ((inf_le_inf inf_le_right inf_le_right).trans
        ((stepBoundInProof_3 y' z' _ _).trans ((y' ⊞₂ z').anti (by exact_mod_cast hab'.le))))

theorem prodLeStep_2 (c c' : ℝ) :
    ((jointRankMeasure y y').prod (jointRankMeasure z z')).real ((fun r => r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine (measureReal_mono ?_).trans (h.prodBound_17 hy hz hy' hz'
    (J := {r : ℚ × ℚ // c < r.1 + r.2} ⊕ {r : ℚ × ℚ // c' < r.1 + r.2})
    (Sum.elim (fun r => (((r.1.1 : ℝ) : WithBot ℝ), ⊥)) fun r => (⊥, ((r.1.1 : ℝ) : WithBot ℝ)))
    (Sum.elim (fun r => (((r.1.2 : ℝ) : WithBot ℝ), ⊥)) fun r => (⊥, ((r.1.2 : ℝ) : WithBot ℝ)))
    fun j => ?_)
  · intro r hr
    simp at hr
    rcases hr with hr | hr
    · obtain ⟨a, b, ha, hb, hab⟩ := addBound_701 hr
      exact mem_iUnion.2 ⟨.inl ⟨(a, b), by exact_mod_cast hab⟩, by simp [distBound_4, ha, hb]⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := addBound_701 hr
      exact mem_iUnion.2 ⟨.inr ⟨(a, b), by exact_mod_cast hab⟩, by simp [distBound_4, ha, hb]⟩
  · rcases j with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
    · simp [distBound_6]
      exact le_sup_of_le_left ((stepBoundInProof_3 y z _ _).trans
          ((y ⊞₂ z).anti (by exact_mod_cast hab.le)))
    · simp [distBound_6]
      exact le_sup_of_le_right ((stepBoundInProof_3 y' z' _ _).trans
          ((y' ⊞₂ z').anti (by exact_mod_cast hab.le)))

theorem prodIdentity_7 : jointRankMeasure (y ⊞₂ z) (y' ⊞₂ z') = ((jointRankMeasure y y').prod (jointRankMeasure z z')).map fun r => r.1 + r.2 := by
  have hS : Measurable fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.1 + r.2 := by fun_prop
  have hA : Measurable fun r : ℝ × ℝ => r.1 + r.2 := by fun_prop
  refine posOneDivPosOfNatEq ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [Measure.map_map measurable_fst hS, map_fst_jointRankMeasure, measureIdentity_9, h.prodIdentity_14 hy hz,
        ← map_fst_jointRankMeasure y y',
      ← map_fst_jointRankMeasure z z', Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map hA (measurable_fst.prodMap measurable_fst)]
    rfl
  · rw [Measure.map_map measurable_snd hS, map_snd_jointRankMeasure, measureIdentity_9, h.prodIdentity_14 hy' hz',
        ← map_snd_jointRankMeasure y y',
      ← map_snd_jointRankMeasure z z', Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map hA (measurable_snd.prodMap measurable_snd)]
    rfl
  · rw [map_measureReal_apply hS (measurableSet_Ioi.prod measurableSet_Ioi), jointRankMeasure_Ici_prod_Ici]
    exact h.prodLeStep hy hz hy' hz' c c'
  · rw [map_measureReal_apply hS ((measurableSet_Ioi.prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod measurableSet_Ioi)), measureEqStep_7]
    exact h.prodLeStep_2 hy hz hy' hz' c c'

theorem distIdentity_29 (hm : totalRank L = 1) (h0 : y.firstMoment = y'.firstMoment) :
    dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have one (x x' : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (jointRankMeasure x x') :=
    ((memLpGtMeasure x x').sub (memLpGtMeasure_2 x x')).integrable one_le_two
  have sq (x x' : L2Filtration L) : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (jointRankMeasure x x') :=
    ((memLpGtMeasure x x').sub (memLpGtMeasure_2 x x')).integrable_sq
  have e (x : L2Filtration L) (g : ℝ × ℝ → ℝ) (hg : Measurable g) (hx : (jointRankMeasure y y').map g = x.rankMeasure) :
      ∫ p, g p ∂jointRankMeasure y y' = x.firstMoment := by
    rw [L2Filtration.firstMoment, ← hx, integral_map (f := fun a : ℝ => a) hg.aemeasurable
      continuous_id.aestronglyMeasurable]
  have zero : ∫ p : ℝ × ℝ, p.1 - p.2 ∂jointRankMeasure y y' = 0 := by
    rw [integral_sub ((memLpGtMeasure y y').integrable one_le_two) ((memLpGtMeasure_2 y y').integrable one_le_two),
      e y _ measurable_fst (map_fst_jointRankMeasure y y'), e y' _ measurable_snd (map_snd_jointRankMeasure y y'), h0, sub_self]
  simp only [L2Filtration.dist_sq_eq_integral_sq_sub]
  rw [h.prodIdentity_7 hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  simp_rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm, add_sq', mul_assoc]
  rw [integral_add ?_ (((one y y').mul_prod (one z z')).const_mul 2),
    integral_add ((sq y y').comp_fst _) ((sq z z').comp_snd _),
    integral_const_mul, integral_prod_mul (fun p : ℝ × ℝ => p.1 - p.2) (fun p : ℝ × ℝ => p.1 - p.2), zero,
    integral_fun_fst (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2), integral_fun_snd (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2),
    measureIdentity_5, measureIdentity_5, hm]
  · simp
  · exact ((sq y y').comp_fst _).add ((sq z z').comp_snd _)
end SublatticeBotTopIciData

end ArithmeticProofFramework
