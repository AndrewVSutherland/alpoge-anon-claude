import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.UncountableBaseFields.OverAdjoin
set_option autoImplicit false

noncomputable section
namespace UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W
open Set IntermediateField UniformBounds UniformPoints.W
open ValuationHeightToolkit (Over)
open scoped Classical
variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k K]

theorem valuationEqOne_7 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {T : Set K} {A : Finset K} {β : K} {h : σ → K} (c : MvPolynomialTotalDegreeCondition k T A β h) (ε : τ ≃ σ) :
    MvPolynomialTotalDegreeCondition k T A β (h ∘ ε) :=
  ⟨⟨c.mem.1, c.mem.2.1, fun i => c.mem.2.2 (ε i)⟩, fun O o m b x p => c.unit O o m b x (p.imp_right fun ⟨i, e⟩ => ⟨ε i, e⟩),
    c.aevalEqPolynomial.elim fun D d => ⟨D ∘ ε, subringInProof_242 d.1 ε, fun i => d.2 (ε i)⟩⟩

variable [CharZero k] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
theorem overComap {O : ValuationSubring K} (o : Over k O) : Over k (O.comap (algebraMap F K)) := fun c => by
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact o c

theorem chartImpl (ht2Impl : IsAlgebraicAdjoinCondition) (subgroupInProof_5 : AddSubgroupRowCondition) (symGt : SubalgebraValuationCondition_3) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) {n : ℕ} {u w : K} {S T : Set F} {A : Finset F} {β : F} {h : Fin n → F} {A' : Finset K}
    (mapDomainEqDegree : Transcendental F w) (top : adjoin F {w} = ⊤) (torZMod : u = w ∨ u = w⁻¹) (hS : ∀ b ∈ S, b ≠ 0 → b ∈ T) (addBound_2 : MvPolynomialTotalDegreeCondition k T A β h)
    (hA : ∀ y, y ∈ A' ↔ y = w ∨ y = algebraMap F K β * w ∨ (∃ c ∈ A, algebraMap F K c = y) ∨ ∃ b ∈ S, u / (u - algebraMap F K b) = y) :
    MvPolynomialTotalDegreeCondition k (algebraMap F K '' T ∪ (fun b => u - algebraMap F K b) '' S) A' (algebraMap F K β * w) (Sum.elim (algebraMap F K ∘ h) fun _ : Fin 1 => w) := by
  have finsuppStrictBound : w ≠ 0 := fun e => mapDomainEqDegree (e ▸ isAlgebraic_zero)
  have submoduleInProof_36 : Transcendental F u := by
    rcases torZMod with rfl | rfl
    exacts [mapDomainEqDegree, fun a => mapDomainEqDegree (IsAlgebraic.inv_iff.1 a)]
  have ub : ∀ b, u - algebraMap F K b ≠ 0 := fun b e => submoduleInProof_36 (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap b)
  have hValuePos_27 : algebraMap F K β ≠ 0 := (map_ne_zero _).2 addBound_2.mem.2.1
  have m1 : w ∈ A' := (hA _).2 (.inl rfl)
  have maxLeMaxRightMap : ∀ c ∈ A, algebraMap F K c ∈ A' := fun c m => (hA _).2 (.inr (.inr (.inl ⟨c, m, rfl⟩)))
  have modelInProof : ∀ b ∈ S, u / (u - algebraMap F K b) ∈ A' := fun b m => (hA _).2 (.inr (.inr (.inr ⟨b, m, rfl⟩)))
  have heightLeExp : ∀ i, Sum.elim (algebraMap F K ∘ h) (fun _ : Fin 1 => w) i ∈ A' := fun i => by
    cases i with
    | inl i => exact maxLeMaxRightMap _ (addBound_2.mem.2.2 i)
    | inr i => exact m1
  have up : ∀ c, subalgebraInProof k A c → subalgebraInProof k A' (algebraMap F K c) := fun c p O o m => p (O.comap (algebraMap F K)) (overComap o) fun b q => m _ (maxLeMaxRightMap b q)
  refine ⟨⟨(hA _).2 (.inr (.inl rfl)), mul_ne_zero hValuePos_27 finsuppStrictBound, heightLeExp⟩, fun O o m b => ?_, ?_⟩
  · have valuationLePow_2 : O.valuation w = 1 := zModMatrix (m _ m1) (m _ (maxLeMaxRightMap _ addBound_2.mem.1)) (by rw [mul_comm]; exact b)
    have hValuationIdentity_15 : ∀ τ ∈ T ∪ range h, O.valuation (algebraMap F K τ) = 1 := fun τ p => (comapIffValuation_3 _).1
      (addBound_2.unit (O.comap (algebraMap F K)) (overComap o) (fun c q => m _ (maxLeMaxRightMap c q)) ((comapIffValuation_3 _).2 (zModMatrix (m _ (maxLeMaxRightMap _ addBound_2.mem.1)) (m _ m1) b)) τ p)
    have valuationIff_5 : O.valuation u = 1 := by
      rcases torZMod with e | e
      · rw [e, valuationLePow_2]
      · rw [e, map_inv₀, valuationLePow_2, inv_one]
    rintro _ ((⟨τ, p, rfl⟩ | ⟨c, p, rfl⟩) | ⟨i | i, rfl⟩)
    · exact hValuationIdentity_15 τ (.inl p)
    · have isAdicCompleteSpan : algebraMap F K c ∈ O := by
        by_cases z : c = 0
        · rw [z, map_zero]
          exact zero_mem _
        · exact (valuationEqOne_9.1 (hValuationIdentity_15 c (.inl (hS c p z)))).2.1
      exact zModMatrix (sub_mem (valuationEqOne_9.1 valuationIff_5).2.1 isAdicCompleteSpan) (m _ (modelInProof c p)) (by rw [mul_div_cancel₀ _ (ub c)]; exact valuationIff_5)
    · exact hValuationIdentity_15 _ (.inr ⟨i, rfl⟩)
    · exact valuationLePow_2
  obtain ⟨D, mvPolynomialLam, hD⟩ := addBound_2.aevalEqPolynomial
  have fg : IntermediateFieldCharZeroCondition k K := IntermediateFieldCharZeroCondition.trans mvPolynomialLam.fg ⟨{w}, by rw [Finset.coe_singleton]; exact top⟩
  obtain ⟨D', hTopInProof_45, -⟩ := (vEqZero k K fg _ _ (isTranscendenceBasisElim mvPolynomialLam.tb (isTranscendenceBasisGtT mapDomainEqDegree top))).1
  obtain ⟨s, hs⟩ : ∃ s : Set K, ∀ y, y ∈ s ↔ y = w ∨ (∃ c, subalgebraInProof k A c ∧ algebraMap F K c = y) ∨ ∃ b ∈ S, u / (u - algebraMap F K b) = y := ⟨_, fun _ => Iff.rfl⟩
  have r1 : w ∈ Algebra.adjoin k s := Algebra.subset_adjoin ((hs _).2 (.inl rfl))
  have r2 : ∀ c, subalgebraInProof k A c → algebraMap F K c ∈ Algebra.adjoin k s := fun c p => Algebra.subset_adjoin ((hs _).2 (.inr (.inl ⟨c, p, rfl⟩)))
  have addBound : ∀ b ∈ S, u / (u - algebraMap F K b) ∈ Algebra.adjoin k s := fun b p => Algebra.subset_adjoin ((hs _).2 (.inr (.inr ⟨b, p, rfl⟩)))
  have submoduleValuationSubring : ∀ y ∈ A', y ∈ Algebra.adjoin k s := fun y p => by
    rcases (hA y).1 p with rfl | rfl | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
    exacts [r1, mul_mem (r2 β fun _ _ m => m β addBound_2.mem.1) r1, r2 c fun _ _ m => m c q, addBound b q]
  have hAdjoinEqTop_2 : adjoin k (Algebra.adjoin k s : Set K) = ⊤ := adjoinEqTop_3 top _ (fun c => by
    obtain ⟨d, d0, p⟩ := den mvPolynomialLam.tb.isAlgebraic c
    have q : ∀ O : ValuationSubring F, (∀ b ∈ A, b ∈ O) → ∀ a ∈ range h, a ∈ O := fun O m _ ⟨i, e⟩ => e ▸ m _ (addBound_2.mem.2.2 i)
    have := div_mem (subset_adjoin k _ (r2 (d * c) fun O o m => (p O o (q O m)).2)) (subset_adjoin k _ (r2 d fun O o m => (p O o (q O m)).1))
    rwa [← map_div₀, mul_div_cancel_left₀ _ d0] at this) (subset_adjoin k _ r1)
  have key : ∀ δ : Derivation k K K, (δ w = w ∨ δ w = 0) → (∀ c, ∃ c', δ (algebraMap F K c) = algebraMap F K c' ∧ (subalgebraInProof k A c → subalgebraInProof k A c') ∧ (c = β ∨ c ∈ T → subalgebraInProof k A (c' / c))) →
      subalgebraInProof k A' (δ (algebraMap F K β * w) / (algebraMap F K β * w)) ∧ ∀ a, subalgebraInProof k A' a → subalgebraInProof k A' (δ a) := fun δ p1 p2 => by
    refine ⟨fun O o m => ?_, fun a ia => ht2Impl k K fg _ _ D' hTopInProof_45 A' (isAlgebraicAdjoin_24 (range_subset_iff.2 heightLeExp) hTopInProof_45.tb.isAlgebraic_field) _ fun O pa => ?_⟩
    · obtain ⟨c', e, -, q⟩ := p2 β
      have : δ (algebraMap F K β * w) / (algebraMap F K β * w) = δ w / w + algebraMap F K (c' / β) := by
        rw [δ.leibniz, e, map_div₀, smul_eq_mul, smul_eq_mul]
        field_simp
      rw [this]
      refine add_mem ?_ (up _ (q (.inl rfl)) O o m)
      rcases p1 with p | p
      · rw [p, div_self finsuppStrictBound]
        exact one_mem _
      · rw [p, zero_div]
        exact zero_mem _
    have o : Over k O := pa.2.elim fun _ q => q.elim fun _ q => elimBound_3 q.1
    obtain ⟨e, he⟩ := mulIdentity_9 δ finsuppStrictBound torZMod p1
    refine (subgroupInProof_5 k K fg _ A' O δ pa).1 (Algebra.adjoin k s) submoduleValuationSubring hAdjoinEqTop_2 (fun x m => ⟨intermediateFieldGt o (fun y spanUniv_3 => ?_) m, adjoinLeSubmodule δ (fun y spanUniv_3 => ?_) m⟩) a trivial (ia O o pa.1)
    · rcases (hs y).1 spanUniv_3 with rfl | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
      exacts [pa.1 _ m1, up c q O o pa.1, pa.1 _ (modelInProof b q)]
    rcases (hs y).1 spanUniv_3 with e' | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
    · rw [e']
      rcases p1 with p | p
      · rw [p]
        exact r1
      · rw [p]
        exact zero_mem _
    · obtain ⟨c', e, r, -⟩ := p2 c
      rw [e]
      exact r2 _ (r q)
    obtain ⟨l, l1, l2Impl⟩ : ∃ l ∈ Algebra.adjoin k s, δ (algebraMap F K b) = l * algebraMap F K b := by
      by_cases z : b = 0
      · exact ⟨0, zero_mem _, by rw [z, map_zero, map_zero, mul_zero]⟩
      · obtain ⟨c', e, -, r⟩ := p2 b
        exact ⟨_, r2 _ (r (.inr (hS b q z))), by rw [e, ← map_mul, div_mul_cancel₀ _ z]⟩
    rw [derivLogDeriv δ (ub b) he l2Impl]
    exact mul_mem (mul_mem (addBound b q) (sub_mem (addBound b q) (one_mem _))) (sub_mem l1 (intCast_mem _ e))
  refine ⟨D', hTopInProof_45, fun i => ?_⟩
  have du := hTopInProof_45.dual i (.inr 0)
  cases i with
  | inl i =>
    refine key (algebraMap F K (h i) • D' (.inl i)) (.inr ?_) fun c => ⟨h i * D i c, ?_, (hD i).2 c, ?_⟩
    · exact (congrArg (algebraMap F K (h i) * ·) (du.trans (if_neg Sum.inl_ne_inr))).trans (mul_zero _)
    · exact (congrArg (algebraMap F K (h i) * ·) ((mvPolynomialLam.algebraMapIdentity hTopInProof_45 c).1 i)).trans (map_mul _ _ _).symm
    · rintro (rfl | m)
      exacts [(hD i).1, (symGt k F mvPolynomialLam.fg _ h D mvPolynomialLam T A β addBound_2).1 i c m]
  | inr i =>
    refine key (w • D' (.inr i)) (.inl ?_) fun c => ⟨0, ?_, fun _ O _ _ => zero_mem O, fun _ O _ _ => by rw [zero_div]; exact zero_mem O⟩
    · exact (congrArg (w * ·) (du.trans (if_pos (congrArg _ (Subsingleton.elim _ _))))).trans (mul_one _)
    · exact (congrArg (w * ·) ((mvPolynomialLam.algebraMapIdentity hTopInProof_45 c).2 i)).trans ((mul_zero _).trans (map_zero _).symm)

theorem uniformPoints_16 (ht2Impl : UniformPoints.W.IsAlgebraicAdjoinCondition) (subgroupInProof_5 : UniformPoints.W.AddSubgroupRowCondition) (symGt : UniformPoints.W.SubalgebraValuationCondition_3) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) : UniformPoints.W.AddSubgroupPreCondition := by
  intro k F K _ _ _ _ _ _ _ _ n t S T Ξ tt top ne hS comapIffValuation j G O o
  obtain ⟨A, β, h, hAddBoundComap, IdealMvPolynomialCondition_12, addBound_2⟩ := comapIffValuation (O.comap (algebraMap F K)) (overComap o)
  obtain ⟨a₀, m₀, aevalEqZero⟩ := S.exists_min_image (fun a => O.valuation (t - algebraMap F K a)) ne
  obtain ⟨u, hu⟩ : ∃ u, u = t - algebraMap F K a₀ := ⟨_, rfl⟩
  have euImpl : ∀ a, u - algebraMap F K (a - a₀) = t - algebraMap F K a := fun a => by rw [hu, map_sub]; ring
  have submoduleInProof_36 : Transcendental F u := fun a => tt (by
    have := a.add (isAlgebraic_algebraMap a₀)
    rwa [hu, sub_add_cancel] at this)
  have mvPolynomialInProof_1031 : u ∈ G := .inr (.inl ⟨a₀, m₀, hu.symm⟩)
  obtain ⟨w, hOMembership_4, torZMod, mvPolynomialEval_5⟩ : ∃ w ∈ O, (u = w ∨ u = w⁻¹) ∧ ∃ p ∈ G, ∃ q ∈ G, w = p / q := by
    rcases O.mem_or_inv_mem u with m | m
    · exact ⟨u, m, .inl rfl, u, mvPolynomialInProof_1031, 1, .inl rfl, (div_one u).symm⟩
    · exact ⟨u⁻¹, m, .inr (inv_inv u).symm, 1, .inl rfl, u, mvPolynomialInProof_1031, (one_div u).symm⟩
  have mapDomainEqDegree : Transcendental F w := fun a => submoduleInProof_36 (by
    rcases torZMod with e | e
    · exact e ▸ a
    · exact e ▸ a.inv)
  have top' : adjoin F {w} = ⊤ := top_unique (top.ge.trans (adjoin_simple_le_iff.2 (by
    have m : u ∈ adjoin F {w} := by
      rcases torZMod with e | e
      · exact e ▸ mem_adjoin_simple_self F _
      · rw [e]
        exact inv_mem (mem_adjoin_simple_self F w)
    have := add_mem m (IntermediateField.algebraMap_mem _ a₀)
    rwa [hu, sub_add_cancel] at this)))
  obtain ⟨A', hA⟩ : ∃ A' : Finset K, ∀ y, y ∈ A' ↔ y = w ∨ y = algebraMap F K β * w ∨ (∃ c ∈ A, algebraMap F K c = y) ∨
      ∃ b ∈ (· - a₀) '' (S : Set F), u / (u - algebraMap F K b) = y :=
    ⟨insert w (insert (algebraMap F K β * w) (A.image (algebraMap F K) ∪ (S.image (· - a₀)).image fun b => u / (u - algebraMap F K b))), fun y => by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, mem_image, Finset.mem_coe]⟩
  have c := valuationEqOne_7 (chartImpl ht2Impl subgroupInProof_5 symGt vEqZero mapDomainEqDegree top' torZMod (T := T) (by
    rintro _ ⟨a, m, rfl⟩ z
    exact hS a m a₀ m₀ (sub_ne_zero.1 z)) addBound_2 hA) (finSumFinEquiv (m := n) (n := 1)).symm
  rw [image_image, funext euImpl] at c
  obtain ⟨p, morMvPolynomialGt, q, hPowIdentity_151, e⟩ := mvPolynomialEval_5
  refine ⟨A', _, _, fun y m => ?_, fun y m => ?_, c⟩
  · rcases (hA y).1 m with rfl | rfl | ⟨x, r, rfl⟩ | ⟨_, ⟨a, r, rfl⟩, rfl⟩
    · exact ⟨1, .inl rfl, p, morMvPolynomialGt, q, hPowIdentity_151, by rw [map_one, one_mul]; exact e⟩
    · exact ⟨β, .inr (hAddBoundComap addBound_2.mem.1), p, morMvPolynomialGt, q, hPowIdentity_151, by rw [e, mul_div_assoc]⟩
    · exact ⟨x, .inr (hAddBoundComap r), 1, .inl rfl, 1, .inl rfl, by rw [mul_one, div_one]⟩
    · exact ⟨1, .inl rfl, u, mvPolynomialInProof_1031, _, .inr (.inl ⟨a, r, (euImpl a).symm⟩), by rw [map_one, one_mul]⟩
  · rcases (hA y).1 m with rfl | rfl | ⟨x, r, rfl⟩ | ⟨_, ⟨a, r, rfl⟩, rfl⟩
    · exact hOMembership_4
    · exact mul_mem (IdealMvPolynomialCondition_12 β addBound_2.mem.1) hOMembership_4
    · exact IdealMvPolynomialCondition_12 x r
    · beta_reduce
      rw [euImpl, ← O.valuation_le_one_iff, map_div₀, hu]
      exact div_le_one_of_le₀ (aevalEqZero a r) zero_le

end UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W
