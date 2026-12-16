import P.TranscendenceValuations.TranscendenceBasisExistence.ValuationIffUniformBoundsCondition
import P.TranscendenceValuations.ResidueMaps.TransitionMap
import P.TranscendenceValuations.TranscendenceBasisExistence.SumAlgEquivAlgebraicIndepOn
set_option autoImplicit false
noncomputable section
namespace UniformPoints.RangeSubsetIffTowerTopOfSubalgebraTheory.S
open MvPolynomial Set IntermediateField GT UniformBounds
open ValuationHeightToolkit (valueGroupInProof)
variable {k F L K σ ρ : Type} [Field k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [Algebra k K] [IsScalarTower k F L] {j : K →ₐ[k] L} {O : ValuationSubring L}
omit [Algebra k F] [IsScalarTower k F L] in
theorem algebraicIndependent_52 (G : ∀ (ι : Type) [Fintype ι] (a : ι → F) (f : ι → K), LinearIndependent k f → O.valuation (∑ l, a l • j (f l)) = valueGroupInProof O (algebraMap F L ∘ a)) (m : ∀ a, j a ∈ O)
    {x : σ → K} (algebraicIndependentElim : AlgebraicIndependent k x) {y : σ → L} (h : ∀ s, O.valuation (y s - j (x s)) < 1) : AlgebraicIndependent F y := algebraicIndependent_iff.2 fun P e => by_contra fun n => by
  have g := G P.support (fun α => P.coeff α) _ (((basisMonomials σ k).linearIndependent.map' (aeval x).toLinearMap (LinearMap.ker_eq_bot.2 algebraicIndependentElim)).comp Subtype.val Subtype.val_injective)
  obtain ⟨α, hα⟩ := support_nonempty.2 n
  have p : 0 < valueGroupInProof O (algebraMap F L ∘ fun α : P.support => P.coeff α) :=
    (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 (mem_support_iff.1 hα)))).trans_le (valuationBound_24 O (algebraMap F L ∘ fun α : P.support => P.coeff α) ⟨α, hα⟩)
  have e' : ∑ α : P.support, P.coeff α • aeval y (monomial α.1 (1 : k)) = 0 := by
    rw [Finset.sum_coe_sort P.support fun α => P.coeff α • aeval y (monomial α (1 : k)), ← e]
    conv_rhs => rw [P.as_sum]
    simp only [map_sum, aeval_monomial, map_one, one_mul, Algebra.smul_def]
  rw [← Valuation.map_neg, ← zero_sub, ← e', ← Finset.sum_sub_distrib] at g
  refine (O.valuation.map_sum_lt p.ne' fun α _ => ?_).ne g
  rw [← smul_sub, Algebra.smul_def, map_mul]
  refine (mul_le_mul' (valuationBound_24 O (algebraMap F L ∘ fun α : P.support => P.coeff α) α) le_rfl).trans_lt (mul_lt_of_lt_one_right p ?_)
  have := IntermediateFieldAllSubringXData.isOpenMemTarget (fun c => j.commutes c ▸ m _) (y := fun s => j (x s)) (fun s => m _) h (monomial α.1 1)
  rwa [← comp_aeval_apply] at this
theorem idealInclusion [Fintype ρ] (u : ∀ a ≠ 0, O.valuation (j a) = 1) (m : ∀ a, j a ∈ O) (β : ρ → K) {a b : ρ → k} {a' b' : ρ → F} (ha : ∀ l, O.valuation (algebraMap F L (a' l - algebraMap k F (a l))) < 1)
    (hb : ∀ l, O.valuation (algebraMap F L (b' l - algebraMap k F (b l))) < 1) (n : ∑ l, b l • β l ≠ 0) :
    O.valuation ((∑ l, a' l • j (β l)) / (∑ l, b' l • j (β l)) - j ((∑ l, a l • β l) / ∑ l, b l • β l)) < 1 := by
  have s : ∀ {c : ρ → k} {c' : ρ → F}, (∀ l, O.valuation (algebraMap F L (c' l - algebraMap k F (c l))) < 1) → O.valuation (∑ l, c' l • j (β l) - j (∑ l, c l • β l)) < 1 := fun {c _} h => by
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine O.valuation.map_sum_lt one_ne_zero fun l _ => ?_
    rw [map_smul, ← algebraMap_smul F (c l), ← sub_smul, Algebra.smul_def]
    exact IntermediateFieldAllSubringXData.small (h l) (m _)
  have d := (O.valuation.map_eq_of_sub_lt ((s hb).trans_eq (u _ n).symm)).trans (u _ n)
  have d0 : ∑ l, b' l • j (β l) ≠ 0 := fun e => by simp [e] at d
  have := O.valuation.map_sub_lt (s ha) (IntermediateFieldAllSubringXData.small (s hb) (m ((∑ l, a l • β l) / ∑ l, b l • β l)))
  rwa [sub_mul, ← map_mul j, mul_div_cancel₀ _ n, sub_sub_sub_cancel_right, ← mul_div_cancel₀ (∑ l, a' l • j (β l)) d0, ← mul_sub, map_mul, d, one_mul] at this
theorem existsIsTranscendenceBasisElim_2 (fg : IntermediateFieldCharZeroCondition k K) {x : σ → K} (algebraicIndependentElim : AlgebraicIndependent k x) : ∃ (κ : Type) (_ : Fintype κ) (z : κ → K), IsTranscendenceBasis k (Sum.elim x z) := by
  obtain ⟨s, hs⟩ := IntermediateFieldAllSubringXData.intermediateFieldInProof_45 (Ω := adjoin k (range x)) fg
  obtain ⟨Y, hY⟩ := IntermediateFieldAllSubringXData.linearIndependentMemSubmodule (k := adjoin k (range x)) (Subtype.val : s → K) (by rw [Subtype.range_coe_subtype]; exact hs)
  let x' : σ → adjoin k (range x) := fun i => ⟨x i, subset_adjoin k _ ⟨i, rfl⟩⟩
  have g : adjoin k (range x') = ⊤ := IntermediateFieldAllSubringXData.gen x
  have a : AlgebraicIndependent k x' := .of_comp (adjoin k (range x)).val algebraicIndependentElim
  have b := a.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, g.ge mem_top⟩ : adjoin k (range x')))⟩
  have t := IntermediateFieldAllSubringXData.trdegEqCardinal b hY
  rw [show algebraMap (adjoin k (range x)) K ∘ x' = x from _root_.funext fun _ => rfl] at t
  exact ⟨Y, Fintype.ofFinite Y, _, t⟩
theorem posDefEqMul (hk : ∀ c, algebraMap k L c ∈ O) {x : ρ → L} {i : σ} {y : σ → L} {i' : ρ} (d : ∀ P : MvPolynomial ρ k, P ≠ 0 → i' ∉ P.vars → O.valuation (aeval x P) = 1) (f : σ → ρ)
    (inj : f.Injective) (m : ∀ s, x (f s) ∈ O) (h : ∀ s, O.valuation (y s - x (f s)) < 1) {P : MvPolynomial σ k} (n : P ≠ 0) (q : i ∉ P.vars) (e : f i = i' := by rfl) :
    O.valuation (aeval y P) = 1 := by
  have b := d (rename f P) ((map_ne_zero_iff _ (rename_injective _ inj)).2 n) fun y => by
    obtain ⟨s, y, e'⟩ := mem_vars_rename _ _ y
    exact q (inj (e'.trans e.symm) ▸ y)
  rw [aeval_rename] at b
  exact (O.valuation.map_eq_of_sub_lt ((IntermediateFieldAllSubringXData.isOpenMemTarget hk (y := x ∘ f) m h P).trans_eq b.symm)).trans b
theorem isTranscendenceBasisInProof_17 {v : Option σ → K} (top : adjoin k (range v) = ⊤) (a : AlgebraicIndependent k (v ∘ some)) (n : ¬ AlgebraicIndependent k v) : IsTranscendenceBasis k (v ∘ some) := by
  have e : (fun o : Option σ => o.elim (v none) (v ∘ some)) = v := _root_.funext fun o => by cases o <;> rfl
  have l : adjoin k (range v) ≤ (algebraicClosure (adjoin k (range (v ∘ some))) K).restrictScalars k := adjoin_le_iff.2 (range_subset_iff.2 fun o => by
    cases o with
    | none => exact mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (not_not.1 fun q => n (e ▸ AlgebraicIndependent.option_iff.2 ⟨a, q⟩)))
    | some s => exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, subset_adjoin _ _ ⟨s, rfl⟩⟩ : adjoin k (range (v ∘ some)))))
  exact a.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 ⟨fun x => mem_algebraicClosure_iff.1 (l (top.ge mem_top))⟩)

theorem mulIdentityNatAbs (natDegreeBound : SubalgebraIsTranscendenceBasis) (uniformBounds : UpdateSubringCondition) (valuationBound_15 : ValuationSubringMvPolynomial_2) (sub : GeneralTypeIsAlgebraicCondition) (natDegreeEqQ : ValuationSubringIsTranscendence) [CharZero k] [IsAlgClosed k] (fg : IntermediateFieldCharZeroCondition k K) (fr : LeadInlCarrier F j) {π R : Type} [Finite π] [Fintype σ] [Field R] [Algebra F R]
    [Algebra R L] [Algebra k R] [IsScalarTower F R L] [IsScalarTower k R L] [IsScalarTower k F R] {p : π → k} {η : π → F} (top : adjoin k (range η) = ⊤)
    (h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0) {w : Option σ → K} {v : Option σ → R} (submoduleInProof_73 : adjoin F (range v) = ⊤)
    (c : ∀ O : ValuationSubring L, (∀ a ≠ 0, O.valuation (j a) = 1) → (∀ a, j a ∈ O) → (∀ l, O.valuation (algebraMap F L (η l - algebraMap k F (p l))) < 1) →
      ∀ o, O.valuation (algebraMap R L (v o) - j (w o)) < 1)
    (algebraicIndependentElim : AlgebraicIndependent k (w ∘ some)) (sumLeMul : ¬ AlgebraicIndependent F v) (gt : GeneralType k (adjoin k (range w))) : GeneralType F R := by
  classical
  have N : ∀ O : ValuationSubring L, (∀ a ≠ 0, O.valuation (j a) = 1) → (∀ a, j a ∈ O) → (∀ o, O.valuation (algebraMap R L (v o) - j (w o)) < 1) →
      ∀ P : MvPolynomial (Option σ) k, O.valuation (algebraMap R L (aeval v P)) < 1 ↔ aeval w P = 0 := fun O u m h P => by
    have := IntermediateFieldAllSubringXData.isOpenMemTarget (fun c => j.commutes c ▸ m _) (x := algebraMap R L ∘ v) (y := fun s => j (w s)) (fun s => m _) h P
    rw [← comp_aeval_apply, aeval_algebraMap_apply] at this
    exact ⟨fun l => by_contra fun n => l.ne ((O.valuation.map_eq_of_sub_lt (this.trans_eq (u _ n).symm)).trans (u _ n)), fun e => by rwa [e, map_zero, sub_zero] at this⟩
  by_cases eq : ∀ i, η i = algebraMap k F (p i)
  · have t : ∀ a ≠ (0 : L), (⊤ : ValuationSubring L).valuation a = 1 := fun a n => IntermediateFieldAllSubringXData.detNeAlgebraMap n trivial trivial
    have u := fun a (n : a ≠ 0) => t (j a) ((map_ne_zero j).2 n)
    obtain ⟨i, hi⟩ := IntermediateFieldAllSubringXData.lift w v fun P => Iff.trans ⟨fun e => by simp [e], fun l => by_contra fun n => l.ne (t _ ((map_ne_zero _).2 n))⟩
      (N ⊤ u (fun _ => trivial) (c ⊤ u (fun _ => trivial) fun l => by simp [eq l]) P)
    exact sub k F R _ i gt (IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 submoduleInProof_73) ⟨fun a => isAlgebraic_algebraMap (⟨a, (submoduleInProof_73.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 hi))) mem_top⟩ : adjoin F (range i))⟩
  obtain ⟨Z, hZImpl⟩ := IntermediateFieldAllSubringXData.linearIndependentMemSubmodule η top
  have := Fintype.ofFinite Z
  obtain ⟨A, a, specInProof, measureInProof_2, a0, ia, hA⟩ := IntermediateFieldAllSubringXData.valuationLtOne_4 η p h0 (not_forall.1 eq)
  obtain ⟨valuationSubringRatFunc_4, t₀, i, d₁, submoduleSubfield_3, va⟩ := natDegreeBound k F (IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 top) Z _ A a hZImpl specInProof measureInProof_2 a0 ia
  obtain ⟨t, d₀, un⟩ : ∃ t, IsTranscendenceBasisValuation k valuationSubringRatFunc_4 t i ∧ IooCarrierCondition valuationSubringRatFunc_4 (t i) := by
    obtain ⟨-, -, ⟨ϖ, u⟩, up, -⟩ := uniformBounds k F (IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 top) Z valuationSubringRatFunc_4 t₀ i d₁
    exact ⟨_, up ϖ u, by rwa [Function.update_self]⟩
  obtain ⟨κ, _, z, tendstoGtAtTop_2⟩ := existsIsTranscendenceBasisElim_2 fg algebraicIndependentElim
  obtain ⟨O, oMembership, d, -, G⟩ := valuationBound_15 k F L K j fg (IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 top) (fun _ a => (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k K)).le (mem_algebraicClosure_iff.2 a)) fr Z _ valuationSubringRatFunc_4 t i _ d₀ un tendstoGtAtTop_2
  have u : ∀ a ≠ 0, O.valuation (j a) = 1 := fun a n => by
    simpa [valueGroupInProof] using G Unit (fun _ => 1) (fun _ => a) (linearIndependent_unique_iff.2 n)
  have m : ∀ a, j a ∈ O := fun a => (eq_or_ne a 0).elim (fun e => by rw [e, map_zero]; exact O.zero_mem) fun n => (O.valuation_le_one_iff _).1 (u a n).le
  have cl := c O u m fun l => (IntermediateFieldAllSubringXData.comapAlgebraMap_2 _ O).lt_one_iff_lt_one.1 (oMembership ▸ hA _ submoduleSubfield_3 va l)
  have a1 : AlgebraicIndependent F (v ∘ some) := .of_comp (IsScalarTower.toAlgHom F R L) (algebraicIndependent_52 G m algebraicIndependentElim (y := fun s => algebraMap R L (v (some s))) fun s => cl (some s) :)
  have a2 := isTranscendenceBasisInProof_17 submoduleInProof_73 a1 sumLeMul
  have evalAtomInProof : ∀ s, algebraMap F L (t s) ∈ O := fun s => oMembership.ge ((uniformBounds k F (IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 top) Z _ t i d₀).2.1 s)
  have d' : IsTranscendenceBasisValuation k (O.comap (algebraMap R L)) (Sum.elim (algebraMap F R ∘ t) (v ∘ some)) (.inl i) := by
    refine ⟨IntermediateFieldAllSubringXData.trdegEqCardinal d₀.1 a2, (IntermediateFieldAllSubringXData.comapAlgebraMap_2 (algebraMap R L) O).lt_one_iff_lt_one.2 ?_, fun P n q => (IntermediateFieldAllSubringXData.comapAlgebraMap_2 (algebraMap R L) O).eq_one_iff_eq_one.2 ?_⟩
    · rw [Valuation.comap_apply, Sum.elim_inl, Function.comp_apply, ← IsScalarTower.algebraMap_apply]
      exact d.2.1
    rw [Valuation.comap_apply, ← aeval_algebraMap_apply]
    refine posDefEqMul (fun c => j.commutes c ▸ m _) d.2.2 (Sum.map id .inl) (Function.injective_id.sumMap Sum.inl_injective) ?_ ?_ n q
    · rintro (s | s)
      exacts [evalAtomInProof s, m _]
    · rintro (s | s)
      · simp [← IsScalarTower.algebraMap_apply]
      · exact cl (some s)
  have hO : ∀ o, v o ∈ O.comap (algebraMap R L) := fun o => by
    simpa using O.add_mem _ _ ((O.valuation_le_one_iff _).1 (cl o).le) (m (w o))
  have submoduleZMod_10 : IntermediateFieldCharZeroCondition k R := IntermediateFieldAllSubringXData.intermediateFieldInProof_44 (IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 top) (IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 submoduleInProof_73)
  obtain ⟨comapInProof, valuationSubringInProof_7, -, -, -, submoduleInProof_2⟩ := uniformBounds k R submoduleZMod_10 (Z ⊕ σ) _ _ _ d'
  obtain ⟨S, _, _, φ, injectiveIdentity, lo, hc, ev⟩ := IntermediateFieldAllSubringXData.finrankBound (σ := Option σ) comapInProof.2
  obtain ⟨dualInProof_2, mvPowerSeries_4⟩ := submoduleInProof_2 S φ (fun o => φ ⟨_, valuationSubringInProof_7 o.1⟩) injectiveIdentity lo hc fun o => ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := IntermediateFieldAllSubringXData.lift w (fun o => φ ⟨v o, hO o⟩) fun P => (ev v hO P).trans ((IntermediateFieldAllSubringXData.comapAlgebraMap_2 _ O).lt_one_iff_lt_one.trans (N O u m cl P))
  refine natDegreeEqQ k F R S Z σ t _ i _ φ (fun o => φ ⟨_, valuationSubringInProof_7 (.inl o.1)⟩) submoduleZMod_10 d₀.1 d' injectiveIdentity lo hc (fun o => ⟨_, rfl⟩) (sub k _ S _ g gt (IntermediateFieldAllSubringXData.intermediateFieldInProof_45 dualInProof_2) (IntermediateFieldAllSubringXData.vanishingIdealIff mvPowerSeries_4 _ ?_))
  rintro ⟨o | o, n⟩
  · have m : φ ⟨_, valuationSubringInProof_7 (.inl o)⟩ ∈ adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, valuationSubringInProof_7 (.inl o.1)⟩) := subset_adjoin k _ ⟨⟨o, fun z => n (congrArg _ z)⟩, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, m⟩ : adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, valuationSubringInProof_7 (.inl o.1)⟩))
  · exact subset_adjoin _ _ (hg (some o))
end UniformPoints.RangeSubsetIffTowerTopOfSubalgebraTheory.S
