import P.TranscendenceValuations.DualDerivationBases.ContainsSpecialLinear
import P.TranscendenceValuations.DualDerivationBases.ExistsLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UniformBoundedness.subIff
open MvPolynomial IntermediateField Filter ValuationHeightToolkit FunctionFieldHeights ENNReal UltrafilterTendstoAtTopRepData
noncomputable section

section
variable {Ω L Q ι : Type} [Field Ω] [Field L] [Field Q] [Algebra Ω L] [Algebra Ω Q] {M : ℕ}
theorem finsuppIdentity_4 {P : subringInProof_4 M Ω} {m : ℕ} (hP : P.IsHomogeneous m) {u} (hu : u ∈ P.support) : ∑ i ∈ u.support, u i = m := by
  simpa [Finsupp.weight_apply, Finsupp.sum] using hP (mem_support_iff.mp hu)
theorem valuationLeMul_2 (O : ValuationSubring L) (x : Fin (M + 1) → L) {m : ℕ} {P : subringInProof_4 M Ω} (hP : P.IsHomogeneous m)
    (hO : ∀ α, algebraMap Ω L (P.coeff α) ∈ O) : O.valuation (aeval x P) ≤ valueGroupInProof O x ^ m := by
  rw [aeval_def, eval₂_eq]
  refine Valuation.map_sum_le _ fun u hu => ?_
  rw [map_mul, map_prod, ← finsuppIdentity_4 hP hu, ← Finset.prod_pow_eq_pow_sum]
  refine (mul_le_mul' ((O.valuation_le_one_iff _).2 (hO _)) (Finset.prod_le_prod fun i _ => ?_)).trans_eq (one_mul _)
  rw [map_pow]
  exact pow_le_pow_left' (valuationBound_26 O x i) _
theorem powIdentity_11 {F : Fin (M + 1) → subringInProof_4 M Ω} {m : ℕ} (h : ∀ j, (F j).IsHomogeneous m) (c : L) (x : Fin (M + 1) → L) :
    eNNRealIdentity F (c • x) = c ^ m • eNNRealIdentity F x := _root_.funext fun j => by
  simp only [eNNRealIdentity, Pi.smul_apply, smul_eq_mul, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, finsuppIdentity_4 (h j) hu]
  ring
theorem aevalIdentity_98 (e : L →ₐ[Ω] Q) (z : ι → L) (P : MvPolynomial ι Ω) : e (aeval z P) = aeval (e ∘ z) P :=
  AlgHom.congr_fun (comp_aeval z e) P
theorem powIdentity_366 (e : L →ₐ[Ω] Q) (F : Fin (M + 1) → subringInProof_4 M Ω) (n : ℕ) (z : Fin (M + 1) → L) :
    e ∘ (eNNRealIdentity F)^[n] z = (eNNRealIdentity F)^[n] (e ∘ z) :=
  Function.Semiconj.iterate_right (f := fun z : Fin (M + 1) → L => e ∘ z) (ga := eNNRealIdentity F) (gb := eNNRealIdentity F)
    (fun z => _root_.funext fun j => aevalIdentity_98 e z (F j)) n z
theorem aevalMemAdjoin (E : IntermediateField Ω L) {z : ι → L} (h : ∀ j, z j ∈ E) (P : MvPolynomial ι Ω) : aeval z P ∈ E := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact E.algebraMap_mem a
  | add P Q h1 h2 => rw [map_add]; exact add_mem h1 h2
  | mul_X P i h1 => rw [map_mul, aeval_X]; exact mul_mem h1 (h i)
theorem powMemP (E : IntermediateField Ω L) (F : Fin (M + 1) → subringInProof_4 M Ω) (n : ℕ) {z : Fin (M + 1) → L} (h : ∀ j, z j ∈ E) (j) :
    (eNNRealIdentity F)^[n] z j ∈ E := by
  cases n with
  | zero => exact h j
  | succ n =>
    induction n generalizing j with
    | zero => exact aevalMemAdjoin E h _
    | succ n ih => rw [Function.iterate_succ_apply']; exact aevalMemAdjoin E ih _
theorem valuationLeH {s : Set L} (S : Subfield L) (h1 : ∀ c, algebraMap Ω L c ∈ S) (h2 : ∀ a ∈ s, a ∈ S) {a : L}
    (ha : a ∈ adjoin Ω s) : a ∈ S := (adjoin_le_iff (T := S.toIntermediateField h1)).2 h2 ha
theorem traceIdentity_8 (j : L →ₐ[Ω] Q) (s : Set L) : algebraicIndependentEqZero Ω (j '' s) = algebraicIndependentEqZero Ω s := by
  rw [algebraicIndependentEqZero, algebraicIndependentEqZero, ← adjoin_map]
  exact ((adjoin Ω s).equivMap j).trdeg_eq.symm
theorem algebraicIndependentGt (e : L →ₐ[Ω] Q) {I : Ideal (subringInProof_4 M Ω)} {κ : ℕ} {z : ι → Fin (M + 1) → L} (h : AlgebraicIndependentIntermediate I κ fun i => e ∘ z i) :
    AlgebraicIndependentIntermediate I κ z := by
  refine ⟨fun i => ⟨fun P hP => e.injective ((aevalIdentity_98 e _ P).trans (((h.1 i).1 hP).trans (map_zero e).symm)),
    (h.1 i).2.imp fun j hj => e.injective (hj.trans (map_one e).symm)⟩, fun s => ?_⟩
  rw [← h.2 s, ← traceIdentity_8 e]
  refine congrArg _ (Set.ext fun a => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨i, hi, j, rfl⟩, rfl⟩; exact ⟨i, hi, j, rfl⟩
  · rintro ⟨i, hi, j, rfl⟩; exact ⟨_, ⟨i, hi, j, rfl⟩, rfl⟩
theorem valueGroupIdentity_6 {k : Type} [Field k] [Algebra k Ω] (Φ : FamImpl k Ω) (O : ValuationSubring L)
    (h1 : ∀ c : k, algebraMap Ω L (algebraMap k Ω c) ∈ O) (h2 : ∀ i, algebraMap Ω L (Φ.b i) ∈ O) (n : ℕ)
    (x : Fin (Φ.M + 1) → L) (hx : Φ.I ≤ colLeSpan Ω x) : valueGroupInProof O ((eNNRealIdentity Φ.F)^[n] x) = valueGroupInProof O x ^ Φ.δ ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (eNNRealIdentity Φ.F x) fun P hP => (aeval_bind₁ x Φ.F P).symm.trans (hx (Φ.maps P hP)),
      Φ.mNePolynomial L O x h1 h2 hx, ← pow_mul, pow_succ']
theorem valueGroupIdentity_2 [CharZero Ω] [Finite ι] {δ t : ℕ} (δ0 : δ ≠ 0) (J : Ideal (subringInProof_4 M Ω)) (F : Fin (M + 1) → subringInProof_4 M Ω)
    (G : Fin (M + 1) → Fin (M + 1) → subringInProof_4 M Ω) (hF : ∀ j, (F j).IsHomogeneous δ) (hG : ∀ i j, (G i j).IsHomogeneous t)
    (hc : ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ J) (y : ι → Ω) (hy : ∀ a, a ∈ Subfield.closure (Set.range y)) :
    ∃ (s : ℕ) (b : Fin s → Ω), adjoin ℚ (Set.range b) = ⊤ ∧ ∀ (L : Type) [Field L] [Algebra Ω L] (O : ValuationSubring L)
      (x : Fin (M + 1) → L), (∀ i, algebraMap Ω L (b i) ∈ O) → J ≤ colLeSpan Ω x → valueGroupInProof O (eNNRealIdentity F x) = valueGroupInProof O x ^ δ := by
  have fin : ∀ P : subringInProof_4 M Ω, (Set.range fun α => P.coeff α).Finite := fun P =>
    ((P.support.finite_toSet.image fun α => P.coeff α).insert 0).subset (by
      rintro _ ⟨α, rfl⟩
      by_cases h : P.coeff α = 0
      exacts [.inl h, .inr ⟨α, mem_support_iff.2 h, rfl⟩])
  obtain ⟨s, b, hb⟩ := ((Set.finite_range y).union ((Set.finite_iUnion fun j => fin (F j)).union
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => fin (G i j)))).fin_embedding
  refine ⟨s, b, eq_top_iff.2 fun a _ => (Subfield.closure_le (t := (adjoin ℚ (Set.range b)).toSubfield)).2
    (fun c h => subset_adjoin _ _ (hb.ge (.inl h))) (hy a), fun L _ _ O x hO hx => ?_⟩
  have k : ∀ a ∈ Set.range b, algebraMap Ω L a ∈ O := Set.forall_mem_range.2 hO
  refine le_antisymm (Finset.sup_le fun j _ => valuationLeMul_2 O x (hF j) fun α =>
    k _ (hb.ge (.inr (.inl (Set.mem_iUnion.2 ⟨j, α, rfl⟩))))) ?_
  rcases eq_or_ne (valueGroupInProof O x) 0 with h0 | h0
  · rw [h0, zero_pow δ0]; exact zero_le
  refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 h0) t)
  rw [← pow_add]
  refine dBound O x (· ^ (t + δ)) (zero_pow (by omega)) fun i => ?_
  have e : aeval x (X i ^ (t + δ) - ∑ j, G i j * F j) = 0 := hx (hc i)
  rw [map_sub, map_pow, aeval_X, sub_eq_zero, map_sum] at e
  rw [← map_pow, e]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [map_mul, map_mul]
  exact mul_le_mul' (valuationLeMul_2 O x (hG i j) fun α =>
    k _ (hb.ge (.inr (.inr (Set.mem_iUnion₂.2 ⟨i, j, α, rfl⟩))))) (valuationBound_26 O (eNNRealIdentity F x) j)

variable [Fintype ι]
theorem valueGroupIdentity {κ : Type} [Fintype κ] (O : ValuationSubring L) (a : ι → L) (e : κ ≃ ι) : valueGroupInProof O (a ∘ e) = valueGroupInProof O a :=
  le_antisymm (Finset.sup_le fun i _ => valuationBound_26 O a (e i)) (Finset.sup_le fun i _ => by
    simpa using valuationBound_26 O (a ∘ e) (e.symm i))
theorem valueGroupEqMax_2 (O : ValuationSubring L) (a : ι → L) : valueGroupInProof O (fun o : Option ι => o.elim 1 a) = max 1 (valueGroupInProof O a) := by
  refine le_antisymm (Finset.sup_le ?_) (max_le ((map_one O.valuation).ge.trans (valuationBound_26 O (fun o : Option ι => o.elim 1 a) none))
    (Finset.sup_le fun i _ => valuationBound_26 O (fun o : Option ι => o.elim 1 a) (some i)))
  rintro (_ | i) -
  exacts [(map_one O.valuation).trans_le (le_max_left _ _), (valuationBound_26 O a i).trans (le_max_right _ _)]
theorem valueGroupIdentity_5 {e : L →+* Q} {O : ValuationSubring Q} {O' : ValuationSubring L} {φ : O'.ValueGroup →*₀ O.ValueGroup}
    (h1 : Monotone φ) (h2 : ∀ a, φ (O'.valuation a) = O.valuation (e a)) (a : ι → L) : φ (valueGroupInProof O' a) = valueGroupInProof O (e ∘ a) := by
  refine le_antisymm ?_ (Finset.sup_le fun i _ => (h2 _).ge.trans (h1 (valuationBound_26 O' a i)))
  obtain ⟨_ | i, h⟩ := valuationIdentity_39 O' a
  · simp [h]
  · exact (congrArg φ h).trans_le ((h2 _).trans_le (valuationBound_26 O (e ∘ a) i))
def CountGeneralPositionCondition (E : IntermediateField Ω L) (f : ∀ O : ValuationSubring L, O.ValueGroup) : Prop :=
  ∃ (l : ℕ) (s : Fin l → L), s ≠ 0 ∧ (∀ i, s i ∈ E) ∧ ∀ O, valueGroupInProof O s = f O
variable {E : IntermediateField Ω L}
theorem CountGeneralPositionCondition.subringLinearMap {a : ι → L} (h0 : a ≠ 0) (h : ∀ i, a i ∈ E) : CountGeneralPositionCondition E (valueGroupInProof · a) :=
  ⟨_, a ∘ (Fintype.equivFin ι).symm, fun e => h0 (_root_.funext fun i => by simpa using congrFun e (Fintype.equivFin ι i)),
    fun _ => h _, fun O => valueGroupIdentity O a _⟩
theorem CountGeneralPositionCondition.mul {f f'} (h : CountGeneralPositionCondition E f) (h' : CountGeneralPositionCondition E f') : CountGeneralPositionCondition E fun O => f O * f' O := by
  obtain ⟨_, a, a1, a2, a3⟩ := h
  obtain ⟨_, b, b1Impl, b2Impl, b3Impl⟩ := h'
  simpa only [DynamicalSmallPoints.ContainsSpecialLinearImpl.valueGroupEqValuation, a3, b3Impl] using CountGeneralPositionCondition.subringLinearMap (DynamicalSmallPoints.ContainsSpecialLinearImpl.mulNeZero_7 a1 b1Impl) fun p => mul_mem (a2 p.1) (b2Impl p.2)
theorem CountGeneralPositionCondition.ackMembership : CountGeneralPositionCondition E fun _ => 1 := ⟨1, 1, one_ne_zero, fun _ => one_mem _, fun O => by simp [valueGroupInProof]⟩
theorem CountGeneralPositionCondition.pow {f} (h : CountGeneralPositionCondition E f) (n : ℕ) : CountGeneralPositionCondition E fun O => f O ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using CountGeneralPositionCondition.ackMembership
  | succ n ih => simpa only [pow_succ] using ih.mul h
omit [Fintype ι] in
theorem CountGeneralPositionCondition.inlMemInr {f : ι → ∀ O : ValuationSubring L, O.ValueGroup} (h : ∀ i, CountGeneralPositionCondition E (f i)) (s : Finset ι) :
    CountGeneralPositionCondition E fun O => ∏ i ∈ s, f i O := by
  induction s using Finset.cons_induction with
  | empty => exact CountGeneralPositionCondition.ackMembership
  | cons i s hi ih => simpa only [Finset.prod_cons] using (h i).mul ih
theorem CountGeneralPositionCondition.opt {a : ι → L} (h : ∀ i, a i ∈ E) : CountGeneralPositionCondition E fun O => max 1 (valueGroupInProof O a) := by
  simpa only [valueGroupEqMax_2] using CountGeneralPositionCondition.subringLinearMap (E := E) (a := fun o : Option ι => o.elim 1 a) (fun e => one_ne_zero (congrFun e none))
    (by rintro (_ | i); exacts [one_mem _, h i])
end

variable {σ : UltrafilterTendstoAtTopRepData} {ι : Type} [Fintype ι]
theorem containsSpecialLinearGtMax (a : ι → σ.Q) : DynamicalSmallPoints.ContainsSpecialLinearImpl.AffineHeightSubfieldCondition σ (fun O => max 1 (valueGroupInProof O a)) (σ.gam fun o : Option ι => o.elim 1 a) :=
  ⟨_, inferInstance, _, fun e => one_ne_zero (congrFun e none), fun O => valueGroupEqMax_2 O a, le_rfl⟩
theorem algebraMapMembership_2 {O : ValuationSubring σ.Q} (h : Over AlgebraicClosureCarrier O) (q : ℚ) : (q : σ.Q) ∈ O := by simpa using h q
theorem gamBound_5 {x : ι → σ.Q} {i} (h : x i = 1) (j) : σ.gam ![1, x j] ≤ σ.gam x := by
  simpa using σ.multiplicativeIff ![1, x j] x (fun e => one_ne_zero (congrFun e 0)) 1 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one, pow_one]
    exact Finset.sup_le (Fin.forall_fin_two.2 ⟨fun _ => (congrArg O.valuation h).ge.trans (valuationBound_26 O x i),
      fun _ => valuationBound_26 O x j⟩)
theorem gamEqZero_11 {x : ι → σ.Q} (h : ∀ i, ∃ q : ℚ, x i = q) : σ.gam x = 0 := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact σ.gamEqZero 0
  simpa using σ.multiplicativeIff x x x0 1 0 one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, pow_zero]
    exact Finset.sup_le fun i _ => (h i).elim fun q e => (O.valuation_le_one_iff _).2 (e ▸ algebraMapMembership_2 hO q)
theorem idealMemAdjoin {Ω : Type} [Field Ω] [CharZero Ω] [Algebra Ω σ.Q] (a : Ω) (hr : SubmoduleMatrixCondition (algebraMap Ω σ.Q a)) (h : IsAlgebraic ℚ a) :
    a ∈ (⊥ : IntermediateField ℚ Ω) := by
  have h1 : IsAlgebraic AlgebraicClosureCarrier (algebraMap Ω σ.Q a) :=
    h.ringHom_of_comp_eq (Rat.castHom AlgebraicClosureCarrier) (algebraMap Ω σ.Q) (RingHom.injective _) (RingHom.ext_rat _ _)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h1.isIntegral))
  obtain ⟨i, h2, q, h3⟩ := ((σ.repEqC c).and hr).exists
  refine IntermediateField.mem_bot.2 ⟨q, (algebraMap Ω σ.Q).injective ?_⟩
  rw [← hc, h2] at h3
  rw [← hc, h3]
  simp

end
end UniformBoundedness.subIff
