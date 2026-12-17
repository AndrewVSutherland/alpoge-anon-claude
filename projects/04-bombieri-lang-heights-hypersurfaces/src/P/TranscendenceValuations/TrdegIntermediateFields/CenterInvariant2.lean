import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.UncountableBaseFields.Subalgebra
import P.TranscendenceValuations.UncountableBaseFields.Prods
import P.TranscendenceValuations.TrdegIntermediateFields.Subring
set_option autoImplicit false

namespace UniformPoints.PowLePowRightValuationTheory.C
open UniformBounds Set IntermediateField Filter
open UniformPoints.ValueGroupValuationLeOneIffTheory.W (intermediateFieldBound valuationBound_28)
open UniformPoints.P (matrixInProof_19 BallEvalCondition_3)
open UniformBoundedness.ReductionModP.J (evalInProof)
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}

theorem varAtlas (polynomialInProof : UniformPoints.W.SubmoduleCondition_20) (subMembership : UniformBounds.SubringSubCondition) (isHomogeneousIdentity : subringInProof_4 z D) (T : Finset K) (t0 : 0 ∉ T) : ∃ Ξ : Finset K, UniformPoints.W.submonoidEnd_2 k σ (T : Set K) Ξ := by
  classical
  obtain ⟨c, -, al⟩ := polynomialInProof
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  have f := subringInProof_255 isHomogeneousIdentity e.symm
  obtain ⟨θ, top⟩ := monicEqAlgebraMap f
  have zilberPinkConjectureEqToL : ∀ τ, ∀ᶠ s in atTop, UniformPoints.W.TrdegOverCondition k (z ∘ e.symm) s ![τ] := fun τ => by
    obtain ⟨d, d0, l, h⟩ := subMembership k K _ _ (z ∘ e.symm) ![τ] fun i => f.tb.isAlgebraic_field.1 _
    exact (eventually_ge_atTop l).mono fun s le => ⟨d, d0, fun O o => (h O o).trans (pow_le_pow_right' (oneBound_2 _ O) le)⟩
  obtain ⟨s, ⟨q1Impl, q2Impl⟩, q3Impl, q4Impl, q5⟩ := (((eventually_ge_atTop (Fintype.card σ)).and (eventually_ge_atTop (Module.finrank (adjoin k (range (z ∘ e.symm))) K))).and
    ((eventually_ge_atTop T.card).and ((zilberPinkConjectureEqToL θ).and ((eventually_all_finset T).2 fun τ _ => zilberPinkConjectureEqToL τ)))).exists
  obtain ⟨Ξ, -, -, comapIffValuation⟩ := al s _ k K (z ∘ e.symm) θ T ⟨q1Impl, f.tb, top, q2Impl, q3Impl, t0, fun τ m => by
    rcases (by simpa using m : τ = θ ∨ τ ∈ T) with rfl | q
    exacts [q4Impl, q5 τ q]⟩
  refine ⟨Ξ, fun O o => ?_⟩
  obtain ⟨A, β, h, a, b, ⟨c1, c2, c3Impl⟩, u, mkSingle, baseSuppIdentity, d⟩ := comapIffValuation O o
  exact ⟨A, β, h ∘ e, a, b, ⟨c1, c2, fun i => c3Impl _⟩, fun O o m q τ w => u O o m q τ (Or.imp_right (fun ⟨i, y⟩ => ⟨e i, y⟩) w), mkSingle ∘ e, subringInProof_255 baseSuppIdentity e, fun i => d _⟩

theorem centerInvariant (subgroupInProof_5 : UniformPoints.W.AddSubgroupRowCondition) (symGt : UniformPoints.W.SubalgebraValuationCondition_3) (uniformBounds : UniformBounds.UpdateSubringCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (isHomogeneousIdentity : subringInProof_4 z D) {T : Set K} {A A' : Finset K} {β : K} {h : σ → K} (addBound_2 : UniformPoints.W.MvPolynomialTotalDegreeCondition k T A β h)
    (s1' : A ⊆ A') (s2' : ∀ c ∈ A', c ∈ A ∨ c ∈ T ∨ c = 0) {O : ValuationSubring K} (pa : UniformPoints.W.Pa k σ A' O) {π g : K} (un : IooCarrierCondition O π) {m : ℕ} :
    (O.valuation β = 1 → BoundedByJacobianPower D O m g 1 → g * ((∏ j, h j) / evalInProof D h) ^ m ∈ O) ∧
      (O.valuation β < 1 → ∀ r ≤ m, BoundedByJacobianPower D O m (g * π ^ (m - r)) 1 → O.valuation (g * ((∏ j, h j) / evalInProof D h) ^ m) ≤ O.valuation π ^ r) := by
  obtain ⟨mkSingle, baseSuppIdentity, ddImpl⟩ := addBound_2.aevalEqPolynomial
  obtain ⟨J0Impl, hJImpl⟩ := (vEqZero k K isHomogeneousIdentity.fg σ h baseSuppIdentity.tb).2 z D isHomogeneousIdentity
  have st := fun i => subgroupInProof_5 k K isHomogeneousIdentity.fg σ A' O (h i • mkSingle i) pa
  obtain ⟨a1, u, i, du, -⟩ := pa
  obtain ⟨comapInProof, -, -, mulLePow, -⟩ := uniformBounds k K isHomogeneousIdentity.fg σ O u i du
  obtain ⟨R, r1, r2, addBound⟩ : ∃ R : Subalgebra k K, (∀ b ∈ A', b ∈ R) ∧ adjoin k (R : Set K) = ⊤ ∧ ∀ i, ∀ a ∈ R, a ∈ O ∧ (h i • mkSingle i) a ∈ R := by
    have l : ∀ a, UniformPoints.W.subalgebraInProof k A a → a ∈ Algebra.adjoin k ({a | UniformPoints.W.subalgebraInProof k A a} ∪ (A' : Set K)) := fun a m => Algebra.subset_adjoin (.inl m)
    refine ⟨Algebra.adjoin k ({a | UniformPoints.W.subalgebraInProof k A a} ∪ (A' : Set K)), fun b m => Algebra.subset_adjoin (.inr m),
      top_unique ((RangeSubsetIffTowerTopOfSubalgebraTheory.W.adjoinEqTop_10 baseSuppIdentity.tb addBound_2.mem.2.2).ge.trans (adjoin.mono k _ _ l)), fun i a m => ?_⟩
    induction m using Algebra.adjoin_induction with
    | mem a m =>
      rcases m with m | m
      · exact ⟨m O comapInProof.2 fun b q => a1 b (s1' q), l _ ((ddImpl i).2 a m)⟩
      refine ⟨a1 a m, ?_⟩
      rcases eq_or_ne a 0 with rfl | a0
      · rw [map_zero]
        exact zero_mem _
      refine (s2' a m).elim (fun q => l _ ((ddImpl i).2 a fun O _ w => w a q)) fun q => ?_
      rw [← div_mul_cancel₀ ((h i • mkSingle i) a) a0]
      exact mul_mem (l _ ((symGt k K isHomogeneousIdentity.fg σ h mkSingle baseSuppIdentity T A β addBound_2).1 i a (q.resolve_right a0))) (Algebra.subset_adjoin (.inr m))
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact ⟨comapInProof.2 c, zero_mem _⟩
    | add a b _ _ p q =>
      rw [map_add]
      exact ⟨add_mem p.1 q.1, add_mem p.2 q.2⟩
    | mul a b measureInProof_2 submoduleInProof_8 p q =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨mul_mem p.1 q.1, add_mem (mul_mem measureInProof_2 q.2) (mul_mem submoduleInProof_8 p.2)⟩
  refine ⟨fun _ ⟨w, hOMembership_4, hw⟩ => ?_, fun e r l a => ?_⟩
  · rw [hJImpl mkSingle baseSuppIdentity w] at hw
    have := intermediateFieldBound (N := 1) J0Impl one_ne_zero hw (valuationBound_28 O _ h (fun _ => 1) i (fun _ => one_mem _) fun a b =>
      ((O.valuation_le_one_iff _).2 ((st a).1 R r1 r2 (addBound a) _ trivial (hOMembership_4 b))).trans_eq (map_one _).symm) (pow_one _).le
    rwa [pow_one, one_pow, div_one] at this
  · have hw := ((uniformBounds_2 k K isHomogeneousIdentity.fg σ z D isHomogeneousIdentity O comapInProof).2.1 _ i m _ 1 (mulLePow π un) (by rwa [Function.update_self])).1 a
    rw [hJImpl mkSingle baseSuppIdentity] at hw
    exact overEqLift l un.1 (intermediateFieldBound J0Impl un.1 hw ((valuationBound_28 O _ h _ i (uniformBounds k K isHomogeneousIdentity.fg σ O _ i (mulLePow π un)).2.1 fun a b => (st a).2 β addBound_2.mem.2.1 e
      (fun c q => (addBound a _ (addBound a c (r1 c q)).2).1) ((ddImpl a).1 O comapInProof.2 fun b q => a1 b (s1' q)) _).trans_eq (by rw [Function.update_self])) (pow_one _).le)

theorem uniformPoints_52 (polynomialInProof : UniformPoints.W.SubmoduleCondition_20) (ht2Impl : UniformPoints.W.IsAlgebraicAdjoinCondition) (subgroupInProof_5 : UniformPoints.W.AddSubgroupRowCondition) (symGt : UniformPoints.W.SubalgebraValuationCondition_3) (uniformPoints_53 : UniformPoints.P.SubringEvalCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (existsMvPolynomialTotalDegree : UniformBounds.IsIntegralComapCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (subMembership : UniformBounds.SubringSubCondition) :
    UniformPoints.C.ValuationSubringMatrixCondition_2 := by
  intro k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity ι _ b μ w ⟨T₀, h₀⟩ hμ
  classical
  have m1 : ∀ O : ValuationSubring K, (∀ i, b i ∈ O) → 0 < μ O ∧ μ O ≤ w := fun O o => by
    have := hμ O
    rwa [ite_eq_left o] at this
  have prodEqMul : ∀ O : ValuationSubring K, (¬ ∀ i, b i ∈ O) → μ O = 0 := fun O o => by
    have := hμ O
    rwa [ite_eq_right o] at this
  obtain ⟨B, hB⟩ : ∃ B : Finset K, ∀ c, c ∈ B ↔ c ∈ range b := ⟨_, fun c => (finite_range b).mem_toFinset⟩
  obtain ⟨Ξ, comapIffValuation⟩ := varAtlas polynomialInProof subMembership isHomogeneousIdentity ((T₀ ∪ B).erase 0) (Finset.notMem_erase _ _)
  obtain ⟨N, inlInr_2, hN⟩ := logHeightBound (σ := σ) vEqZero uniformBounds existsMvPolynomialTotalDegree fg (Ξ ∪ B).finite_toSet
  obtain ⟨W, fWImpl, w1Impl, w2Impl⟩ : ∃ W : Set K, W.Finite ∧ (∀ c ∈ Ξ ∪ B, c ∈ W) ∧ ∀ a ∈ Ξ, ∀ c ∈ Ξ, ∀ p ≤ N * w * N, ∀ q ≤ N * w * N, a ^ p / c ^ q ∈ W :=
    have f := Ξ.finite_toSet.image2 (fun (a : K) (p : ℕ) => a ^ p) (finite_Iic (N * w * N))
    ⟨_, (Ξ ∪ B).finite_toSet.union (f.image2 (· / ·) f), fun c m => .inl m, fun a u c v p l q l' => .inr ⟨_, ⟨a, u, p, l, rfl⟩, _, ⟨c, v, q, l', rfl⟩, rfl⟩⟩
  obtain ⟨x, -, -, ch⟩ := MtCardLtOfInjectiveOfNotMemTheory.W.prodsImpl (Subtype.val : fWImpl.toFinset → K)
  refine ⟨_, x, {O | ∃ (u : σ → K) (i : σ), IsTranscendenceBasisValuation k O u i ∧ ∀ j ≠ i, u j ∈ W}, fun O ⟨u, i, d, q⟩ => (ch O).imp fun c e => ⟨e.1, e.2.1, u, i, d, fun j n =>
    e.2.2 _ ⟨⟨_, fWImpl.mem_toFinset.2 (q j n)⟩, rfl⟩ ((uniformBounds k K fg σ O u i d).2.1 j)⟩, (finite_iUnion fun i : {i // b i ≠ 0} => valuationSubringValuation (σ := σ) vEqZero uniformBounds existsMvPolynomialTotalDegree fg fWImpl (inv_ne_zero i.2)).subset
      fun O o => ?_, fun m g H => Submodule.subset_span fun O comapInProof π un => ?_⟩
  · obtain ⟨i, n⟩ := not_forall.1 fun q : ∀ i, b i ∈ O => (m1 O q).1.ne' o.2
    refine mem_iUnion.2 ⟨⟨i, fun q => n (by rw [q]; exact zero_mem _)⟩, ?_, o.1⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 n))
  obtain ⟨A, β, h, hSym, subInProof_48, addBound_2⟩ := comapIffValuation O comapInProof.2
  replace hSym := Finset.coe_subset.1 hSym
  obtain ⟨hOrd, hValuePos_27, hA⟩ := addBound_2.mem
  obtain ⟨mkSingle, baseSuppIdentity, -⟩ := addBound_2.aevalEqPolynomial
  have h0 : ∀ j, h j ≠ 0 := baseSuppIdentity.tb.1.ne_zero
  have loc : ∀ A' : Finset K, A ⊆ A' → A' ⊆ A ∪ B → ∀ O', UniformPoints.W.Pa k σ A' O' → ∃ π', IooCarrierCondition O' π' ∧ (∀ a ∈ A, a ≠ 0 → O'.valuation π' ^ N ≤ O'.valuation a) ∧
      ((O'.valuation β = 1 ∧ (∀ j, O'.valuation (h j) = 1) ∧ g * ((∏ j, h j) / evalInProof D h) ^ m ∈ O') ∨
        O'.valuation β < 1 ∧ O'.valuation (g * ((∏ j, h j) / evalInProof D h) ^ m) ≤ O'.valuation π' ^ (m ⌈/⌉ μ O')) := fun A' s1' s2' O' pa => by
    have kkImpl := fun π' u => centerInvariant subgroupInProof_5 symGt uniformBounds uniformBounds_2 vEqZero isHomogeneousIdentity addBound_2 s1' (fun c q => (Finset.mem_union.1 (s2' q)).imp_right fun q => or_iff_not_imp_right.2 fun n =>
      Finset.mem_coe.2 (Finset.mem_erase.2 ⟨n, Finset.mem_union_right _ q⟩)) pa (π := π') (g := g) u (m := m)
    obtain ⟨a1, u, i, du, powMemMem⟩ := pa
    have hUnionSubsetUnionIdentity := fun j n => Finset.union_subset_union hSym (Finset.Subset.refl B) (s2' (powMemMem j n))
    obtain ⟨hComapIdentity_4, -, ⟨π', subfieldIdentity_3⟩, -⟩ := uniformBounds k K fg σ O' u i du
    have am := H O' ⟨u, i, du, fun j n => w1Impl _ (hUnionSubsetUnionIdentity j n)⟩ π' subfieldIdentity_3
    refine ⟨π', subfieldIdentity_3, fun a q a0 => hN a (Finset.mem_coe.2 (Finset.mem_union_left _ (hSym q))) a0 O' u i π' du hUnionSubsetUnionIdentity subfieldIdentity_3,
      ((O'.valuation_le_one_iff β).2 (a1 β (s1' hOrd))).eq_or_lt.imp (fun e => ?_) fun e => ⟨e, (kkImpl π' subfieldIdentity_3).2 e _ (ProdLeOneLinearOrderedCommGroupTheory.P.mBound_12 _ _) am⟩⟩
    have unitsEqMul := addBound_2.unit O' hComapIdentity_4.2 (fun c q => a1 c (s1' q)) e
    rw [h₀ O' hComapIdentity_4 fun t q => (eq_or_ne t 0).elim (fun n => by rw [n]; exact zero_mem _) fun n => (O'.valuation_le_one_iff t).1
      (unitsEqMul t (.inl (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨n, Finset.mem_union_left _ q⟩)))).le, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at am
    exact ⟨e, fun j => unitsEqMul _ (.inr ⟨j, rfl⟩), (kkImpl π' subfieldIdentity_3).1 e am⟩
  obtain ⟨l1, l2Impl⟩ := uniformPoints_53 k K fg σ z D isHomogeneousIdentity μ O h mkSingle m g 1 comapInProof baseSuppIdentity (fun j => subInProof_48 _ (hA j)) one_ne_zero
  rw [div_one, map_one] at l1 l2Impl
  generalize g * ((∏ j, h j) / evalInProof D h) ^ m = G at loc l1 l2Impl
  have hLocIdentity_8 : G ∈ O := ht2Impl k K fg σ z D isHomogeneousIdentity A (ValueGroupValuationLeOneIffTheory.W.vanishingIdealIff baseSuppIdentity.tb hA) G (fun O' pa => (loc A subset_rfl Finset.subset_union_left O' pa).elim fun π' q => q.2.2.elim (fun e => e.2.2)
    fun e => (O'.valuation_le_one_iff G).1 (e.2.trans (pow_le_one₀ zero_le q.1.2.1.le))) O comapInProof.2 subInProof_48
  refine (Classical.em (BallEvalCondition_3 k O h)).elim (fun lp => ?_) fun n => l1 n hLocIdentity_8 π un
  refine (Classical.em (∀ i, b i ∈ O)).elim (fun subInProof_39 => ?_) fun n => (l2Impl lp).2.2 ⟨hLocIdentity_8, fun _ => by rw [prodEqMul O n, ceilDiv_zero]; exact Nat.zero_le _⟩ π un
  have grpOverEqSpan : ∀ O', UniformPoints.W.Pa k σ (A ∪ B) O' → G ^ (N * w) / β ^ m ∈ O' ∧ ∀ j, β ^ N / h j ∈ O' := fun O' pa => by
    obtain ⟨π', subfieldIdentity_3, rangeLeStar, q⟩ := loc _ Finset.subset_union_left subset_rfl O' pa
    have mm := m1 O' fun i => pa.1 _ (Finset.mem_union_right _ ((hB _).2 ⟨i, rfl⟩))
    simp only [ValueGroupValuationLeOneIffTheory.W.natDegreeBound (pow_ne_zero m hValuePos_27), ValueGroupValuationLeOneIffTheory.W.natDegreeBound (h0 _), map_pow]
    rcases q with ⟨e, e', e''⟩ | ⟨e, e'⟩
    · exact ⟨(pow_le_one₀ zero_le ((O'.valuation_le_one_iff G).2 e'')).trans_eq (by rw [e, one_pow]), fun j => le_of_eq (by rw [e, e', one_pow])⟩
    · exact ⟨((pow_le_pow_left₀ zero_le e' _).trans_eq (pow_mul _ _ _).symm).trans ((pow_le_pow_of_le_one zero_le subfieldIdentity_3.2.1.le (padicIntDistinct mm.1 mm.2 N)).trans
        ((pow_mul _ _ _).trans_le (pow_le_pow_left₀ zero_le (rangeLeStar β hOrd hValuePos_27) m))), fun j => (pow_le_pow_left₀ zero_le (subfieldIdentity_3.2.2 β e) N).trans (rangeLeStar _ (hA j) (h0 j))⟩
  have I := fun a q => ht2Impl k K fg σ z D isHomogeneousIdentity (A ∪ B) (ValueGroupValuationLeOneIffTheory.W.vanishingIdealIff baseSuppIdentity.tb fun j => Finset.mem_coe.2 (Finset.mem_union_left _ (hA j))) a q O comapInProof.2 fun c q =>
    (Finset.mem_union.1 q).elim (subInProof_48 c) fun q => ((hB c).1 q).elim fun i e => e ▸ subInProof_39 i
  have i1Impl := (ValueGroupValuationLeOneIffTheory.W.natDegreeBound (pow_ne_zero m hValuePos_27)).1 (I _ fun O' pa => (grpOverEqSpan O' pa).1)
  have i2Impl := fun j => (ValueGroupValuationLeOneIffTheory.W.natDegreeBound (h0 j)).1 (I _ fun O' pa => (grpOverEqSpan O' pa).2 j)
  simp only [map_pow] at i1Impl i2Impl
  rcases le_total (O.valuation β) (O.valuation π ^ (N * w)) with q | q
  · refine (l2Impl lp).2.2 ⟨hLocIdentity_8, fun EvalEvalCondition => (ProdLeOneLinearOrderedCommGroupTheory.P.mBound_12 _ _).trans ((valuationBound_56 comapInProof.1 un hLocIdentity_8 EvalEvalCondition m).1 (le_of_pow_le_pow_left₀
      (mul_ne_zero inlInr_2 ((m1 O subInProof_39).1.trans_le (m1 O subInProof_39).2).ne') zero_le ?_))⟩ π un
    exact i1Impl.trans ((pow_le_pow_left₀ zero_le q m).trans_eq (pow_right_comm _ _ _))
  obtain ⟨i, y, valueEqZero_14, -, r⟩ := lp
  have ol := fun j => (valuationBound_56 comapInProof.1 un (subInProof_48 _ (hA j)) (h0 j) (N * w * N)).2 ((pow_mul _ _ _).trans_le ((pow_le_pow_left₀ zero_le q N).trans (i2Impl j)))
  exact H O ⟨y, i, valueEqZero_14, fun j n => Set.mem_of_eq_of_mem (r j n) (w2Impl _ (hSym (hA j)) _ (hSym (hA i)) _ (ol i) _ (ol j))⟩ π un

end UniformPoints.PowLePowRightValuationTheory.C
