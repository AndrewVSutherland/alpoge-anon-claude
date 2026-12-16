import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubmoduleConditionMatrixCondition_3

open Module FunctionFieldCurves
open scoped NNReal Matrix

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}

theorem univEqMax {α : Type} {r s : ℕ} (φ : α → ℝ≥0) (f : Fin r → α) (g : Fin s → α) :
    (Finset.univ.sup fun i => φ (Fin.append f g i)) =
      max (Finset.univ.sup fun i => φ (f i)) (Finset.univ.sup fun j => φ (g j)) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact le_max_of_le_left (Finset.le_sup (f := fun i => φ (f i)) (Finset.mem_univ j))
    | right j =>
      rw [Fin.append_right]
      exact le_max_of_le_right (Finset.le_sup (f := fun j => φ (g j)) (Finset.mem_univ j))
  · refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun j _ => ?_)
    · have h := Finset.le_sup (f := fun i => φ (Fin.append f g i))
        (Finset.mem_univ (Fin.castAdd s j))
      rwa [Fin.append_left] at h
    · have h := Finset.le_sup (f := fun i => φ (Fin.append f g i))
        (Finset.mem_univ (Fin.natAdd r j))
      rwa [Fin.append_right] at h

theorem univEqMax_10 {n : ℕ} (φ : Fin (n + 1) → ℝ≥0) :
    Finset.univ.sup φ = max (Finset.univ.sup fun i => φ (Fin.castSucc i)) (φ (Fin.last n)) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.lastCases with
    | last => exact le_max_right _ _
    | cast j =>
      exact le_max_of_le_left (Finset.le_sup (f := fun i => φ (Fin.castSucc i)) (Finset.mem_univ j))
  · exact max_le (Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.le_sup (Finset.mem_univ _))

theorem appendEqSum {r s : ℕ} (a : Fin r → Ω) (a' : Fin s → Ω) (e : Fin r → V) (e' : Fin s → V) :
    ∑ i, Fin.append a a' i • Fin.append e e' i = ∑ i, a i • e i + ∑ j, a' j • e' j := by
  rw [Fin.sum_univ_add]
  simp

theorem appendInProof_7 {r s : ℕ} {e : Fin r → V} {e' : Fin s → V}
    (h : UnivSupCondition b ν (Fin.append e e')) :
    UnivSupCondition b ν e := by
  intro a
  have h1 := h (Fin.append a 0)
  rw [appendEqSum, univEqMax] at h1
  simpa using h1

theorem compApplySumIdentity {r n : ℕ} {e : Fin r → V} (h : UnivSupCondition b ν e) {σ : Fin n → Fin r}
    (hσ : Function.Injective σ) : UnivSupCondition b ν (e ∘ σ) := by
  classical
  intro a
  set A : Fin r → Ω := Function.extend σ a 0 with hA
  have hA1 : ∀ k, A (σ k) = a k := fun k => hσ.extend_apply a 0 k
  have hA0Impl : ∀ j, j ∉ Finset.univ.image σ → A j = 0 := fun j hj =>
    Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hj (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩)
  have hs : ∑ j, A j • e j = ∑ k, a k • (e ∘ σ) k := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image σ))
        fun j _ hj => by rw [hA0Impl j hj, zero_smul],
      Finset.sum_image fun x _ y _ hxy => hσ hxy]
    simp [hA1]
  rw [← hs, h]
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    by_cases hj : j ∈ Finset.univ.image σ
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
      rw [hA1]
      exact Finset.le_sup (f := fun k => b (a k)) (Finset.mem_univ k)
    · rw [hA0Impl j hj, map_zero]
      exact zero_le
  · refine Finset.sup_le fun k _ => ?_
    rw [← hA1]
    exact Finset.le_sup (f := fun j => b (A j)) (Finset.mem_univ _)

theorem sumIdentity_483 (nlImpl : ContinuousEtaleCoordinatesCondition Ω V V b) {W : Submodule Ω V} (hW : PeriodPairMatrixPrimData b ν W) :
    ∀ (n : ℕ) (ε : Fin n → V), LinearIndependent Ω ε → Submodule.span Ω (Set.range ε) ≤ W →
      ∃ M : Matrix (Fin n) (Fin n) Ω, (∀ i j, i < j → M i j = 0) ∧
        UnivSupCondition b ν fun i => ∑ j, M i j • ε j
  | 0, ε, _, _ => by
    obtain ⟨r, e, -, he⟩ := hW
    refine ⟨0, fun i => i.elim0, fun a => ?_⟩
    simpa using he.toFunEqZero
  | n + 1, ε, hi, hs => by
    obtain ⟨r₁, s₁, e₁, e₁', h₁, -, he₁⟩ := nlImpl.sub ν W _ hW hs
    have hL : PeriodPairMatrixPrimData b ν (Submodule.span Ω (Set.range ε)) := ⟨r₁, e₁, h₁, appendInProof_7 he₁⟩
    have hsub : Set.range (Fin.init ε) ⊆ Set.range ε := Set.range_subset_iff.2 fun i => ⟨_, rfl⟩
    have hi' : LinearIndependent Ω (Fin.init ε) := hi.comp _ (Fin.castSucc_injective n)
    obtain ⟨M, hM, hF⟩ := sumIdentity_483 nlImpl hW n (Fin.init ε) hi' ((Submodule.span_mono hsub).trans hs)
    obtain ⟨r, s, e, e', h, h', he⟩ := nlImpl.sub ν _ _ hL (Submodule.span_mono hsub)
    have hr : r = n := by
      have h2 := PeriodPairMatrixPrimData.finrankIdentity_3 (appendInProof_7 he) h
      rw [finrank_span_eq_card hi', Fintype.card_fin] at h2
      exact h2.symm
    have hrs : r + s = n + 1 := by
      have h2 := PeriodPairMatrixPrimData.finrankIdentity_3 he h'
      rw [finrank_span_eq_card hi, Fintype.card_fin] at h2
      exact h2.symm
    obtain rfl : s = 1 := by omega
    subst hr
    have hmem : Fin.append e e' (Fin.natAdd r 0) ∈ Submodule.span Ω (Set.range ε) :=
      h' ▸ Submodule.subset_span ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hmem
    rw [Fin.append_right] at hc
    refine ⟨Matrix.of fun i j =>
        Fin.lastCases (c j) (fun i' => Fin.lastCases 0 (fun j' => M i' j') j) i,
      fun i j hij => ?_, fun a => ?_⟩
    · induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.2 (Fin.le_last j))
      | cast i' =>
        induction j using Fin.lastCases with
        | last => simp
        | cast j' => simpa using hM i' j' (Fin.castSucc_lt_castSucc_iff.1 hij)
    have mulLeAdd : ∀ i', ∑ j, (Matrix.of fun i j => Fin.lastCases (c j)
        (fun i' => Fin.lastCases 0 (fun j' => M i' j') j) i : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω)
          (Fin.castSucc i') j • ε j = ∑ j', M i' j' • Fin.init ε j' := fun i' => by
      simp [Fin.sum_univ_castSucc, Fin.init]
    have hlast : ∑ j, (Matrix.of fun i j => Fin.lastCases (c j)
        (fun i' => Fin.lastCases 0 (fun j' => M i' j') j) i : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω)
          (Fin.last r) j • ε j = e' 0 := by
      simpa using hc
    rw [Fin.sum_univ_castSucc]
    simp only [mulLeAdd, hlast]
    set v := ∑ i', a (Fin.castSucc i') • ∑ j', M i' j' • Fin.init ε j' with hvImpl
    have hvm : v ∈ Submodule.span Ω (Set.range e) := by
      rw [h]
      exact Submodule.sum_mem _ fun i' _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j' _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j', rfl⟩))
    obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hvm
    have key := he (Fin.append c' fun _ => a (Fin.last r))
    rw [appendEqSum, univEqMax, hc'] at key
    have hv1 : ν v = Finset.univ.sup fun i => b (c' i) := by
      rw [← hc']
      exact appendInProof_7 he c'
    have hv2Impl : ν v = Finset.univ.sup fun i' => b (a (Fin.castSucc i')) := hF _
    rw [univEqMax_10 (fun i => b (a i)), ← hv2Impl, hv1]
    simpa using key

end Local


section Coord

variable {Ω : Type} [Field Ω] {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : (Fin r → Ω) → ℝ≥0}

theorem sumIdentity_746 (M ε : Matrix (Fin r) (Fin r) Ω) :
    (M * ε : Fin r → Fin r → Ω) = fun i => ∑ j, M i j • ε j := by
  funext i k
  simp [Matrix.mul_apply, Finset.sum_apply]

theorem valueNeZero_105 {M ε : Matrix (Fin r) (Fin r) Ω} (hM : ∀ i j, i < j → M i j = 0)
    (appendInProof_8 : UnivSupCondition b ν (M * ε)) (i : Fin r) : M i i ≠ 0 := by
  have hu : IsUnit (M * ε) := Matrix.linearIndependent_rows_iff_isUnit.1 appendInProof_8.linearIndependentGtPow
  have hd := ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular M fun k l existsDenCast => hM k l existsDenCast] at hd
  exact Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hd) i (Finset.mem_univ i)

theorem castLEEqSum {V : Type} [AddCommMonoid V] {n : ℕ} (h : n ≤ r) (g : Fin r → V)
    (hg : ∀ j : Fin r, n ≤ (j : ℕ) → g j = 0) : ∑ j, g j = ∑ l : Fin n, g (Fin.castLE h l) := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := Fin.castLE h)
    fun x _ y _ hxy => Fin.castLE_injective h hxy]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hg j ?_).symm
  by_contra hlt
  exact hj (Finset.mem_image.2 ⟨⟨j, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)

theorem integralIdentityEqCastLE_2 (nlImpl : ContinuousEtaleCoordinatesCondition Ω (Fin r → Ω) (Fin r → Ω) b) {M ε : Matrix (Fin r) (Fin r) Ω}
    (hM : ∀ i j, i < j → M i j = 0) (appendInProof_8 : UnivSupCondition b ν fun i => ∑ j, M i j • ε j) (hd : ∀ i, M i i ≠ 0)
    {n : ℕ} (h : n ≤ r) : integralIdentity Ω ν (fun k : Fin n => ε (Fin.castLE h k)) =
      (∏ k : Fin n, b (M (Fin.castLE h k) (Fin.castLE h k)))⁻¹ := by
  set IntermediateFieldBaseSubmoduleSum : Matrix (Fin n) (Fin n) Ω := Matrix.of fun k l => M (Fin.castLE h k) (Fin.castLE h l)
  have hdetImpl : IntermediateFieldBaseSubmoduleSum.det = ∏ k, M (Fin.castLE h k) (Fin.castLE h k) :=
    Matrix.det_of_isLowerTriangular IntermediateFieldBaseSubmoduleSum fun k l existsDenCast => hM _ _ ((Fin.castLE_lt_castLE_iff h).2 existsDenCast)
  have hdet0 : IntermediateFieldBaseSubmoduleSum.det ≠ 0 := hdetImpl ▸ Finset.prod_ne_zero_iff.2 fun k _ => hd _
  have hF : UnivSupCondition b ν fun k : Fin n => ∑ j, M (Fin.castLE h k) j • ε j :=
    compApplySumIdentity appendInProof_8 (σ := Fin.castLE h) (Fin.castLE_injective h)
  have mulLeAdd : ∀ k, ∑ j, M (Fin.castLE h k) j • ε j = ∑ l, IntermediateFieldBaseSubmoduleSum k l • ε (Fin.castLE h l) := fun k => by
    rw [castLEEqSum h]
    · rfl
    · intro j hj
      rw [hM _ _ (show Fin.castLE h k < j from Fin.lt_def.2 (by simp; omega)), zero_smul]
  have hpre : (fun k : Fin n => ε (Fin.castLE h k)) =
      fun k => ∑ l, IntermediateFieldBaseSubmoduleSum⁻¹ k l • ∑ j, M (Fin.castLE h l) j • ε j := by
    funext k
    simp_rw [mulLeAdd, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet0),
      Matrix.one_apply, ite_smul, one_smul, zero_smul]
    simp
  rw [hpre, nlImpl.integralIdentityEqProd ν n _ IntermediateFieldBaseSubmoduleSum⁻¹ hF, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, hdetImpl,
    map_prod]

theorem integralIdentityEqCastLE (nlImpl : ContinuousEtaleCoordinatesCondition Ω (Fin r → Ω) (Fin r → Ω) b) {M ε : Matrix (Fin r) (Fin r) Ω}
    (hM : ∀ i j, i < j → M i j = 0) (appendInProof_8 : UnivSupCondition b ν fun i => ∑ j, M i j • ε j) (hd : ∀ i, M i i ≠ 0)
    {n : ℕ} (h : n ≤ r) : logLeNatAbs (integralIdentity Ω ν (fun k : Fin n => ε (Fin.castLE h k))) =
      ∑ k : Fin n, -logLeNatAbs (b (M (Fin.castLE h k) (Fin.castLE h k))) := by
  rw [integralIdentityEqCastLE_2 nlImpl hM appendInProof_8 hd h, logInvEq, prodEqSum _ _ fun k _ => (Valuation.ne_zero_iff b).2 (hd _),
    Finset.sum_neg_distrib]

theorem stepEqNorm (nlImpl : ContinuousEtaleCoordinatesCondition Ω (Fin r → Ω) (Fin r → Ω) b) {M ε : Matrix (Fin r) (Fin r) Ω}
    (hM : ∀ i j, i < j → M i j = 0) (appendInProof_8 : UnivSupCondition b ν fun i => ∑ j, M i j • ε j) (hd : ∀ i, M i i ≠ 0)
    (i : Fin r) : logLeNatAbs (integralIdentity Ω ν (fun k : Fin (i + 1) => ε (Fin.castLE i.2 k))) -
      logLeNatAbs (integralIdentity Ω ν (fun k : Fin i => ε (Fin.castLE i.2.le k))) = -logLeNatAbs (b (M i i)) := by
  rw [integralIdentityEqCastLE nlImpl hM appendInProof_8 hd, integralIdentityEqCastLE nlImpl hM appendInProof_8 hd, Fin.sum_univ_castSucc]
  have e1 : ∀ k : Fin i, Fin.castLE i.2 (Fin.castSucc k) = Fin.castLE i.2.le k :=
    fun k => Fin.ext rfl
  have e2 : Fin.castLE i.2 (Fin.last i) = i := Fin.ext rfl
  simp only [e1, e2]
  ring

end Coord

end Arithmetic.Parshin.CanonicalClassInequality.SubmoduleConditionMatrixCondition_3

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves SubmoduleConditionMatrixCondition_3
open scoped NNReal Matrix

theorem spanRangeNorm : GroundConditionCondition := by
  intro k L Ω _ _ _ t h r ν hν ε hε
  have nlImpl : ∀ b : FieldPointAbsoluteValueStrictData L t, ContinuousEtaleCoordinatesCondition Ω (Fin r → Ω) (Fin r → Ω) b.1 := fun b =>
    k.spanRange_3.norm Ω (Fin r → Ω) (Fin r → Ω) b.1
  have dl := k.spanRange_3.degree L Ω t h (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  have aevalEqZero := k.meanInProof h
  have hli : LinearIndependent Ω ε := Matrix.linearIndependent_rows_of_det_ne_zero hε
  have hpre : ∀ n (hn : n ≤ r), LinearIndependent Ω fun k : Fin n => ε (Fin.castLE hn k) :=
    fun n hn =>
    hli.comp _ (Fin.castLE_injective hn)
  have hspanImpl : ∀ n (hn : n ≤ r), Submodule.span Ω (Set.range fun k : Fin n => ε (Fin.castLE hn k)) =
      Submodule.span Ω (ε '' {j | (j : ℕ) < n}) := fun n hn => by
    congr 1
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨Fin.castLE hn k, k.2, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  have hdegImpl : ∀ n (hn : n ≤ r),
      SubmoduleColIdentityCondition (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (integralIdentity Ω (ν b) fun k : Fin n => ε (Fin.castLE hn k))) ∧
      integralIdentity_2 ν (Submodule.span Ω (ε '' {j | (j : ℕ) < n})) =
        eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (integralIdentity Ω (ν b) fun k : Fin n => ε (Fin.castLE hn k)) :=
    fun n hn => by
    obtain ⟨h1, h2, -⟩ := dl.basis ν n _ (dl.sub ν ⊤ _ hν le_top) (hpre n hn)
    exact ⟨h1, hspanImpl n hn ▸ h2⟩
  have hstepImpl : ∀ i : Fin r, polynomialIdentity_2 (Ω := Ω) ν ε i =
      integralIdentity_2 ν (Submodule.span Ω (ε '' {j | (j : ℕ) < i + 1})) -
        integralIdentity_2 ν (Submodule.span Ω (ε '' {j | (j : ℕ) < i})) := by
    intro i
    have e1 : {j | j ≤ i} = {j : Fin r | (j : ℕ) < i + 1} := by
      ext j
      exact Fin.le_def.trans Nat.lt_succ_iff.symm
    have e2 : {j | j < i} = {j : Fin r | (j : ℕ) < i} := by
      ext j
      exact Fin.lt_def
    simp only [polynomialIdentity_2, e1, e2]
  refine ⟨⟨fun b => (sumIdentity_483 (nlImpl b) (hν.1 b) r ε hli le_top).choose, fun b => ?_⟩, ?_, ?_⟩
  · obtain ⟨hm, hon⟩ := (sumIdentity_483 (nlImpl b) (hν.1 b) r ε hli le_top).choose_spec
    exact ⟨hm, (sumIdentity_746 _ ε) ▸ hon⟩
  · rw [Finset.sum_congr rfl fun i _ => hstepImpl i,
      Fin.sum_univ_eq_sum_range (fun n => integralIdentity_2 ν (Submodule.span Ω (ε '' {j | (j : ℕ) < n + 1})) -
        integralIdentity_2 ν (Submodule.span Ω (ε '' {j | (j : ℕ) < n}))) r,
      Finset.sum_range_sub (fun n => integralIdentity_2 ν (Submodule.span Ω (ε '' {j : Fin r | (j : ℕ) < n})))]
    have htop : Submodule.span Ω (ε '' {j : Fin r | (j : ℕ) < r}) = ⊤ := by
      rw [← hspanImpl r le_rfl]
      exact (hpre r le_rfl).span_eq_top_of_card_eq_finrank' (by simp)
    have hbot : integralIdentity_2 ν (Submodule.span Ω (ε '' {j : Fin r | (j : ℕ) < 0})) = 0 := by
      rw [(hdegImpl 0 (Nat.zero_le r)).2]
      have e : (fun b : FieldPointAbsoluteValueStrictData L t =>
          logLeNatAbs (integralIdentity Ω (ν b) fun k : Fin 0 => ε (Fin.castLE (Nat.zero_le r) k))) = 0 := by
        funext b
        simp [integralIdentity, logLeNatAbs]
      rw [e]
      exact aevalEqZero.vInProof.aevalIff
    rw [htop, hbot, sub_zero]
  · intro m hm i
    have appendInProof_8 : ∀ b : FieldPointAbsoluteValueStrictData L t, UnivSupCondition b.1 (ν b) fun i => ∑ j, m b i j • ε j := fun b =>
      (sumIdentity_746 (m b) ε) ▸ (hm b).2
    have hd : ∀ (b : FieldPointAbsoluteValueStrictData L t) j, m b j j ≠ 0 := fun b => valueNeZero_105 (hm b).1 (hm b).2
    have hφ : (fun b : FieldPointAbsoluteValueStrictData L t => -logLeNatAbs (b.1 (m b i i))) = fun b =>
        logLeNatAbs (integralIdentity Ω (ν b) fun k : Fin (i + 1) => ε (Fin.castLE i.2 k)) -
          logLeNatAbs (integralIdentity Ω (ν b) fun k : Fin i => ε (Fin.castLE i.2.le k)) := by
      funext b
      exact (stepEqNorm (nlImpl b) (hm b).1 (appendInProof_8 b) (hd b) i).symm
    have h1 := hdegImpl (i + 1) i.2
    have h0 := hdegImpl i i.2.le
    refine ⟨fun b => hd b i, ?_, ?_⟩
    · rw [hφ]
      exact aevalEqZero.map₂ (fun x y => x - y) _ _ (by simp) h1.1 h0.1
    · rw [hφ, hstepImpl, h1.2, h0.2]
      exact SmulPlaceReadConditionSInfData.intermediateFieldGt aevalEqZero.vInProof aevalEqZero.both h1.1 h0.1

end Arithmetic.Parshin.CanonicalClassInequality
