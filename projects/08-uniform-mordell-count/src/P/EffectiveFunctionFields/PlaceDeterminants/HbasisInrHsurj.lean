module
public import P.EffectiveFunctionFields.PlaceDeterminants.BoundConditionCondition
import P.EffectiveVojtaInequality.UltrafilterFrames.SubmoduleDerivation
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
open AbcStatement Module MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
open Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.System
open Fintype (card)

private theorem supportBound {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [show (P + Q).coeff a = P.coeff a + Q.coeff a from by simp]
      exact Int.natAbs_add_le _ _

private theorem mvPolynomialEqOne_36 {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  classical
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, boundedDegree h hb, he⟩

private theorem boundedDegreeCard_10 {ι : Type} [Fintype ι] : Bounded (card ι + 1) (∑ i,
    X i : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_), ?_⟩
  · rw [MvPolynomial.totalDegree_X]
    omega
  · have key : ∀ s : Finset ι, ∑ a ∈ (∑ i ∈ s, X i : MvPolynomial ι ℤ).support,
        ((∑ i ∈ s, X i : MvPolynomial ι ℤ).coeff a).natAbs ≤ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
        refine (supportBound _ _).trans ?_
        rw [mvPolynomialEqOne_36]
        omega
    have h2 : card ι ≤ 2 ^ (card ι + 1) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    exact (key Finset.univ).trans (by rw [Finset.card_univ]; exact h2)

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [MvPolynomial.totalDegree_one]; omega, ?_⟩
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, MvPolynomial.support_monomial]
  simpa using Nat.one_le_two_pow

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y (0 : K) := by
  refine ⟨X none, MvPolynomial.X_ne_zero _, ⟨by rw [MvPolynomial.totalDegree_X], ?_⟩, by simp⟩
  rw [mvPolynomialEqOne_36]
  norm_num

private abbrev indepInProof_4 (S : EtaleCoordinates) (h : AlgebraicIndependent ℚ S.y) : FieldCharZeroCharZeroQuotData where
  K := S.K
  τ := Fin S.m ⊕ Fin S.s
  y := S.y
  indep := h

private theorem algOfSizeMembership {G : ℕ →
    ℕ} (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) {S : EtaleCoordinates} (h : AlgebraicIndependent ℚ S.y)
    {ℓ : ℕ} {ι : Type} [Fintype ι] (t : ι → S.K) (ht : ∀ i,
        AlgOfSize ℓ S.y (t i)) (hc : card ι + 1 ≤ ℓ) :
    AlgOfSize (G ℓ) S.y (∑ i, t i) :=
  (hR (indepInProof_4 S h) ℓ ι).1 t _ ht ⟨∑ i, X i, 1, boundedDegree hc boundedDegreeCard_10, boundedDegreeMvPolynomial_2 ℓ,
      by simp, by simp [MvPolynomial.aeval_X]⟩

private theorem sumIdentity_9 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (c : ι → K)
    (d : ι → Derivation ℚ K K) (x : K) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem sizeBound_2 {S : EtaleCoordinates} {g g' : ℕ} (h : g ≤ g') (hS : S.CardNatAbsCondition g) : S.CardNatAbsCondition g' :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => algOfSize h (hS.size.1 j),
    fun l => algOfSize h (hS.size.2.1 l), fun i => algOfSize h (hS.size.2.2 i)⟩

private theorem arithmeticInProof_55 {S : EtaleCoordinates} {g g' : ℕ} (h : g ≤ g') {κ : Type} {v : κ →
    Derivation ℚ S.K S.K}
    (hvImpl : S.LinearIndependentCondition g v) : S.LinearIndependentCondition g' v :=
  ⟨hvImpl.1, hvImpl.2.1, fun a i => algOfSize h (hvImpl.2.2 a i)⟩

private theorem linearIndependentDual (S : EtaleCoordinates) : LinearIndependent S.K S.D := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun d : Derivation ℚ S.K S.K => d (S.T j)) hc
  simp only [sumIdentity_9, S.dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ,
    ite_true, Derivation.zero_apply] at h
  exact h

theorem hbasisInrHsurj : LiftBoundConditionCondition_3 := by
  intro hzInProof hbasisInr _ G G' hL hSLImpl hDL S g n r' v f γ hS hvImpl hn hAevalNeZero_6 hinv hSubMemIdeal_2 hsurj hinj
  classical
  have hG : ValuationCondition G := hL.1
  obtain ⟨hA, hR, -⟩ := hSLImpl
  set W := Submodule.span S.K (Set.range v) with hWdef
  have hind : AlgebraicIndependent ℚ S.y := hS.indep
  have hsucc : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have up : ∀ {i j : ℕ} {x : S.K}, i ≤ j → AlgOfSize (G^[i] g) S.y x → AlgOfSize (G^[j] g) S.y x :=
    fun h hx => algOfSize (hG.powLeSize h le_rfl) hx
  have hcard : ∀ {i k : ℕ}, 1 ≤ i → k ≤ g → k + 1 ≤ G^[i] g := by
    intro i k hi hk
    have := hG.addLeMax i g
    omega
  have add' : ∀ {i : ℕ} {a b : S.K}, AlgOfSize (G^[i] g) S.y a → AlgOfSize (G^[i] g) S.y b →
      AlgOfSize (G^[i + 1] g) S.y (a + b) := fun ha hb => by
    rw [← hsucc]; exact (hA (indepInProof_4 S hind) _ _ _ ha hb).1
  have mul' : ∀ {i : ℕ} {a b : S.K}, AlgOfSize (G^[i] g) S.y a → AlgOfSize (G^[i] g) S.y b →
      AlgOfSize (G^[i + 1] g) S.y (a * b) := fun ha hb => by
    rw [← hsucc]; exact (hA (indepInProof_4 S hind) _ _ _ ha hb).2.1
  have neg' : ∀ {i : ℕ} {a : S.K}, AlgOfSize (G^[i] g) S.y a → AlgOfSize (G^[i + 1] g) S.y (-a) :=
    fun ha => by rw [← hsucc]; exact (hA (indepInProof_4 S hind) _ _ _ ha ha).2.2.1
  have inv' : ∀ {i : ℕ} {a : S.K}, AlgOfSize (G^[i] g) S.y a → AlgOfSize (G^[i + 1] g) S.y a⁻¹ :=
    fun ha => by rw [← hsucc]; exact (hA (indepInProof_4 S hind) _ _ _ ha ha).2.2.2.1
  have sub' : ∀ {i : ℕ} {a b : S.K}, AlgOfSize (G^[i] g) S.y a → AlgOfSize (G^[i] g) S.y b →
      AlgOfSize (G^[i + 2] g) S.y (a - b) := fun ha hb => by
    rw [sub_eq_add_neg]; exact add' (up (Nat.le_succ _) ha) (neg' hb)
  have div' : ∀ {i : ℕ} {a b : S.K}, AlgOfSize (G^[i] g) S.y a → AlgOfSize (G^[i] g) S.y b →
      AlgOfSize (G^[i + 2] g) S.y (a / b) := fun ha hb => by
    rw [div_eq_mul_inv]; exact mul' (up (Nat.le_succ _) ha) (inv' hb)
  have sum' : ∀ {i k : ℕ} (t : Fin k → S.K), 1 ≤ i → k ≤ g → (∀ j, AlgOfSize (G^[i] g) S.y (t j)) →
      AlgOfSize (G^[i + 1] g) S.y (∑ j, t j) := fun t hi hk ht => by
    rw [← hsucc]; exact algOfSizeMembership hR hind t ht (by simpa using hcard hi hk)
  have hAlgOfSizeIdentity_44 : AlgOfSize (G^[1] g) S.y 0 :=
    algOfSize (by have := hG.addLeMax 1 g; omega) (algOfSize_2 S.y)
  have valuationLtPow : AlgOfSize (G^[2] g) S.y 1 := by
    have h := (hA (indepInProof_4 S hind) _ _ _ hAlgOfSizeIdentity_44 hAlgOfSizeIdentity_44).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [hsucc] at h
    simpa using h
  have hAlgOfSizeIdentity_42 : ∀ j i, AlgOfSize (G^[2] g) S.y (S.D j (S.T i)) := fun j i => by
    rw [S.dual]
    split_ifs
    · exact valuationLtPow
    · exact up (by norm_num) hAlgOfSizeIdentity_44
  have hLawsIdentity : S.LinearIndependentCondition (G^[2] g) S.D :=
    ⟨fun a x hx => S.vertical a x hx, linearIndependentDual S, hAlgOfSizeIdentity_42⟩
  have hLogLeZ : ∀ i, S.CardNatAbsCondition (G^[i] g) := fun i => sizeBound_2 (hG.bLePow i g) hS
  have hv2Impl : S.LinearIndependentCondition (G^[2] g) v := arithmeticInProof_55 (hG.bLePow 2 g) hvImpl
  have expand : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → d = ∑ j, d (S.T j) • S.D j :=
    fun d hd => hzInProof S.K S.κ S.s S.T S.D S.basis ⟨fun i x hx => S.vertical i x hx, S.dual⟩ d hd
  obtain ⟨-, -, -, hc4Impl⟩ := hDL S g (Fin r') v hS hvImpl
  obtain ⟨nu, u, hHVspanSizeDim, hVspan⟩ := hc4Impl Empty (fun e => e.elim) (fun m => m.elim) (fun m => m.elim)
  set V := Sum.elim v u with hVdef
  have hV2 : S.LinearIndependentCondition (G^[2] g) V := arithmeticInProof_55 (hG.powLeSize (i :=
      1) (by norm_num) le_rfl) hHVspanSizeDim
  obtain ⟨-, -, hc3, -⟩ := hDL S (G^[2] g) _ V (hLogLeZ 2) hV2
  have hDmem : ∀ j, S.D j ∈ Submodule.span S.K (Set.range V) := fun j =>
    (hVspan (S.D j)).2 ⟨fun x hx => S.vertical j x hx, fun m => m.elim⟩
  choose cf hcf using fun j => (Submodule.mem_span_range_iff_exists_fun S.K).1 (hDmem j)
  have hDimIdentity_9 : ∀ j a, AlgOfSize (G^[3] g) S.y (cf j a) := fun j a => by
    rw [← hsucc]; exact hc3 (cf j) (fun i => by rw [hcf j]; exact hAlgOfSizeIdentity_42 j i) a
  obtain ⟨-, hHsucc_13, -, -⟩ := hDL S (G^[2] g) _ v (hLogLeZ 2) hv2Impl
  obtain ⟨-, hHsucc_10, -, -⟩ := hDL S (G^[2] g) _ S.D (hLogLeZ 2) hLawsIdentity
  have hf2 : ∀ i, AlgOfSize (G^[2] g) S.y (f i) := fun i => up (Nat.zero_le 2) (hAevalNeZero_6 i).1
  have vecMulVecInProof : ∀ i, AlgOfSize (G^[2] g) S.y (γ i) := fun i => up (Nat.zero_le 2) (hAevalNeZero_6 i).2
  have hvf : ∀ a i, AlgOfSize (G^[3] g) S.y (v a (f i)) := fun a i =>
      by rw [← hsucc]; exact hHsucc_13 a _ (hf2 i)
  have hValuationDistinct_14 : ∀ a i, AlgOfSize (G^[3] g) S.y (v a (γ i)) := fun a i =>
      by rw [← hsucc]; exact hHsucc_13 a _ (vecMulVecInProof i)
  have hDf : ∀ j i, AlgOfSize (G^[3] g) S.y (S.D j (f i)) := fun j i => by
    rw [← hsucc]; exact hHsucc_10 j _ (hf2 i)
  have hSubIdentity_13 : ∀ j i, AlgOfSize (G^[3] g) S.y (S.D j (γ i)) := fun j i => by
    rw [← hsucc]; exact hHsucc_10 j _ (vecMulVecInProof i)
  have hq : ∀ (d : Derivation ℚ S.K S.K) i, AlgOfSize (G^[3] g) S.y (d (f i)) →
      AlgOfSize (G^[5] g) S.y (d (f i) / f i) := fun d i h => div' h (up (by norm_num) (hf2 i))
  have hDerivationDim_2 : ∀ d : Derivation ℚ S.K S.K, (∀ i, AlgOfSize (G^[3] g) S.y (d (f i))) →
      AlgOfSize (G^[7] g) S.y (aevalInProof_2 f γ d) := fun d h =>
    sum' (fun i => γ i * (d (f i) / f i)) (by norm_num) hn fun i =>
        mul' (up (by norm_num) (vecMulVecInProof i)) (hq d i (h i))
  have hDerivationDim : ∀ j a, AlgOfSize (G^[9] g) S.y (submoduleDerivation f γ (S.D j) (v a)) := fun j a =>
    sum' (fun i => v a (γ i) * (S.D j (f i) / f i) - S.D j (γ i) *
        (v a (f i) / f i)) (by norm_num) hn fun i =>
      sub' (mul' (up (by norm_num) (hValuationDistinct_14 a i)) (hq _ i (hDf j i))) (mul' (up (by norm_num) (hSubIdentity_13 j i))
          (hq _ i (hvf a i)))
  obtain ⟨AnalyticOnNhdMetricCondition, hBD⟩ : ∃ AnalyticOnNhdMetricCondition : Fin S.s → Fin r' → S.K, ∀ j a,
      AnalyticOnNhdMetricCondition j a = submoduleDerivation f γ (S.D j) (v a) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨natDenominatorInProof_2, natDenominatorInProof_3⟩ : ∃ natDenominatorInProof_2 : Fin nu → Fin S.s → S.K, ∀ k j, natDenominatorInProof_2 k j = cf j (.inr k) := ⟨_,
      fun _ _ => rfl⟩
  obtain ⟨hPowIdentity_86, hAeval_6⟩ : ∃ hPowIdentity_86 : Fin S.s → S.K, ∀ j, hPowIdentity_86 j = aevalInProof_2 f γ (S.D j) := ⟨_, fun _ => rfl⟩
  obtain ⟨hExpand, hExpand_2⟩ : ∃ hExpand : Fin r' × Fin r' → Fin S.s → S.K, ∀ p j,
      hExpand p j = AnalyticOnNhdMetricCondition j p.1 * aevalInProof_2 f γ (v p.2) - AnalyticOnNhdMetricCondition j p.2 * aevalInProof_2 f γ (v p.1) := ⟨_, fun _ _ =>
          rfl⟩
  have hProjectiveVarietiesBound : ∀ k j, AlgOfSize (G^[12] g) S.y (natDenominatorInProof_2 k j) := fun k j => by
    rw [natDenominatorInProof_3]; exact up (by norm_num) (hDimIdentity_9 j _)
  have hDimIdentity_7 : ∀ j, AlgOfSize (G^[12] g) S.y (hPowIdentity_86 j) := fun j => by
    rw [hAeval_6]; exact up (by norm_num) (hDerivationDim_2 _ (hDf j))
  have hAr : ∀ p j, AlgOfSize (G^[12] g) S.y (hExpand p j) := fun p j => by
    rw [hExpand_2, hBD, hBD]
    exact sub' (mul' (hDerivationDim j p.1) (up (by norm_num) (hDerivationDim_2 _ (hvf p.2))))
      (mul' (hDerivationDim j p.2) (up (by norm_num) (hDerivationDim_2 _ (hvf p.1))))

  have hDEqSum : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      d = ∑ a, (∑ j, cf j a * d (S.T j)) • V a := fun d hd => by
    conv_lhs => rw [expand d hd]
    simp_rw [← hcf, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have hHsucc_3 : ∀ d ∈ W, ∀ x ∈ S.κ, d x = 0 := fun d hd =>
    ((hVspan d).1 (Submodule.span_mono
      (Set.range_subset_iff.2 fun a => ⟨Sum.inl a, rfl⟩ : Set.range v ⊆ Set.range V) hd)).1
  have hSubmoduleIdentity_19 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      (d ∈ W ↔ ∀ k, ∑ j, natDenominatorInProof_2 k j * d (S.T j) = 0) := by
    intro d hd
    simp only [natDenominatorInProof_3]
    constructor
    · intro hW k
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 hW
      have h0 : ∑ x, ((∑ j, cf j x * d (S.T j)) - Sum.elim c 0 x) • V x = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← hDEqSum d hd, Fintype.sum_sum_type]
        simp [hVdef, hc]
      have := Fintype.linearIndependent_iff.1 hHVspanSizeDim.2.1 _ h0 (.inr k)
      simpa [sub_eq_zero] using this
    · intro h
      rw [hDEqSum d hd, Fintype.sum_sum_type]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)) ?_
      simp [h]
  have hAevalEqSum : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      aevalInProof_2 f γ d = ∑ j, hPowIdentity_86 j * d (S.T j) := by
    intro d hd
    conv_lhs => rw [expand d hd]
    rw [← derivationEqAeval_4, map_sum]
    simp only [map_smul, derivationEqAeval_4, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hAeval_6, mul_comm]
  have hSumIdentity_14 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → ∀ a,
      derivationInProof_28 f γ d (v a) = ∑ j, AnalyticOnNhdMetricCondition j a * d (S.T j) := by
    intro d hd a
    conv_lhs => rw [expand d hd]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, derivationEqSubmoduleDerivation, hBD, mul_comm]
  have hAevalIdentity_103 : ∀ c : Fin r' → S.K, aevalInProof_2 f γ (∑ a, c a • v a) = ∑ a, c a * aevalInProof_2 f γ (v a) :=
      fun c => by
    rw [← derivationEqAeval_4, map_sum]
    simp only [map_smul, derivationEqAeval_4, smul_eq_mul]
  obtain ⟨i₀, hi₀⟩ := hSubMemIdeal_2
  obtain ⟨w₀, hHsurjSingle, hw₀⟩ := hsurj (Pi.single i₀ 1)
  have hAevalIdentity_116 : aevalInProof_2 f γ w₀ = 1 := by
    simp only [aevalInProof_2, hw₀]
    simp [Pi.single_apply, hi₀]
  obtain ⟨a₀, ha₀⟩ : ∃ a, aevalInProof_2 f γ (v a) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 hHsurjSingle
    rw [← hc, hAevalIdentity_103] at hAevalIdentity_116
    simp [hcon] at hAevalIdentity_116
  have hDerivation_4 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → ∀ a b,
      ∑ j, hExpand (a, b) j * d (S.T j) =
        derivationInProof_28 f γ d (v a) * aevalInProof_2 f γ (v b) - derivationInProof_28 f γ d (v b) * aevalInProof_2 f γ (v a) :=
            by
    intro d hd a b
    rw [hSumIdentity_14 d hd a, hSumIdentity_14 d hd b, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hExpand_2]; ring
  have hradImpl : ∀ d ∈ submoduleDerivation_4 W f γ, ((∀ x ∈ submoduleDerivation_4 W f γ, derivationInProof_28 f γ d x = 0) ↔
      ∀ a b, derivationInProof_28 f γ d (v a) * aevalInProof_2 f γ (v b) - derivationInProof_28 f γ d (v b) *
          aevalInProof_2 f γ (v a) = 0) := by
    intro d _
    constructor
    · intro h a b
      have hx : aevalInProof_2 f γ (v b) • v a - aevalInProof_2 f γ (v a) • v b ∈ submoduleDerivation_4 W f γ := by
        refine submoduleDerivationIffAeval.2 ⟨W.sub_mem (W.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩))
          (W.smul_mem _ (Submodule.subset_span ⟨b, rfl⟩)), ?_⟩
        rw [← derivationEqAeval_4, map_sub, map_smul, map_smul, derivationEqAeval_4, derivationEqAeval_4,
            smul_eq_mul,
          smul_eq_mul]
        ring
      have := h _ hx
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
      linear_combination this
    · intro h x hx
      obtain ⟨hxW, hx0⟩ := submoduleDerivationIffAeval.1 hx
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 hxW
      rw [hAevalIdentity_103] at hx0
      have key : aevalInProof_2 f γ (v a₀) * derivationInProof_28 f γ d (∑ a, c a • v a) = 0 := by
        rw [map_sum, Finset.mul_sum]
        calc ∑ a, aevalInProof_2 f γ (v a₀) * derivationInProof_28 f γ d (c a • v a)
            = ∑ a, derivationInProof_28 f γ d (v a₀) * (c a * aevalInProof_2 f γ (v a)) :=
              Finset.sum_congr rfl fun a _ => by
                rw [map_smul, smul_eq_mul]
                linear_combination c a * h a a₀
          _ = 0 := by rw [← Finset.mul_sum, hx0, mul_zero]
      exact (mul_eq_zero.1 key).resolve_left ha₀
  have hDerivation_7 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → (d ∈ submoduleDerivation_4 W f γ ↔
      (∀ k, ∑ j, natDenominatorInProof_2 k j * d (S.T j) = 0) ∧ ∑ j, hPowIdentity_86 j * d (S.T j) = 0) := fun d hd => by
    rw [submoduleDerivationIffAeval, hSubmoduleIdentity_19 d hd, hAevalEqSum d hd]
  have placeCondition_2 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      (d ∈ isLocalRingMaximalIdeal (submoduleDerivation_4 W f γ) (derivationInProof_28 f γ) ↔ ((∀ k, ∑ j, natDenominatorInProof_2 k j * d (S.T j) = 0) ∧
        ∑ j, hPowIdentity_86 j * d (S.T j) = 0) ∧ ∀ p, ∑ j, hExpand p j * d (S.T j) = 0) := fun d hd => by
    rw [xMemIdeal, ← hDerivation_7 d hd]
    constructor
    · rintro ⟨hH, h⟩
      exact ⟨hH, fun ⟨a, b⟩ => by rw [hDerivation_4 d hd]; exact (hradImpl d hH).1 h a b⟩
    · rintro ⟨hH, h⟩
      exact ⟨hH, (hradImpl d hH).2 fun a b => by rw [← hDerivation_4 d hd]; exact h (a, b)⟩

  obtain ⟨-, -, -, hRenameId⟩ := hDL S (G^[12] g) (Fin 0) (fun a => a.elim0) (hLogLeZ 12)
    ⟨fun a => a.elim0, linearIndependent_empty_type, fun a => a.elim0⟩
  obtain ⟨nR, mvPolynomialInProof_95, hMvPolynomialDim_3, hSubmoduleIdentity_37⟩ := hRenameId ((Fin nu ⊕ Unit) ⊕ (Fin r' × Fin r'))
    (Sum.elim (Sum.elim natDenominatorInProof_2 fun _ => hPowIdentity_86) hExpand)
    (by rintro ((k | _) | p) i; exacts [hProjectiveVarietiesBound k i, hDimIdentity_7 i, hAr p i]) (fun _ a => a.elim0)
  have hClosedBallEqClosedBallSubsetBall : Submodule.span S.K (Set.range mvPolynomialInProof_95) = isLocalRingMaximalIdeal (submoduleDerivation_4 W f γ) (derivationInProof_28 f γ) := by
    have hr : Set.range (Sum.elim (fun a : Fin 0 => a.elim0) mvPolynomialInProof_95) = Set.range mvPolynomialInProof_95 := by
      rw [Set.Sum.elim_range]
      simp
    ext d
    rw [← hr, hSubmoduleIdentity_37]
    constructor
    · rintro ⟨hd, h⟩
      exact (placeCondition_2 d hd).2 ⟨⟨fun k => h (.inl (.inl k)), h (.inl (.inr ()))⟩, fun p => h (.inr p)⟩
    · intro hd
      have hRangeNotMem : ∀ x ∈ S.κ, d x = 0 := hHsucc_3 d (submoduleDerivationIffAeval.1 (xMemIdeal.1 hd).1).1
      obtain ⟨⟨h1, h2⟩, h3⟩ := (placeCondition_2 d hRangeNotMem).1 hd
      exact ⟨hRangeNotMem, by rintro ((k | _) | p); exacts [h1 k, h2, h3 p]⟩
  have hSpecEqFromSpec : S.LinearIndependentCondition (G^[13] g) mvPolynomialInProof_95 := by
    have hli : LinearIndependent S.K mvPolynomialInProof_95 := by
      have := (linearIndependent_sum.1 hMvPolynomialDim_3.2.1).2.1
      rwa [Sum.elim_comp_inr] at this
    have : S.LinearIndependentCondition (G (G^[12] g)) mvPolynomialInProof_95 := ⟨fun a => hMvPolynomialDim_3.1 (.inr a), hli, fun a i =>
        hMvPolynomialDim_3.2.2 (.inr a) i⟩
    rwa [hsucc] at this
  have hMvPolynomialIdentity_122 : ∀ a, mvPolynomialInProof_95 a ∈ isLocalRingMaximalIdeal (submoduleDerivation_4 W f γ) (derivationInProof_28 f γ) := fun a =>
    hClosedBallEqClosedBallSubsetBall ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨-, -, -, hMvPolynomial_53⟩ := hDL S (G^[13] g) _ mvPolynomialInProof_95 (hLogLeZ 13) hSpecEqFromSpec
  obtain ⟨mulIdentityNatAbs_2, h, hHHspanDim, hHspan⟩ := hMvPolynomial_53 (Fin nu ⊕ Unit) (Sum.elim natDenominatorInProof_2 fun _ => hPowIdentity_86)
    (by rintro (k | _) i; exacts [up (by norm_num) (hProjectiveVarietiesBound k i), up (by norm_num) (hDimIdentity_7 i)])
    (by
      intro m a
      have := (hDerivation_7 (mvPolynomialInProof_95 a) (hSpecEqFromSpec.1 a)).1 (xMemIdeal.1 (hMvPolynomialIdentity_122 a)).1
      rcases m with k | _
      exacts [this.1 k, this.2])
  have hSubmoduleIdentity_72 : Submodule.span S.K (Set.range (Sum.elim mvPolynomialInProof_95 h)) = submoduleDerivation_4 W f γ := by
    ext d
    rw [hHspan]
    constructor
    · rintro ⟨hd, hm⟩
      exact (hDerivation_7 d hd).2 ⟨fun k => hm (.inl k), hm (.inr ())⟩
    · intro hd
      have hRangeNotMem := hHsucc_3 d (submoduleDerivationIffAeval.1 hd).1
      obtain ⟨h1, h2⟩ := (hDerivation_7 d hRangeNotMem).1 hd
      exact ⟨hRangeNotMem, by rintro (k | _); exacts [h1 k, h2]⟩
  have hF0 : S.LinearIndependentCondition (G^[14] g) (Sum.elim mvPolynomialInProof_95 h) := by
    rwa [hsucc] at hHHspanDim
  have hElimIdentity_25 : ∀ x, Sum.elim mvPolynomialInProof_95 h x ∈ submoduleDerivation_4 W f γ := fun x =>
      hSubmoduleIdentity_72 ▸ Submodule.subset_span ⟨x, rfl⟩
  obtain ⟨-, -, -, hElimMvPolynomial⟩ := hDL S (G^[14] g) _ (Sum.elim mvPolynomialInProof_95 h) (hLogLeZ 14) hF0
  obtain ⟨ne, e, hHsucc_11, hHsucc_8⟩ := hElimMvPolynomial (Fin nu) natDenominatorInProof_2 (fun k i => up (by norm_num) (hProjectiveVarietiesBound k i))
    (fun k x => (hSubmoduleIdentity_19 _ (hF0.1 x)).1 (submoduleDerivationIffAeval.1 (hElimIdentity_25 x)).1 k)
  have hWsubImpl : Submodule.span S.K (Set.range (Sum.elim (Sum.elim mvPolynomialInProof_95 h) e)) = W := by
    ext d
    rw [hHsucc_8]
    exact ⟨fun ⟨hd, hm⟩ => (hSubmoduleIdentity_19 d hd).2 hm, fun hd => ⟨hHsucc_3 d hd, (hSubmoduleIdentity_19 d (hHsucc_3 d hd)).1 hd⟩⟩
  have hDisjointEqBy_4 : Disjoint (submoduleDerivation_4 W f γ) (Submodule.span S.K (Set.range e)) := by
    have := (linearIndependent_sum.1 hHsucc_11.2.1).2.2
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inr, hSubmoduleIdentity_72] at this
  have hMulIdentity_16 : LinearIndependent S.K e := by
    have := (linearIndependent_sum.1 hHsucc_11.2.1).2.1
    rwa [Sum.elim_comp_inr] at this
  have heW : ∀ k, e k ∈ W := fun k => hWsubImpl ▸ Submodule.subset_span ⟨.inr k, rfl⟩
  have hne1 : ne ≤ 1 := by
    let φ : (Fin ne → S.K) →ₗ[S.K] S.K := derivationInProof_26 f γ ∘ₗ Fintype.linearCombination S.K e
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro t ht
      have hmem : ∑ k, t k • e k ∈ submoduleDerivation_4 W f γ :=
        submoduleDerivationIffAeval.2 ⟨W.sum_mem fun k _ => W.smul_mem _ (heW k), by
          rw [← derivationEqAeval_4]; exact ht⟩
      have hmemImpl : ∑ k, t k • e k ∈ Submodule.span S.K (Set.range e) :=
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      exact funext (Fintype.linearIndependent_iff.1 hMulIdentity_16 t
          (Submodule.disjoint_def.1 hDisjointEqBy_4 _ hmem hmemImpl))
    have := LinearMap.finrank_le_finrank_of_injective hφ
    simpa using this
  have hne0 : ne ≠ 0 := by
    rintro rfl
    have hr : Set.range (Sum.elim (Sum.elim mvPolynomialInProof_95 h) e) = Set.range (Sum.elim mvPolynomialInProof_95 h) := by
      rw [Set.Sum.elim_range (Sum.elim mvPolynomialInProof_95 h) e]
      simp
    have hSubmoduleDerivationEqBy : w₀ ∈ submoduleDerivation_4 W f γ := by
      rw [← hSubmoduleIdentity_72, ← hr, hWsubImpl]
      exact hHsurjSingle
    rw [(submoduleDerivationIffAeval.1 hSubmoduleDerivationEqBy).2] at hAevalIdentity_116
    exact zero_ne_one hAevalIdentity_116
  obtain rfl : ne = 1 := by omega
  let b : (Fin nR ⊕ Fin mulIdentityNatAbs_2) ⊕ Unit → Derivation ℚ S.K S.K := Sum.elim (Sum.elim mvPolynomialInProof_95 h) fun _ => e 0
  have hBEqElim : b = Sum.elim (Sum.elim mvPolynomialInProof_95 h) e ∘ Sum.map id (fun _ => (0 : Fin 1)) := by
    funext x
    rcases x with x | _ <;> rfl
  have hembImpl : Function.Injective (Sum.map id (fun _ : Unit =>
      (0 : Fin 1)) : (Fin nR ⊕ Fin mulIdentityNatAbs_2) ⊕ Unit → _) :=
    Sum.map_injective.2 ⟨Function.injective_id, fun _ _ _ => rfl⟩
  have hPowEqBy_272 : S.LinearIndependentCondition (G^[15] g) b := by
    have : S.LinearIndependentCondition (G (G^[14] g)) b := by
      rw [hBEqElim]
      exact ⟨fun x => hHsucc_11.1 _, hHsucc_11.2.1.comp _ hembImpl, fun x i => hHsucc_11.2.2 _ i⟩
    rwa [hsucc] at this
  have hrange : Set.range b = Set.range (Sum.elim (Sum.elim mvPolynomialInProof_95 h) e) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rcases y with y | _
      exacts [⟨.inl y, rfl⟩, ⟨.inr 0, rfl⟩]
    · rintro ⟨y, rfl⟩
      rcases y with y | k
      · exact ⟨.inl y, rfl⟩
      · exact ⟨.inr (), by rw [Subsingleton.elim k 0]; rfl⟩
  obtain ⟨-, hHsurj⟩ := finiteDimensionalLtCard hi₀ hsurj hinj
  have hCLeH_2 : Submodule.span S.K (Set.range h) ≤ submoduleDerivation_4 W f γ :=
    hSubmoduleIdentity_72 ▸ Submodule.span_mono (Set.range_subset_iff.2 fun a => ⟨.inr a, rfl⟩)
  obtain ⟨-, hBracket_2⟩ := finiteDimensionalLeCard_4 hi₀ hinj hCLeH_2
  have hLinearIndependentEqBy_8 : LinearIndependent S.K h := by
    have := (linearIndependent_sum.1 hHHspanDim.2.1).2.1
    rwa [Sum.elim_comp_inr] at this
  rw [← hClosedBallEqClosedBallSubsetBall, finrank_span_eq_card hSpecEqFromSpec.2.1, Fintype.card_fin, Fintype.card_fin] at hHsurj
  rw [finrank_span_eq_card hLinearIndependentEqBy_8, Fintype.card_fin, Fintype.card_fin] at hBracket_2
  have hDisjointSubmoduleDerivation : Disjoint (isLocalRingMaximalIdeal (submoduleDerivation_4 W f γ) (derivationInProof_28 f γ)) (Submodule.span S.K
      (Set.range h)) := by
    have := (linearIndependent_sum.1 hHHspanDim.2.1).2.2
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inr, hClosedBallEqClosedBallSubsetBall] at this
  have hSubmoduleDerivationBound : submoduleDerivation_4 W f γ ≤
      isLocalRingMaximalIdeal (submoduleDerivation_4 W f γ) (derivationInProof_28 f γ) ⊔ Submodule.span S.K (Set.range h) := by
    intro x hx
    rw [← hSubmoduleIdentity_72, Set.Sum.elim_range, Submodule.span_union, hClosedBallEqClosedBallSubsetBall] at hx
    exact hx
  have he0 : aevalInProof_2 f γ (e 0) ≠ 0 := fun h0 =>
    hMulIdentity_16.ne_zero 0 (Submodule.disjoint_def.1 hDisjointEqBy_4 _ (submoduleDerivationIffAeval.2 ⟨heW 0, h0⟩)
      (Submodule.subset_span ⟨0, rfl⟩))
  refine ⟨nR, mulIdentityNatAbs_2, b, hHsurj, hBracket_2, arithmeticInProof_55 ?_ hPowEqBy_272, ?_, ?_, ?_, he0, ?_, ?_⟩
  · exact (hG.powLeSize (by norm_num : 15 ≤ 99) le_rfl).trans (hL.2 g)
  · rw [hrange, hWsubImpl]
  · show ArithmeticCondition_18 (Submodule.span S.K (Set.range mvPolynomialInProof_95))
    rw [hClosedBallEqClosedBallSubsetBall]
    exact submoduleDerivationDerivation hbasisInr hinv
  · intro x
    exact (submoduleDerivationIffAeval.1 (hElimIdentity_25 x)).2
  · intro a x
    exact (aevalEqDerivation_6 hbasisInr (xMemIdeal.1 (hMvPolynomialIdentity_122 a)).1 (hElimIdentity_25 x)).trans
      ((xMemIdeal.1 (hMvPolynomialIdentity_122 a)).2 _ (hElimIdentity_25 x))
  · exact matrixNeZero_4 hbasisInr hCLeH_2 hDisjointSubmoduleDerivation hSubmoduleDerivationBound hLinearIndependentEqBy_8 rfl

end Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
