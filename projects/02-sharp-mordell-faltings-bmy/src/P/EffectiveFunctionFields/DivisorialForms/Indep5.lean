import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.AvoidsCenters

noncomputable section

namespace Arithmetic.MilnorWood.Cone

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality

namespace hGGValuationCondition_5

def indepInProof_4 {n : ℕ} (X : submoduleInProof_4 n) : FieldCharZeroCharZeroQuotData where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (boundedDegree_2 _ Unit g g' H H).1 h hb, he⟩

theorem famInProof_5 {n r : ℕ} (X : submoduleInProof_4 n) {e : Fin r → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.FamImpl s e) :
    X.FamImpl s' e :=
  ⟨he.1.trans h, fun i => algOfSize h (he.2 i)⟩

theorem huInProof_2 {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K} {s s' : ℕ} (h : s ≤ s')
    (hs : IndexMatrixCondition s τ) : IndexMatrixCondition s' τ := by
  obtain ⟨hi, hn, r, hr, w, hw, hg⟩ := hs
  exact ⟨hi, hn.trans h, r, hr.trans h, w, fun l => algOfSize h (hw l), hg⟩

theorem sizeBound_2 {n : ℕ} (P : SubmoduleLogEtaleCoordinatesRegData n) {s s' : ℕ} (h : s ≤ s') (hP : P.CardNatAbsCondition s) : P.CardNatAbsCondition s' := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨huInProof_2 h h1, famInProof_5 _ h h2, h3.trans h, fun C hC => ?_⟩
  obtain ⟨c1, c2, c3Impl⟩ := h4 C hC
  exact ⟨huInProof_2 h c1, famInProof_5 _ h c2, algOfSize h c3Impl⟩

theorem mvPolynomialIdentity_18 {n : ℕ} {X Y : submoduleInProof_4 n} (ι : X.K →+* Y.K) (hι : ι ∘ X.τ = Y.τ)
    (H : MvPolynomial (Fin n) ℤ) : ι (aeval X.τ H) = aeval Y.τ H := by
  rw [← hι]
  induction H using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, hp, Function.comp_apply]

theorem mvPolynomialNeZero {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval τ H ≠ 0 := by
  intro h0
  have hm : MvPolynomial.map (algebraMap ℤ ℚ) H ≠ 0 := by
    intro h
    apply hH
    have hinj : Function.Injective (MvPolynomial.map (σ := Fin n) (algebraMap ℤ ℚ)) :=
      MvPolynomial.map_injective _ (RingHom.injective_int _)
    exact hinj (by rw [h, map_zero])
  apply hm
  apply hτ
  rw [map_zero, MvPolynomial.aeval_map_algebraMap]
  exact h0

theorem submoduleSpanInProof_45 {n N : ℕ} (X : submoduleInProof_4 n) (O : ValuationSubring X.K)
    (hO : ∀ q : ℚ, (q : X.K) ∈ O) (k : ℕ) (z : Fin N → X.K) (hz : ∀ j, X.ValuationConditionCondition O k (z j)) :
    ∀ x ∈ Submodule.span ℚ (Set.range z), X.ValuationConditionCondition O k x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hz j
  | zero =>
    intro B _ _
    simp
  | add x y _ _ hx hy =>
    intro B hB hl
    exact (Valuation.map_add _ _ _).trans (max_le (hx B hB hl) (hy B hB hl))
  | smul q x _ hx =>
    intro B hB hl
    rw [Rat.smul_def, map_mul]
    have hq : O.valuation (q : X.K) ≤ 1 := (O.valuation_le_one_iff _).mpr (hO q)
    calc O.valuation (q : X.K) * O.valuation x ≤ 1 * B ^ k :=
          mul_le_mul' hq (hx B hB hl)
      _ = B ^ k := one_mul _

end hGGValuationCondition_5

theorem hGGValuationCondition_5 : LogConditionLiftCondition_5 := by
  intro hzInProof_2 hPow G G' hGG' logHeightInProof_12 relativeFormAvoidsCenters extInProof_4 univInvFun s n P f hPs hf aevalElim_16
  have hG : ValuationCondition G := hGG'.1
  obtain ⟨phiInProof_4, toSInProof, -⟩ := logHeightInProof_12
  have hf1 : P.SmoothMatrixMembershipCondition 1 f := by
    obtain ⟨i, hi⟩ := P.one
    simpa [hi] using aevalElim_16 i
  obtain ⟨N, e, hSubIdentity_3, hspanImpl⟩ := extInProof_4 s n P hPs
  have hfspan : f ∈ isUnitGtElim e := hspanImpl f hf1
  have hns : n ≤ s := hPs.1.2.1
  have hms : P.m ≤ s := hPs.2.2.1
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = G (G s) := ⟨_, rfl⟩
  have hByIdentity_53 : s ≤ s1 := by
    have := hG.bLePow 2 s
    simpa [hs1] using this
  have hHGG_5 : G s ≤ s1 := by rw [hs1]; exact (hG.valuationStrictBound_2 (G s)).le
  obtain ⟨H, hH0, boundedDegree_138, -, hHp⟩ := relativeFormAvoidsCenters s1 n (hns.trans hByIdentity_53)
  have hSizeSumEqHsize : ∀ C ∈ P.log, AlgOfSize s1 C.Y.τ 1 ∧ ∀ j, AlgOfSize s1 C.Y.τ (C.a * C.ι (e j)) := by
    intro C hC
    have ha : AlgOfSize s C.Y.τ C.a := (hPs.2.2.2 C hC).2.2
    have hmapImpl := ((hzInProof_2 n C.Y).1 P.B C.ι C.map).2.2.1
    have hSingleIdentityDivisibility : ∀ j, AlgOfSize (G s) C.Y.τ (C.ι (e j)) := fun j => (hmapImpl (G s) (e j)).mpr (hSubIdentity_3.2 j)
    have ha' : AlgOfSize (G s) C.Y.τ C.a := hGGValuationCondition_5.algOfSize (hG.valuationStrictBound_2 s).le ha
    refine ⟨?_, fun j => ?_⟩
    · have := (phiInProof_4 (hGGValuationCondition_5.indepInProof_4 C.Y) s C.a C.a ha ha).2.2.2.2.2 1
        (by simpa using Nat.one_le_two_pow)
      have h1 := hGGValuationCondition_5.algOfSize hHGG_5 this
      rw [Int.cast_one] at h1
      exact h1
    · have := (phiInProof_4 (hGGValuationCondition_5.indepInProof_4 C.Y) (G s) C.a (C.ι (e j)) ha' (hSingleIdentityDivisibility j)).2.1
      rw [hs1]
      exact this
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = aeval P.B.τ H := ⟨_, rfl⟩
  have hValueNonneg_26 : Δ ≠ 0 := hΔ ▸ hGGValuationCondition_5.mvPolynomialNeZero P.B.basis.1 hH0
  obtain ⟨L, hL⟩ : ∃ L, L = G s1 + 2 * n * P.m + 1 := ⟨_, rfl⟩
  have detIdentity_104 : ∀ b ∈ isUnitGtElim e, ∀ C ∈ P.log, ∀ O, ArithmeticCondition_2 O C.t →
      C.Y.ValuationConditionCondition O (G s1) (C.ι Δ) ∧ C.Y.ValuationConditionCondition O (G s1) (C.a * C.ι (Δ * b)) := by
    intro b hb C hC O hO
    have hAevalIdentity_124 : C.ι Δ = aeval C.Y.τ H := hΔ ▸ hGGValuationCondition_5.mvPolynomialIdentity_18 C.ι C.map H
    refine ⟨?_, ?_⟩
    · have := hHp C.Y O 1 (hSizeSumEqHsize C hC).1
      simpa [hAevalIdentity_124] using this
    · have hz : ∀ j, C.Y.ValuationConditionCondition O (G s1) (aeval C.Y.τ H * (C.a * C.ι (e j))) :=
        fun j => hHp C.Y O _ ((hSizeSumEqHsize C hC).2 j)
      have hlinImpl : ∀ x ∈ isUnitGtElim e, aeval C.Y.τ H * (C.a * C.ι x) ∈
          Submodule.span ℚ (Set.range fun j => aeval C.Y.τ H * (C.a * C.ι (e j))) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          exact Submodule.subset_span ⟨j, rfl⟩
        | zero => simp
        | add x y _ _ hx hy =>
          rw [map_add, mul_add, mul_add]
          exact add_mem hx hy
        | smul q x _ hx =>
          have : aeval C.Y.τ H * (C.a * C.ι (q • x)) = q • (aeval C.Y.τ H * (C.a * C.ι x)) := by
            rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast]
            ring
          rw [this]
          exact Submodule.smul_mem _ q hx
      have := hGGValuationCondition_5.submoduleSpanInProof_45 C.Y O hO.1 (G s1) _ hz _ (hlinImpl b hb)
      have e2 : C.a * C.ι (Δ * b) = aeval C.Y.τ H * (C.a * C.ι b) := by
        rw [map_mul, hAevalIdentity_124]
        ring
      rw [e2]
      exact this
  obtain ⟨s2, hs2Impl⟩ : ∃ s2, s2 = L + G s := ⟨_, rfl⟩
  obtain ⟨b, hbspanImpl, hb0Impl, hAlgOfSizeEqBy_2, hHbspan_2⟩ :=
    univInvFun s2 n L N P e (hGGValuationCondition_5.sizeBound_2 P (by have := (hG.valuationStrictBound_2 s).le; omega) hPs)
      (hGGValuationCondition_5.famInProof_5 _ (by omega) hSubIdentity_3) (by omega) f hfspan hf aevalElim_16
  have hres : P.SmoothMatrixMembershipCondition L (b ^ L * Δ) := by
    have := hPow n (G s1) P b Δ (hL ▸ hHbspan_2) (detIdentity_104 b hbspanImpl)
    rw [hL]
    exact this
  obtain ⟨s3Impl, hEquivIdentity⟩ : ∃ s3Impl, s3Impl = G s2 + L + G s1 := ⟨_, rfl⟩
  have hsize : AlgOfSize (G s3Impl) P.B.τ (b ^ L * Δ) := by
    obtain ⟨i0, -⟩ := P.one
    have hy0 : AlgOfSize s P.B.τ (P.y i0) := hPs.2.1.2 i0
    have hτ : ∀ l, AlgOfSize (G s) P.B.τ (P.B.τ l) :=
      (phiInProof_4 (hGGValuationCondition_5.indepInProof_4 P.B) s (P.y i0) (P.y i0) hy0 hy0).2.2.2.2.1
    have hHGG_13 : G s ≤ s2 := by omega
    have hHGG_4 : G s2 ≤ s3Impl := by omega
    have hHGG_11 : s2 ≤ G s2 := (hG.valuationStrictBound_2 s2).le
    let w : Option (Fin n) → P.B.K := fun o => o.elim b P.B.τ
    have hw : ∀ l, AlgOfSize s3Impl (hGGValuationCondition_5.indepInProof_4 P.B).y (w l) := by
      intro l
      cases l with
      | none => exact hGGValuationCondition_5.algOfSize hHGG_4 hAlgOfSizeEqBy_2
      | some i => exact hGGValuationCondition_5.algOfSize (by omega) (hτ i)
    have hquot : QuotOfSize s3Impl w (b ^ L * Δ) := by
      refine ⟨MvPolynomial.X none ^ L * rename some H, 1, ?_, ?_, by simp, ?_⟩
      · have derivInProof_3 := boundedDegree_2 (Option (Fin n)) (Fin n) 1 0 (MvPolynomial.X none) 0
        have h1 := derivInProof_3.2.2.2.2.2.2.2.1 (derivInProof_3.2.2.1 none) L
        have h2 := (boundedDegree_2 (Fin n) (Option (Fin n)) (G s1) 0 H 0).2.2.2.2.2.2.2.2.2.1 boundedDegree_138 some
        have h3 := (boundedDegree_2 (Option (Fin n)) (Fin n) (L * 1) (G s1)
          (MvPolynomial.X none ^ L) (rename some H)).2.2.2.2.2.2.1 h1 h2
        exact (boundedDegree_2 (Option (Fin n)) (Fin n) (L * 1 + G s1) s3Impl _ 0).1 (by omega) h3
      · have := (boundedDegree_2 (Option (Fin n)) (Fin n) s3Impl 0 0 0).2.2.2.1 1
          (by simpa using Nat.one_le_two_pow)
        simpa using this
      · simp [w, hΔ, aeval_rename, Function.comp_def]
    exact (toSInProof (hGGValuationCondition_5.indepInProof_4 P.B) s3Impl (Option (Fin n))).1 w _ hw hquot
  have hG1Impl : G s ≤ G^[1] s := by simp
  have hs1' : s1 ≤ G^[2] s := hs1 ▸ hG.powBoundInProof_4 hG1Impl
  have hPowEqPowBound_37 : G s1 ≤ G^[3] s := hG.powBoundInProof_4 hs1'
  have hn3 : n ≤ G^[3] s := hns.trans (hG.bLePow 3 s)
  have hMBound : P.m ≤ G^[3] s := hms.trans (hG.bLePow 3 s)
  have h23 : 2 ≤ G^[3] s := le_trans (by norm_num) (hG.up (hG.powBoundInProof_7 s) (by norm_num))
  have h4 : 2 * n ≤ G^[4] s := hG.mulLeMax h23 hn3
  have h5 : 2 * n * P.m ≤ G^[5] s := hG.mulLeMax h4 (hG.up hMBound (by norm_num))
  have h6Impl : G s1 + 2 * n * P.m ≤ G^[6] s := hG.add_memInProof (hG.up hPowEqPowBound_37 (by norm_num)) h5
  have honeImpl : 1 ≤ G^[6] s := le_trans (by norm_num) (hG.up h23 (by norm_num))
  have frameInProof_24 : L ≤ G^[7] s := hL ▸ hG.add_memInProof h6Impl honeImpl
  have hs2' : s2 ≤ G^[8] s := hs2Impl ▸ hG.add_memInProof frameInProof_24 (hG.up hG1Impl (by norm_num))
  have hPowEqPowBound_32 : G s2 ≤ G^[9] s := hG.powBoundInProof_4 hs2'
  have h10Impl : G s2 + L ≤ G^[10] s := hG.add_memInProof hPowEqPowBound_32 (hG.up frameInProof_24 (by norm_num))
  have hPowEqCeilLtAddOne : s3Impl ≤ G^[11] s := hEquivIdentity ▸ hG.add_memInProof h10Impl (hG.up hPowEqPowBound_37 (by norm_num))
  have hHGGIdentity : G s3Impl ≤ G' s := hGG'.le (hG.powBoundInProof_4 hPowEqCeilLtAddOne) (by norm_num)
  have monicInProof_37 : L ≤ G' s := hGG'.le frameInProof_24 (by norm_num)
  exact ⟨L, b ^ L * Δ, by omega, monicInProof_37, mul_ne_zero (pow_ne_zero _ hb0Impl) hValueNonneg_26,
    hGGValuationCondition_5.algOfSize hHGGIdentity hsize, hres⟩

end Arithmetic.MilnorWood.Cone
