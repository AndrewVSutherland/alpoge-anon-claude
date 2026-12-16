import P.CurvesOverFunctionFields.LocalNodalReduction.Ground
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LocalImpl

open Module
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] {S : FintFieldAlgRedData L}

theorem rangeEqPar (hC : CardInjectiveSupportMonomialPrimes) {b : Valuation Ω ℝ≥0} {M : EtaleCoordinates Ω F S} (hM : ValuationEtaleCoordinatesSlopePar b M) (β : S.endInProof) (n : ℕ)
    {c c' : ℕ → Ω} (h : ∀ k, b (c k) ≤ 1 ∧ b (c' k) ≤ 1) (A : Subring F) (h1 : M.par β ∈ A)
    (h2 : M.par (S.topInProof β) ∈ A) (h3 : ∀ e, b e ≤ 1 → algebraMap Ω F e ∈ A) : ∃ p ∈ A, ∃ q ∈ A,
      ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.topInProof β) ^ (k + 1)) =
        M.par β * p + M.par (S.topInProof β) * q :=
  ⟨_, A.sum_mem fun k _ => A.mul_mem (h3 _ (h k).1) (A.pow_mem h1 k), _,
    A.sum_mem fun k _ => A.mul_mem (h3 _ (h k).2) (A.pow_mem h2 k), by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Algebra.smul_def]
    ring⟩

theorem topInProof_32 : GroundAvoidsCentersCondition_6 := by
  intro G hAnalyticAtLeMax lamInProof_78 L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.aevalEqAlgebraMap
  have hV := hM.toValuationAlgebraMapInjRedData
  obtain ⟨coeffEqConstantCoeff_2, powBoundInProof_41, x1, x2Impl⟩ := hAnalyticAtLeMax L Ω F t hB X b S M hM β
  obtain ⟨hTopInProof_53, -, y1Impl, y2⟩ := hAnalyticAtLeMax L Ω F t hB X b S M hM (S.topInProof β)
  refine ⟨?_, fun a ha => ?_⟩
  · by_cases hβ : β ∈ S.rangeBound
    · obtain ⟨c, -, h1, h2⟩ := FieldPointAbsoluteValueStrictData.continuousLeReal hB b
        ((iffUnfoldNegPos ((map_ne_zero (M.v (S.topInProof β).1)).mpr fun h => by simp [h] at x1)).mp (x2Impl hβ).1)
      exact (powBoundInProof_41 c ⟨h2, fun _ => h1⟩).exists.imp fun _ h => h.1
    · exact (powBoundInProof_41 0 ⟨by simp, fun h => (hβ h).elim⟩).exists.imp fun _ h => h.1
  let T : F → L → Prop := fun f l => (M.v β.1 f ≤ 1 ∧ β.2.oneLeFinrank 0 (M.red β.1 f) ∧ β.2.val (M.red β.1 f) = l) ∧
    ∀ x, M.Over x β → x.oneLeFinrank 0 f ∧ b.1 (x.val f - algebraMap L Ω l) < 1
  have add : ∀ {f g l r}, T f l → T g r → T (f + g) (l + r) := by
    rintro f g _ _ ⟨⟨h1, h2, rfl⟩, h3⟩ ⟨⟨h4, h5, rfl⟩, h6Impl⟩
    refine ⟨⟨hV.addLeOne h1 h4, ?_⟩, fun x hx => ⟨hC.addValuationWithTop _ _ _ _ _ _ (h3 x hx).1 (h6Impl x hx).1, ?_⟩⟩
    · rw [hV.polynomialIdentityIdentity_2 _ _ _ h1 h4]
      exact ⟨hC.addValuationWithTop _ _ _ _ _ _ h2 h5, β.2.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 h2 h5⟩
    · rw [x.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (h3 x hx).1 (h6Impl x hx).1, map_add, add_sub_add_comm]
      exact b.1.map_add_lt (h3 x hx).2 (h6Impl x hx).2
  have mul : ∀ {f g l r}, T f l → T g r → T (f * g) (l * r) := by
    rintro f g l r ⟨⟨h1, h2, e1⟩, h3⟩ ⟨⟨h4, h5, e2⟩, h6Impl⟩
    refine ⟨⟨hV.mulLeOne h1 h4, ?_⟩, fun x hx => ⟨x.algebraMapInProof_3 hC.unfoldVAdd (h3 x hx).1 (h6Impl x hx).1, ?_⟩⟩
    · rw [hV.polynomialIdentityIdentity _ _ _ h1 h4, ← e1, ← e2]
      exact ⟨β.2.algebraMapInProof_3 hC.unfoldVAdd h2 h5, β.2.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 h2 h5⟩
    · have g1 := b.1.map_add_le (h6Impl x hx).2.le (b.algebraMapLeOne_2 r)
      rw [sub_add_cancel] at g1
      rw [x.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (h3 x hx).1 (h6Impl x hx).1, map_mul,
        show x.val f * x.val g - algebraMap L Ω l * algebraMap L Ω r =
          (x.val f - algebraMap L Ω l) * x.val g + (x.val g - algebraMap L Ω r) * algebraMap L Ω l by ring]
      exact b.1.map_add_lt (map_mul b.1 _ _ ▸ mul_lt_one_of_lt_of_le (h3 x hx).2 g1)
        (map_mul b.1 _ _ ▸ mul_lt_one_of_lt_of_le (h6Impl x hx).2 (b.algebraMapLeOne_2 l))
  have mk : ∀ f (l : L), M.v β.1 f ≤ 1 → β.2.oneLeFinrank 1 (M.red β.1 f - algebraMap L _ l) →
      (∀ x, M.Over x β → x.oneLeFinrank 0 f ∧ b.1 (x.val f - algebraMap L Ω l) < 1) → T f l := fun f l h1 h2 h3 =>
    ⟨⟨h1, by simpa using hC.addValuationWithTop _ _ _ 0 _ _ (β.2.leTransInProof zero_le_one h2) (β.2.algebraMapInProof_4 hC.ratFunc l),
      β.2.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 h2⟩, h3⟩
  have coeffEqSupport : ∀ e, b.1 e ≤ 1 → ∃ l, T (algebraMap Ω F e) l := fun e he => by
    obtain ⟨l, hl⟩ := (G.spanRange_3.mean L Ω t hB).residue b e he
    exact ⟨l, mk _ l ((hV.ext _ e).le.trans he) (.inl (sub_eq_zero.mpr (hV.redEqAlgebraMap (b.algebraMapLeOne_2 l) hl)))
      fun x _ => ⟨x.algebraMapInProof_4 hC.ratFunc e, by rwa [x.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]⟩⟩
  let A : Subring F :=
    { carrier := {f | ∃ l, T f l}
      mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, mul h h'⟩
      add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, add h h'⟩
      one_mem' := by simpa using coeffEqSupport 1 (by simp)
      zero_mem' := by simpa using coeffEqSupport 0 (by simp)
      neg_mem' := fun ⟨_, h⟩ => by
        obtain ⟨_, h'⟩ := coeffEqSupport (-1) (by simp)
        exact ⟨_, by simpa using mul h' h⟩ }
  have hx : M.par β ∈ A := ⟨0, mk _ 0 x1.le (.inr (by simp [(hM.par β).2.1])) fun x hx =>
    ⟨(hM.par β).1.1 x hx, by simpa using (coeffEqConstantCoeff_2 x hx).1.1⟩⟩
  have hy : M.par (S.topInProof β) ∈ A := by
    by_cases hβ : β ∈ S.rangeBound
    swap
    · rwa [S.rangeBoundIffTop.mp hβ]
    have h := (iffUnfoldNegPos ((map_ne_zero (M.v (S.topInProof (S.topInProof β)).1)).mpr fun h => by simp [h] at y1Impl)).mp
      (y2 (S.topMemRangeBound.mpr hβ)).1
    rw [S.hTopIdentity] at h
    exact ⟨0, mk _ 0 h.le (.inl (by simpa using (hV.polynomialIdentityEqZero _ _ h.le).mpr h)) fun x hx =>
      ⟨(hM.par _).1.1 x (M.overIff.mpr hx), by simpa using (hTopInProof_53 x (M.overIff.mpr hx)).1.1⟩⟩
  obtain ⟨n, e, c, c', u, he, hc, hu, rfl⟩ := lamInProof_78 L Ω F t hB X b S M hM β a ha
  obtain ⟨p, hp, q, hq, h⟩ := rangeEqPar hC hM β n hc A hx hy coeffEqSupport
  obtain ⟨_, ⟨-, h1, rfl⟩, h2⟩ := A.mul_mem (A.add_mem (coeffEqSupport e he) (A.add_mem (A.mul_mem hx hp) (A.mul_mem hy hq)))
    ⟨1, mk u 1 hu.genMembership_2.2.1 (by simpa using (hu.2 β (.inl rfl)).2) fun x hx =>
      ⟨hu.genMembership_2.1 x hx, by simpa using (hu.1 x hx).2⟩⟩
  rw [h, ← Algebra.algebraMap_eq_smul_one]
  exact ⟨h1, fun x hx => (h2 x hx).2⟩

end Arithmetic.FunctionFieldCurves.LocalImpl
