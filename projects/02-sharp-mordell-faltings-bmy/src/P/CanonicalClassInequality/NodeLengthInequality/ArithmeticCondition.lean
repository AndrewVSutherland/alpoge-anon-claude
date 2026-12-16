import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace MatrixDetCondition_16

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] {ρ r : ℕ}

theorem isLocalRingIffValuation_3 (hL : FramePlaceCondition_3) (X : Frame Ω F) (P : PlaceImpl Ω F) : X.finrankBound P 0 = 0 := by
  simpa using (hL Ω F X P 0 0 0).2

theorem finrankBoundIdentity_20 (hL : FramePlaceCondition_3) (X : Frame Ω F) (P : PlaceImpl Ω F) {ι : Type} (s : Finset ι)
    (f : ι → F) : X.finrankBound P (∑ i ∈ s, f i) = ∑ i ∈ s, X.finrankBound P (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isLocalRingIffValuation_3 hL X P
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, (hL Ω F X P _ _ 0).1, ih]

theorem finrankBoundIdentity_56 (hL : FramePlaceCondition_3) (X : Frame Ω F) (P : PlaceImpl Ω F) (c : Ω) (f : F) :
    X.finrankBound P (c • f) = c * X.finrankBound P f := by
  rw [Algebra.smul_def]
  exact (hL Ω F X P f 0 c).2

theorem finrankBoundEqZero_9 (hT : FramePlaceCondition_4) (hL : FramePlaceCondition_3) (E : Ext Ω F ρ r) (q : Fin ρ → F) :
    ∃ S : Finset (PlaceImpl Ω F), ∀ P ∉ S, ∀ i l, E.X.finrankBound P (E.prodMemF P.R i * q l) = 0 := by
  choose S hS using fun p : Fin ρ × Fin ρ => hT Ω F E.X (E.h p.1 * q p.2)
  refine ⟨Finset.univ.biUnion S, fun P hP i l => ?_⟩
  unfold Ext.prodMemF
  split_ifs
  · rw [zero_mul]
    exact isLocalRingIffValuation_3 hL E.X P
  · exact (hS (i, l)).1 P fun h => hP (Finset.mem_biUnion.2 ⟨(i, l), Finset.mem_univ _, h⟩)

omit [IrreducibleSubmoduleCondition Ω F] in
theorem sumIdentity_618 {g : PlaceImpl Ω F → Ω} (S : Finset (PlaceImpl Ω F)) (h : ∀ P ∉ S, g P = 0) :
    ∑ᶠ P, g P = ∑ P ∈ S, g P :=
  finsum_eq_sum_of_support_subset g (Function.support_subset_iff'.2 h)

theorem submatrixIdentity_26 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (k l : Fin ρ) :
    ∑ j, m⁻¹ k j * m j l = if k = l then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul m (isUnit_iff_ne_zero.2 hm), Matrix.one_apply]

theorem mulEqUpdateRow (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (k l : Fin ρ) :
    ∑ j, m k j * m⁻¹ j l = if k = l then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv m (isUnit_iff_ne_zero.2 hm), Matrix.one_apply]

theorem pNeNatDegree_2 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) {M : Type} [AddCommGroup M]
    [Module Ω M] (v : Fin ρ → M) (j : Fin ρ) : ∑ i, m⁻¹ j i • ∑ l, m i l • v l = v j := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, submatrixIdentity_26 m hm]
  simp

omit [IrreducibleSubmoduleCondition Ω F] in
theorem algebraMapIdentity_276 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (V : ValuationSubring F)
    (i : Fin ρ) : (E.subMemSubmodule m).prodMemF V i = ∑ k, m⁻¹ k i • E.prodMemF V k := by
  dsimp only [Ext.prodMemF, Ext.subMemSubmodule]
  split_ifs
  · simp
  · simp [Matrix.vecMul, dotProduct, Algebra.smul_def, mul_comm]

theorem finrankBoundEqZero_7 (k : SchemeBranchSmoothCurveIntegralData) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (E : Ext Ω F ρ r)
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (hE : E.Is L t η ξ) (S : Finset (PlaceImpl Ω F))
    (hS : ∀ P ∉ S, ∀ i l, E.X.finrankBound P (E.prodMemF P.R i * η l) = 0) :
    ∀ P ∉ S, ∀ l, E.X.finrankBound P (η l * E.a P.aevalIff_4 / E.X.D P.aevalIff_4) = 0 := by
  intro P hP l
  have hL := k.aevalEqAlgebraMap.ratFunc_13
  have hM := k.aevalEqAlgebraMap.unfoldVAdd
  have hη : P.oneLeFinrank (-(2 * E.X.K P)) (η l) := by
    have h1 : η l ∈ E.X.R 2 0 := hE.span ▸ Submodule.subset_span ⟨l, rfl⟩
    have h2 := (k.aevalEqAlgebraMap.placeCondition Ω F ((2 : ℤ) • E.X.K + 0) (η l)).1 h1 P
    simpa using h2
  have hgeImpl : P.oneLeFinrank (-(E.X.K P)) (η l * (E.a P.aevalIff_4 / E.X.D P.aevalIff_4 - ∑ j, E.κ j • E.prodMemF P.R j)) :=
    P.leTransInProof (by linarith) (P.algebraMapInProof_3 hM hη (hE.reg P))
  have e1 : ∑ j, E.κ j • (E.prodMemF P.R j * η l) = η l * ∑ j, E.κ j • E.prodMemF P.R j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring
  have hsplit : η l * E.a P.aevalIff_4 / E.X.D P.aevalIff_4 =
      η l * (E.a P.aevalIff_4 / E.X.D P.aevalIff_4 - ∑ j, E.κ j • E.prodMemF P.R j) +
        ∑ j, E.κ j • (E.prodMemF P.R j * η l) := by
    rw [e1, ← mul_add, sub_add_cancel, mul_div_assoc]
  rw [hsplit, (hL Ω F E.X P _ _ 0).1, k.aevalEqAlgebraMap.ratFunc_16 Ω F E.X P _ hgeImpl, finrankBoundIdentity_20 hL]
  simp [finrankBoundIdentity_56 hL, hS P hP]

theorem rangeEqIdeal (k : SchemeBranchSmoothCurveIntegralData) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (E : Ext Ω F ρ r)
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (hE : E.Is L t η ξ) (m : Matrix (Fin ρ) (Fin ρ) Ω)
    (hm : m.det ≠ 0) : (E.subMemSubmodule m).Is L t (fun i => ∑ j, m i j • η j) ξ := by
  have hL := k.aevalEqAlgebraMap.ratFunc_13
  obtain ⟨S, hS⟩ := finrankBoundEqZero_9 k.aevalEqAlgebraMap.ratFunc_25 hL E η
  have mulIdentity_8 := finrankBoundEqZero_7 k E η ξ hE S hS
  refine ⟨?_, ?_, ?_, hE.lift, ?_, ?_, ?_, hE.can⟩
  · show _ = E.X.R 2 0
    rw [← hE.span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [← pNeNatDegree_2 m hm η j]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ∀ l, ∑ i, g i * m i l = 0 := by
      have h0 : ∑ l, (∑ i, g i * m i l) • η l = 0 := by
        rw [← hg]
        simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
      exact Fintype.linearIndependent_iff.1 hE.ind _ h0
    intro i
    calc g i = ∑ l, (∑ j, g j * m j l) * m⁻¹ l i := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, mulEqUpdateRow m hm]
          simp
      _ = 0 := by simp [h1]
  · intro i j
    have hd : ∀ k l, ∑ P ∈ S, E.X.finrankBound P (E.prodMemF P.R k * η l) = if k = l then 1 else 0 :=
      fun k l => by rw [← hE.dual k l, sumIdentity_618 S fun P hP => hS P hP k l]
    have hsum : ∀ P : PlaceImpl Ω F, E.X.finrankBound P ((E.subMemSubmodule m).prodMemF P.R i * ∑ l, m j l • η l) =
        ∑ k, ∑ l, m⁻¹ k i * m j l * E.X.finrankBound P (E.prodMemF P.R k * η l) := by
      intro P
      rw [algebraMapIdentity_276, Finset.sum_mul_sum, finrankBoundIdentity_20 hL]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [finrankBoundIdentity_20 hL]
      refine Finset.sum_congr rfl fun l _ => ?_
      have e : m⁻¹ k i • E.prodMemF P.R k * m j l • η l = (m⁻¹ k i * m j l) • (E.prodMemF P.R k * η l) := by
        simp only [Algebra.smul_def, map_mul]
        ring
      rw [e, finrankBoundIdentity_56 hL]
    show ∑ᶠ P : PlaceImpl Ω F, E.X.finrankBound P ((E.subMemSubmodule m).prodMemF P.R i * ∑ l, m j l • η l) = _
    rw [sumIdentity_618 S fun P hP => by rw [hsum]; simp [hS P hP]]
    simp_rw [hsum]
    calc ∑ P ∈ S, ∑ k, ∑ l, m⁻¹ k i * m j l * E.X.finrankBound P (E.prodMemF P.R k * η l)
        = ∑ k, ∑ l, m⁻¹ k i * m j l * ∑ P ∈ S, E.X.finrankBound P (E.prodMemF P.R k * η l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
      _ = ∑ k, m j k * m⁻¹ k i := by
          simp only [hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = if i = j then 1 else 0 := by
          rw [mulEqUpdateRow m hm]
          simp [eq_comm]
  · intro j
    have hk : ∀ l, flipCondition E.X E.a (η l) = ∑ P ∈ S, E.X.finrankBound P (η l * E.a P.aevalIff_4 / E.X.D P.aevalIff_4) :=
      fun l => sumIdentity_618 S fun P hP => mulIdentity_8 P hP l
    have hsum : ∀ P : PlaceImpl Ω F, E.X.finrankBound P ((∑ l, m j l • η l) * E.a P.aevalIff_4 / E.X.D P.aevalIff_4) =
        ∑ l, m j l * E.X.finrankBound P (η l * E.a P.aevalIff_4 / E.X.D P.aevalIff_4) := by
      intro P
      rw [Finset.sum_mul, Finset.sum_div, finrankBoundIdentity_20 hL]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_mul_assoc, smul_div_assoc, finrankBoundIdentity_56 hL]
    show (m *ᵥ E.κ) j = flipCondition E.X E.a (∑ l, m j l • η l)
    unfold flipCondition
    rw [sumIdentity_618 S fun P hP => by rw [hsum]; simp [mulIdentity_8 P hP]]
    simp_rw [hsum, Matrix.mulVec, dotProduct, hE.pair, hk, Finset.mul_sum]
    exact Finset.sum_comm
  · intro y
    have hc : ∀ k, ∑ j, (∑ l, m j l * E.κ l) * m⁻¹ k j = E.κ k := by
      intro k
      have e : ∀ j l, m j l * E.κ l * m⁻¹ k j = m⁻¹ k j * m j l * E.κ l := fun _ _ => by ring
      simp_rw [Finset.sum_mul, e]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, submatrixIdentity_26 m hm]
      simp
    have e : ∑ j, (E.subMemSubmodule m).κ j • (E.subMemSubmodule m).prodMemF y.R j = ∑ k, E.κ k • E.prodMemF y.R k := by
      simp_rw [algebraMapIdentity_276]
      show ∑ j, (m *ᵥ E.κ) j • ∑ k, m⁻¹ k j • E.prodMemF y.R k = _
      simp_rw [Matrix.mulVec, dotProduct, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, hc]
    have h := hE.reg y
    rw [← e] at h
    exact h
  · intro a j
    show (E.Ξ * mᵀ) a j = ξ a (∑ l, m j l • η l)
    rw [Matrix.mul_apply, map_sum]
    simp_rw [map_smul, ← hE.formsImpl, smul_eq_mul, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end MatrixDetCondition_16

theorem arithmeticCondition_34 : ArithmeticCondition_317 := fun k _ _ _ _ _ _ _ _ _ _ _ _ _ _ E η ξ hE m hm =>
  MatrixDetCondition_16.rangeEqIdeal k E η ξ hE m hm

end Arithmetic.Parshin.CanonicalClassInequality
