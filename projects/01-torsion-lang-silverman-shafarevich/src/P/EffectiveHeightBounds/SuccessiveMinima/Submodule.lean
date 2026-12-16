import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegreeCondition3
import P.EffectiveHeightBounds.KappaConstants.Submodule

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open Arithmetic.Roth.Subspace (submoduleInProof_213 finrankEqK submoduleIdentity_53)

namespace ArithmeticFixedDegreeCondition_11
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

theorem oneBound_12 (w : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  have h := FinitePlace.norm_le_one (K := F) (FinitePlace.maximalIdeal w) (⟨x, hx⟩ : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

theorem aevalDistinct_10 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ (w : FinitePlace F) l j, w ((c : F) * (Φ w * V) l j) ≤ 1 := by
  classical
  let M : Option S → Matrix ι (Fin s) F := fun o => o.elim V fun w => Φ w * V
  obtain ⟨c, hc, hint⟩ := exists_integral_multiples ℤ ℚ
    (Finset.univ.image fun p : Option S × ι × Fin s => M p.1 p.2.1 p.2.2)
  refine ⟨c, hc, fun w l j => ?_⟩
  obtain ⟨o, ho⟩ : ∃ o, Φ w * V = M o := by
    by_cases hw : w ∈ S
    · exact ⟨some ⟨w, hw⟩, rfl⟩
    · exact ⟨none, by simp [M, hΦ w hw]⟩
  rw [ho, ← zsmul_eq_mul]
  exact oneBound_12 w (hint _ (Finset.mem_image_of_mem _ (Finset.mem_univ (o, l, j))))

theorem zNotMemW (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) {W : Submodule F (Fin s → F)}
    (hW : W ≠ ⊤) : ∃ z ∈ addSubgroupInProof_7 V Φ, z ∉ W := by
  obtain ⟨c, hc, hclImpl⟩ := aevalDistinct_10 V Φ S hΦ
  have hc' : (c : F) ≠ 0 := Int.cast_ne_zero.mpr hc
  obtain ⟨j, hj⟩ : ∃ j : Fin s, (Pi.single j (1 : F) : Fin s → F) ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  refine ⟨Pi.single j (c : F), fun w l => ?_, fun h => hj ?_⟩
  · have h1 : ((Φ w * V) *ᵥ Pi.single j (c : F)) l = (c : F) * (Φ w * V) l j := by
      simp [Matrix.mulVec, dotProduct_single, mul_comm]
    rw [h1]
    exact hclImpl w l j
  · have h' : (c : F) • (Pi.single j (1 : F) : Fin s → F) ∈ W := by
      rwa [← Pi.single_smul, smul_eq_mul, mul_one]
    exact (Submodule.smul_mem_iff W hc').mp h'

theorem existsSubsetExistsMinImage_2 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1)
    (hfin : ∀ R : ℝ, {a | a ∈ addSubgroupInProof_7 V Φ ∧ infinitePlaceInProof_2 V a ≤ R}.Finite)
    {W : Submodule F (Fin s → F)} (hW : W ≠ ⊤) :
    ∃ y ∈ addSubgroupInProof_7 V Φ, y ∉ W ∧
      ∀ z ∈ addSubgroupInProof_7 V Φ, z ∉ W → infinitePlaceInProof_2 V y ≤ infinitePlaceInProof_2 V z := by
  obtain ⟨z₀, hz₀, hFinitePlace_25⟩ := zNotMemW V Φ S hΦ hW
  have hf : {z | (z ∈ addSubgroupInProof_7 V Φ ∧ z ∉ W) ∧ infinitePlaceInProof_2 V z ≤ infinitePlaceInProof_2 V z₀}.Finite :=
    (hfin (infinitePlaceInProof_2 V z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, hyWImpl⟩, hFinitePlace_24⟩, hminImpl⟩ :=
    Set.exists_min_image _ (infinitePlaceInProof_2 V) hf ⟨z₀, ⟨hz₀, hFinitePlace_25⟩, le_rfl⟩
  refine ⟨y, hy, hyWImpl, fun z hz hzWImpl => ?_⟩
  by_cases h : infinitePlaceInProof_2 V z ≤ infinitePlaceInProof_2 V z₀
  · exact hminImpl z ⟨⟨hz, hzWImpl⟩, h⟩
  · exact hFinitePlace_24.trans (not_le.mp h).le

end ArithmeticFixedDegreeCondition_11

open ArithmeticFixedDegreeCondition_11 in
theorem submoduleInProof_233 : ArithmeticFixedDegreeCondition_11 := by
  intro hfin F ι _ _ _ _ s V Φ S hst
  have hΦ : ∀ w ∉ S, Φ w = 1 := fun w hw => (hst.2 w).2.2 hw
  have hex : ∀ U : Submodule F (Fin s → F), U ≠ ⊤ → ∃ y ∈ addSubgroupInProof_7 V Φ, y ∉ U ∧
      ∀ z ∈ addSubgroupInProof_7 V Φ, z ∉ U → infinitePlaceInProof_2 V y ≤ infinitePlaceInProof_2 V z :=
    fun U hU => existsSubsetExistsMinImage_2 V Φ S hΦ (hfin F ι s V Φ S hst) hU
  choose! g hgl hgU finitePlace_25 using hex
  set x : Fin s → Fin s → F := fun i => g (submoduleInProof_213 g i.val)
  have hrank := finrankEqK g hgU
  have hToBlocksEqSym := submoduleIdentity_53 g
  have hNeInProof : ∀ k < s, submoduleInProof_213 g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  have hli : LinearIndependent F x := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : submoduleInProof_213 g s = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank s le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin s | j.val < s} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← hToBlocksEqSym s le_rfl]
      rfl
    · simp
  refine ⟨(Matrix.of x)ᵀ, ?_, fun k => ?_⟩
  · rw [det_transpose]
    exact ((Matrix.linearIndependent_rows_iff_isUnit.mp hli).map detMonoidHom).ne_zero
  · have hk := hNeInProof k.val k.isLt
    refine ⟨hgl _ hk, fun z hz hzf => finitePlace_25 _ hk z hz ?_⟩
    rw [← hToBlocksEqSym k.val k.isLt.le]
    exact hzf

end Arithmetic.FixedDegree
