module
public import P.ThetaNullHeights.SymmetricForms.NontrivialMvPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open PDerivationLifts Matrix

namespace RankConditionCondition

variable {k E : Type} [Field k] {𝒮 : UltrafilterTendstoTendstoCharZero k}

theorem existsBase (p : ℕ) [Fact p.Prime] [CharP k p] {T : Type} [CommRing T] [Nontrivial T]
    [Algebra k T] (M : ModelInProof 𝒮 T) (η : E → Fin 𝒮.dim → M.carrierInProof_5) : ∃ P₀ P, FrameDimCondition_3 M p η P₀ P := by
  obtain ⟨_, δ, frameDim, ϖ, hδ, hϖ, -⟩ := charPCharPOfInjectiveAlgebraMap_4 hringSecond_2 outPrime_11 originRedHringSecond p k 𝒮 T M
  exact ⟨fun l f e => baseInProof_6 M p l (η e) (frameDim f), fun l f e i => baseInProof_6 M p l (η e) (ϖ f i), δ, frameDim, ϖ, hδ, hϖ,
    fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩

theorem charPCharPOfInjectiveAlgebraMapEq (p : ℕ) [Fact p.Prime] [CharP k p] {T : Type} [CommRing T] [Nontrivial T]
    [Algebra k T] (M : ModelInProof 𝒮 T) (f : 𝒮.Frame) (hJImpl : IsUnit (M.coord (𝒮.red (𝒮.jacobian f)))) (c₀ : T)
    (c : 𝒮.Coord → T) (h : ∀ δ ϖ, MapAddDepMapMulLeftEqAddData p M.subgroupGtArithmeticAction.base 1 δ → M.subgroupGtArithmeticAction.AlgebraMapRedCondition p 1 δ ϖ →
      c₀ + ∑ i, c i * δ (algebraMap _ _ (𝒮.frame f i)) = 0) : c₀ = 0 ∧ ∀ i, c i = 0 := by
  have : CharP T p := charP_of_injective_algebraMap' k p
  have : CharP M.Total p := charP_of_injective_algebraMap M.subgroupGtArithmeticAction.injective p
  obtain ⟨_, δ, -, -, hδ, -, -⟩ := charPCharPOfInjectiveAlgebraMap_4 hringSecond_2 outPrime_11 originRedHringSecond p k 𝒮 T M
  obtain ⟨hb, nonnegativeLeMax, hbf, hpf, -⟩ := outPrime_11 p M.carrierInProof_5 T 𝒮.Coord
    (fun i => algebraMap 𝒮.Base M.carrierInProof_5 (𝒮.frame f i)) _ (M.partDerivative f) M.subgroupGtArithmeticAction.base δ hδ
  obtain ⟨J, hJ'⟩ := hJImpl
  set ι : T := (↑J⁻¹ : T) ^ p
  have hι : ι * M.subgroupGtArithmeticAction.base (algebraMap 𝒮.Base M.carrierInProof_5 (𝒮.jacobian f)) ^ p = 1 := by
    rw [M.hBaseEqCoord, ← hJ', ← mul_pow, Units.inv_mul, one_pow]
  have hAlgebraMapIdentity_182 := hb.algebraMapInProof_6 ι
  rw [hι] at hAlgebraMapIdentity_182
  obtain ⟨frameDim, irreducibleInProof_22⟩ := originRedHringSecond p _ _ _ _ _ _ _ _ M.subgroupGtArithmeticAction 1 _ hAlgebraMapIdentity_182
  have h₀ := h _ frameDim hAlgebraMapIdentity_182 irreducibleInProof_22
  simp only [hbf, mul_zero, Finset.sum_const_zero, add_zero] at h₀
  refine ⟨h₀, fun j => ?_⟩
  have matrixInProof_954 := (hb.add (nonnegativeLeMax j)).algebraMapInProof_6 ι
  rw [add_zero, hι] at matrixInProof_954
  obtain ⟨ϖ, hϖ⟩ := originRedHringSecond p _ _ _ _ _ _ _ _ M.subgroupGtArithmeticAction 1 _ matrixInProof_954
  have hj := h _ ϖ matrixInProof_954 hϖ
  simpa [hbf, hpf, h₀, mul_ite, hι] using hj

end RankConditionCondition

open RankConditionCondition in
public theorem charPGen : RankConditionCondition := by
  intro hvImpl p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _
  show ∃ P₀ P, GenCoordCondition η p P₀ P
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  obtain ⟨hExistsBaseGen, LtPowSelfCondition, hg⟩ := existsBase p 𝒜.gen η.gen.η
  have hloc : ∀ a, ∃ hLoc_5 Pa, FrameDimCondition_3 (𝒜.loc a) p (η.loc a).η hLoc_5 Pa := fun a =>
    have : Nontrivial (𝒜.Loc a) := (𝒜.res a).mvPolynomialInProof_36.domain_nontrivial
    existsBase p (𝒜.loc a) (η.loc a).η
  choose hLoc_5 Pa ha using hloc
  have hcmp : ∀ a l f e, (𝒜.res a).mvPolynomialInProof_36 (hLoc_5 a l f e) = hExistsBaseGen l f e ∧
      ∀ i, (𝒜.res a).mvPolynomialInProof_36 (Pa a l f e i) = LtPowSelfCondition l f e i := by
    intro a l f e
    have hbase : 𝒜.gen.subgroupGtArithmeticAction.base.comp (𝒜.res a).onBase = (𝒜.res a).mvPolynomialInProof_36.comp (𝒜.loc a).subgroupGtArithmeticAction.base :=
      RingHom.ext (𝒜.res a).toOnBaseAlgebraMapRedOnFunData.baseIdentity_2
    have hc := charPCharPOfInjectiveAlgebraMapEq p 𝒜.gen f (𝒜.isUnitGen f)
      ((𝒜.res a).mvPolynomialInProof_36 (hLoc_5 a l f e) - hExistsBaseGen l f e) (fun i => (𝒜.res a).mvPolynomialInProof_36 (Pa a l f e i) - LtPowSelfCondition l f e i)
      fun δ formsInProof_11 hδ valuationAlgebraMap_7 => by
        have h₁ := hvImpl p k E (𝒜.Loc a) 𝒜.Gen 𝒮 (𝒜.loc a) 𝒜.gen (𝒜.res a).toOnFunMatrixMatrixOnFunData (η.loc a).η η.gen.η 1 1 1
          (hLoc_5 a) (Pa a) (fun b => δ ((𝒜.res a).onBase b)) formsInProof_11 (ha a) (𝒜.res a).compatible
          (fun e => by simpa only [one_mul] using η.res a e) (hbase ▸ hδ.comp (𝒜.res a).onBase)
          (valuationAlgebraMap_7.comapSubmodule (𝒜.res a).toOnBaseAlgebraMapRedOnFunData) l f e
        have h₂ := hvImpl p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflImpl _) η.gen.η η.gen.η 1 1 1 hExistsBaseGen LtPowSelfCondition δ formsInProof_11 hg
          ⟨fun j => by simp [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflImpl], fun l ω => by rw [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflIdentity]; simp [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflImpl]⟩
          (fun e => by simp [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflImpl]) hδ valuationAlgebraMap_7.reflImpl l f e
        simp only [(𝒜.res a).hOnBaseEqAlgebraMap, (𝒜.res a).hMvPolynomialEqCoord, one_pow, one_mul] at h₁
        simp only [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflImpl, RingHom.id_apply, one_pow, one_mul] at h₂
        simp only [sub_mul, Finset.sum_sub_distrib]
        linear_combination h₁ - h₂
    exact ⟨sub_eq_zero.1 hc.1, fun i => sub_eq_zero.1 (hc.2 i)⟩
  choose Q₀ inrInProof_38 using fun l f e => 𝒜.univLeAdd (hExistsBaseGen l f e) fun a => ⟨_, (hcmp a l f e).1⟩
  choose Q hQ using fun l f e i => 𝒜.univLeAdd (LtPowSelfCondition l f e i) fun a => ⟨_, (hcmp a l f e).2 i⟩
  refine ⟨Q₀, Q, ?_, fun a => ?_⟩
  · simp only [inrInProof_38, hQ]
    exact hg
  · have h₀ : ∀ l f e, (𝒜.loc a).coord (Q₀ l f e) = hLoc_5 a l f e := fun l f e =>
      (𝒜.res a).injectiveMvPolynomial_2 (by rw [(𝒜.res a).hMvPolynomialEqCoord, inrInProof_38, (hcmp a l f e).1])
    have h₁ : ∀ l f e i, (𝒜.loc a).coord (Q l f e i) = Pa a l f e i := fun l f e i =>
      (𝒜.res a).injectiveMvPolynomial_2 (by rw [(𝒜.res a).hMvPolynomialEqCoord, hQ, (hcmp a l f e).2 i])
    simp only [h₀, h₁]
    exact ha a

end Arithmetic.AbelianHeights.ThetaNullHeight
