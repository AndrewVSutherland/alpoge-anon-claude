module
public import P.ThetaNullHeights.SymmetricForms.CharPGen
public import P.ThetaNullHeights.PDerivationLifts.EvalRed

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open PDerivationLifts Matrix

namespace RankConditionCondition_2

variable {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : UltrafilterTendstoTendstoCharZero k} {𝒜 : GenIndexLocRedData 𝒮}
  {Λ : RedData 𝒮.Base E Θ 𝒮.dim}

private theorem sumIdentity_184 {ι R : Type} [Fintype ι] [CommRing R] (X Y Z : ι → R) (a b : R) :
    ∑ i, X i * (a * Y i + b * Z i) = a * ∑ i, X i * Y i + b * ∑ i, X i * Z i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem sumIdentity_697 {ι R : Type} [Fintype ι] [CommRing R] (X Y Z : ι → R) (a b : R) :
    ∑ i, (a * X i - b * Y i) * Z i = a * ∑ i, X i * Z i - b * ∑ i, Y i * Z i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem redIdentity_26 (hvImpl : PrimeCharPCondition_94) (p : ℕ) [Fact p.Prime] [CharP k p] (η : BaseDimGenRedData 𝒜 Λ)
    {P₀ : RankFuncCarrier 𝒮 → 𝒮.Frame → E → 𝒮.Red} {P : RankFuncCarrier 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red}
    (hD : GenCoordCondition η p P₀ P) (b : ℕ) (hb : 𝒮.rank * 𝒮.integerInProof_5 + (𝒮.rank + 1) * 𝒮.monicConditionFactorial = b)
    (t : kˣ) (z : k) (l : RankFuncCarrier 𝒮) (f : 𝒮.Frame) (e : E) :
    (𝒜.toAlgebraSubtype t).redInProof_5 (P₀ l f e) + z • ∑ i, (𝒜.toAlgebraSubtype t).redInProof_5 (P l f e i) * 𝒮.red (𝒮.frame f i) ^ p =
        (t : k) ^ (p * (𝒮.naturalInProof_7 + 1) + b) • P₀ l f e ∧
      ∀ i, (t : k) ^ p • (𝒜.toAlgebraSubtype t).redInProof_5 (P l f e i) =
        (t : k) ^ (p * (𝒮.naturalInProof_7 + 1) + b) • P l f e i := by
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.gen.Total p := charP_of_injective_ringHom 𝒜.gen.subgroupGtArithmeticAction.injective p
  have hunit : ∀ d : ℤ, algebraMap k 𝒜.Gen ((t : k) ^ d) =
      ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t ^ d : 𝒜.Genˣ) : 𝒜.Gen) := fun d => by
    rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]; rfl
  have hfac : ((t : k) ^ 𝒮.integerInProof_5) ^ 𝒮.rank * ((t : k) ^ 𝒮.monicConditionFactorial) ^ (𝒮.rank + 1) =
      (t : k) ^ b := by
    have h : (t ^ 𝒮.integerInProof_5) ^ 𝒮.rank * (t ^ 𝒮.monicConditionFactorial) ^ (𝒮.rank + 1) = t ^ b := by
      rw [← _root_.zpow_natCast, ← _root_.zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add,
        ← _root_.zpow_natCast t b, ← hb]
      congr 1
      push_cast
      ring
    simpa [Units.val_zpow_eq_zpow_val] using congrArg Units.val h
  have hc := RankConditionCondition.charPCharPOfInjectiveAlgebraMapEq p 𝒜.gen f (𝒜.isUnitGen f)
    (𝒜.gen.coord ((𝒜.toAlgebraSubtype t).redInProof_5 (P₀ l f e) + z • ∑ i, (𝒜.toAlgebraSubtype t).redInProof_5 (P l f e i) * 𝒮.red (𝒮.frame f i) ^ p) -
      𝒜.gen.coord ((t : k) ^ (p * (𝒮.naturalInProof_7 + 1) + b) • P₀ l f e))
    (fun i => 𝒜.gen.coord ((t : k) ^ p • (𝒜.toAlgebraSubtype t).redInProof_5 (P l f e i)) - 𝒜.gen.coord ((t : k) ^ (p * (𝒮.naturalInProof_7 + 1) + b) • P l f e i))
    fun δ ϖ hδ hϖ => by
      obtain ⟨δ', hLe_2, hvalImpl, idealSpan_48⟩ := primeOut_8 arithmeticAbelianHeights_210 depIdentityAeval p _ _ _ _ _ _ _ _
        𝒜.gen.subgroupGtArithmeticAction 𝒜.depInProof_18 (𝒜.toAlgebraSubtype t).toOnFunMatrixMatrixOnFunData (Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t)
        (algebraMap k 𝒜.Gen z) δ ϖ (fun d v hvImpl => by rw [(𝒜.toAlgebraSubtype t).hDegreeMembership d v hvImpl, hunit]) hϖ
      have h₁ := hvImpl p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (𝒜.toAlgebraSubtype t).toOnFunMatrixMatrixOnFunData η.gen.η η.gen.η
        (algebraMap k 𝒜.Gen ((t : k) ^ 𝒮.integerInProof_5)) (algebraMap k 𝒜.Gen ((t : k) ^ 𝒮.monicConditionFactorial))
        (algebraMap k 𝒜.Gen (t : k)) (fun l f e => 𝒜.gen.coord (P₀ l f e))
        (fun l f e i => 𝒜.gen.coord (P l f e i)) δ' ϖ hD.1 (𝒜.toAlgebraSubtype t).compatible
        (fun e => by rw [η.toAlgebraSubtype t e]; funext i; rw [Algebra.smul_def]) hLe_2 idealSpan_48 l f e
      have h₂ := hvImpl p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflImpl _) η.gen.η η.gen.η 1 1 1
        (fun l f e => 𝒜.gen.coord (P₀ l f e)) (fun l f e i => 𝒜.gen.coord (P l f e i)) δ ϖ hD.1
        ⟨fun j => by simp [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflImpl], fun l ω => by
          rw [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflIdentity]; simp [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflImpl]⟩
        (fun e => by simp [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflImpl]) hδ hϖ.reflImpl l f e
      simp only [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflImpl, RingHom.id_apply, one_pow, one_mul] at h₂
      have hval' := fun i => hvalImpl _ (𝒜.hAlgebraMapMemDep f i)
      simp only [(𝒜.toAlgebraSubtype t).hMvPolynomialEqCoord, hval', 𝒜.gen.hBaseEqCoord,
        (𝒜.toAlgebraSubtype t).hGradeEqPow _ _ (𝒮.hRedMemGrade_2 f)] at h₁
      have hcoe : ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t : 𝒜.Genˣ) : 𝒜.Gen) = algebraMap k 𝒜.Gen t := rfl
      simp only [hcoe, map_add, map_sub, map_smul, map_sum, map_mul, map_pow, Algebra.smul_def,
        AlgHom.commutes] at h₁ ⊢
      have hf' := congrArg (algebraMap k 𝒜.Gen) hfac
      simp only [map_mul, map_pow] at hf'
      rw [sumIdentity_184] at h₁
      rw [sumIdentity_697]
      linear_combination h₁ - algebraMap k 𝒜.Gen (t : k) ^ (p * (𝒮.naturalInProof_7 + 1) + b) * h₂ + (algebraMap k 𝒜.Gen (t : k) ^ p *
        (algebraMap k 𝒜.Gen (t : k) ^ 𝒮.naturalInProof_7) ^ p * 𝒜.gen.coord (𝒮.red (𝒮.jacobian f)) ^ p *
        baseInProof_6 𝒜.gen p l (η.gen.η e) ϖ) * hf'
  refine ⟨𝒜.coord_injective (sub_eq_zero.1 hc.1), fun i => 𝒜.coord_injective (sub_eq_zero.1 (hc.2 i))⟩

end RankConditionCondition_2

open RankConditionCondition_2 in
public theorem redIdentityUniv : RankConditionCondition_2 := by
  intro hvImpl p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hD b hb l f e
  have hscImpl := fun t z => redIdentity_26 hvImpl p η hD b hb t z l f e
  have hinf : (Set.univ : Set kˣ).Infinite := by
    have : Infinite (({0}ᶜ : Set k)) := Set.infinite_coe_iff.2 (Set.finite_singleton (0 : k)).infinite_compl
    refine Set.infinite_of_injective_forall_mem (f := fun x : ({0}ᶜ : Set k) => Units.mk0 x.1 x.2) ?_ ?_
    · intro x y h; exact Subtype.ext (congrArg Units.val h)
    · intro x; trivial
  have hPi : ∀ (t : kˣ) i, (𝒜.toAlgebraSubtype t).redInProof_5 (P l f e i) = (t : k) ^ (p * 𝒮.naturalInProof_7 + b) • P l f e i := by
    intro t i
    have h := (hscImpl t 0).2 i
    refine smul_right_injective 𝒮.Red (pow_ne_zero p t.ne_zero) ?_
    simp only [h, smul_smul, ← pow_add]
    ring_nf
  have hP₀ : ∀ t : kˣ, (𝒜.toAlgebraSubtype t).redInProof_5 (P₀ l f e) = (t : k) ^ (p * (𝒮.naturalInProof_7 + 1) + b) • P₀ l f e := by
    intro t; simpa using (hscImpl t 0).1
  have hom : ∀ (c : 𝒮.Red) (w : ℕ), (∀ t : kˣ, (𝒜.toAlgebraSubtype t).redInProof_5 c = (t : k) ^ w • c) → c ∈ 𝒮.grade w := by
    intro c w h
    rcases directSumSumSupportDecompose k 𝒮.Red 𝒮.grade Set.univ c w hinf fun t _ =>
      ⟨(𝒜.toAlgebraSubtype t).redInProof_5, (𝒜.toAlgebraSubtype t).hGradeEqPow, by rw [h t, _root_.zpow_natCast]⟩ with h0 | ⟨d, hd, hc⟩
    · rw [h0]; exact Submodule.zero_mem _
    · rwa [← Nat.cast_inj.1 hd]
  refine ⟨hom _ _ hP₀, fun i => hom _ _ (hPi · i), ?_⟩
  have h1 := (hscImpl 1 1).1
  simp only [hP₀ 1, hPi 1, Units.val_one, one_pow, one_smul] at h1
  simpa using h1

end Arithmetic.AbelianHeights.ThetaNullHeight
