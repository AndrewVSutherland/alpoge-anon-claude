module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.AddIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SlopeMonoAdjacentGeomMeanLeArithTheory

theorem tendstoGt_21 {g : ℝ → ℝ} {B : ℝ} (hg : ConvexOn ℝ (Set.Ioc 0 1) g)
    (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ B) : ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have h1 := hB 1 ⟨one_pos, le_rfl⟩
  have hB0 : 0 ≤ B := h1.1.trans h1.2
  have hA : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    show g y - 2 * B * y ≤ g x - 2 * B * x
    rcases hxy.eq_or_lt with rfl | hlt
    · rfl
    have hs := hg.slope_mono_adjacent ⟨hx.1, by linarith [hx.2]⟩ ⟨one_pos, le_rfl⟩ hlt
      (by linarith [hy.2])
    rw [div_le_div_iff₀ (by linarith) (by linarith [hy.2])] at hs
    have hy' := hB y ⟨hy.1, by linarith [hy.2]⟩
    by_contra hc
    have hd : 0 < g y - g x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - y by linarith [hy.2]) hd.le,
      mul_le_mul_of_nonneg_right (show g 1 - g y ≤ B by linarith) (sub_nonneg.2 hlt.le)]
  refine ⟨_, ((hA.tendsto_nhdsWithin_Ioo_right ⟨1 / 4, by norm_num, by norm_num⟩ ⟨B, ?_⟩).add
    ((tendsto_id.const_mul (2 * B)).mono_left nhdsWithin_le_nhds)).congr fun x => by simp⟩
  rintro _ ⟨x, hx, rfl⟩
  nlinarith [hB x ⟨hx.1, by linarith [hx.2]⟩, mul_nonneg hB0 hx.1.le]

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → mvPolynomialMatrix A) (β : κ → ℝ) (a : ι → mvPolynomialMatrix A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

def evalIff_7 (η : ℝ) : kroneckerMapTraceEnd :=
  adjoinIdentity 1 (fun k => ((b k).evalIff η).up (-β k)) (fun i => ((a i).evalIff η).up (α i)) m

def adjoinIdentity_17 (η : ℝ) : (adjoinIdentity 1 b a m).V → EuclideanPlane := (evalIff_7 b β a α m η).y

def adjoinIdentity_15 (η : ℝ) : ∀ v, (adjoinIdentity 1 b a m).X v → ℝ := (evalIff_7 b β a α m η).wt

theorem evalIffEqAdjoinIdentity (η : ℝ) :
    evalIff_7 b β a α m η =
      (adjoinIdentity 1 b a m).leftInvSourceEq (adjoinIdentity_17 b β a α m η) (adjoinIdentity_15 b β a α m η) (adjoinIdentity 1 b a m).finsuppStrictBound := rfl

theorem adjoinIdentityIdentity_7 (x y θ : ℝ) :
    adjoinIdentity_17 b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • adjoinIdentity_17 b β a α m x + θ • adjoinIdentity_17 b β a α m y := by
  funext v
  change adjoinIdentity_17 b β a α m _ v = (1 - θ) • adjoinIdentity_17 b β a α m x v + θ • adjoinIdentity_17 b β a α m y v
  rcases v with (_ | _) | (_ | _) <;>
    simp only [adjoinIdentity_17, evalIff_7, adjoinIdentity, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, mvPolynomialMatrix.detEqFromCols, mvPolynomialMatrix.up, mvPolynomialMatrix.evalIff, Option.elim,
      Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr] <;> module

theorem adjoinIdentityIdentity_5 (x y θ : ℝ) :
    adjoinIdentity_15 b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • adjoinIdentity_15 b β a α m x + θ • adjoinIdentity_15 b β a α m y := by
  funext v o
  change adjoinIdentity_15 b β a α m _ v o = (1 - θ) * adjoinIdentity_15 b β a α m x v o + θ * adjoinIdentity_15 b β a α m y v o
  rcases v with (_ | _) | (_ | _) <;> (try cases o) <;>
    simp only [adjoinIdentity_15, evalIff_7, adjoinIdentity, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, mvPolynomialMatrix.detEqFromCols, mvPolynomialMatrix.up, mvPolynomialMatrix.evalIff, Option.elim,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem evalIffBound (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (evalIff_7 b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (evalIff_7 b β a α m x).ex F 1 + θ * (evalIff_7 b β a α m y).ex F 1 := by
  have h := kroneckerMapTraceEnd.addLePow_11 F (adjoinIdentity 1 b a m) (adjoinIdentity_17 b β a α m x) (adjoinIdentity_17 b β a α m y)
    (adjoinIdentity_15 b β a α m x) (adjoinIdentity_15 b β a α m y) (adjoinIdentity 1 b a m).finsuppStrictBound (adjoinIdentity 1 b a m).finsuppStrictBound hθ one_pos
  rw [← adjoinIdentityIdentity_7, ← adjoinIdentityIdentity_5, ← add_mul, sub_add_cancel, one_mul] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (kroneckerMapTraceEnd.valueNonneg_16 ..)
    (kroneckerMapTraceEnd.valueNonneg_16 ..) (sub_add_cancel 1 θ))

theorem adjoinIdentityEqEvalIff (hF : F.IsPositivelyHomogeneous) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (adjoinIdentity s (fun k => ((b k).evalIff δ).up (-(s * β k)))
      (fun i => ((a i).evalIff δ).up (s * α i)) m).ex F s =
      (evalIff_7 b β a α m (δ / s)).ex F 1 := by
  have h := evalIffIdentity_3 F hF hs 1 1 (fun k => ((b k).evalIff (δ / s)).up (-β k))
    (fun i => ((a i).evalIff (δ / s)).up (α i)) m
  simp only [TagTransposeTransposeTheory.evalIffIdentity_5, TagTransposeTransposeTheory.evalIffIdentity, mul_div_cancel₀ _ hs.ne', mul_one, mul_neg] at h
  exact h

theorem evalIffLeExp {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).idealMembership ≤ R)
    (ha : ∀ i, (a i).idealMembership ≤ R) (hB : ∀ k i, (evalEqZero 1 ((b k).evalIff η) ((a i).evalIff η)).ex F 1 ≤ B) :
    (evalIff_7 b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  rw [kroneckerMapTraceEnd.powIdentity_34 F hG one_pos, div_one]
  refine Real.rpow_le_rpow (kroneckerMapTraceEnd.valueNonneg_16 ..) ((sumBound_51 F zero_le_one
    (fun k => ((b k).evalIff η).up (-β k)) (fun i => ((a i).evalIff η).up (α i)) m
    (fun k => (mvPolynomialMatrix.evalIffEqMul_3 _ hη.1.le).trans_le
      ((mul_le_of_le_one_left (mvPolynomialMatrix.valueNonneg_30 _) hη.2).trans (hb k)))
    (fun i => (mvPolynomialMatrix.evalIffEqMul_3 _ hη.1.le).trans_le
      ((mul_le_of_le_one_left (mvPolynomialMatrix.valueNonneg_30 _) hη.2).trans (ha i)))
    hR le_rfl hG).trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)) hG.le
  rw [← adjoinIdentityIdentity, adjoinIdentityEqExp_4, adjoinIdentityIdentity, kroneckerMapTraceEnd.powIdentity_34 F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (kroneckerMapTraceEnd.valueNonneg_16 ..) (hB k i) (by positivity))
    (Real.exp_pos _).le

end ArithmeticProofFramework.FlatRealization.SlopeMonoAdjacentGeomMeanLeArithTheory
