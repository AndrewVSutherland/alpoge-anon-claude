module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.LogSum
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework
namespace EMapBEqTheory

def degInProof (Q : ℚ) (i j : ℕ) : ℚ := if j ≤ i then -(Q⁻¹) ^ (i - j + 1) else 0

def matrixInProof_685 (Q : ℚ) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) ℚ := fun i j => degInProof Q i j

theorem matrixEqOne_79 {Q : ℚ} (hQ : Q ≠ 0) (e : ℕ) :
    matrixInProof_685 Q e * BinaryForms.linearMulMatrix (1 : ℚ) (-Q) e = 1 := by
  have hq : Q⁻¹ * Q = 1 := inv_mul_cancel₀ hQ
  ext i k
  have hk : (k : ℕ) < e := k.isLt
  rw [Matrix.mul_apply]
  simp only [matrixInProof_685, BinaryForms.linearMulMatrix]
  rw [Fin.sum_univ_eq_sum_range (fun j => degInProof Q i j *
    ((if j = (k : ℕ) + 1 then (1 : ℚ) else 0) + if j = (k : ℕ) then -Q else 0)) (e + 1)]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  rw [if_pos (by omega), if_pos (by omega), Matrix.one_apply]
  unfold degInProof
  rcases lt_trichotomy (i : ℕ) k with h | h | h
  · have a : ¬ ((k : ℕ) + 1 ≤ i) := by omega
    have b : ¬ ((k : ℕ) ≤ i) := by omega
    have c : i ≠ k := fun hh => by rw [hh] at h; exact lt_irrefl _ h
    rw [if_neg a, if_neg b, if_neg c]
    ring
  · have c : i = k := Fin.ext h
    have a : ¬ ((k : ℕ) + 1 ≤ i) := by omega
    have b : (k : ℕ) ≤ i := by omega
    rw [if_neg a, if_pos b, if_pos c, show (i : ℕ) - k + 1 = 1 by omega]
    linear_combination hq
  · have a : (k : ℕ) + 1 ≤ i := by omega
    have b : (k : ℕ) ≤ i := by omega
    have c : i ≠ k := fun hh => by rw [hh] at h; exact lt_irrefl _ h
    rw [if_pos a, if_pos b, if_neg c]
    obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) - (k + 1) + 1 = n + 1 := ⟨(i : ℕ) - (k + 1), rfl⟩
    rw [hn, show (i : ℕ) - k + 1 = n + 2 by omega]
    linear_combination (Q⁻¹) ^ (n + 1) * hq

theorem matrixInvNonneg {Q : ℕ} (hQ : 1 ≤ Q) (e : ℕ) (i : Fin e) (j : Fin (e + 1)) :
    |((matrixInProof_685 (Q : ℚ) e i j : ℚ) : ℝ)| ≤ 1 / (Q : ℝ) := by
  have negYInProof : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h0 : (0 : ℝ) ≤ (Q : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ negYInProof
  simp only [matrixInProof_685, degInProof]
  split_ifs
  · push_cast
    rw [abs_neg, abs_of_nonneg (pow_nonneg h0 _), one_div]
    exact pow_le_of_le_one h0 h1 (by omega)
  · simp only [Rat.cast_zero, abs_zero]
    positivity

theorem addLeLog_15 (d e : ℕ) (hd : 1 ≤ d) :
    2 * lamBinEntropy ((e + 1) * d + e * d) ≤ d * (4 * ((e : ℝ) + 1) * Real.log (4 * d * ((e : ℝ) + 1))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  unfold lamBinEntropy
  have hc : (((e + 1) * d + e * d : ℕ) : ℝ) = ((e : ℝ) + 1) * d + e * d := by push_cast; ring
  rw [hc]
  have h1 : ((e : ℝ) + 1) * d + e * d ≤ 2 * ((e : ℝ) + 1) * d := by nlinarith
  have h2 : (1 : ℝ) ≤ 2 * (((e : ℝ) + 1) * d + e * d) := by nlinarith
  have hAlgebraMapNeZero : 0 ≤ Real.log (2 * (((e : ℝ) + 1) * d + e * d)) := Real.log_nonneg h2
  have hl : Real.log (2 * (((e : ℝ) + 1) * d + e * d)) ≤ Real.log (4 * d * ((e : ℝ) + 1)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  calc 2 * ((((e : ℝ) + 1) * d + e * d) * Real.log (2 * (((e : ℝ) + 1) * d + e * d)))
      ≤ 2 * ((2 * ((e : ℝ) + 1) * d) * Real.log (2 * (((e : ℝ) + 1) * d + e * d))) := by gcongr
    _ ≤ 2 * ((2 * ((e : ℝ) + 1) * d) * Real.log (4 * d * ((e : ℝ) + 1))) := by gcongr
    _ = d * (4 * ((e : ℝ) + 1) * Real.log (4 * d * ((e : ℝ) + 1))) := by ring

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem oneLeSupportMonomial : ∃ c : ℝ, 0 ≤ c ∧ ∀ {e : ℕ} (S : h.W.M.Sub (Fin e)), h.W.IsStepGenerated S → ∀ {Q : ℕ}, 1 ≤ Q →
    h.onePoint (S.map (BinaryForms.linearMulMatrix (1 : L) (-(Q : L)) e)) ≤
      h.onePoint S - FiniteMassSubmoduleSystem.rank S * Real.log Q +
        c * ((e : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((e : ℝ) + 1)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro e S hS Q hQ
  have hCardEqBy_87 : 1 ≤ Fintype.card h.D := by
    haveI : Nonempty h.D := h.b.index_nonempty
    exact Fintype.card_pos
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast hCardEqBy_87
  have hAevalGtElim : (Q : ℚ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have hQPos : (0 : ℝ) < 1 / (Q : ℝ) := div_pos one_pos (by exact_mod_cast (show 0 < Q by omega))
  set m : Matrix (Fin (e + 1)) (Fin e) L := BinaryForms.linearMulMatrix (1 : L) (-(Q : L)) e with hm
  have hMLeIntermediateField : m = (BinaryForms.linearMulMatrix (1 : ℚ) (-(Q : ℚ)) e).map (algebraMap ℚ L) := by
    rw [BinaryForms.matrixIdentity_130]; simp [hm]
  set spanInProof_21 : Matrix (Fin (e + 1)) (Fin e) (𝓞 L) := BinaryForms.linearMulMatrix (1 : 𝓞 L) (-(Q : 𝓞 L)) e with hBlockSizeEqLeTrans
  have isHomogeneousGt : m = toF spanInProof_21 := by
    simp only [toF, hBlockSizeEqLeTrans]; rw [BinaryForms.matrixIdentity_130]; simp [hm]
  have realInProof_34 : spanInProof_21 = (BinaryForms.linearMulMatrix (1 : ℤ) (-(Q : ℤ)) e).map (Int.castRingHom (𝓞 L)) := by
    rw [BinaryForms.matrixIdentity_130]; simp [hBlockSizeEqLeTrans]
  obtain ⟨sZ, hsZ⟩ := IsCoprimePadicValIntTheory.mulEqOne_21 (isCoprime_one_left : IsCoprime (1 : ℤ) (-(Q : ℤ))) e
  set EvalCondition_2 := idealMemAdjoin h.ω spanInProof_21 with hMLeZ
  have hsplit : idealMemAdjoin h.ω (sZ.map (Int.castRingHom (𝓞 L))) * EvalCondition_2 = 1 := by
    rw [hMLeZ, ← polynomialIdentity_5, realInProof_34, ← Matrix.map_mul, hsZ, Matrix.map_one _ (map_zero _) (map_one _), matrixEqOne_12]
  set M := idealMemAdjoin h.b m with hM
  have hMc : M = intMatrixCast ℚ EvalCondition_2 := by rw [hM, isHomogeneousGt]; exact toFCast h.ω h.b h.b_eq spanInProof_21
  set T := idealMemAdjoin h.b ((matrixInProof_685 (Q : ℚ) e).map (algebraMap ℚ L)) with hT
  have symplecticGroupInProof_18 : T * M = 1 := by
    rw [hT, hM, ← polynomialIdentity_5, hMLeIntermediateField, ← Matrix.map_mul, matrixEqOne_79 hAevalGtElim,
      Matrix.map_one _ (map_zero _) (map_one _), matrixEqOne_12]
  have hTn : StepLogCondition_2 T (1 / (Q : ℝ)) := by
    intro p q
    have hvalImpl : T p q = matrixInProof_685 (Q : ℚ) e p.1 q.1 * Finsupp.single q.2 (1 : ℚ) p.2 := by
      rw [hT]
      show h.b.repr (algebraMap ℚ L (matrixInProof_685 (Q : ℚ) e p.1 q.1) * h.b q.2) p.2 = _
      rw [← Algebra.smul_def, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    have h1 := matrixInvNonneg hQ e p.1 q.1
    have h2 : |((Finsupp.single q.2 (1 : ℚ) p.2 : ℚ) : ℝ)| ≤ 1 := by
      rw [Finsupp.single_apply]; split_ifs <;> simp
    rw [hvalImpl, Rat.cast_mul, abs_mul]
    calc _ ≤ (1 / (Q : ℝ)) * 1 := mul_le_mul h1 h2 (abs_nonneg _) hQPos.le
      _ = _ := mul_one _
  have hw1 := h.submoduleSystemFinrank S hS
  have hw2Impl : h.A.IsStepGenerated ((h.e (Fin e) S).map M) := ArithmeticGaussianGeometry.subInProof_16 M hw1
  have hS2 : h.e (Fin (e + 1)) (S.map m) = (h.e (Fin e) S).map M := h.e_map m S
  have hmul := h.deg.submoduleSystemEqSub_2 hw1 T M
  rw [symplecticGroupInProof_18, SubmoduleSystem.Sub.comapIffValuation_4, inf_bot_eq, h.deg.matrixEqZero_11 hw1,
    h.deg.valueEqZero_62 ArithmeticGaussianGeometry.subInProof_21 (SubmoduleSystem.Sub.subEqBot_2 M)] at hmul
  have hvImpl : h.deg.rationalMapDegreeDefect (h.e (Fin e) S) M =
      h.deg.deg (h.e (Fin e) S) - h.deg.deg ((h.e (Fin e) S).map M) := by
    have hkerImpl : h.e (Fin e) S ⊓ SubmoduleSystem.Sub.comap M ⊥ = ⊥ := by
      refine eq_bot_iff.2 (inf_le_right.trans ?_)
      calc SubmoduleSystem.Sub.comap M (⊥ : h.A.M.Sub (Fin (e + 1) × h.D))
          ≤ SubmoduleSystem.Sub.comap M (SubmoduleSystem.Sub.comap T ⊥) := SubmoduleSystem.Sub.monotoneSetoid M bot_le
        _ = ⊥ := by rw [SubmoduleSystem.Sub.comapEqV, symplecticGroupInProof_18, SubmoduleSystem.Sub.comapIffValuation_4]
    rw [hMc, h.deg.integralIdentityIdentity_4 hw1]
    unfold ArakelovDegree.integralMapDegreeDefect
    simp only [ArithmeticGaussianGeometry.rationalImage, ArithmeticGaussianGeometry.restrictedKernel]
    rw [← hMc, hkerImpl, h.deg.degEqZero, MatrixDegreeCalculus.globalImageDefect_eq_zero_of_leftInverse hsplit]
    ring
  have hle := h.deg.logCardLe hw2Impl hQPos hTn
  rw [SubmoduleSystem.Sub.hIdentity, symplecticGroupInProof_18, SubmoduleSystem.Sub.matrixEqS, h.hCardIdentity] at hle
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  rw [one_div, Real.log_inv] at hle
  have hb := addLeLog_15 (Fintype.card h.D) e hCardEqBy_87
  unfold Ext.onePoint
  rw [hS2, div_le_iff₀ hd, add_mul, sub_mul, div_mul_cancel₀ _ hd.ne']
  have hfin : h.deg.deg ((h.e (Fin e) S).map M) =
      h.deg.deg (h.e (Fin e) S) + h.deg.rationalMapDegreeDefect ((h.e (Fin e) S).map M) T := by linarith
  rw [hfin]
  nlinarith [hle, hb]

end EMapBEqTheory
end ZeroFreeHalfPlane.Field
