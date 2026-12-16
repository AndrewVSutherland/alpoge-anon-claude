module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition4
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition3
import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData
open Corollaries.Curves.OfAdjoinSimpleEqTopTraceTheory

section Dual
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def matrixInProof_511 (P : F[X][X]) {m : ℕ} (A : Fin (m + 1) → F[X][X])
    (B : Fin (m + 1) → F[X]) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F[X] :=
  Matrix.of fun l b => (∏ k ∈ Finset.univ.erase l, B k) * (∏ k ∈ Finset.univ.erase b, B k) *
    rangeNatDegree_6 P (A l * A b)

private theorem aevalIdentity_748 (t : K) (p : F[X]) :
    ((aeval (AdjoinSimple.gen F t) p : F⟮t⟯) : K) = aeval t p := by
  simp

private theorem aevalIdentity_777 (t : K) (p : F[X]) (x : K) :
    aeval t p * x = (aeval (AdjoinSimple.gen F t) p : F⟮t⟯) • x := by
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, aevalIdentity_748]

private theorem traceEqAeval_21 (𝓑 : MatrixIsSymmHermiteHermiteData F K) (l l' a : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l' * 𝓑.dual a) =
      aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l l' a) := by
  rw [𝓑.mul_eq l l', Finset.sum_mul, map_sum]
  simp_rw [mul_assoc, aevalIdentity_777, map_smul, 𝓑.traceEqRepr, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  simp

private theorem matrixNeAeval (𝓑 : MatrixIsSymmHermiteHermiteData F K) {P : F[X][X]} {y : K}
    (hM : IsModel P 𝓑.t y) (hm : P.Monic) (A : Fin (𝓑.m + 1) → F[X][X])
    (B : Fin (𝓑.m + 1) → F[X]) (hB : ∀ l, B l ≠ 0)
    (hAB : ∀ l, aeval 𝓑.t (B l) * 𝓑.ω l = (A l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y) :
    (matrixInProof_511 P A B).det ≠ 0 ∧ ∀ a, aeval 𝓑.t (matrixInProof_511 P A B).det * 𝓑.dual a =
      (∑ b, C ((matrixInProof_511 P A B).adjugate b a * (∏ k, B k) *
        ∏ k ∈ Finset.univ.erase b, B k) *
        A b).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y := by
  classical
  have hinj := transcendental_iff_injective.1 hM.transcendental
  have hB0 : ∀ l, aeval 𝓑.t (B l) ≠ 0 := fun l h => hB l (hinj (by rw [h, map_zero]))
  set β : K := aeval 𝓑.t (∏ k, B k) with hβ
  have filterInProof_54 : β ≠ 0 := by
    rw [hβ, map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hB0 k
  have hcol : ∀ b,
      aeval 𝓑.t (∏ k ∈ Finset.univ.erase b, B k) * aeval 𝓑.t (B b) = β := by
    intro b; rw [hβ, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
  have htrImpl : ∀ l b, aeval 𝓑.t (rangeNatDegree_6 P (A l * A b)) = aeval 𝓑.t (B l * B b) *
      ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) := by
    intro l b
    rw [← traceEqAeval_4 hM hm, eval₂_mul, ← hAB, ← hAB]
    have h : aeval 𝓑.t (B l) * 𝓑.ω l * (aeval 𝓑.t (B b) * 𝓑.ω b) =
        aeval 𝓑.t (B l * B b) * (𝓑.ω l * 𝓑.ω b) := by
      simp only [map_mul]; ring
    rw [h, aevalIdentity_777, map_smul, smul_eq_mul, IntermediateField.coe_mul, aevalIdentity_748]
  set M : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K :=
    (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom.mapMatrix (matrixInProof_511 P A B) with hMdefImpl
  have hMatrixDistinct : ∀ l b,
      M l b = β ^ 2 * ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) := by
    intro l b
    simp only [hMdefImpl, RingHom.mapMatrix_apply, Matrix.map_apply, matrixInProof_511, Matrix.of_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [map_mul, map_mul, htrImpl, map_mul]
    linear_combination ((aeval 𝓑.t) (∏ k ∈ Finset.univ.erase b, B k) * (aeval 𝓑.t) (B b) *
      ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K)) * hcol l +
      (β * ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K)) * hcol b
  set c : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K :=
    Matrix.of fun b a => ((𝓑.ω.repr (𝓑.dual a) b : F⟮𝓑.t⟯) : K) with hc
  have hSpanGtWithLp : ∀ a, 𝓑.dual a = ∑ b, c b a * 𝓑.ω b := by
    intro a
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual a)]
    simp [hc, Algebra.smul_def]
  have hMc : M * c = β ^ 2 • (1 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K) := by
    ext l a
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp_rw [hMatrixDistinct, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    have h1 : ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.dual a) : F⟮𝓑.t⟯) : K) =
        ∑ b, ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) * c b a := by
      rw [hSpanGtWithLp a, Finset.mul_sum, map_sum, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hs : (((𝓑.ω.repr (𝓑.dual a)) b : F⟮𝓑.t⟯) : K) * 𝓑.ω b =
          (𝓑.ω.repr (𝓑.dual a)) b • 𝓑.ω b := by
        rw [Algebra.smul_def]; rfl
      simp only [hc, Matrix.of_apply]
      rw [hs, mul_smul_comm, map_smul, smul_eq_mul]
      rw [IntermediateField.coe_mul, mul_comm]
    rw [← h1, 𝓑.traceEqRepr]
    split_ifs <;> simp
  have hdetImpl : M.det * c.det = β ^ (2 * (𝓑.m + 1)) := by
    rw [← Matrix.det_mul, hMc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      pow_mul]
  have hMdet : M.det ≠ 0 := fun h => by
    rw [h, zero_mul] at hdetImpl; exact pow_ne_zero _ filterInProof_54 hdetImpl.symm
  have matrixInProof_964 : aeval 𝓑.t (matrixInProof_511 P A B).det = M.det := by
    rw [hMdefImpl, ← RingHom.map_det]; rfl
  refine ⟨fun h => hMdet (by rw [← matrixInProof_964, h, map_zero]), fun a => ?_⟩
  have hadj : M.det • c = β ^ 2 • M.adjugate := by
    calc M.det • c = (M.adjugate * M) * c := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = M.adjugate * (M * c) := Matrix.mul_assoc _ _ _
      _ = β ^ 2 • M.adjugate := by rw [hMc, Matrix.mul_smul, Matrix.mul_one]
  have hIntermediateFieldEqTop_5 : ∀ b, M.det * c b a = β ^ 2 * M.adjugate b a := fun b => by
    have h := congrFun (congrFun hadj b) a
    simpa using h
  have hAevalEqAdjugate : ∀ b, aeval 𝓑.t ((matrixInProof_511 P A B).adjugate b a) = M.adjugate b a := by
    intro b; rw [hMdefImpl, ← RingHom.map_adjugate]; rfl
  rw [matrixInProof_964, hSpanGtWithLp a, Finset.mul_sum, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval₂_mul, eval₂_C, ← hAB b]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
  rw [← mul_assoc, hIntermediateFieldEqTop_5 b, hAevalEqAdjugate, ← hβ]
  linear_combination (-(M.adjugate b a * β * 𝓑.ω b)) * hcol b

private theorem genEqNatDegree (𝓑 : MatrixIsSymmHermiteHermiteData F K) {P : F[X][X]} {y : K} (hM : IsModel P 𝓑.t y)
    (hm : P.Monic) (A : Fin (𝓑.m + 1) → F[X][X]) (B : Fin (𝓑.m + 1) → F[X])
    (A' : Fin (𝓑.m + 1) → F[X][X]) (B' : Fin (𝓑.m + 1) → F[X])
    (hAB : ∀ l, aeval 𝓑.t (B l) * 𝓑.ω l = (A l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y)
    (hAB' : ∀ l, aeval 𝓑.t (B' l) * 𝓑.dual l =
      (A' l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y) (l l' a : Fin (𝓑.m + 1)) :
    B l * B l' * B' a * 𝓑.table l l' a = rangeNatDegree_6 P (A l * A l' * A' a) := by
  apply (transcendental_iff_injective.1 hM.transcendental)
  rw [← traceEqAeval_4 hM hm, eval₂_mul, eval₂_mul, ← hAB, ← hAB, ← hAB']
  have h : aeval 𝓑.t (B l) * 𝓑.ω l * (aeval 𝓑.t (B l') * 𝓑.ω l') *
      (aeval 𝓑.t (B' a) * 𝓑.dual a) =
      aeval 𝓑.t (B l * B l' * B' a) * (𝓑.ω l * 𝓑.ω l' * 𝓑.dual a) := by
    simp only [map_mul]; ring
  rw [h, aevalIdentity_777, map_smul, traceEqAeval_21, smul_eq_mul, IntermediateField.coe_mul,
    aevalIdentity_748, aevalIdentity_748, map_mul]

end Dual

section Main
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
variable {G : ℕ → ℕ} {g : ℕ} {H : ℝ}

private theorem bNeAeval (hG : ValuationCondition G) (hH : 0 ≤ H) {t y f : K} (h : InlCondition F t y g H f) :
    ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ CorollariesCurvesCondition_22 G g 1 H A ∧ CorollariesCurvesCondition_20 G g 1 H B ∧
      aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, hAB⟩ := h
  have hg : g ≤ G^[1] g := hG.bLePow 1 g
  have h1 : 1 ≤ G^[1] g := by
    rw [Function.iterate_one]; exact Nat.one_le_of_lt (hG.valuationStrictBound_2 g)
  have h1Impl : (1 : ℝ) ≤ ((G^[1] g : ℕ) : ℝ) := by exact_mod_cast h1
  have hLogBound_65 : H ≤ ((G^[1] g : ℕ) : ℝ) * (1 + H) := by nlinarith
  exact ⟨A, B, hB,
    ⟨hA.1.trans hg, fun i => ⟨(hA.2 i).trans hg, fun j => (coeffInProof_56 i j).trans hLogBound_65⟩⟩,
    ⟨hBd.trans hg, fun j => (coeffInProof_57 j).trans hLogBound_65⟩, hAB⟩

private theorem inlCondition_22 (hH : 0 ≤ H) {G' : ℕ → ℕ} {k : ℕ} (hk : G^[k] g ≤ G' g)
    {t y f : K}
    {A : F[X][X]} {B : F[X]} (hB : B ≠ 0) (hA : CorollariesCurvesCondition_22 G g k H A) (hbasisInl : CorollariesCurvesCondition_20 G g k H B)
    (hAB : aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) :
    InlCondition F t y (G' g) (G' g * (1 + H)) f := by
  have hc : ((G^[k] g : ℕ) : ℝ) * (1 + H) ≤ (G' g : ℝ) * (1 + H) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)
  exact ⟨A, B, hB, ⟨hA.1.trans hk, fun i => (hA.2 i).1.trans hk⟩, hbasisInl.1.trans hk,
    fun i j => ((hA.2 i).2 j).trans hc, fun j => (hbasisInl.2 j).trans hc, hAB⟩

end Main

theorem hGGValuationCondition_3 : LiftCondition_179 := by
  intro G G' hGG' F K _ _ _ _ 𝓑 P y g H hC hM hmonImpl hdegImpl hFinrankIdentity hd
  have hG : ValuationCondition G := hGG'.1
  have hG' : ∀ k ≤ 99, G^[k] g ≤ G' g := fun k hk => (hG.up le_rfl hk).trans (hGG'.2 g)
  have hNatDegreeEqNatDegreeComp : 0 ≤ height P :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => valueNonneg_2 _
  have hH0 : 0 ≤ H := hNatDegreeEqNatDegreeComp.trans hFinrankIdentity
  have hPc : ∀ i j, ht ((P.coeff i).coeff j) ≤ H := by
    intro i j
    refine le_trans ?_ hFinrankIdentity
    by_cases hi : P.coeff i = 0
    · rw [hi, coeff_zero, valueEqZero_19]; exact hNatDegreeEqNatDegreeComp
    by_cases hj : (P.coeff i).coeff j = 0
    · rw [hj, valueEqZero_19]; exact hNatDegreeEqNatDegreeComp
    exact le_trans (Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
      (fun j _ => valueNonneg_2 _) (mem_support_iff.mpr hj))
      (Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
        (fun i _ => Finset.sum_nonneg fun j _ => valueNonneg_2 _) (mem_support_iff.mpr hi))
  have hn0Impl : 0 < P.natDegree := hM.natDegree_pos
  have hnm : P.natDegree = 𝓑.m + 1 := by
    rw [hM.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hg1 : ∀ k, g ≤ G^[k] g := fun k => hG.bLePow k g
  have hm1 : 𝓑.m + 1 ≤ G^[1] g := by rw [← hnm]; exact hdegImpl.1.trans (hg1 1)
  refine ⟨fun b hb => ?_, fun hω => ?_⟩
  · obtain ⟨A, B, hB, hA, hbasisInl, hAB⟩ := bNeAeval hG hH0 hb
    have htrImpl := traceEqAeval_4 hM hmonImpl A
    have hTraceIdentity_6 : ((Algebra.trace F⟮𝓑.t⟯ K (aeval 𝓑.t B * b) : F⟮𝓑.t⟯) : K) =
        aeval 𝓑.t B * ((Algebra.trace F⟮𝓑.t⟯ K b : F⟮𝓑.t⟯) : K) := by
      rw [aevalIdentity_777, map_smul, smul_eq_mul, IntermediateField.coe_mul, aevalIdentity_748]
    have hNatDegreeNeCastNeZero : (P.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr hn0Impl.ne'
    have hB' : CorollariesCurvesCondition_20 G g 2 H ((P.natDegree : F[X]) * B) :=
      leRflAddMem_4 hG hH0 (hdegImpl.1.trans (hg1 1)) hbasisInl
    have htlImpl : CorollariesCurvesCondition_20 G g 8 H (rangeNatDegree_6 P A) := natDegreeHn hG hH0 hmonImpl hn0Impl hdegImpl hPc hA
    have hA' : CorollariesCurvesCondition_22 G g 10 H (C (P.natDegree : F[X]) * A - C (rangeNatDegree_6 P A)) := by
      refine ⟨?_, fun i => ?_⟩
      · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (hG.up le_rfl (by norm_num)))
        · rw [natDegree_C]; exact Nat.zero_le _
      · rw [coeff_sub, coeff_C_mul, coeff_C]
        have h1 : CorollariesCurvesCondition_20 G g 9 H ((P.natDegree : F[X]) * A.coeff i) :=
          leRfl_17 hG hH0 (leRflAddMem_4 hG hH0 (hdegImpl.1.trans (hg1 1)) (hA.2 i))
            (by norm_num)
        have h2 : CorollariesCurvesCondition_20 G g 9 H (if i = 0 then rangeNatDegree_6 P A else 0) := by
          split_ifs
          · exact leRfl_17 hG hH0 htlImpl (by norm_num)
          · exact corollariesCurves_16 (by positivity)
        exact leRfl_21 hG hH0 h1 h2
    refine inlCondition_22 hH0 (hG' 10 (by norm_num)) (mul_ne_zero (Nat.cast_ne_zero.mpr hn0Impl.ne') hB)
      hA' (leRfl_17 hG hH0 hB' (by norm_num)) ?_
    rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at htrImpl hAB ⊢
    rw [← htrImpl, ← hAB, hTraceIdentity_6, map_mul, map_natCast]
    field_simp
  · choose A B hB hA hbasisInl hAB using fun l => bNeAeval (G := G) hG hH0 (hω l)
    obtain ⟨hdetImpl, hSpanGtWithLp⟩ := matrixNeAeval 𝓑 hM hmonImpl A B hB hAB
    have hcard : ∀ s : Finset (Fin (𝓑.m + 1)), s.card ≤ G^[1] g := fun s =>
      (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact hm1)
    have hPe : ∀ l, CorollariesCurvesCondition_20 G g 4 H (∏ k ∈ Finset.univ.erase l, B k) :=
      fun l => prodMembership_10 hG hH0 _ _ (hcard _) fun k _ => hbasisInl k
    have hAsIdealIff : CorollariesCurvesCondition_20 G g 4 H (∏ k, B k) := prodMembership_10 hG hH0 _ _ (hcard _) fun k _ => hbasisInl k
    have hT : ∀ l b, CorollariesCurvesCondition_20 G g 14 H (matrixInProof_511 P A B l b) := by
      intro l b
      have h1 : CorollariesCurvesCondition_20 G g 6 H
          ((∏ k ∈ Finset.univ.erase l, B k) * ∏ k ∈ Finset.univ.erase b, B k) :=
        leRflAddMem_3 hG hH0 (hPe l) (hPe b)
      have h2 : CorollariesCurvesCondition_20 G g 12 H (rangeNatDegree_6 P (A l * A b)) :=
        natDegreeHn hG hH0 hmonImpl hn0Impl hdegImpl hPc (leRflAddMem_5 hG hH0 (hA l) (hA b))
      simp only [matrixInProof_511, Matrix.of_apply]
      exact leRflAddMem_3 hG hH0 (leRfl_17 hG hH0 h1 (by norm_num)) h2
    have hMaxEqBy_24 : 𝓑.m + 1 ≤ G^[14] g := hG.up hm1 (by norm_num)
    have hdl : CorollariesCurvesCondition_20 G g 19 H (matrixInProof_511 P A B).det := detInProof_7 hG hH0 _ hMaxEqBy_24 hT
    have hadj : ∀ b a, CorollariesCurvesCondition_20 G g 19 H ((matrixInProof_511 P A B).adjugate b a) :=
      adjugateInProof_5 hG hH0 _ hMaxEqBy_24 hT
    set A' : Fin (𝓑.m + 1) → F[X][X] := fun a => ∑ b, C ((matrixInProof_511 P A B).adjugate b a *
      (∏ k, B k) * ∏ k ∈ Finset.univ.erase b, B k) * A b with starProjectionInProof_2
    have hA' : ∀ a, CorollariesCurvesCondition_22 G g 27 H (A' a) := by
      intro a
      refine sumMembership_39 hG hH0 _ _ (hG.up (hcard _) (by norm_num)) fun b _ => ?_
      have h1 : CorollariesCurvesCondition_20 G g 21 H ((matrixInProof_511 P A B).adjugate b a * ∏ k, B k) :=
        leRflAddMem_3 hG hH0 (hadj b a) (leRfl_17 hG hH0 hAsIdealIff (by norm_num))
      have h2 : CorollariesCurvesCondition_20 G g 23 H ((matrixInProof_511 P A B).adjugate b a * (∏ k, B k) *
          ∏ k ∈ Finset.univ.erase b, B k) :=
        leRflAddMem_3 hG hH0 h1 (leRfl_17 hG hH0 (hPe b) (by norm_num))
      exact leRflAddMem_2 hG hH0 h2 (leRfl_19 hG hH0 (hA b) (by norm_num))
    have hAB' : ∀ a, aeval 𝓑.t (matrixInProof_511 P A B).det * 𝓑.dual a =
        (A' a).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y := hSpanGtWithLp
    refine ⟨fun a => inlCondition_22 hH0 (hG' 27 (by norm_num)) hdetImpl (hA' a)
      (leRfl_17 hG hH0 hdl (by norm_num)) (hAB' a), fun l l' a j => ?_⟩
    have heq := genEqNatDegree 𝓑 hM hmonImpl A B A' (fun _ => (matrixInProof_511 P A B).det) hAB hAB' l l' a
    have htargetInProof : CorollariesCurvesCondition_20 G g 21 H (B l * B l') :=
      leRflAddMem_3 hG hH0 (leRfl_17 hG hH0 (hbasisInl l) (k' := 19) (by norm_num))
        (leRfl_17 hG hH0 (hbasisInl l') (k' := 19) (by norm_num))
    have hD : CorollariesCurvesCondition_20 G g 38 H (B l * B l' * (matrixInProof_511 P A B).det) :=
      leRfl_17 hG hH0 (leRflAddMem_3 hG hH0 htargetInProof (leRfl_17 hG hH0 hdl (k' := 21) (by norm_num)))
        (by norm_num)
    have hquotInProof_2 : CorollariesCurvesCondition_20 G g 38 H (rangeNatDegree_6 P (A l * A l' * A' a)) :=
      natDegreeHn hG hH0 hmonImpl hn0Impl hdegImpl hPc (leRflAddMem_5 hG hH0
        (leRfl_19 hG hH0 (leRflAddMem_5 hG hH0 (hA l) (hA l')) (by norm_num)) (hA' a))
    have hQ : (𝓑.table l l' a).natDegree ≤ G^[38] g := by
      by_cases h0 : 𝓑.table l l' a = 0
      · rw [h0, natDegree_zero]; exact Nat.zero_le _
      · have h1 := 𝓑.hTableLeAdd l l' a h0
        have h2 : g + g ≤ G^[1] g := hG.add_memInProof le_rfl le_rfl
        exact hG.up (by linarith [hd l, hd l']) (by norm_num : 1 ≤ 38)
    have hq := leRflAddMem_6 hG hH0 (mul_ne_zero (mul_ne_zero (hB l) (hB l')) hdetImpl) hD hquotInProof_2.2 hQ heq
    exact (hq.2 j).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hG' 43 (by norm_num))
      (by linarith))

end Corollaries.Curves
