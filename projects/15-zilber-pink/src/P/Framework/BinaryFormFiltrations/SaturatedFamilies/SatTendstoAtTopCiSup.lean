module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedFamily
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

namespace SaturatedFamily
variable (𝔟 limInProof_3 : SaturatedFamily M)
private theorem matrixMemAdjoin {ι : Type} [Fintype ι] {A B : M.Sub ι} (h : A ≤ B) : FiniteMassSubmoduleSystem.rank A ≤ FiniteMassSubmoduleSystem.rank B :=
  FiniteMassSubmoduleSystem.strictMono_rank.monotone h
private theorem leISupSubLe (p : K × K) (e : ℕ) : (𝔟.b e).map (monomialRow p e) ≤ 𝔟.fiber p :=
  le_iSup (fun e => (𝔟.b e).map (monomialRow p e)) e
theorem satAddSubCancelRight {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (M := M) ((𝔟.b (e + 1)).map (monomialRow p (e + 1))) = FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e) := by
  have h := ValCastSuccValSuccTheory.comapSubmoduleEq (M := M) hp (𝔟.b (e + 1))
  rw [𝔟.sat _ _ e (ValCastSuccValSuccTheory.valueNeZero_37 hp)] at h
  linarith
theorem depMemFinsupp_2 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (monomialRow p e) :=
  ValCastSuccValSuccTheory.depMemFinsupp_2 𝔟.sat.mul hp
private theorem valueNeZero_456 : ((1 : K), (0 : K)) ≠ 0 := by simp

private theorem monotoneGtAdd : Monotone fun e => FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e) := fun i j hij => by
  simp only [← 𝔟.satAddSubCancelRight valueNeZero_456]
  exact matrixMemAdjoin (𝔟.depMemFinsupp_2 valueNeZero_456 (by omega : i + 1 ≤ j + 1))
private theorem bddAboveGtAdd : BddAbove (Set.range fun e => FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e)) :=
  ⟨FiniteMassSubmoduleSystem.rank (⊤ : M.Sub Unit),
      by rintro _ ⟨e, rfl⟩; exact (𝔟.satAddSubCancelRight valueNeZero_456 e).ge.trans (matrixMemAdjoin le_top)⟩
theorem tendstoGtAtTop_21 : Tendsto (fun e => FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e)) atTop (𝓝 𝔟.rank) :=
  tendsto_atTop_ciSup 𝔟.monotoneGtAdd 𝔟.bddAboveGtAdd
private theorem addBound_747 (e : ℕ) : FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e) ≤ 𝔟.rank := le_ciSup 𝔟.bddAboveGtAdd e
theorem tendstoNhdsUniqueEq {p : K × K} (hp : p ≠ 0) : FiniteMassSubmoduleSystem.rank (𝔟.fiber p) = 𝔟.rank :=
  tendsto_nhds_unique (((CompleteRankLattice.tendstoGtAtTop_7 (𝔟.depMemFinsupp_2 hp)).comp
      (tendsto_add_atTop_nat 1)).congr
    fun e => 𝔟.satAddSubCancelRight hp e) 𝔟.tendstoGtAtTop_21
private theorem iSupMonoPowIdentityLe (p : K × K) (c : K) : 𝔟.fiber (c • p) ≤ 𝔟.fiber p := iSup_mono fun e => by
  rw [ValCastSuccValSuccTheory.powIdentity_78]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  rw [actIdentity]
  exact Submodule.smul_mem _ _ (SubmoduleSystem.Sub.specIffTop.2 ⟨x, hx, rfl⟩)
theorem matrixMatrixIdentityEq (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.fiber (c • p) = 𝔟.fiber p :=
  le_antisymm (𝔟.iSupMonoPowIdentityLe p c)
      (by simpa [smul_smul, inv_mul_cancel₀ hc] using 𝔟.iSupMonoPowIdentityLe (c • p) c⁻¹)
theorem iSupMonoSubmoduleSystemLe {𝔟 limInProof_3 : SaturatedFamily M} (h : 𝔟 ≤ limInProof_3) (p : K × K) : 𝔟.fiber p ≤ limInProof_3.fiber p :=
  iSup_mono fun e => SubmoduleSystem.Sub.monoIdentity _ (iffIffConst.1 h e)
theorem monotoneGtMul : Monotone fun e : ℕ => e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by have := 𝔟.addBound_747 e; push_cast; linarith
private theorem logLePow (e : ℕ) : FiniteMassSubmoduleSystem.rank (𝔟.b e) ≤ e * 𝔟.rank := by
  have h := 𝔟.monotoneGtMul (Nat.zero_le e)
  have h0 := ValCastSuccValSuccTheory.valueEqZero_77 (𝔟.b 0)
  simp only [Nat.cast_zero, zero_mul, zero_sub] at h
  linarith
theorem valueNonneg_33 : 0 ≤ 𝔟.degree := Real.iSup_nonneg fun e => by linarith [𝔟.logLePow e]
theorem HasFiniteDegree.tendstoGtAtTop_5 {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    Tendsto (fun e : ℕ => e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e)) atTop (𝓝 𝔟.degree) := tendsto_atTop_ciSup 𝔟.monotoneGtMul h
private theorem HasFiniteDegree.adjoinBound {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (e : ℕ) : e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e) ≤ 𝔟.degree :=
  le_ciSup h e
private theorem cBound_22 {𝔟 : SaturatedFamily M} {C : ℝ} (h : ∀ e : ℕ, e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b e) ≤ C) :
    𝔟.HasFiniteDegree ∧ 𝔟.degree ≤ C := ⟨⟨C, by rintro _ ⟨e, rfl⟩; exact h e⟩, ciSup_le h⟩
theorem constEqS (S : M.Sub Unit) (p : K × K) : (const S).fiber p = S := by
  refine le_antisymm (iSup_le fun e y hy => ?_) (le_iSup_of_le 1 fun y hy => ?_)
  · obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
    rw [show arithmeticAction M.W (monomialRow p e) x = ∑ i, monomialRow p e () i • fun _ : Unit => x i from
      funext fun k => by simp [arithmeticActionEqSum, Finset.sum_apply, monomialRow]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((iffEquivIdentity _ x).1 hx i)
  · refine SubmoduleSystem.Sub.specIffTop.2 ⟨fun _ => y (), (iffEquivIdentity _ _).2 fun _ => hy, funext fun k => ?_⟩
    simp [arithmeticActionEqSum, monomialRow]
private theorem constEqMul (S : M.Sub Unit) (e : ℕ) : FiniteMassSubmoduleSystem.rank ((const S).b e) = e * FiniteMassSubmoduleSystem.rank S := by
  simp [const, sumIdentity_7]
theorem constIdentity_3 (S : M.Sub Unit) : (const S).rank = FiniteMassSubmoduleSystem.rank S := by
  simp only [rank, constEqMul]
  push_cast
  ring_nf
  exact ciSup_const
theorem constEqZero (S : M.Sub Unit) : (const S).HasFiniteDegree ∧ (const S).degree = 0 := by
  have h : ∀ e : ℕ, e * (const S).rank - FiniteMassSubmoduleSystem.rank ((const S).b e) = 0 := fun e =>
      by rw [constIdentity_3, constEqMul]; ring
  refine ⟨⟨0, by rintro _ ⟨e, rfl⟩; exact (h e).le⟩, ?_⟩
  simp only [degree, h, ciSup_const]
theorem constEqTop (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := subEqTop
theorem constEqBot_2 (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := subEqBot_6
private theorem xNonpos_2 {x C : ℝ} (h : ∀ k : ℕ, k * x ≤ C) : x ≤ 0 := by
  by_contra hx
  obtain ⟨k, hk⟩ := exists_nat_gt (C / x)
  have := h k
  rw [div_lt_iff₀ (not_le.1 hx)] at hk
  linarith

private theorem tendstoAtTopEq {𝔟 : SaturatedFamily M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ FiniteMassSubmoduleSystem.rank (𝔟.b e))
    (high : ∀ e : ℕ, FiniteMassSubmoduleSystem.rank (𝔟.b e) ≤ e * ρ) : 𝔟.rank = ρ := by
  refine le_antisymm (ciSup_le fun n => ?_) ?_
  · have sum : ∀ k : ℕ, k * (FiniteMassSubmoduleSystem.rank (𝔟.b (n + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b n)) ≤ FiniteMassSubmoduleSystem.rank (𝔟.b (n + k)) -
        FiniteMassSubmoduleSystem.rank (𝔟.b n) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := 𝔟.monotoneGtAdd (Nat.le_add_right n k)
        rw [← add_assoc]
        push_cast
        simp only at this
        linarith
    refine sub_nonpos.1 (xNonpos_2 (C := C) fun k => ?_)
    have := sum k
    have := low n
    have := high (n + k)
    push_cast at *
    linarith
  · refine sub_nonpos.1 (xNonpos_2 (C := C) fun k => ?_)
    have := low k
    have := 𝔟.logLePow k
    linarith

section
variable [Infinite K] {𝔟 limInProof_3}
set_option linter.unusedSectionVars false
theorem leInfInfLeLeftLe_2 (𝔟 limInProof_3 : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.degreeOfLeN limInProof_3).rank ≤ FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber p ⊓ limInProof_3.fiber p) := by
  rw [← tendstoNhdsUniqueEq _ hp]
  exact matrixMemAdjoin (le_inf (iSupMonoSubmoduleSystemLe (iffIffConst.2 fun _ => inf_le_left) p)
      (iSupMonoSubmoduleSystemLe (iffIffConst.2 fun _ => inf_le_right) p))
private theorem eqSubOfAddEq (𝔟 limInProof_3 : SaturatedFamily M) (e : ℕ) : FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊔ limInProof_3.b e) =
    FiniteMassSubmoduleSystem.rank (𝔟.b e) + FiniteMassSubmoduleSystem.rank (limInProof_3.b e) - FiniteMassSubmoduleSystem.rank ((𝔟.degreeOfLeN limInProof_3).b e) := by
  have := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (𝔟.b e) (limInProof_3.b e)
  change _ = _ - FiniteMassSubmoduleSystem.rank (𝔟.b e ⊓ limInProof_3.b e)
  linarith

private theorem addSubCancelRightSubmoduleSystem (𝔟 limInProof_3 : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (M := M) ((𝔟.b e ⊔ limInProof_3.b e).map (monomialRow p e)) ≤ 𝔟.rank + limInProof_3.rank - FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber p ⊓ limInProof_3.fiber p) := by
  have := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (𝔟.fiber p) (limInProof_3.fiber p)
  have := matrixMemAdjoin (M := M) (sup_le_sup (𝔟.leISupSubLe p e) (limInProof_3.leISupSubLe p e))
  rw [SubmoduleSystem.Sub.subDirectSumSubmodules]
  rw [tendstoNhdsUniqueEq _ hp, tendstoNhdsUniqueEq _ hp] at *
  linarith
private theorem subLeSubLeft (𝔟 limInProof_3 : SaturatedFamily M) (s : OnePoint K) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (M := M) ((𝔟.b e ⊔ limInProof_3.b e).map (monomialRow (homogeneousCoords s) e)) ≤ 𝔟.rank + limInProof_3.rank - (𝔟.degreeOfLeN limInProof_3).rank :=
  (addSubCancelRightSubmoduleSystem 𝔟 limInProof_3 (valueNeZero_4 s) e).trans (by linarith [leInfInfLeLeftLe_2 𝔟 limInProof_3 (valueNeZero_4 s)])
theorem HasFiniteDegree.degreeOfLeN (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) : (𝔟.degreeOfLeN limInProof_3).HasFiniteDegree := by
  refine ⟨𝔟.degree + limInProof_3.degree, ?_⟩
  rintro _ ⟨e, rfl⟩
  have := ValCastSuccValSuccTheory.infiniteOnePoint (Eventually.of_forall fun s => subLeSubLeft 𝔟
      limInProof_3 s e)
  have := eqSubOfAddEq 𝔟 limInProof_3 e
  have := h.adjoinBound e
  have := h'.adjoinBound e
  dsimp only
  linarith

theorem genBound_3 {a : GradedFamily M} (h : a.FamIsSaturatedCondition) (ρ C : ℝ) (logHeightLeFinrank : ∀ s e, FiniteMassSubmoduleSystem.rank (M := M) ((a e).map (monomialRow (homogeneousCoords s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ FiniteMassSubmoduleSystem.rank (a e)) :
    (gen a h).HasFiniteDegree ∧ (gen a h).rank = ρ ∧ (gen a h).degree ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => FiniteMassSubmoduleSystem.rank (M := M) (⨆ e, (a e).map (monomialRow (homogeneousCoords s) e))) cofinite (𝓝 ρ) := by
  have hle : ∀ e, a e ≤ (gen a h).b e := ValCastSuccValSuccTheory.famBound_2 a
  have low : ∀ e : ℕ, e * ρ - C ≤ FiniteMassSubmoduleSystem.rank ((gen a h).b e) := fun e => (hlg e).trans (matrixMemAdjoin (hle e))
  have hrk := tendstoAtTopEq low (ValCastSuccValSuccTheory.famFilterUpwards h logHeightLeFinrank)
  obtain ⟨hf, hd⟩ := cBound_22 (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨hf, hrk, hd, hle, ValCastSuccValSuccTheory.tendstoCofinite_2 h logHeightLeFinrank hlg⟩

private theorem addIdentity_493 (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) :
    (𝔟.algebraicIndependentAlgebraic limInProof_3).HasFiniteDegree ∧ (𝔟.algebraicIndependentAlgebraic limInProof_3).rank = 𝔟.rank + limInProof_3.rank - (𝔟.degreeOfLeN limInProof_3).rank := by
  obtain ⟨hf, hr, -⟩ := genBound_3 (𝔟.sat.mul.submoduleEqTop limInProof_3.sat.mul) _ (𝔟.degree + limInProof_3.degree)
      (subLeSubLeft 𝔟 limInProof_3) fun e => by
    have := eqSubOfAddEq 𝔟 limInProof_3 e
    have := h.adjoinBound e
    have := h'.adjoinBound e
    have := (𝔟.degreeOfLeN limInProof_3).logLePow e
    linarith
  exact ⟨hf, hr⟩
theorem HasFiniteDegree.algebraicIndependentAlgebraic (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) : (𝔟.algebraicIndependentAlgebraic limInProof_3).HasFiniteDegree := (addIdentity_493 h h').1
theorem addIdentity_132 (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) : (𝔟.algebraicIndependentAlgebraic limInProof_3).rank + (𝔟.degreeOfLeN limInProof_3).rank = 𝔟.rank + limInProof_3.rank := by
  linarith [(addIdentity_493 h h').2]
theorem leSupLeftLeSupRightLe : 𝔟 ≤ 𝔟.algebraicIndependentAlgebraic limInProof_3 :=
  iffIffConst.2 fun e => le_sup_left.trans (ValCastSuccValSuccTheory.famBound_2 (fun e => 𝔟.b e ⊔ limInProof_3.b e) e)
theorem leSupRightLe_2 : limInProof_3 ≤ 𝔟.algebraicIndependentAlgebraic limInProof_3 :=
  iffIffConst.2 fun e => le_sup_right.trans (ValCastSuccValSuccTheory.famBound_2 (fun e => 𝔟.b e ⊔ limInProof_3.b e) e)

theorem drop (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) (T : Finset (OnePoint K)) :
    (𝔟.algebraicIndependentAlgebraic limInProof_3).degree + (𝔟.degreeOfLeN limInProof_3).degree + ∑ s ∈ T, (FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (homogeneousCoords s) ⊓ limInProof_3.fiber (homogeneousCoords s)) - (𝔟.degreeOfLeN limInProof_3).rank)
      ≤ 𝔟.degree + limInProof_3.degree := by
  obtain ⟨q, hq, hL⟩ := ValCastSuccValSuccTheory.cardIdentity_10 (M := M) T
  have hJImpl := addIdentity_493 h h'
  refine le_of_tendsto' ((hJImpl.1.tendstoGtAtTop_5.add ((h.degreeOfLeN h').tendstoGtAtTop_5.comp
      (tendsto_add_atTop_nat T.card))).add_const _)
    fun e => ?_
  have h1 := hL e _ rfl (𝔟.b (e + T.card) ⊔ limInProof_3.b (e + T.card))
  have h2 : FiniteMassSubmoduleSystem.rank ((𝔟.b (e + T.card) ⊔ limInProof_3.b (e + T.card)).comap (polyMulMatrix q e (e + T.card))) ≤
      FiniteMassSubmoduleSystem.rank ((𝔟.algebraicIndependentAlgebraic limInProof_3).b e) :=
    matrixMemAdjoin (ValCastSuccValSuccTheory.comapSubmoduleBound_2 (a := fun e => 𝔟.b e ⊔ limInProof_3.b e) (e := e)
            (e' := e + T.card) hq rfl)
  have h3 := Finset.sum_le_sum fun s (_ : s ∈ T) => addSubCancelRightSubmoduleSystem 𝔟 limInProof_3 (valueNeZero_4 s) (e + T.card)
  have := eqSubOfAddEq 𝔟 limInProof_3 (e + T.card)
  have := h.adjoinBound (e + T.card)
  have := h'.adjoinBound (e + T.card)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply] at h3 ⊢
  rw [hJImpl.2]
  push_cast at *
  linarith
theorem tendstoGt_2 (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) :
    Tendsto (fun s : OnePoint K => FiniteMassSubmoduleSystem.rank (M := M) (𝔟.fiber (homogeneousCoords s) ⊓ limInProof_3.fiber (homogeneousCoords s))) cofinite (𝓝 (𝔟.degreeOfLeN limInProof_3).rank) := by
  have := ValCastSuccValSuccTheory.tendstoCofinite (c := 𝔟.degree + limInProof_3.degree)
      (fun s => sub_nonneg.2 (leInfInfLeLeftLe_2 𝔟 limInProof_3 (valueNeZero_4 s)))
    fun T => by linarith [drop h h' T, (𝔟.algebraicIndependentAlgebraic limInProof_3).valueNonneg_33, (𝔟.degreeOfLeN limInProof_3).valueNonneg_33]
  simpa using this.add_const (𝔟.degreeOfLeN limInProof_3).rank
end

theorem tendstoIdentity_2 [Infinite K] {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) (h : 𝔟.HasFiniteDegree) :
    (𝔟.valueNonnegPolynomialLe d).HasFiniteDegree ∧ (𝔟.valueNonnegPolynomialLe d).rank = 𝔟.rank ∧ (𝔟.valueNonnegPolynomialLe d).degree ≤ 𝔟.degree ∧
      Tendsto (fun s => RealValuedLattice.rankDistance ((𝔟.valueNonnegPolynomialLe d).fiber (homogeneousCoords s)) (d.app Unit (𝔟.fiber (homogeneousCoords s)))) cofinite (𝓝 0) := by
  have tBound_4 : ∀ s e, ((d.app (Fin e) (𝔟.b e)).map (monomialRow (homogeneousCoords s) e)) ≤ d.app Unit (𝔟.fiber (homogeneousCoords s)) :=
    fun s e => (d.map_le _ _).trans ((d.app Unit).mono (𝔟.leISupSubLe _ e))
  obtain ⟨hf, hr, hd, hle, ht⟩ := genBound_3 (𝔟.sat.mul.valueNonnegPolynomialLe d) 𝔟.rank 𝔟.degree
    (fun s e => (matrixMemAdjoin (tBound_4 s e)).trans_eq (by rw [d.rank_app, tendstoNhdsUniqueEq _ (valueNeZero_4 s)]))
    fun e => by have := h.adjoinBound e; have := d.rank_app (Fin e) (𝔟.b e); linarith
  refine ⟨hf, hr, hd, squeeze_zero (fun s => RealValuedLattice.valueNonneg_8 _ _) (fun s => ?_)
    (by simpa using (ht.const_sub 𝔟.rank).const_mul 2)⟩
  have := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf ((𝔟.valueNonnegPolynomialLe d).fiber (homogeneousCoords s)) (d.app Unit (𝔟.fiber (homogeneousCoords s)))
  have : FiniteMassSubmoduleSystem.rank (⨆ e, (d.app (Fin e) (𝔟.b e)).map (monomialRow (homogeneousCoords s) e)) ≤
      FiniteMassSubmoduleSystem.rank ((𝔟.valueNonnegPolynomialLe d).fiber (homogeneousCoords s) ⊓ d.app Unit (𝔟.fiber (homogeneousCoords s))) :=
    matrixMemAdjoin (le_inf (iSup_mono fun e => SubmoduleSystem.Sub.monoIdentity _ (hle e)) (iSup_le (tBound_4 s)))
  have hr' : (𝔟.valueNonnegPolynomialLe d).rank = 𝔟.rank := hr
  have := (𝔟.valueNonnegPolynomialLe d).tendstoNhdsUniqueEq (valueNeZero_4 s)
  have := d.rank_app Unit (𝔟.fiber (homogeneousCoords s))
  simp only [RealValuedLattice.rankDistance, FiniteMassSubmoduleSystem.subCardEq]
  rw [𝔟.tendstoNhdsUniqueEq (valueNeZero_4 s)] at *
  linarith
end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
