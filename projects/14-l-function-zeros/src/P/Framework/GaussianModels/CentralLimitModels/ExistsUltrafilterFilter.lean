module

public import P.Framework.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel
import P.Framework.GaussianModels.CentralLimitModels.ExistsSubalgebraAlgebraicIndependent
import P.Framework.GaussianModels.CentralLimitModels.MemInjInjectiveUnpairData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 PairwiseDisjointMemSigmaTheory
set_option warn.classDefReducibility false
universe u

section AddSubmonoidIsFormCondition_4
variable (P : RepresentedGaussianModel) {f : ColumnFunctional MixedAlphabetIndex} (hf : BGtIsAdmissibleSubData PartitionPath.IsFinitelySupportedFiltration P.J f) {ρ κ : Type} [Fintype ρ]
  [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (hvImpl : GaussianRealCondition v) (β : κ → ℝ)
include hf hvImpl

private theorem normPlus {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') {a b : κ → PartitionPath MixedAlphabetIndex}
    (ha : ∀ i, (a i).IsFiltrationOn I) (hb : ∀ i, (b i).IsFiltrationOn I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have pa : ∀ i, (a i).IsFinitelySupportedFiltration := fun i => ⟨I, ha i⟩
  have pab : ∀ i, ((a i).add (b i)).IsFinitelySupportedFiltration := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have key : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add _ _ _ _ (ha i) (hb i) hd, RadialMetricAction.distIdentity_4,
      (P.rep.addEqRange aevalIffImpMap P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨(hf.coordLeWithZero aevalIffImpMap P.model ⟨v, fun i => (a i).add (b i), β⟩ a
    ⟨pab, hvImpl⟩ pa).trans (Finset.sum_le_sum fun i _ => ?_), (hf.coordLeWithZero aevalIffImpMap P.model
    ⟨v, a, β⟩ (fun i => (a i).add (b i)) ⟨pa, hvImpl⟩ pab).trans (Finset.sum_le_sum fun i _ => ?_)⟩
  · exact (P.rep.subLeNorm aevalIffImpMap P.model (pab i) (pa i)).trans
      ((dist_comm _ _).trans (key i)).le
  · exact (P.rep.subLeNorm aevalIffImpMap P.model (pa i) (pab i)).trans (key i).le
private theorem matrixNorm {m : ℕ} {I : Fin m → Finset MixedAlphabetIndex} {A A' : Type} [DecidableEq A]
    [DecidableEq A'] (𝓕 : MvPolynomialDenCondition I A) (𝓖 : MvPolynomialDenCondition I A') {t : Finset A} (ht : t ⊆ 𝓕.s) {e : A → A'}
    (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → PartitionPath MixedAlphabetIndex} (hx : ∀ i j, (x i j).IsFiltrationOn (I j))
    (total : ∀ i, (𝓕.matrixInProof_44 𝓕.s (x i)).norm = (𝓖.matrixInProof_44 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.matrixInProof_44 𝓕.s (x i), β⟩ - f ⟨v, fun i => 𝓖.matrixInProof_44 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.matrixInProof_44 (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, supportEqAlgebraMap, hg⟩ := 𝓕.moveIdentity_8 𝓖 ht inj mem hj hw
  have sF : 𝓕.s \ t ⊆ 𝓕.s := Finset.sdiff_subset
  have monoMvPolynomial : 𝓖.s \ t.image e ⊆ 𝓖.s := Finset.sdiff_subset
  have natStarIdentityGt := normPlus P hf hvImpl β (𝓕.disjointBiUnion ht) (fun i => 𝓕.matrixBiUnion (hx i) ht)
    fun i => 𝓕.matrixBiUnion (hx i) sF
  have instLogDetMax := normPlus P hf hvImpl β (𝓖.disjointBiUnion mem) (fun i => 𝓖.matrixBiUnion (hx i) mem)
    fun i => 𝓖.matrixBiUnion (hx i) monoMvPolynomial
  have mv : f ⟨v, fun i => 𝓖.matrixInProof_44 (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.matrixInProof_44 t (x i), β⟩ := by
    rw [← hf.bGt.move ⟨v, fun i => 𝓕.matrixInProof_44 t (x i), β⟩ g ⟨fun i => ⟨_, 𝓕.matrixBiUnion (hx i) ht⟩, hvImpl⟩ supportEqAlgebraMap]
    simp [FilteredColumnSystem.mapLabels, hg _ (hx _)]
  have nR : ∀ i, (𝓖.matrixInProof_44 (𝓖.s \ t.image e) (x i)).norm ≤ (𝓕.matrixInProof_44 (𝓕.s \ t) (x i)).norm := fun i => by
    have a1 := PartitionPath.normIdentity_10 (𝓕.matrixBiUnion (hx i) ht) (𝓕.matrixBiUnion (hx i) sF) (𝓕.disjointBiUnion ht)
    have a2 := PartitionPath.normIdentity_10 (𝓖.matrixBiUnion (hx i) mem) (𝓖.matrixBiUnion (hx i) monoMvPolynomial) (𝓖.disjointBiUnion mem)
    rw [← 𝓕.matrixIdentity_290 ht, total i] at a1
    rw [← 𝓖.matrixIdentity_290 mem, ← hg _ (hx i), PartitionPath.IsFinitelySupportedFiltration.moveEqNorm ⟨_, 𝓕.matrixBiUnion (hx i) ht⟩ supportEqAlgebraMap] at a2
    exact le_of_sq_le_sq (by linarith) (PartitionPath.normNonneg _)
  have hS := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => nR i
  rw [funext fun i => 𝓕.matrixIdentity_290 ht (x i), funext fun i => 𝓖.matrixIdentity_290 mem (x i)]
  rw [abs_le] at natStarIdentityGt instLogDetMax ⊢
  constructor <;> linarith [natStarIdentityGt.1, natStarIdentityGt.2, instLogDetMax.1, instLogDetMax.2]
omit hf hvImpl in
private theorem matrixLeNorm {m : ℕ} {W : PosMoveAddData} (c : BlockCopies m) {δ : ℝ} (hδ : 0 ≤ δ)
    {T : Fin m → Finset ℕ} (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → PartitionPath MixedAlphabetIndex}
    (hx : ∀ j, (x j).IsFiltrationOn (c.I j)) :
    ((existsSubalgebraAlgebraicIndependent W c).matrixInProof_44 ((existsSubalgebraAlgebraicIndependent W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have e : (existsSubalgebraAlgebraicIndependent W c).s \ Finset.univ.sigma (fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext ⟨j, k, n⟩; simp [existsSubalgebraAlgebraicIndependent]
  rw [e]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(existsSubalgebraAlgebraicIndependent W c).matrixEqNorm_2 hx (e ▸ Finset.sdiff_subset), mul_pow, Real.sq_sqrt (by positivity),
    Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hq : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [existsSubalgebraAlgebraicIndependent, Finset.sum_product, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_pow, div_pow, one_pow, Real.sq_sqrt hq.le]
        exact Finset.sum_congr rfl fun n _ => by field_simp
    _ ≤ δ ^ 2 * (x j).norm ^ 2 := by gcongr; exact hT j
private theorem matrixOfFn {m : ℕ} {W : PosMoveAddData} (c : BlockCopies m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, MemInjInjectiveUnpairData W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → PartitionPath MixedAlphabetIndex}
    (hx : ∀ i j, (x i j).IsFiltrationOn (c.I j)) :
    |f ⟨v, fun i => W.matrixInProof_44 (c.pow (x i)), β⟩ -
      f ⟨v, fun i => W.matrixInProof_44 (PartitionPath.listSum (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  choose T e hA using hW
  rw [funext fun i => matrixIdentity_338 W c (hx i), funext fun i => matrixIdentity_354 W c (hx i)]
  have inj : Function.Injective fun a : Σ j, Fin (c.q j) × ℕ => (a.1, e a.1 a.2) := by
    rintro ⟨j, k, n⟩ ⟨j', k', n'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hA j).inj h)
    rfl
  refine (matrixNorm P hf hvImpl β (existsSubalgebraAlgebraicIndependent W c) (subInProof_9 W c)
    (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (fun ⟨j, k, n⟩ ha => by simpa [existsSubalgebraAlgebraicIndependent] using (hA j).sub (by simpa using ha)) inj
    (Finset.image_subset_iff.2 fun ⟨j, k, n⟩ ha => by
      simpa [subInProof_9] using (hA j).mem k n (by simpa using ha))
    (fun _ _ => rfl) (fun ⟨j, k, n⟩ ha => (hA j).weight k n (by simpa using ha)) hx fun i => by
    simp only [← matrixIdentity_338 W c (hx i), ← matrixIdentity_354 W c (hx i), W.matrixEqNorm, c.ofFnInProof (hx i),
      c.normEqOfFn (hx i)]).trans ?_
  rw [mul_left_comm δ 2, Finset.mul_sum _ _ δ]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    matrixLeNorm c hδ (fun j => (hA j).sumMemSubmodule_2) (hx i)) two_pos.le
end AddSubmonoidIsFormCondition_4

private theorem diffLim (P : RepresentedGaussianModel) {f f' : ColumnFunctional MixedAlphabetIndex} (hf : BGtIsAdmissibleSubData PartitionPath.IsFinitelySupportedFiltration P.J f)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem MixedAlphabetIndex ρ κ),
      s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration → Tendsto (fun i => f (s.mapLabels (matrixNeNatAbs i).matrixInProof_44)) l (𝓝 (f' s))) :
    MatrixOfFnCondition f' := by
  intro m c ρ κ _ _ _ v x β hvImpl hx
  have lim' := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.ofFnInProof (hx i)).1, hvImpl⟩).sub
    (lim ⟨v, fun i => PartitionPath.listSum (List.ofFn (x i)), β⟩ ⟨fun i => (c.ofFnInProof (hx i)).2, hvImpl⟩)).abs
  have hC : 0 ≤ 2 * ∑ i, √(∑ j, (x i j).norm ^ 2) := by positivity
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  have hδ := div_pos hε (add_pos_of_nonneg_of_pos hC one_pos)
  refine (le_of_tendsto lim' (((Filter.eventually_all.2 fun j =>
    atTopInProof_8 (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono fun i hi =>
      matrixOfFn P hf hvImpl β c hδ.le hi hx)).trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith
theorem existsUltrafilterFilter : ∃ W : ℕ → PosMoveAddData, PosMoveAddData.AtTopMeasureCondition W ∧
    ∀ (P : RepresentedGaussianModel) (𝒰 : Ultrafilter ℕ) J Δ, (𝒰 : Filter ℕ) ≤ atTop → P.IsAdmissibleTendstoCondition W 𝒰 J Δ →
      MatrixOfFnCondition J ∧ ∀ ℓ, ℓ.Prime → MatrixOfFnCondition (Δ ℓ) := by
  exact ⟨matrixNeNatAbs, filterUpwardsPowPos, fun P 𝒰 J Δ hl h =>
    ⟨diffLim P P.model.comapAlgebraMap hl fun s hs => (h s hs).1, fun ℓ hℓ =>
      diffLim P (P.model.letIBGt hℓ) hl fun s hs => (h s hs).2 ℓ hℓ⟩⟩
end ArithmeticProofFramework
