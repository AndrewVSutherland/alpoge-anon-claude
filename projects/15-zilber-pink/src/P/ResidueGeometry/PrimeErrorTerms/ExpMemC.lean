module

public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.ExistsLift
public import P.ResidueGeometry.FiltrationSystems.ValNeOfNeDown
public import P.GaussianGeometryEstimates.Ultralimits.OnePointComm

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
open RadialMetricAction ResidueGeometry Function

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem injectiveGtZMod : Injective (onePointAlgebraicClosure (p := p)) := by
  intro a b h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

def rangeBound (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨onePointAlgebraicClosure, injectiveGtZMod⟩

def invFunInProof_3 {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X := z (invFun onePointAlgebraicClosure v)

omit [NeZero p] in
@[simp] theorem invFunIdentity {X : Type*} (z : ZMod p → X) (s : ZMod p) : invFunInProof_3 z (onePointAlgebraicClosure s) = z s := by
  rw [invFunInProof_3, Function.leftInverse_invFun (injectiveGtZMod (p := p)) s]

omit [NeZero p] in
theorem coeffEqRange {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ rangeBound T, f v (invFunInProof_3 z v) = ∑ t ∈ T, f (onePointAlgebraicClosure t) (z t) := by
  simp only [rangeBound, Finset.sum_map, Function.Embedding.coeFn_mk, invFunIdentity]

variable {W : ResidueGeometry.ResidueGaussianGeometry p}

def expMemC (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) : W.M.F := frobeniusLimit p (rangeBound T) (invFunInProof_3 z) (onePointAlgebraicClosure s)

omit [NeZero p] in
theorem sumBound_29 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) :
    RadialMetricAction.radius (expMemC T z s) ≤ ∑ t ∈ T, RadialMetricAction.radius (z t) := by
  unfold expMemC
  exact (sumBound_5 p _ _ _).trans (coeffEqRange T z fun _ x => RadialMetricAction.radius x).le

omit [NeZero p] in
theorem matrixBound_62 (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) (u : W.M.F) :
    ∑ t ∈ T, RadialMetricAction.conePairing (z t) u ≤ RadialMetricAction.conePairing (expMemC T z s) u := by
  have hg := submoduleInProof_52 p (rangeBound T) (invFunInProof_3 z)
  have c := hg.le (BinaryForms.submonoidEnd.coeffEqSupport _ u) (by unfold BinaryForms.submonoidEnd.MatrixSubmonoidEndCondition; rw [BinaryForms.submonoidEnd.matrixEqZero_9]; simp)
  rw [BinaryForms.submonoidEnd.matrixIdentity_49] at c
  have f := BinaryForms.submonoidEnd.matrixBound_5 (BinaryForms.submonoidEnd.coeffEqSupport _ u) (submoduleInProof_34 p (rangeBound T) (invFunInProof_3 z)) (onePointAlgebraicClosure s)
  rw [BinaryForms.submonoidEnd.zIdentity_3, submoduleIdentity_2] at f
  have e : ∑ v ∈ rangeBound T, RadialMetricAction.conePairing (invFunInProof_3 z v) u = ∑ t ∈ T, RadialMetricAction.conePairing (z t) u :=
    coeffEqRange T z fun _ x => RadialMetricAction.conePairing x u
  have comm : RadialMetricAction.conePairing u (expMemC T z s) = RadialMetricAction.conePairing (expMemC T z s) u := by
    unfold RadialMetricAction.conePairing; rw [dist_comm]; ring
  unfold expMemC at comm ⊢
  linarith

omit [NeZero p] in
theorem evalIdentityEqUniv {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N) (z : ZMod p → W.M.F) (s : ZMod p) :
    evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v)) (fun v => z (N v)) (onePointAlgebraicClosure s) = expMemC (Finset.univ.map ⟨N, hN⟩) z s := by
  classical
  unfold evalIdentity_7 expMemC
  refine (rangeConditionOnePointEq p _ _ (invFunInProof_3 z) _ fun v hvImpl => ?_).trans ?_
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hvImpl
    rw [invFunIdentity]
    exact (injectiveGtZMod.comp hN).extend_apply _ _ k
  · congr 1
    ext x
    simp [rangeBound]

omit [NeZero p] in
theorem distLeMatrix_18 {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (a r q : ZMod p → W.M.F)
    (h0 : ∀ v, (a v).firstMoment = 0 ∧ (r v).firstMoment = 0 ∧ (q v).firstMoment = 0) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ)
    (s : ZMod p) :
    ∑ v ∈ T, (RadialMetricAction.radius (expMemC T' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • expMemC T' q v) * RadialMetricAction.radius (expMemC T' q s) +
        ∑ t ∈ T', RadialMetricAction.conePairing (q t) (r v)) -
      RadialMetricAction.radius (expMemC T' q s) * (∑ t ∈ T', RadialMetricAction.radius (q t) - RadialMetricAction.radius (expMemC T' q s)) ≤
    RadialMetricAction.conePairing (expMemC T (fun v => a v ⊞₂ r v) s) (expMemC T' q s) := by
  have key := distLeMatrix_3 p (M := W.M) W.2
    (rangeBound T) (rangeBound T') ((Finset.disjoint_map _).2 hd) (by rwa [rangeBound, Finset.card_map])
    (invFunInProof_3 a) (invFunInProof_3 r) (invFunInProof_3 q) (fun v => h0 (invFun onePointAlgebraicClosure v)) ξ (by rwa [rangeBound, Finset.card_map]) (onePointAlgebraicClosure s)
  simp only [expMemC, rangeBound, Finset.sum_map, Function.Embedding.coeFn_mk, invFunIdentity] at key ⊢
  exact key

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω δ => E δ ω) (hNeInProof : α ≠ γ)
include hE

theorem matrixIdentity_95 (w w' : σ × Λ × Fin n → ℝ≥0) : RadialMetricAction.conePairing (𝒥.comb E w) (𝒥.comb E w') = natDegreeIdentity η w w' := by
  exact 𝒥.gram E w w' hE

theorem combIdentity_4 (w : σ × Λ × Fin n → ℝ≥0) : RadialMetricAction.radius (𝒥.comb E w) ^ 2 = natDegreeIdentity η w w := by
  rw [← matrixIdentity_95 𝒥 hE w w]
  unfold RadialMetricAction.conePairing
  simp

theorem combLeSum (h0 : 0 ≤ windowMass η) (h1 : windowMass η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    RadialMetricAction.radius (𝒥.comb E w) ≤ n * ∑ q, (w q : ℝ) := by
  have hf := expIff h0 h1 w
  rw [← combIdentity_4 𝒥 hE w] at hf
  have hB : 0 ≤ (n : ℝ) * ∑ q, (w q : ℝ) := by positivity
  nlinarith

include hNeInProof

theorem polynomialEqComb (l : Λ) (j : Fin n) (s : ZMod p) :
    𝒥.polynomialInProof_2 l j (E α) (E γ) s = 𝒥.comb (aevalNeIdeal E α γ s) (existsMatrixTrace α γ l j) := by
  let i : Fin 2 ↪ σ := ⟨![α, γ], fun a b h => by
    fin_cases a <;> fin_cases b <;> simp_all [hNeInProof.symm]⟩
  have i0 : i 0 = α := rfl
  have i1Impl : i 1 = γ := rfl
  have hz : ∀ q : σ × Λ × Fin n, q.1 ∉ Set.range i → existsMatrixTrace α γ l j q = 0 := by
    rintro ⟨δ, l', k⟩ hq
    exact valueEqZero_311 (fun h => hq ⟨0, i0.trans h.symm⟩) (fun h => hq ⟨1, i1Impl.trans h.symm⟩) l l' j k
  rw [𝒥.sub (aevalNeIdeal E α γ s) i (existsMatrixTrace α γ l j) (zModInfty hE hNeInProof s) hz]
  dsimp only [ExpSymSubmoduleValuationSubringData.polynomialInProof_2]
  congr 1
  · funext k ω
    fin_cases k
    · simp [i0, aevalNeIdeal, matrixZMod_5]
    · simp [i1Impl, aevalNeIdeal, update_of_ne hNeInProof.symm]
  · funext q
    obtain ⟨k, l', m⟩ := q
    fin_cases k
    · change _ = existsMatrixTrace α γ l j (α, l', m)
      rw [zModIdentity_87 hNeInProof]
      simp only [zMod_3, add_zero, Nat.add_right_cancel_iff, Fin.val_inj]
      split_ifs <;> simp_all
    · change _ = existsMatrixTrace α γ l j (γ, l', m)
      rw [zModIdentity_74 hNeInProof]
      simp only [zMod_3]
      split_ifs <;> simp_all

theorem toNNRealComb_2 (hK : 𝒥.SubmoduleZModCondition_2) (l : Λ) (j : Fin n) {T : Finset (ZMod p)} (h3 : 3 ≤ T.card) (s : ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (aevalNeIdeal E α γ t) (existsMatrixTrace α γ l j)
    RadialMetricAction.radius (expMemC T q s) ^ 2 = T.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * windowMass η -
      2 * T.card * lo η l * (hiEnd η l - lo η l) + (hiEnd η l ^ 2 - lo η l ^ 2) ∧
    dist (expMemC T q s) ((T.card : ℝ≥0) • q s) ^ 2 = hiEnd η l ^ 2 - lo η l ^ 2 := by
  intro q
  set N : Finset (OnePoint (ZMod p)) :=
    T.map ⟨((↑) : ZMod p → OnePoint (ZMod p)), OnePoint.coe_injective⟩
    with hN
  have hc : N.card = T.card := Finset.card_map _
  have H := hK l j (E α) (E γ) N (s : OnePoint (ZMod p)) (coordGt_2 hE hNeInProof) (by rw [hc]; exact h3)
  simp only at H
  obtain ⟨h1, h2⟩ := H
  have hmapImpl : N.map (onePointEmbedding p) = rangeBound T := by
    rw [hN, Finset.map_map]
    rfl
  have key : frobeniusLimit p (N.map (onePointEmbedding p))
      (fun v => (lo η l).toNNReal • 𝒥.polynomialInProof_2 l j (E α) (E γ) (Function.invFun (onePointEmbedding p) v))
      (onePointEmbedding p (s : OnePoint (ZMod p))) = expMemC T q s := by
    rw [hmapImpl]
    refine rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hvImpl
    have ht : Function.invFun (onePointEmbedding p) (onePointAlgebraicClosure t) = (t : OnePoint (ZMod p)) :=
      Function.leftInverse_invFun (onePointEmbedding p).injective (t : OnePoint (ZMod p))
    simp only [Function.Embedding.coeFn_mk, invFunIdentity, ht, polynomialEqComb 𝒥 hE hNeInProof, q]
  rw [key, hc] at h1 h2
  refine ⟨h1, ?_⟩
  rw [mul_smul, polynomialEqComb 𝒥 hE hNeInProof] at h2
  exact h2

theorem matrixIdentity_574 (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ completionIdentity α γ R l m)
    (hR0Impl : completionIdentity α γ R l j = 0) {t v : ZMod p} (h : v ≠ t) :
    RadialMetricAction.conePairing (𝒥.comb (aevalNeIdeal E α γ t) (existsMatrixTrace α γ l j)) (𝒥.comb (aevalNeIdeal E α γ v) R) = natDegreeIdentity η (existsMatrixTrace α γ l j) R := by
  have hP : ∀ (l' : Λ) (m : ℕ),
      subMembership (fun i => existsMatrixTrace α γ l j (γ, l', i)) m ≤ subMembership (fun i => existsMatrixTrace α γ l j (α, l', i)) m := by
    intro l' m
    rw [← completionIdentityIffSubMembership, completionIdentityIdentity hNeInProof]
    split_ifs <;> norm_num
  rw [combIdentity_5 hE hNeInProof 𝒥 h hP, equivIdentity_9,
    combIdentity_6 hE hNeInProof 𝒥 h fun l' m => completionIdentityIffSubMembership.1 (hR l' m)]
  have key : RadialMetricAction.conePairing (𝒥.comb (mvPolynomialGtBit E α γ v t) (existsMatrixTrace γ α l j)) (𝒥.comb (mvPolynomialGtBit E α γ v t) R) =
      natDegreeIdentity η (existsMatrixTrace γ α l j) R := 𝒥.gram _ _ _ (equivProdProdProdComm hE hNeInProof h)
  rw [key, completionIdentityIdentity_4, hR0Impl, zero_mul, sub_zero]

theorem toNNRealComb (hK : 𝒥.SubmoduleZModCondition_2) (hη : 0 < η) (existsCongr : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ hiEnd η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ completionIdentity α γ R l m)
    (hR0Impl : completionIdentity α γ R l j = 0) {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let P := (lo η l).toNNReal • existsMatrixTrace α γ l j
    let h := expMemC T (fun v => 𝒥.comb (aevalNeIdeal E α γ v) (c • P + R)) s
    T.card * natDegreeIdentity η (c • P) (c • P + R) - c * ((1 + η) * (lo η l ^ 2 * windowMass η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + RadialMetricAction.radius h * L) / p ≤ RadialMetricAction.conePairing h (𝒥.comb (aevalNeIdeal E α γ s) (c • P)) := by
  dsimp only
  classical
  have hlo : 0 < lo η l := valuePos_9 existsCongr hl.1
  have hLoLeHi_2 : lo η l ≤ hiEnd η l := mulLeMulOfNonnegLeftLe hη hl.1
  have hWdPos : 0 ≤ windowMass η := valueNonneg_31 hη existsCongr
  have hOneLeWd : windowMass η ≤ 1 := oneBound_72 hη existsCongr
  have hMatrixBound : hiEnd η l - lo η l ≤ (1 + η) * lo η l * windowMass η := subLeAdd_4 hη existsCongr hl.1
  have hL : hiEnd η l ≤ L := hl.2
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hu : ∀ v : ZMod p, IsUniformLocal fun ω δ => aevalNeIdeal E α γ v δ ω := fun v => zModInfty hE hNeInProof v
  set lo' : ℝ≥0 := (lo η l).toNNReal with hScIdentity_5
  have hlor : (lo' : ℝ) = lo η l := Real.coe_toNNReal _ hlo.le
  set hC := expMemC T (fun v => 𝒥.comb (aevalNeIdeal E α γ v) (c • lo' • existsMatrixTrace α γ l j + R)) s with hCastNeZeroDistinct_5
  have hH : 0 ≤ RadialMetricAction.radius hC := valueNonneg _
  have hQuantitativeIdentity_3 : natDegreeIdentity η (existsMatrixTrace α γ l j) (existsMatrixTrace α γ l j) = (2 * j + 1) * windowMass η := addIdentity_194 hNeInProof l j
  have hform : natDegreeIdentity η (c • lo' • existsMatrixTrace α γ l j) (c • lo' • existsMatrixTrace α γ l j + R) =
      c * lo η l * (c * lo η l * ((2 * j + 1) * windowMass η) + natDegreeIdentity η (existsMatrixTrace α γ l j) R) := by
    rw [mulIdentity_244, mulIdentity_244, sumCongrSumCommEq, addIdentity_136, mulIdentity_244, mulIdentity_244,
      sumCongrSumCommEq R, hQuantitativeIdentity_3, hlor]
    ring
  rw [hform]
  rcases eq_or_ne c 0 with hc0 | hcneImpl
  · subst hc0
    rw [𝒥.spanIdentityEq _ _ _ (hu s), matrixIdentity_2]
    have : 0 ≤ 2 * (T.card * (2 + 2 * n) * L ^ 2 + RadialMetricAction.radius hC * L) / p := by
      have : 0 < L := hlo.trans_le (hLoLeHi_2.trans hL)
      positivity
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_zero, zero_sub]
    linarith
  set T' : Finset (ZMod p) := Finset.univ \ T with hT'
  have hd : Disjoint T T' := Finset.disjoint_sdiff
  have hN : T'.card = p - T.card := by rw [hT', Finset.card_univ_sdiff, ZMod.card]
  have h3 : 3 ≤ T'.card := by omega
  have cn := toNNRealComb_2 𝒥 hE hNeInProof hK l j h3 s
  dsimp only at cn
  set q : ZMod p → W.M.F := fun t => lo' • 𝒥.comb (aevalNeIdeal E α γ t) (existsMatrixTrace α γ l j) with hq
  have hqPImpl : ∀ t, q t = 𝒥.comb (aevalNeIdeal E α γ t) (lo' • existsMatrixTrace α γ l j) := fun t =>
    (𝒥.spanIdentityEq (aevalNeIdeal E α γ t) lo' (existsMatrixTrace α γ l j) (hu t)).symm
  set N : ℝ := (T'.card : ℝ) with hXIdentity_2
  have hNDistinct : (8 : ℝ) ≤ N := by
    have : 8 ≤ T'.card := by omega
    rw [hXIdentity_2]
    exact_mod_cast this
  have coreInProof_93 : (p : ℝ) ≤ 2 * N := by
    have : p ≤ 2 * T'.card := by omega
    rw [hXIdentity_2]
    exact_mod_cast this
  have hcpos : 0 < c := pos_iff_ne_zero.2 hcneImpl
  have hcrImpl : (0 : ℝ) < c := hcpos
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have hFractionalIdealDistinct : (T'.card : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set ξ : ℝ≥0 := (T'.card : ℝ≥0) / c with intermediateFieldMemAdjoinSimple_2
  have hNNRealIdentity_5 : (ξ : ℝ) = N / c := by rw [intermediateFieldMemAdjoinSimple_2, NNReal.coe_div, NNReal.coe_natCast]
  have hξ : (T'.card : ℝ) - 2 ≤ ξ := by
    rw [hNNRealIdentity_5, le_div_iff₀ hcrImpl]
    nlinarith
  set a : ZMod p → W.M.F := fun v => 𝒥.comb (aevalNeIdeal E α γ v) (c • lo' • existsMatrixTrace α γ l j) with ha
  set r : ZMod p → W.M.F := fun v => 𝒥.comb (aevalNeIdeal E α γ v) R with hr
  have h0 : ∀ v, (a v).firstMoment = 0 ∧ (r v).firstMoment = 0 ∧ (q v).firstMoment = 0 := fun v =>
    ⟨𝒥.mean _ _ (hu v), 𝒥.mean _ _ (hu v), by rw [hqPImpl]; exact 𝒥.mean _ _ (hu v)⟩
  have test := distLeMatrix_18 hd h3 a r q h0 ξ hξ s
  have hh : hC = expMemC T (fun v => a v ⊞₂ r v) s := by
    rw [hCastNeZeroDistinct_5]
    congr 1
    funext v
    exact 𝒥.addIdentity_7 _ _ _ (hu v)
  rw [← hh] at test
  set G := RadialMetricAction.radius (expMemC T' q s) with hGdef
  set D := dist (expMemC T' q s) ((T'.card : ℝ≥0) • q s) with denInProof_12
  have hDv : ∀ v, dist (expMemC T' q v) ((T'.card : ℝ≥0) • q v) = D := fun v => by
    have e := (toNNRealComb_2 𝒥 hE hNeInProof hK l j h3 v).2
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (e.trans cn.2.symm)
  have hav : ∀ v, a v = c • q v := fun v => by
    rw [hqPImpl]
    exact 𝒥.spanIdentityEq _ _ _ (hu v)
  have hRangeNotMem : ∀ v, dist (a v) (ξ⁻¹ • expMemC T' q v) = c * (((T'.card : ℝ≥0)⁻¹ : ℝ≥0) * D) := fun v => by
    rw [hav, intermediateFieldMemAdjoinSimple_2, inv_div, div_eq_mul_inv, ← smul_smul, RadialMetricAction.distIdentity, ← hDv v]
    congr 1
    conv_lhs => rw [← inv_smul_smul₀ hFractionalIdealDistinct (q v)]
    rw [RadialMetricAction.distIdentity, dist_comm]
  have hip : ∀ v ∈ T, ∑ t ∈ T', RadialMetricAction.conePairing (q t) (r v) = N * (lo η l * natDegreeIdentity η (existsMatrixTrace α γ l j) R) := by
    intro v hvImpl
    rw [Finset.sum_congr rfl (g := fun _ => lo η l * natDegreeIdentity η (existsMatrixTrace α γ l j) R), Finset.sum_const,
      nsmul_eq_mul]
    intro t ht
    have hvt : v ≠ t := fun e => Finset.disjoint_left.1 hd hvImpl (e ▸ ht)
    simp only [hq, hr]
    rw [matrixIdentity, matrixIdentity_2, matrixIdentity, matrixIdentity_574 𝒥 hE hNeInProof l j hR hR0Impl hvt, hlor]
  have hnq : ∀ t, RadialMetricAction.radius (q t) ^ 2 = lo η l ^ 2 * ((2 * j + 1) * windowMass η) := fun t => by
    rw [hqPImpl, combIdentity_4 𝒥 (hu t), mulIdentity_244, sumCongrSumCommEq, mulIdentity_244, hQuantitativeIdentity_3, hlor]
    ring
  have hComb : ∀ t, RadialMetricAction.radius (q t) = RadialMetricAction.radius (q s) := fun t =>
    (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 ((hnq t).trans (hnq s).symm)
  have hsum : ∑ v ∈ T, (G ^ 2 / ξ - dist (a v) (ξ⁻¹ • expMemC T' q v) * G +
      ∑ t ∈ T', RadialMetricAction.conePairing (q t) (r v)) =
      T.card * (G ^ 2 / ξ - c * (((T'.card : ℝ≥0)⁻¹ : ℝ≥0) * D) * G +
        N * (lo η l * natDegreeIdentity η (existsMatrixTrace α γ l j) R)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun v hvImpl => by rw [hRangeNotMem v, hip v hvImpl]
  have hsq : ∑ t ∈ T', RadialMetricAction.radius (q t) = N * RadialMetricAction.radius (q s) := by
    rw [Finset.sum_congr rfl fun t _ => hComb t, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hsq, hNNRealIdentity_5, NNReal.coe_inv, NNReal.coe_natCast] at test
  rw [𝒥.spanIdentityEq _ _ _ (hu s), matrixIdentity_2, ← hqPImpl s]
  have hB := matrixLeDist_2 hC (expMemC T' q s) ((T'.card : ℝ≥0) • q s)
  rw [matrixIdentity_2, NNReal.coe_natCast] at hB
  have hB' := (abs_le.1 hB).2
  rw [← denInProof_12] at hB'
  simp only [← hXIdentity_2] at test hB'
  set H := RadialMetricAction.radius hC
  set J := RadialMetricAction.conePairing hC (q s)
  set I := RadialMetricAction.conePairing hC (expMemC T' q s)
  set instValuationSubringMax := RadialMetricAction.radius (q s)
  set F := natDegreeIdentity η (existsMatrixTrace α γ l j) R
  have hG0Impl : 0 ≤ G := valueNonneg _
  have hD0 : 0 ≤ D := dist_nonneg
  have hSumNonnegIdentity_11 : 0 ≤ instValuationSubringMax := valueNonneg _
  have hG2Impl := cn.1
  have hD2Impl := cn.2
  have hPowIdentity_595 : instValuationSubringMax ^ 2 = lo η l ^ 2 * ((2 * j + 1) * windowMass η) := hnq s
  have hNpos : (0 : ℝ) < N := by linarith
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hj0 : (0 : ℝ) ≤ j := by positivity
  set w := windowMass η
  set x := lo η l
  set y := hiEnd η l
  have hinv : N * N⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
  have hDivPosIdentity : 0 < N⁻¹ := inv_pos.2 hNpos
  have hinv1 : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hIsHomogeneousEqEventuallyAll : G ^ 2 / (N / c) = c * G ^ 2 * N⁻¹ := by field_simp
  rw [hIsHomogeneousEqEventuallyAll] at test
  clear_value G D H J I instValuationSubringMax F w x y N
  have e1 : G * (N * instValuationSubringMax - G) ≤ N * ((1 + η) * (x ^ 2 * w)) := by
    have k1Impl : N * x * (y - x) ≤ N * x * ((1 + η) * x * w) :=
      mul_le_mul_of_nonneg_left hMatrixBound (mul_nonneg hNpos.le hlo.le)
    have k2Impl : (N * instValuationSubringMax) ^ 2 = N ^ 2 * (x ^ 2 * ((2 * j + 1) * w)) := by rw [mul_pow, hPowIdentity_595]
    linarith [sq_nonneg (N * instValuationSubringMax - G), sq_nonneg D, cn.1, cn.2]
  have hL0Impl : 0 ≤ L := hlo.le.trans (hLoLeHi_2.trans hL)
  have hxL : x ≤ L := hLoLeHi_2.trans hL
  have hyL : y * y ≤ L * L := mul_le_mul hL hL (by linarith) hL0Impl
  have hPowEqSqNonneg_9 : D ^ 2 ≤ L ^ 2 := by linarith only [hyL, cn.2, sq_nonneg x]
  have hDL : D ≤ L := (pow_le_pow_iff_left₀ hD0 hL0Impl two_ne_zero).1 hPowEqSqNonneg_9
  have hMulEqBy_183 : instValuationSubringMax ≤ n * L := by
    have a1 : x ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlo.le hxL 2
    have a0 := mul_le_mul_of_nonneg_left hOneLeWd (by linarith : (0 : ℝ) ≤ 2 * j + 1)
    have a2 : (2 * j + 1) * w ≤ (n : ℝ) ^ 2 := by
      linarith only [a0, hj, sq_nonneg ((n : ℝ) - 1)]
    have a3 := mul_le_mul a1 a2 (by positivity) (sq_nonneg L)
    have : instValuationSubringMax ^ 2 ≤ (n * L) ^ 2 := by rw [hPowIdentity_595]; linarith only [a3]
    exact (pow_le_pow_iff_left₀ hSumNonnegIdentity_11 (mul_nonneg (Nat.cast_nonneg n) hL0Impl) two_ne_zero).1 this
  have k1Impl : 0 ≤ N * x * (y - x) := mul_nonneg (mul_nonneg hNpos.le hlo.le) (sub_nonneg.2 hLoLeHi_2)
  have k2Impl : (N * instValuationSubringMax) ^ 2 = N ^ 2 * (x ^ 2 * ((2 * j + 1) * w)) := by rw [mul_pow, hPowIdentity_595]
  have hDetEqBy : G ≤ N * instValuationSubringMax + D := by
    have : G ^ 2 ≤ (N * instValuationSubringMax + D) ^ 2 := by
      linarith only [cn.1, cn.2, k1Impl, k2Impl, mul_nonneg (mul_nonneg hNpos.le hSumNonnegIdentity_11) hD0]
    exact (pow_le_pow_iff_left₀ hG0Impl (by positivity) two_ne_zero).1 this
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have e3Impl : c ^ 2 * (2 * x * (y - x) + N⁻¹ * D * G) ≤ (2 + 2 * n) * L ^ 2 := by
    have b1Impl : x * (y - x) ≤ L * L := mul_le_mul hxL (by linarith) (sub_nonneg.2 hLoLeHi_2) hL0Impl
    have e := mul_le_mul_of_nonneg_left hDetEqBy (mul_nonneg hDivPosIdentity.le hD0)
    have e' : N⁻¹ * D * (N * instValuationSubringMax + D) = D * instValuationSubringMax + N⁻¹ * D ^ 2 := by
      linear_combination (D * instValuationSubringMax) * hinv
    have b3Impl : D * instValuationSubringMax ≤ L * (n * L) := mul_le_mul hDL hMulEqBy_183 hSumNonnegIdentity_11 hL0Impl
    have b4Impl : N⁻¹ * D ^ 2 ≤ D ^ 2 := mul_le_of_le_one_left (sq_nonneg D) hinv1
    have pointSubmoduleLePow : 0 ≤ 2 * x * (y - x) + N⁻¹ * D * G :=
      add_nonneg (mul_nonneg (mul_nonneg two_pos.le hlo.le) (sub_nonneg.2 hLoLeHi_2))
        (mul_nonneg (mul_nonneg hDivPosIdentity.le hD0) hG0Impl)
    have phiInProof : (c : ℝ) ^ 2 ≤ 1 := pow_le_one₀ hcrImpl.le hc1
    have phiInProof_2 := mul_le_of_le_one_left pointSubmoduleLePow phiInProof
    linarith only [phiInProof_2, b1Impl, e, e', b3Impl, b4Impl, hPowEqSqNonneg_9, mul_nonneg (sub_nonneg.2 hn1) (sq_nonneg L)]
  set Q := 2 * (T.card * (2 + 2 * n) * L ^ 2 + H * L) / p with hQ
  have eQImpl : T.card * (2 + 2 * n) * L ^ 2 + H * L ≤ N * Q := by
    have xNeZeroIsHomogeneousXNotMem : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + H * L :=
      add_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hn1])) (sq_nonneg L))
        (mul_nonneg hH hL0Impl)
    rw [hQ, mul_div_assoc', le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left coreInProof_93 xNeZeroIsHomogeneousXNotMem]
  have e2 : c * H * D ≤ H * L := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul hc1 hDL hD0 zero_le_one) hH
    linarith only [this]
  have hT0Impl : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have e4 := mul_le_mul_of_nonneg_left e3Impl hT0Impl
  have e5 : 0 ≤ T.card * c ^ 2 * ((y ^ 2 - x ^ 2) * N⁻¹) := by
    rw [← cn.2]
    exact mul_nonneg (mul_nonneg hT0Impl (sq_nonneg _)) (mul_nonneg (sq_nonneg D) hDivPosIdentity.le)
  have hFinrankEqBy_3 : T.card * (c ^ 2 * G ^ 2 * N⁻¹) = T.card * (c ^ 2 * (N * (x ^ 2 * ((2 * j + 1) * w)) -
      2 * x * (y - x) + (y ^ 2 - x ^ 2) * N⁻¹)) := by
    linear_combination (T.card * c ^ 2 * N⁻¹) * cn.1 +
      (T.card * c ^ 2 * (N * x ^ 2 * ((2 * j + 1) * w) - 2 * x * (y - x))) * hinv
  have colIdentityMemValuationSubring := mul_le_mul_of_nonneg_left e1 hcrImpl.le
  have BinaryPolynomialImpl := mul_le_mul_of_nonneg_left hB' hcrImpl.le
  have subIff := mul_le_mul_of_nonneg_left test hcrImpl.le
  have key : N * (T.card * (c * x * (c * x * ((2 * j + 1) * w) + F)) - c * ((1 + η) * (x ^ 2 * w)) -
      Q) ≤ N * (c * J) := by
    linarith only [colIdentityMemValuationSubring, BinaryPolynomialImpl, subIff, hFinrankEqBy_3, e4, e5, eQImpl, e2]
  exact le_of_mul_le_mul_left key hNpos

end ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
