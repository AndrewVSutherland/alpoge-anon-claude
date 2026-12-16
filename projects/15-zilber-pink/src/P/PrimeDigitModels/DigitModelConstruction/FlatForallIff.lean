module

public import P.GaloisReductionEstimates.LiftingModels.Surjective

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (topInProof_2)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (matrixEqZero_8 cardEqFintypeCardCardSubtype spanIdentity spanEqCard)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {σ : Type} [Fintype σ] {n : ℕ}

abbrev zModQ (i : ℕ) (E : σ → MixedSampleSpace → ZMod (p ^ n)) : MixedSampleSpace → σ → ZMod (p ^ i) := fun ω α => lowDigits p i (E α ω)

abbrev submoduleZMod_39 (i : ℕ) (E : σ → MixedSampleSpace → ZMod (p ^ n)) : MixedSampleSpace → {a : σ × Fin n // i ≤ a.2} → ZMod p :=
  fun ω a => digitAt p a.1.2 (E a.1.1 ω)

structure SubmoduleZModFlatFlatData (D : PrimeDigitModel W) (E : σ → MixedSampleSpace → ZMod (p ^ n)) (𝒦 : Set W.M.F) : Prop where
  flat : SmulBoxMatrixInfixlData 𝒦
  indicatorIdentity : ∀ {γ}, IsBoundedWeight p γ → ∀ α, ∀ i < n, D.weightedFiltration γ (digitAt p i ∘ E α) ∈ 𝒦
  topInProof_2 : ∀ x ∈ 𝒦, IsPolarToInvariants x
  fix : ∀ x ∈ 𝒦, IsFixedByStabilizer (fun ω α => E α ω) x
  filterLocal : ∀ {Δ : Type} (Z : MixedSampleSpace → Δ) (P : σ → ℕ → Prop),
    (∀ ω ω', Z ω = Z ω' ↔ ∀ α, ∀ i < n, P α i → digitAt p i (E α ω) = digitAt p i (E α ω')) → entropyFiltration W Z ∈ 𝒦

namespace SubmoduleZModFlatFlatData

variable {D : PrimeDigitModel W} {E : σ → MixedSampleSpace → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : SubmoduleZModFlatFlatData D E 𝒦)

include h

omit [Fintype σ] in
theorem polynomialIdentity (α : σ) {i : ℕ} (hi : i ≤ n) : entropyFiltration W (lowDigits p i ∘ E α) ∈ 𝒦 := by
  refine h.filterLocal _ (fun β k => β = α ∧ k < i) fun ω ω' => ?_
  rw [Function.comp_apply, Function.comp_apply, polynomialIdentityIffZMod_2 hi]
  exact ⟨fun hd => by rintro β k - ⟨rfl, hk⟩; exact hd k hk, fun hd k hk => hd α k (hk.trans_le hi) ⟨rfl, hk⟩⟩

omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : entropyFiltration W (zModQ i E) ∈ 𝒦 := by
  refine h.filterLocal _ (fun _ k => k < i) fun ω ω' => ?_
  simp only [zModQ, funext_iff, polynomialIdentityIffZMod_2 hi]
  exact ⟨fun hd β k _ hk => hd β k hk, fun hd β k hk => hd β k (hk.trans_le hi) hk⟩

omit [Fintype σ] in
theorem high (i : ℕ) : entropyFiltration W (submoduleZMod_39 i E) ∈ 𝒦 := by
  refine h.filterLocal _ (fun _ k => i ≤ k) fun ω ω' => ?_
  simp only [submoduleZMod_39, funext_iff, Subtype.forall, Prod.forall, Fin.forall_iff]

omit [Fintype σ] in
theorem xiImpl (α : σ) : truncEntropySum W n (E α) ∈ 𝒦 := by
  exact h.flat.spanMembership fun i hi => h.polynomialIdentity α (Finset.mem_range.1 hi).le

theorem subgroupInProof_22 : spanUniv_4 W n E ∈ 𝒦 := by
  exact h.flat.spanMembership fun α _ => h.xiImpl α

omit [Fintype σ] in
theorem spanRange_2 {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) (α : σ) : digitFiltration D n γ (E α) ∈ 𝒦 := by
  exact h.flat.spanMembership fun i hi => h.indicatorIdentity (hγ i) α i (Finset.mem_range.1 hi)

end SubmoduleZModFlatFlatData

variable [W.IsDense] [DecidableEq σ] {E L : σ → MixedSampleSpace → ZMod (p ^ n)}

theorem existsFlatIndicatorIdentity (D : PrimeDigitModel W) (hE : IsUniformLocal fun ω α => E α ω) : ∃ 𝒦, SubmoduleZModFlatFlatData D E 𝒦 := by
  classical
  have hF := zModGt hE
  obtain ⟨𝒦, hflatImpl, hAddBound_23, hfix, -⟩ := PrimeDigitModel.flat D hF
  refine ⟨𝒦, hflatImpl, fun hγ α i hi => hAddBound_23 _ (α, ⟨i, hi⟩) hγ, fun x hx => (hfix x hx).1,
    fun x hx => (hfix x hx).2.mono fun ω ω' hw => funext fun q => congrArg (digitAt p q.2) (congrFun hw q.1),
    fun Z P hZImpl => ?_⟩
  rw [spanIdentity_18 hF (Finset.univ.filter fun q : σ × Fin n => P q.1 q.2) fun ω ω' => by
    rw [hZImpl]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall, Fin.forall_iff, Function.comp_apply]]
  refine hflatImpl.spanMembership fun q _ => ?_
  rw [← D.one (digitAt p q.2 ∘ E q.1) ((iffCardSubmoduleIndep.1 hF).1 q)]
  exact hAddBound_23 1 q DupNamespaceIsDenseTheory.constIndicatorBase

omit [W.IsDense] in
theorem zModCastHom (hE : IsUniformLocal fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : IsUniformLocal (zModQ i E) := by
  let c := ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))
  have hf : Function.Surjective (AddMonoidHom.compLeft c.toAddMonoidHom σ) := fun v =>
    ⟨fun α => (ZMod.ringHom_surjective c (v α)).choose,
      funext fun α => (ZMod.ringHom_surjective c (v α)).choose_spec⟩
  convert hE.comp (cardEqFintypeCardCardSubtype _ hf) using 1
  funext ω α
  exact polynomialIdentityEqZMod hi (E α ω)

theorem spanUnivEqSpan (hE : IsUniformLocal fun ω α => E α ω) : spanUniv_4 W n E = boxSum (Finset.range n) fun i => entropyFiltration W (zModQ i E) := by
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
  obtain ⟨𝒦, h⟩ := existsFlatIndicatorIdentity D hE
  unfold spanUniv_4 truncEntropySum
  rw [h.flat.spanIdentity_33 (u := fun α i => entropyFiltration W (lowDigits p i ∘ E α)) fun α _ i hi => h.polynomialIdentity α (Finset.mem_range.1 hi).le]
  exact spanIdentity fun i hi => (spanIdentity_18 (e := fun α => lowDigits p i ∘ E α) (zModCastHom hE (Finset.mem_range.1 hi).le)
    Finset.univ fun ω ω' => by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem PolynomialIdentityCondition_2.flatEq (h : PolynomialIdentityCondition_2 E L) {i : ℕ} (hi : i ≤ n) : entropyFiltration W (zModQ i L) = entropyFiltration W (zModQ i E) := by
  exact leAntisymmSetoidBoundEq (fun ω ω' hw => funext ((h i hi ω ω').1 (congrFun hw)))
    fun ω ω' hw => funext ((h i hi ω ω').2 (congrFun hw))

theorem PolynomialIdentityCondition_2.subgroupInProof_22 (h : PolynomialIdentityCondition_2 E L) (hE : IsUniformLocal fun ω α => E α ω) : spanUniv_4 W n L = spanUniv_4 W n E := by
  rw [spanUnivEqSpan (h.valuationIdentity_2 hE), spanUnivEqSpan hE]
  exact spanIdentity fun i hi => h.flatEq (Finset.mem_range.1 hi).le

omit [W.IsDense] in
theorem indepSubmoduleZMod (hE : IsUniformLocal fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Indep (zModQ i E) (submoduleZMod_39 i E) := by
  exact indepGt_3 (zModGt hE) (fun q : σ × Fin n => (q.2 : ℕ) < i)
    (fun ω ω' hd => funext fun α => (polynomialIdentityIffZMod_2 hi _ _).2 fun k hk => hd (α, ⟨k, hk.trans_le hi⟩) hk)
    fun ω ω' hd => funext fun a => hd a.1 (not_lt.2 a.2)

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem submoduleZModIdentity_9 {i : ℕ} (hi : i ≤ n) : entropyFiltration W (pairVariables (zModQ i E) (submoduleZMod_39 i E)) = entropyFiltration W fun ω α => E α ω := by
  refine leAntisymmSetoidBoundEq (fun ω ω' hw => Prod.ext (funext fun α => congrArg (lowDigits p i) (congrFun hw α))
    (funext fun a => congrArg (digitAt p a.1.2) (congrFun hw a.1.1))) fun ω ω' hw => funext fun α => ?_
  have h2 := (polynomialIdentityIffZMod_2 le_rfl (E α ω) (E α ω')).2 fun k hk => by
    by_cases hki : k < i
    · exact (polynomialIdentityIffZMod_2 hi _ _).1 (congrFun (congrArg Prod.fst hw) α) k hki
    · exact congrFun (congrArg Prod.snd hw) ⟨(α, ⟨k, hk⟩), not_lt.1 hki⟩
  rwa [polynomialIdentityEqX, polynomialIdentityEqX] at h2

private theorem disjointEmptyRight (B : FamElimInrDepNilData) {q : W.M.F} (hq : IsRenamingInvariant q) : B.subalgebraMvPolynomial W q :=
  RenamingDisjointCondition.existsMvPolynomialAeval (I := ∅) (fun g _ _ _ => by rw [hq B.g⁻¹, hq g]) (Finset.disjoint_empty_right _)

omit [W.IsDense] in
private theorem subringInProof_275 {B : FamElimInrDepNilData} {y : W.M.F} (hy : B.subringInProof_3 y) (c : ℝ≥0) : B.subringInProof_3 (c • y) := by
  show RenamingDisjointCondition B.I (B.g⁻¹ • c • y)
  rw [smul_comm]
  exact fun g I' hr hd => by rw [smul_comm, hy g I' hr hd]

omit [W.IsDense] in
private theorem matrixBound_184 (y : W.M.F) {τ : Type} (s : Finset τ) (u : τ → W.M.F) :
    ∑ j ∈ s, conePairing y (u j) ≤ conePairing y (boxSum s u) := by
  rw [boxSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons]; linarith [matrixBound y (u a) (l.map u |>.foldr (· ⊞₂ ·) 0)]

theorem pointSubmoduleMatrixCondition {B : FamElimInrDepNilData} {x pointSubmodule : W.M.F} (hxc : IsPolarToInvariants pointSubmodule ∧ B.subringInProof_3 pointSubmodule) (hx : B.subringInProof_3 x) {ϱ : ℝ≥0}
    (h : x ⊞₂ pointSubmodule = ϱ • B.top W) : L2Filtration.IsOpposite x (pointSubmodule ⊞₂ ϱ • B.existsCharZeroIsAlgClosed W) ∧ IsPolarToInvariants (pointSubmodule ⊞₂ ϱ • B.existsCharZeroIsAlgClosed W) ∧
      B.subringInProof_3 (pointSubmodule ⊞₂ ϱ • B.existsCharZeroIsAlgClosed W) ∧
      ∀ u, B.subringInProof_3 u → ϱ * conePairing u (B.top W) ≤ conePairing u x + conePairing u pointSubmodule → L2Filtration.PairingsCancelOnSteps x (pointSubmodule ⊞₂ ϱ • B.existsCharZeroIsAlgClosed W) u := by
  have hxNImpl : IsPolarToInvariants x := fun q hq => by
    have h1 := matrixBound q x pointSubmodule
    rw [h, matrixIdentity_2, matrixIdentity q x, matrixIdentity q pointSubmodule, matrixEqZero_8 hxc.1 hxc.2 (disjointEmptyRight B hq), matrixIdentity q] at h1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ϱ.coe_nonneg ((FamElimInrDepNilData.topInProof_2 B).1 q hq)]
  rcases eq_or_ne ϱ 0 with rfl | hLamBound_3
  · rw [RadialMetricAction.valueEqZero_3] at h
    rw [RadialMetricAction.valueEqZero_3, boxEqTop]
    refine ⟨h, hxc.1, hxc.2, fun u _ hu => (L2Filtration.IsOpposite.iffStepAddComm h).2 ?_⟩
    have h1 := matrixBound u x pointSubmodule
    rw [h, matrixEqZero] at h1
    show conePairing u x + conePairing u pointSubmodule = 0
    simp only [NNReal.coe_zero, zero_mul] at hu
    linarith
  have hback : ∀ y : W.M.F, ϱ • ϱ⁻¹ • y = y := fun y => by rw [smul_smul, mul_inv_cancel₀ hLamBound_3, one_smul]
  have h1 : ϱ⁻¹ • x ⊞₂ ϱ⁻¹ • pointSubmodule = B.top W := by rw [← boxIdentity, h, smul_smul, inv_mul_cancel₀ hLamBound_3, one_smul]
  obtain ⟨ihInProof_2, hN, hon, hk⟩ := aevalIdentity_5 ⟨hxNImpl.smul _, subringInProof_275 hx _⟩ ⟨hxc.1.smul _, subringInProof_275 hxc.2 _⟩ h1
  have hptImpl : ϱ • (ϱ⁻¹ • pointSubmodule ⊞₂ B.existsCharZeroIsAlgClosed W) = pointSubmodule ⊞₂ ϱ • B.existsCharZeroIsAlgClosed W := by rw [boxIdentity, hback]
  refine ⟨by simpa only [hback, hptImpl] using ihInProof_2.smul ϱ, hptImpl ▸ hN.smul ϱ, hptImpl ▸ subringInProof_275 hon ϱ, fun u hu hle => ?_⟩
  have hk := (hk u hu).2 (by
    rw [matrixIdentity_2, matrixIdentity_2, ← mul_add]
    calc conePairing u (B.top W) = ((ϱ⁻¹ : ℝ≥0) : ℝ) * (ϱ * conePairing u (B.top W)) := by
          rw [← mul_assoc, ← NNReal.coe_mul, inv_mul_cancel₀ hLamBound_3, NNReal.coe_one, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (ϱ⁻¹).coe_nonneg)
  simpa only [hback, hptImpl] using ihInProof_2.smulStepCondition hk ϱ

theorem existsSpanUnivMatrixCondition (hE : IsUniformLocal fun ω α => E α ω) {B : FamElimInrDepNilData} (hB : B.Is fun ω α => E α ω) :
    ∃ hyInProof_2, L2Filtration.IsOpposite (spanUniv_4 W n E) hyInProof_2 ∧ (IsPolarToInvariants (spanUniv_4 W n E) ∧ B.subringInProof_3 (spanUniv_4 W n E)) ∧
      (IsPolarToInvariants hyInProof_2 ∧ B.subringInProof_3 hyInProof_2) ∧ (∀ y, B.subalgebraMvPolynomial W y → L2Filtration.PairingsCancelOnSteps (spanUniv_4 W n E) hyInProof_2 y) ∧
      ∀ i < n, ∀ y, IsFixedByStabilizer (fun ω α => digitAt p i (E α ω)) y → L2Filtration.PairingsCancelOnSteps (spanUniv_4 W n E) hyInProof_2 y := by
  obtain ⟨D⟩ := nonempty_primeDigitModel (W := W)
  obtain ⟨𝒦, h⟩ := existsFlatIndicatorIdentity D hE
  have hon : ∀ x ∈ 𝒦, IsPolarToInvariants x ∧ B.subringInProof_3 x := fun x hx => ⟨h.topInProof_2 x hx, (h.fix x hx).on hB.ge⟩
  have hm : ∀ i ∈ Finset.range n, entropyFiltration W (zModQ i E) ∈ 𝒦 := fun i hi => h.low (Finset.mem_range.1 hi).le
  have hm' : ∀ i ∈ Finset.range n, entropyFiltration W (submoduleZMod_39 i E) ∈ 𝒦 := fun i _ => h.high i
  have hmm : ∀ i ∈ Finset.range n, entropyFiltration W (zModQ i E) ⊞₂ entropyFiltration W (submoduleZMod_39 i E) ∈ 𝒦 :=
    fun i hi => h.flat.box _ (hm i hi) _ (hm' i hi)
  have hT : ∀ i ≤ n, B.top W = entropyFiltration W (pairVariables (zModQ i E) (submoduleZMod_39 i E)) := fun i hi => by rw [hB.top, submoduleZModIdentity_9 hi]
  have hsum : spanUniv_4 W n E ⊞₂ boxSum (Finset.range n) (fun i => entropyFiltration W (submoduleZMod_39 i E)) = (n : ℝ≥0) • B.top W := by
    rw [spanUnivEqSpan hE, show (n : ℝ≥0) = ((Finset.range n).card : ℝ≥0) by simp, ← spanEqCard,
      spanIdentity fun i hi => (hT i (Finset.mem_range.1 hi).le).trans (entropyFiltration_pair_and_orthogonal_of_indep (indepSubmoduleZMod hE (Finset.mem_range.1 hi).le)).1]
    refine h.flat.ext (h.flat.box _ (h.flat.spanMembership hm) _ (h.flat.spanMembership hm')) (h.flat.spanMembership hmm) fun z hz => ?_
    rw [h.flat.add _ (h.flat.spanMembership hm) _ (h.flat.spanMembership hm') _ hz, h.flat.matrixBound_2 hz hm, h.flat.matrixBound_2 hz hm',
      h.flat.matrixBound_2 hz hmm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (h.flat.add _ (hm i hi) _ (hm' i hi) _ hz).symm
  have hx := hon _ h.subgroupInProof_22
  obtain ⟨ihInProof_2, hN, hdiscInProof_2, hk⟩ := pointSubmoduleMatrixCondition (hon _ (h.flat.spanMembership hm')) hx.2 hsum
  refine ⟨_, ihInProof_2, hx, ⟨hN, hdiscInProof_2⟩, fun y hy => (ihInProof_2.sEqStep y).2 ?_, fun i hi y hy => ?_⟩
  · rw [matrixIdentity y, matrixIdentity y, matrixEqZero_8 hx.1 hx.2 hy, matrixEqZero_8 hN hdiscInProof_2 hy, add_zero]
  have isAlgebraicInProof_148 : IsFixedByStabilizer (fun ω α => E α ω) y := hy.mono fun ω ω' hw => funext fun α => congrArg (digitAt p i) (congrFun hw α)
  refine hk y (isAlgebraicInProof_148.on hB.ge) ?_
  have key : ∀ j ∈ Finset.range n, conePairing y (B.top W) = conePairing y (entropyFiltration W (zModQ j E)) + conePairing y (entropyFiltration W (submoduleZMod_39 j E)) := by
    intro j hj
    have hjn := (Finset.mem_range.1 hj).le
    rcases lt_or_ge i j with hij | hji
    · have hl : IsFixedByStabilizer (zModQ j E) y := hy.mono fun ω ω' hw => funext fun α =>
        (polynomialIdentityIffZMod_2 hjn _ _).1 (congrFun hw α) i hij
      obtain ⟨e1, e2⟩ := matrixIdentity_19 (indepSubmoduleZMod hE hjn) hl
      rw [hT j hjn, e1, e2, add_zero]
    · have hh : IsFixedByStabilizer (submoduleZMod_39 j E) y := hy.mono fun ω ω' hw => funext fun α => congrFun hw ⟨(α, ⟨i, hi⟩), hji⟩
      obtain ⟨e1, e2⟩ := matrixIdentity_19 (indepSubmoduleZMod hE hjn).symm hh
      rw [hT j hjn, leAntisymmSetoidBoundEq (Z' := pairVariables (submoduleZMod_39 j E) (zModQ j E)) (fun ω ω' hw => Prod.ext (congrArg Prod.snd hw)
        (congrArg Prod.fst hw)) (fun ω ω' hw => Prod.ext (congrArg Prod.snd hw) (congrArg Prod.fst hw)), e1, e2, zero_add]
  have hs := Finset.sum_congr rfl key
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  rw [spanUnivEqSpan hE, NNReal.coe_natCast, hs]
  linarith [matrixBound_184 y (Finset.range n) fun j => entropyFiltration W (zModQ j E), matrixBound_184 y (Finset.range n) fun j => entropyFiltration W (submoduleZMod_39 j E)]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
