module
public import P.EffectiveFaltingsCosets.ExplicitCosetBounds.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises
public import P.EffectiveFaltingsCosets.ExplicitCosetBounds.MatrixDistinct
public import P.EffectiveFaltingsCosets.ExplicitCosetBounds.QuotOfSizeAeval
public import P.EffectiveFaltingsCosets.ExplicitCosetBounds.ExistsMvPolynomialAeval
public import P.EffectiveFaltingsCosets.ExplicitCosetBounds.PowBound
public import P.EffectiveFaltingsCosets.EffectiveCosetList.LogNonneg
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm
open scoped Pointwise

namespace GCondition_9

theorem subringInProof_420 (S : UltrafilterTendstoTendstoCharZero) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k}
    (hσ : Homogeneous σ) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {P₀ : S.G.Point K₀} {mvPolynomialInProof_1018 : Fin (S.r + 1) → K₀} (h₀ : P₀.SrcCompatAevalIffTgtData mvPolynomialInProof_1018) (hValuationGt : ∀ i, aeval mvPolynomialInProof_1018 (σ i) = 0)
    {p : S.G.Point S.E} (hp : P₀.Specialises S.E p) : p.subringInProof_3 σ := by
  intro i
  obtain ⟨e, he⟩ := hσ i
  have hmapImpl : (map (algebraMap S.k S.E) (σ i)).IsHomogeneous e := he.map _
  have hE : Homogeneous fun i => map (algebraMap S.k S.E) (σ i) := fun i =>
    ⟨(hσ i).choose, (hσ i).choose_spec.map _⟩
  have h1 : aeval P₀.1.rep (map (algebraMap S.k S.E) (σ i)) = 0 :=
    ((LogForms.Point.SrcCompatAevalIffTgtData.subringIffEval hE h₀).2 fun j => by rw [aeval_map_algebraMap]; exact hValuationGt j) i
  have h2 := hp _ e hmapImpl h1
  rwa [aeval_map_algebraMap] at h2

section Val
variable {K F : Type} [Field K] [Field F] (zp : Arithmetic.V.PointImpl K F)

theorem pointEq {a : K} (h : a ∈ zp.A) : zp.val a = zp.φ ⟨a, h⟩ := by
  simp [Arithmetic.V.PointImpl.val, h]

theorem mvPolynomialIdentity_3 {σ : Type} (P : MvPolynomial σ ℤ) {u : σ → K} (hu : ∀ j, u j ∈ zp.A) :
    aeval u P ∈ zp.A ∧ zp.val (aeval u P) = aeval (fun j => zp.val (u j)) P := by
  let u' : σ → zp.A := fun j => ⟨u j, hu j⟩
  have h1 : aeval u P = zp.A.subtype (aeval u' P) := by
    have := MvPolynomial.comp_aeval_apply (f := u') zp.A.subtype.toIntAlgHom P
    simpa [u'] using this.symm
  refine ⟨h1 ▸ (aeval u' P).2, ?_⟩
  rw [pointEq zp (h1 ▸ (aeval u' P).2)]
  have h2 : (⟨aeval u P, h1 ▸ (aeval u' P).2⟩ : zp.A) = aeval u' P := Subtype.ext h1
  rw [h2]
  have := MvPolynomial.comp_aeval_apply (f := u') zp.φ.toIntAlgHom P
  simp only [RingHom.toIntAlgHom_apply] at this
  rw [this]
  congr 2
  funext j
  simp [u', pointEq zp (hu j)]

theorem addNePadicValRat {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a + b ∈ zp.A ∧ zp.val (a + b) = zp.val a + zp.val b := by
  have := mvPolynomialIdentity_3 zp (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem algebraMapInProof_2 {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a * b ∈ zp.A ∧ zp.val (a * b) = zp.val a * zp.val b := by
  have := mvPolynomialIdentity_3 zp (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem valuationBound_11 {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a - b ∈ zp.A ∧ zp.val (a - b) = zp.val a - zp.val b := by
  have := mvPolynomialIdentity_3 zp (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem valueEqZero_2 : zp.val 0 = 0 := by
  have := (mvPolynomialIdentity_3 zp (0 : MvPolynomial (Fin 0) ℤ) (u := Fin.elim0) (fun j => j.elim0)).2
  simpa using this

theorem valuationEqOne : zp.val 1 = 1 := by
  have := (mvPolynomialIdentity_3 zp (1 : MvPolynomial (Fin 0) ℤ) (u := Fin.elim0) (fun j => j.elim0)).2
  simpa using this

theorem eqOrNeInvZeroEq {a : K} (ha : a ∈ zp.A) (hi : a⁻¹ ∈ zp.A) : zp.val a⁻¹ = (zp.val a)⁻¹ := by
  by_cases h0 : a = 0
  · simp [h0, valueEqZero_2]
  · have h := (algebraMapInProof_2 zp ha hi).2
    rw [mul_inv_cancel₀ h0, valuationEqOne] at h
    exact (eq_inv_of_mul_eq_one_right h.symm)

theorem algebraMapEqSum {β : Type} (s : Finset β) (f : β → K) (hf : ∀ j ∈ s, f j ∈ zp.A) :
    ∑ j ∈ s, f j ∈ zp.A ∧ zp.val (∑ j ∈ s, f j) = ∑ j ∈ s, zp.val (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [valueEqZero_2] using zp.A.zero_mem
  | insert j s hj ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have h := addNePadicValRat zp (hf j (Finset.mem_insert_self j s)) ih'.1
    exact ⟨h.1, by rw [h.2, ih'.2]⟩

theorem detEqMatrix {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ zp.A) :
    M.det ∈ zp.A ∧ zp.val M.det = (Matrix.of fun i j => zp.val (M i j)).det := by
  let M' : Matrix n n zp.A := fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = zp.A.subtype M'.det := by
    rw [RingHom.map_det]; rfl
  refine ⟨h1 ▸ M'.det.2, ?_⟩
  rw [pointEq zp (h1 ▸ M'.det.2)]
  have h2 : (⟨M.det, h1 ▸ M'.det.2⟩ : zp.A) = M'.det := Subtype.ext h1
  rw [h2, RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, pointEq zp (hM i j)]
  rfl

end Val

theorem boundedDegreeMvPolynomial_21 {σ : Type} (i : σ) : Bounded 1 (X i - 1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp), ?_⟩
  have hs : (X i - 1 : MvPolynomial σ ℤ).support ⊆ {Finsupp.single i 1, 0} := by
    intro a ha
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_X', coeff_one] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push_neg at h
    simp [Ne.symm h.1, Ne.symm h.2] at ha
  rw [Finset.sum_subset hs (fun a _ ha => by rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero])]
  have hNeInProof : (Finsupp.single i 1 : σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  rw [Finset.sum_pair hNeInProof]
  simp [coeff_sub, coeff_X', coeff_one, hNeInProof, Ne.symm hNeInProof]

theorem algOfSize_4 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, hz⟩


theorem boundedDegreeMvPolynomial {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp

theorem boundedDegree_8 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : AlgOfSize g y 0 :=
  ⟨X none, X_ne_zero _, boundedDegree_8 (boundedDegreeMvPolynomial none) hg, by simp⟩

theorem algOfSize_5 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : AlgOfSize g y 1 := by
  classical
  refine ⟨X none - 1, fun h => ?_, boundedDegree_8 (boundedDegreeMvPolynomial_21 none) hg, by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

theorem divEqMulInvAlgebraMapMem {K F : Type} [Field K] [Field F] (zp : Arithmetic.V.PointImpl K F) {r : ℕ} (Λ : Finset (Fin (r + 1)))
    (b : Fin (r + 1)) (ξ cf : Fin (r + 1) → K) (D : K → K) (D₀ : F → F) (hξ : ∀ l, ξ l ∈ zp.A)
    (hb : (ξ b)⁻¹ ∈ zp.A) (hl : ∀ l ∈ Λ, (ξ l)⁻¹ ∈ zp.A) (hc : ∀ l, cf l ∈ zp.A)
    (hD : ∀ a ∈ zp.A, D a ∈ zp.A ∧ zp.val (D a) = D₀ (zp.val a)) :
    mvPolynomialDomain Λ b ξ cf D ∈ zp.A ∧
      zp.val (mvPolynomialDomain Λ b ξ cf D) = mvPolynomialDomain Λ b (fun l => zp.val (ξ l)) (fun l => zp.val (cf l)) D₀ := by
  have hq : ∀ l, ξ l / ξ b ∈ zp.A ∧ zp.val (ξ l / ξ b) = zp.val (ξ l) / zp.val (ξ b) := fun l => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← eqOrNeInvZeroEq zp (hξ b) hb]
    exact algebraMapInProof_2 zp (hξ l) hb
  have htermImpl : ∀ l, (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) ∈ zp.A ∧
      zp.val (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) =
        if l ∈ Λ then D₀ (zp.val (ξ l) / zp.val (ξ b)) / (zp.val (ξ l) / zp.val (ξ b))
        else D₀ (zp.val (ξ l) / zp.val (ξ b)) := fun l => by
    obtain ⟨hDA, hDv⟩ := hD _ (hq l).1
    split_ifs with hSubmoduleIdentity_14
    · have hinv : (ξ l / ξ b)⁻¹ = ξ b * (ξ l)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      have hIABound : (ξ l / ξ b)⁻¹ ∈ zp.A := hinv ▸ (algebraMapInProof_2 zp (hξ b) (hl l hSubmoduleIdentity_14)).1
      rw [show D (ξ l / ξ b) / (ξ l / ξ b) = D (ξ l / ξ b) * (ξ l / ξ b)⁻¹ from div_eq_mul_inv _ _,
        show D₀ (zp.val (ξ l) / zp.val (ξ b)) / (zp.val (ξ l) / zp.val (ξ b)) =
          D₀ (zp.val (ξ l) / zp.val (ξ b)) * (zp.val (ξ l) / zp.val (ξ b))⁻¹ from div_eq_mul_inv _ _]
      refine ⟨(algebraMapInProof_2 zp hDA hIABound).1, ?_⟩
      rw [(algebraMapInProof_2 zp hDA hIABound).2, eqOrNeInvZeroEq zp (hq l).1 hIABound, hDv, (hq l).2]
    · exact ⟨hDA, by rw [hDv, (hq l).2]⟩
  unfold mvPolynomialDomain
  have hs := algebraMapEqSum zp Finset.univ
    (fun l => cf l * (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)))
    (fun l _ => (algebraMapInProof_2 zp (hc l) (htermImpl l).1).1)
  refine ⟨hs.1, hs.2.trans (Finset.sum_congr rfl fun l _ => ?_)⟩
  rw [(algebraMapInProof_2 zp (hc l) (htermImpl l).1).2, (htermImpl l).2]

end GCondition_9

open GCondition_9 in
theorem gCondition_8 : GCondition_9 := by
  intro hSI G G' G'' hJImpl hJ' hT injectiveAlgebraMap_25 nhdsInProof S g p ι' _ σ c hσ cardCondition_61 hcard hMulEqAdd_8 hdc z P hPz subringInProof_502
  classical
  obtain ⟨o, hEmptyIdentity, hzo⟩ := hPz.interiorInProof
  have hWittVectorEqSubtype : z o ≠ 0 := fun h => hzo (by simp [h])
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  let π : ι' ⊕ (Fin p × Fin (S.r + 1) × Fin (S.r + 1)) → MvPolynomial (Fin (S.r + 1)) S.k :=
    Sum.elim σ fun hGt_59 => c hGt_59.1 hGt_59.2.1 hGt_59.2.2
  have hLeAntisymmIdentity_5 : ∀ i, (π i).totalDegree ≤ g := by
    rintro (i | ⟨i, b, l⟩)
    · exact hMulEqAdd_8 i
    · exact hdc i b l
  let x : Fin (S.r + 1) → S.k := fun l => z l / z o
  let subalgebraMatrixOfReal : SupportCarrier π → S.E := fun j => algebraMap S.k S.E (coeffInProof_13 π j)
  let algebraMapInl_3 : Fin (S.r + 1) → S.E := fun l => algebraMap S.k S.E (x l)
  have hpowImpl : 1 ≤ (g + 2) ^ (g + 2) := Nat.one_le_pow _ _ (by omega)
  obtain ⟨m, K, K₀, _, _, _, _, W, U, T, mvPolynomialInProof_1018, D, D₀, zp, hgm, monicInProof_33, hgen, hind, hsize, hD, hspec, hAevalNeZero_3,
      hadj, htbImpl, hliftInProof_11, hzcImpl, hXIdentity_8, hzDImpl, hzAImpl⟩ :=
    injectiveAlgebraMap_25 (Fintype.card (SupportCarrier π) + g + (g + 2) ^ (g + 2)) (SupportCarrier π) (Fin (S.r + 1)) S.E subalgebraMatrixOfReal algebraMapInl_3
      (by simp only [Fintype.card_fin]; omega)
  letI : Algebra S.k K₀ := ((algebraMap S.E K₀).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E K₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have filterInProof_55 : ValuationCondition G := hJImpl.1
  obtain ⟨hlt, -, -, hmono, hHmonoArithmetic, h10Impl, -⟩ := iterateSuccPos G filterInProof_55
  have hPowEqHmono_5 : m ≤ G^[25] m := by simpa using hmono 0 25 m m (by norm_num) le_rfl
  have hAMembership : ∀ i, W i ∈ zp.A := fun i => (hzAImpl _ (algOfSize_4 (hsize i) hPowEqHmono_5)).1
  have hAlgebraMapCoeff : ∀ i, zp.val (W i) = Sum.elim (fun j => algebraMap S.E K₀ (subalgebraMatrixOfReal j)) mvPolynomialInProof_1018 i := by
    rintro (j | l)
    exacts [hzcImpl j, hXIdentity_8 l]
  have hzeroImpl : ∀ h, Bounded (G^[30] m) h → aeval (Sum.elim subalgebraMatrixOfReal algebraMapInl_3) h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun hNeInProof => hAevalNeZero_3 h hb hNeInProof h0
  have hxE : P.SrcCompatAevalIffTgtData algebraMapInl_3 := by
    have h := hPz.smul (inv_ne_zero hzo)
    convert h using 1
    funext l
    simp [algebraMapInl_3, x, div_eq_inv_mul]
  have hHlift_3 : algebraMapInl_3 o = 1 := by simp [algebraMapInl_3, x, hWittVectorEqSubtype]
  have matrixZMod_47 : ∀ i, aeval algebraMapInl_3 (σ i) = 0 := (LogForms.Point.SrcCompatAevalIffTgtData.subringIffEval hσ hxE).1 subringInProof_502
  have hPowEqHmono_2 : ∀ {e}, e ≤ m → e ≤ G^[30] m := fun he => he.trans (by simpa using hmono 0 30 m m (by norm_num) le_rfl)
  have hrgImpl : S.r ≤ g := by omega
  have hbu : ∀ i, Bounded m (existsMvPolynomialAeval_3 π i) := fun i =>
    boundedDegree_8 (boundedDegree_76 π hLeAntisymmIdentity_5 i)
      ((Nat.pow_le_pow_right (by omega : g + 2 > 0) (show S.r + 2 ≤ g + 2 by omega)).trans (by omega))
  have applyNonneg_2 : W (.inr o) = 1 := by
    have h := hzeroImpl (X (.inr o) - 1) (boundedDegree_8 (boundedDegreeMvPolynomial_21 _) (hPowEqHmono_2 (by omega))) (by simp [hHlift_3])
    simpa [sub_eq_zero] using h
  have hLocGt_2 : ∀ i, aeval W (existsMvPolynomialAeval_3 π (.inl i)) = 0 := fun i => by
    refine hzeroImpl _ (boundedDegree_8 (hbu _) (hPowEqHmono_2 le_rfl)) ?_
    · rw [show Sum.elim subalgebraMatrixOfReal algebraMapInl_3 = Sum.elim (fun j => algebraMap S.k S.E (coeffInProof_13 π j)) algebraMapInl_3 from rfl,
        aevalIdentity_188]
      exact matrixZMod_47 i
  have hAevalIdentity_159 : ∀ i, zp.val (aeval W (existsMvPolynomialAeval_3 π i)) = aeval mvPolynomialInProof_1018 (π i) := fun i => by
    rw [(mvPolynomialIdentity_3 zp _ hAMembership).2, ← aevalIdentity_188 π i K₀ mvPolynomialInProof_1018]
    congr 2
    funext j
    rcases j with j | l
    · rw [hAlgebraMapCoeff]; rfl
    · rw [hAlgebraMapCoeff]; rfl
  have hDivSelfIdentity_2 : mvPolynomialInProof_1018 o = 1 := by rw [← hXIdentity_8 o, applyNonneg_2, valuationEqOne]
  have hValuationGt : ∀ i, aeval mvPolynomialInProof_1018 (σ i) = 0 := fun i => by
    have h := hAevalIdentity_159 (.inl i)
    rw [hLocGt_2 i, valueEqZero_2] at h
    exact h.symm
  obtain ⟨μ, hμ⟩ := cardCondition_61
  have hE0 := hμ K₀ o mvPolynomialInProof_1018 hEmptyIdentity hDivSelfIdentity_2 hValuationGt
  obtain ⟨P₀, hP₀⟩ := LogForms.Point.existsPoint S.homogeneous hE0.1.2.2 ⟨o, hEmptyIdentity, by rw [hDivSelfIdentity_2]; exact one_ne_zero⟩
  by_cases hst : ∃ D' : Derivation S.E K₀ K₀, D' ≠ 0 ∧
      DerivationIntegralIdentityCondition (fun D : Derivation S.E K₀ K₀ => S.homogeneousRestrictScalars D (P₀ : S.G.Point K₀)) D'
  · left
    obtain ⟨D', hValueNonneg_52, hD'⟩ := hst
    have hinf := hSI S K₀ P₀ ⟨o, mvPolynomialInProof_1018, hE0.1, hP₀, hadj⟩ D' hValueNonneg_52 hD'
    refine ⟨S.addSubgroupPoint P₀, hinf, fun b hb => ?_⟩
    have hPl : P ∈ S.supportMatrix P₀ := (LogForms.Point.aevalEqZero_5 hP₀ hxE hDivSelfIdentity_2 hHlift_3).2 hliftInProof_11
    have h : b +ᵥ P ∈ S.supportMatrix P₀ := by
      rw [← AddAction.mem_stabilizer_iff.1 hb]
      exact Set.vadd_mem_vadd_set hPl
    rw [add_comm]
    exact subringInProof_420 S hσ hP₀ hValuationGt h
  · right
    push_neg at hst
    have hSpanGtWithLp : ∀ t t' : T, D₀ t (mvPolynomialInProof_1018 t') = if t = t' then 1 else 0 := by
      intro t t'
      have h := (hzDImpl t (W (.inr t')) (hAMembership _)).2
      rw [hXIdentity_8, (hD t).2 t'] at h
      rw [← h]
      split_ifs
      · exact valuationEqOne zp
      · exact valueEqZero_2 zp
    have hdetImpl : ∀ D' : Derivation S.E K₀ K₀, (∀ t : T, D' (mvPolynomialInProof_1018 t) = 0) → D' = 0 := by
      intro D' h0
      have halg := htbImpl.isAlgebraic_field
      ext a
      rw [Derivation.zero_apply]
      exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 D' (by rintro _ ⟨t, rfl⟩; exact h0 t)
        (halg.isAlgebraic a)
    let V : Fin p → Fin (S.r + 1) → K₀ := fun i l => aeval mvPolynomialInProof_1018 (c i o l)
    have hform : ∀ (D' : Derivation S.E K₀ K₀) a, S.ω.value a o mvPolynomialInProof_1018 D' = ∑ i, μ a i • ∑ l, V i l * D' (mvPolynomialInProof_1018 l) :=
      fun D' a => (hE0.2 D').1 a
    have hElimGtIdentity : ∀ (D' : Derivation S.E K₀ K₀) a,
        S.homogeneousRestrictScalars D' (P₀ : S.G.Point K₀) a = ∑ i, μ a i • ∑ l, V i l * D' (mvPolynomialInProof_1018 l) :=
      fun D' a => (S.G.evalIdentity_11 S.homogeneous a (D'.restrictScalars S.k) hP₀ hE0.1).trans (hform D' a)
    have hinj : ∀ D' : Derivation S.E K₀ K₀, (∀ i, ∑ l, V i l * D' (mvPolynomialInProof_1018 l) = 0) → D' = 0 := by
      intro D' h0
      refine hdetImpl D' fun t => ?_
      exact S.spanning K₀ o mvPolynomialInProof_1018 hE0.1 (D'.restrictScalars S.k) (fun a => (hform D' a).trans (by simp [h0])) t
    have hstat : ∀ D' : Derivation S.E K₀ K₀, (∀ u : Derivation S.E K₀ K₀, ∃ s : Derivation S.E K₀ K₀,
        ∀ i, D' (∑ l, V i l * u (mvPolynomialInProof_1018 l)) = ∑ l, V i l * s (mvPolynomialInProof_1018 l)) → D' = 0 := by
      intro D' h
      by_contra hNeInProof
      refine hst D' hNeInProof fun u => ?_
      obtain ⟨s, hs⟩ := h u
      refine ⟨s, funext fun a => ?_⟩
      show D' (S.homogeneousRestrictScalars u (P₀ : S.G.Point K₀) a) = S.homogeneousRestrictScalars s (P₀ : S.G.Point K₀) a
      rw [hElimGtIdentity, hElimGtIdentity, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.map_smul, hs i]
    obtain ⟨J, hJ0Impl, reflInProof_10⟩ := matrixDistinct_8 (fun t : T => mvPolynomialInProof_1018 t) D₀ hSpanGtWithLp hdetImpl V mvPolynomialInProof_1018 hinj hstat
    let q : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (SupportCarrier π ⊕ Fin (S.r + 1)) ℤ :=
      fun i b l => existsMvPolynomialAeval_3 π (.inr (i, b, l))
    obtain ⟨⟨phiInProof_4, toSInProof, -, -, -, -, -, ofSymmApply, -⟩, -⟩ := hT
    let B : FieldCharZeroCharZeroQuotData :=
      { K := K, τ := U ⊕ T, y := Sum.elim (fun j : U => W (.inl j)) fun t : T => W (.inr t), indep := hind }
    have hlift : ∀ {i j x : ℕ}, i ≤ j → x ≤ G^[i] m → x ≤ G^[j] m := fun hij hx =>
      hx.trans (hmono _ _ m m hij le_rfl)
    have hm1 : 1 ≤ m := by omega
    have hcardTImpl : Fintype.card (U ⊕ T) ≤ m := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      have h1 := Finset.card_le_univ U
      have h2 := Finset.card_le_univ T
      simp only [Fintype.card_fin] at h2
      omega
    let w : (SupportCarrier π ⊕ Fin (S.r + 1)) ⊕ (T × (SupportCarrier π ⊕ Fin (S.r + 1))) → K :=
      Sum.elim W fun p => D p.1 (W p.2)
    have hQuotOfSizeIdentity : ∀ i, QuotOfSize 1 w (W i) := fun i => by
      simpa [w] using quotOfSizeAeval (w := w) (boundedDegreeMvPolynomial (Sum.inl i))
    have naturalInProof_52 : ∀ (t : T) i, QuotOfSize 1 w (D t (W i)) := fun t i => by
      simpa [w] using quotOfSizeAeval (w := w) (boundedDegreeMvPolynomial (Sum.inr (t, i)))
    have hAlgOfSizeEqSize_2 : ∀ j, AlgOfSize (G m) B.y (w j) := by
      rintro (i | ⟨t, i⟩)
      · exact algOfSize_4 (hsize i) (hlt m).le
      · refine ofSymmApply B m (D t) (W i) ⟨hcardTImpl, hcardTImpl, ?_⟩ (hsize i)
        rintro (j | t')
        · simp only [B, Sum.elim_inl, (hD t).1 j]
          exact algOfSize_2 _ hm1
        · simp only [B, Sum.elim_inr, (hD t).2 t']
          split_ifs
          exacts [algOfSize_5 _ hm1, algOfSize_2 _ hm1]
    have hDetEqBy : ∀ {i : ℕ}, i ≤ 24 → G (G^[i] m) ≤ G^[25] m := fun hi => by
      rw [← Function.iterate_succ_apply' G]
      exact hmono _ _ m m (by omega) le_rfl
    have hAevalIdentity_14 : ∀ e N, N ≤ G^[8] m → QuotOfSize N w e → AlgOfSize (G (G^[9] m)) B.y e := fun e N hN hq =>
      (toSInProof B (G^[9] m) _).1 w e (fun j => algOfSize_4 (hAlgOfSizeEqSize_2 j) (hlift (i := 1) (by omega) le_rfl))
        (quotOfSize hq (hlift (i := 8) (by omega) hN))
    have hA : ∀ e, AlgOfSize (G (G^[9] m)) B.y e → e ∈ zp.A ∧ (e ≠ 0 → zp.val e ≠ 0) := fun e he =>
      hzAImpl e (algOfSize_4 he (hDetEqBy (by omega)))
    set C₁ := 2 ^ m * (m * 2 + m + 1) with hC₁
    have hN : 2 * ((S.r + 1) * (C₁ + 10)) + 1 ≤ G^[8] m := by
      have a0 : m ≤ G^[0] m := le_rfl
      have b0Impl : 1 ≤ G^[0] m := hm1
      have a1 : 2 ^ m ≤ G^[1] m := (hHmonoArithmetic 0 m m m a0 a0).2.2.2.1
      have hSumLeSumIdentity : m + m ≤ G^[1] m := (hHmonoArithmetic 0 m m m a0 a0).1
      have a2 : m + m + m ≤ G^[2] m := (hHmonoArithmetic 1 m _ _ hSumLeSumIdentity (hlift (by norm_num) a0)).1
      have a3 : m * 2 + m + 1 ≤ G^[3] m := by
        have := (hHmonoArithmetic 2 m _ 1 a2 (hlift (by norm_num) b0Impl)).1
        calc m * 2 + m + 1 = m + m + m + 1 := by ring
          _ ≤ _ := this
      have a4Impl : C₁ ≤ G^[4] m := (hHmonoArithmetic 3 m _ _ (hlift (by norm_num) a1) a3).2.1
      have ackBound_2 : C₁ + 10 ≤ G^[5] m :=
        (hHmonoArithmetic 4 m _ _ a4Impl (hlift (i := 3) (by norm_num) ((by norm_num : 10 ≤ 10 ^ 9).trans (h10Impl m)))).1
      have ackBound_3 : S.r + 1 ≤ G^[5] m := hlift (i := 1) (by norm_num) ((by omega : S.r + 1 ≤ m + m).trans hSumLeSumIdentity)
      have a7 : (S.r + 1) * (C₁ + 10) ≤ G^[6] m := (hHmonoArithmetic 5 m _ _ ackBound_3 ackBound_2).2.1
      have ackBound_5 : 2 * ((S.r + 1) * (C₁ + 10)) ≤ G^[7] m := by
        have := (hHmonoArithmetic 6 m _ _ a7 a7).1
        rwa [← two_mul] at this
      exact (hHmonoArithmetic 7 m _ 1 ackBound_5 (hlift (by norm_num) b0Impl)).1
    have hMvPolynomialSupportCarrier : ∀ (P : MvPolynomial (SupportCarrier π ⊕ Fin (S.r + 1)) ℤ), Bounded m P →
        ∀ u : SupportCarrier π ⊕ Fin (S.r + 1) → K, (∀ j, QuotOfSize 2 w (u j)) → QuotOfSize C₁ w (aeval u P) :=
      fun P hP u hu => quotOfSizeAeval_3 hP u hu
    have hQuotOfSize : ∀ i (t : T), QuotOfSize ((S.r + 1) * (C₁ + 10)) w
        (∑ l, aeval W (existsMvPolynomialAeval_3 π (.inr (i, o, l))) * D t (W (.inr l))) := fun i t => by
      have h := quotOfSizeCard_2 (N := C₁ + 9) Finset.univ
        (fun l => aeval W (existsMvPolynomialAeval_3 π (.inr (i, o, l))) * D t (W (.inr l))) fun l _ =>
          quotOfSize (quotOfSize_4 (hMvPolynomialSupportCarrier _ (hbu _) W fun j => quotOfSize (hQuotOfSizeIdentity j) (by norm_num))
            (naturalInProof_52 t _)) (by omega)
      simpa using h
    have hentry : ∀ i (t : T), (∑ l, aeval W (existsMvPolynomialAeval_3 π (.inr (i, o, l))) * D t (W (.inr l))) ∈ zp.A ∧
        zp.val (∑ l, aeval W (existsMvPolynomialAeval_3 π (.inr (i, o, l))) * D t (W (.inr l))) =
          ∑ l, V i l * D₀ t (mvPolynomialInProof_1018 l) := fun i t => by
      have hm : ∀ l, aeval W (existsMvPolynomialAeval_3 π (.inr (i, o, l))) * D t (W (.inr l)) ∈ zp.A ∧
          zp.val (aeval W (existsMvPolynomialAeval_3 π (.inr (i, o, l))) * D t (W (.inr l))) = V i l * D₀ t (mvPolynomialInProof_1018 l) := fun l => by
        have h1 := (mvPolynomialIdentity_3 zp (existsMvPolynomialAeval_3 π (.inr (i, o, l))) hAMembership).1
        have h2 := hzDImpl t _ (hAMembership (.inr l))
        refine ⟨(algebraMapInProof_2 zp h1 h2.1).1, ?_⟩
        rw [(algebraMapInProof_2 zp h1 h2.1).2, h2.2, hXIdentity_8, hAevalIdentity_159]
        rfl
      have hs := algebraMapEqSum zp Finset.univ _ fun l _ => (hm l).1
      exact ⟨hs.1, hs.2.trans (Finset.sum_congr rfl fun l _ => (hm l).2)⟩
    let submoduleZMod_8 : Option T → K := fun s =>
      (Matrix.of fun t t' : T => ∑ l, aeval W (existsMvPolynomialAeval_3 π (.inr (J s t, o, l))) * D t' (W (.inr l))).det
    let f₀ : Option T → K₀ := fun s => (Matrix.of fun t t' : T => ∑ l, V (J s t) l * D₀ t' (mvPolynomialInProof_1018 l)).det
    have hfA : ∀ s, submoduleZMod_8 s ∈ zp.A ∧ zp.val (submoduleZMod_8 s) = f₀ s := fun s => by
      have h := detEqMatrix zp _ fun t t' => (hentry (J s t) t').1
      refine ⟨h.1, h.2.trans ?_⟩
      congr 1
      ext t t'
      exact (hentry _ _).2
    have rEqZero : submoduleZMod_8 none ≠ 0 := fun h0 => hJ0Impl ((hfA none).2.symm.trans (by rw [h0, valueEqZero_2]))
    have hMulEqMatrix : (submoduleZMod_8 none)⁻¹ ∈ zp.A := by
      have he : ∀ t t' : T, AlgOfSize (G (G^[9] m)) B.y
          (∑ l, aeval W (existsMvPolynomialAeval_3 π (.inr (J none t, o, l))) * D t' (W (.inr l))) := fun t t' =>
        hAevalIdentity_14 _ ((S.r + 1) * (C₁ + 10)) (le_trans (by omega) hN) (hQuotOfSize _ _)
      have hdetImpl := (toSInProof B (G (G^[9] m)) T).2 (Matrix.of fun t t' : T =>
        ∑ l, aeval W (existsMvPolynomialAeval_3 π (.inr (J none t, o, l))) * D t' (W (.inr l)))
        (by
          have h1 := Finset.card_le_univ T
          simp only [Fintype.card_fin] at h1
          have h2 : m ≤ G (G^[9] m) := by
            rw [← Function.iterate_succ_apply' G]
            exact hlift (i := 0) (Nat.zero_le _) le_rfl
          rw [Fintype.card_coe]
          omega)
        fun t t' => he t t'
      have hinv := (phiInProof_4 B _ _ _ hdetImpl hdetImpl).2.2.2.1
      exact (hzAImpl _ (algOfSize_4 hinv (by
        rw [← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G]
        exact hmono _ _ m m (by omega) le_rfl))).1
    have hjacImpl : (Matrix.of fun s t : T => D t (submoduleZMod_8 (some s) / submoduleZMod_8 none)).det ≠ 0 := by
      have hq : ∀ (s t : T), D t (submoduleZMod_8 (some s) / submoduleZMod_8 none) ∈ zp.A ∧
          zp.val (D t (submoduleZMod_8 (some s) / submoduleZMod_8 none)) = D₀ t (f₀ (some s) / f₀ none) := fun s t => by
        have h1 : submoduleZMod_8 (some s) / submoduleZMod_8 none ∈ zp.A ∧ zp.val (submoduleZMod_8 (some s) / submoduleZMod_8 none) = f₀ (some s) / f₀ none := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← (hfA _).2, ← (hfA none).2, ← eqOrNeInvZeroEq zp (hfA none).1 hMulEqMatrix]
          exact algebraMapInProof_2 zp (hfA _).1 hMulEqMatrix
        have h2 := hzDImpl t _ h1.1
        exact ⟨h2.1, h2.2.trans (by rw [h1.2])⟩
      intro h0
      have h2 := (detEqMatrix zp (Matrix.of fun s t : T => D t (submoduleZMod_8 (some s) / submoduleZMod_8 none)) fun s t => (hq s t).1).2
      rw [h0, valueEqZero_2] at h2
      refine reflInProof_10 (Eq.trans ?_ h2.symm)
      congr 1
      ext s t
      exact ((hq s t).2).symm
    have hcharts : ∀ b, W (.inr b) ≠ 0 → (∀ l ∈ S.ω.Λ b, W (.inr l) ≠ 0) ∧ ∀ i (t : T),
        ∑ l, aeval W (existsMvPolynomialAeval_3 π (.inr (i, o, l))) * D t (W (.inr l)) =
          mvPolynomialDomain (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (existsMvPolynomialAeval_3 π (.inr (i, b, l)))) (D t) := by
      intro b hb
      have hb0Impl : mvPolynomialInProof_1018 b ≠ 0 := by
        rw [← hXIdentity_8 b]
        exact (hzAImpl _ (algOfSize_4 (hsize _) hPowEqHmono_5)).2 hb
      have hunit := S.ω.unit K₀ mvPolynomialInProof_1018 hE0.1.2.2 ⟨o, hEmptyIdentity, by rw [hDivSelfIdentity_2]; exact one_ne_zero⟩ b hb0Impl
      have hAlgebraMapNeZero : ∀ l ∈ S.ω.Λ b, W (.inr l) ≠ 0 := fun l hl h0 => hunit l hl (by rw [← hXIdentity_8 l, h0, valueEqZero_2])
      have hInrIdentity_23 : ∀ j, (W (.inr j))⁻¹ ∈ zp.A := fun j =>
        (hzAImpl _ (algOfSize_4 (phiInProof_4 B m _ _ (hsize (.inr j)) (hsize (.inr j))).2.2.2.1
          (hlift (i := 1) (by omega) le_rfl))).1
      refine ⟨hAlgebraMapNeZero, fun i t => ?_⟩
      by_contra hNeInProof
      have hCNotMemAdjoin : ∀ l, aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
          (existsMvPolynomialAeval_3 π (.inr (i, b, l))) ∈ zp.A ∧
          zp.val (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
            (existsMvPolynomialAeval_3 π (.inr (i, b, l)))) = aeval (fun j => mvPolynomialInProof_1018 j / mvPolynomialInProof_1018 b) (c i b l) := fun l => by
        have hu : ∀ j, (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j ∈ zp.A ∧
            zp.val ((Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j) =
              Sum.elim (fun j => algebraMap S.k K₀ (coeffInProof_13 π j)) (fun j => mvPolynomialInProof_1018 j / mvPolynomialInProof_1018 b) j := by
          rintro (j | j)
          · exact ⟨hAMembership _, by rw [Sum.elim_inl, hzcImpl]; rfl⟩
          · simp only [Sum.elim_inr]
            rw [div_eq_mul_inv, div_eq_mul_inv, ← hXIdentity_8, ← hXIdentity_8, ← eqOrNeInvZeroEq zp (hAMembership _) (hInrIdentity_23 b)]
            exact algebraMapInProof_2 zp (hAMembership _) (hInrIdentity_23 b)
        have h := mvPolynomialIdentity_3 zp (existsMvPolynomialAeval_3 π (.inr (i, b, l))) (fun j => (hu j).1)
        refine ⟨h.1, h.2.trans ?_⟩
        rw [show (fun j => zp.val ((Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j)) =
          Sum.elim (fun j => algebraMap S.k K₀ (coeffInProof_13 π j)) (fun j => mvPolynomialInProof_1018 j / mvPolynomialInProof_1018 b) from funext fun j => (hu j).2]
        exact aevalIdentity_188 π _ K₀ _
      have hABound_2 := divEqMulInvAlgebraMapMem zp (S.ω.Λ b) b (fun l => W (.inr l)) _ (D t) (D₀ t) (fun l => hAMembership _)
        (hInrIdentity_23 b) (fun l _ => hInrIdentity_23 l) (fun l => (hCNotMemAdjoin l).1) (fun a ha => hzDImpl t a ha)
      have hlAImpl := hentry i t
      have hcvImpl : ∀ l, zp.val (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
          (existsMvPolynomialAeval_3 π (.inr (i, b, l)))) = aeval (fun j => mvPolynomialInProof_1018 j / mvPolynomialInProof_1018 b) (c i b l) := fun l => (hCNotMemAdjoin l).2
      have hvalImpl : zp.val ((∑ l, aeval W (existsMvPolynomialAeval_3 π (.inr (i, o, l))) * D t (W (.inr l))) -
          mvPolynomialDomain (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (existsMvPolynomialAeval_3 π (.inr (i, b, l)))) (D t)) = 0 := by
        rw [(valuationBound_11 zp hlAImpl.1 hABound_2.1).2, hlAImpl.2, hABound_2.2]
        simp only [hXIdentity_8, hcvImpl]
        rw [sub_eq_zero]
        exact (hE0.2 (D₀ t)).2 i b hb0Impl
      have hNatDegreeStrictBound : ∀ l, QuotOfSize 2 w (W (.inr l) / W (.inr b)) := fun l => quotOfSize_2 (hQuotOfSizeIdentity _) (hQuotOfSizeIdentity _) hb
      have coeffCondition_101 : ∀ l, QuotOfSize 7 w (D t (W (.inr l) / W (.inr b))) := fun l => by
        rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_pow, ← div_eq_inv_mul]
        exact quotOfSize_2 (quotOfSize_3 (quotOfSize_4 (hQuotOfSizeIdentity _) (naturalInProof_52 t _)) (quotOfSize_4 (hQuotOfSizeIdentity _) (naturalInProof_52 t _)))
          (by simpa [pow_two] using quotOfSize_4 (hQuotOfSizeIdentity (.inr b)) (hQuotOfSizeIdentity (.inr b))) (pow_ne_zero 2 hb)
      have h2 : QuotOfSize ((S.r + 1) * (C₁ + 10)) w (mvPolynomialDomain (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (existsMvPolynomialAeval_3 π (.inr (i, b, l)))) (D t)) := by
        have htermImpl : ∀ l, QuotOfSize (C₁ + 9) w
            (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) (existsMvPolynomialAeval_3 π (.inr (i, b, l))) *
              (if l ∈ S.ω.Λ b then D t (W (.inr l) / W (.inr b)) / (W (.inr l) / W (.inr b))
                else D t (W (.inr l) / W (.inr b)))) := fun l => by
          refine quotOfSize_4 (hMvPolynomialSupportCarrier _ (hbu _) _ ?_) ?_
          · rintro (j | j)
            · exact quotOfSize (hQuotOfSizeIdentity _) (by norm_num)
            · exact hNatDegreeStrictBound j
          · split_ifs with hl
            · exact quotOfSize_2 (coeffCondition_101 l) (hNatDegreeStrictBound l) (div_ne_zero (hAlgebraMapNeZero l hl) hb)
            · exact quotOfSize (coeffCondition_101 l) (by norm_num)
        have h := quotOfSizeCard_2 Finset.univ _ fun l _ => htermImpl l
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact quotOfSize h (le_of_eq (by ring))
      have hq := quotOfSize (quotOfSize_3 (hQuotOfSize i t) h2)
        (by omega : (S.r + 1) * (C₁ + 10) + (S.r + 1) * (C₁ + 10) + 1 ≤ 2 * ((S.r + 1) * (C₁ + 10)) + 1)
      exact (hA _ (hAevalIdentity_14 _ _ hN hq)).2 (sub_ne_zero.2 hNeInProof) hvalImpl
    have key := nhdsInProof m S.r p (SupportCarrier π) K W U T D S.ω.Λ o q J
    dsimp only at key
    obtain ⟨h, coneInProof_47, hLogHeightIdentity, hbound⟩ := key (by omega) hgen hind hsize hD (fun i b l => hbu _) applyNonneg_2 hcharts rEqZero hjacImpl
    have hcomp : ∀ f : MvPolynomial (SupportCarrier π ⊕ Fin (S.r + 1)) ℤ,
        aeval (Sum.elim subalgebraMatrixOfReal algebraMapInl_3) f = algebraMap S.k S.E (aeval (Sum.elim (coeffInProof_13 π) x) f) := fun f => by
      have := MvPolynomial.comp_aeval_apply (f := Sum.elim (coeffInProof_13 π) x) (algebraMap S.k S.E).toIntAlgHom f
      simp only [RingHom.toIntAlgHom_apply] at this
      rw [this]
      congr 2
      funext j
      rcases j with j | l <;> rfl
    have hSpecialisesIdentity_9 : Specialises W (Sum.elim (coeffInProof_13 π) x) := fun f hf => by
      have h1 := hspec f hf
      rw [hcomp] at h1
      exact (map_eq_zero_iff _ (algebraMap S.k S.E).injective).1 h1
    have hPowEqHmono_9 : G m ≤ G^[30] m := by simpa using hmono 1 30 m m (by norm_num) le_rfl
    have hAevalDistinct_3 : aeval (Sum.elim (coeffInProof_13 π) x) h ≠ 0 := by
      intro h0
      exact hAevalNeZero_3 h ⟨coneInProof_47.1.trans hPowEqHmono_9, coneInProof_47.2.trans (Nat.pow_le_pow_right two_pos hPowEqHmono_9)⟩ hLogHeightIdentity
        (by rw [hcomp, h0, map_zero])
    obtain ⟨V, hVleImpl, hV⟩ := logBound_256 S.ω z hEmptyIdentity hWittVectorEqSubtype
    have hb := hbound S.k (coeffInProof_13 π) x hSpecialisesIdentity_9 hAevalDistinct_3 V hV
    have hz : logHeight z = logHeight x := by
      rw [show x = (z o)⁻¹ • z from funext fun l => by simp [x, div_eq_inv_mul]]
      exact (logHeight_smul_eq_logHeight z (inv_ne_zero hWittVectorEqSubtype)).symm
    have hsum : ∑ j, logHeight₁ (coeffInProof_13 π j) =
        ∑ i, coeffHeight (σ i) + ∑ a, ∑ b, ∑ l, coeffHeight (c a b l) := by
      rw [logHeightEqCoeffHeight, Fintype.sum_sum_type]
      simp only [π, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
    obtain ⟨hG1Impl, hG2Impl⟩ := gBound_3 (d := finrank ℚ S.k) hJImpl hJ' (powBoundInProof_741 hcard (by
      have := cardBound_145 π hLeAntisymmIdentity_5
      simpa [π, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using this)) monicInProof_33
    have hch : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, 0 ≤ coeffHeight q := fun q =>
      Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have hB : 0 ≤ ∑ i, coeffHeight (σ i) + ∑ a, ∑ b, ∑ l, coeffHeight (c a b l) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => hch _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hch _)
    have hbc := valueNonneg_45 S.ω z
    have hd := logNonneg_6 S.k
    rw [hz, add_assoc (S.ω.heightOneSpectrumValuation_2 z)]
    refine hb.trans (add_le_add ?_ ?_)
    · rw [hsum]
      calc (G m : ℝ) * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + _)
          ≤ G m * (S.ω.heightOneSpectrumValuation_2 z + (∑ i, coeffHeight (σ i) + ∑ a, ∑ b, ∑ l, coeffHeight (c a b l))) :=
            mul_le_mul_of_nonneg_left (add_le_add hVleImpl le_rfl) (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hG1Impl) (add_nonneg hbc hB)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG2Impl) hd

end Corollaries.LogCotangent
