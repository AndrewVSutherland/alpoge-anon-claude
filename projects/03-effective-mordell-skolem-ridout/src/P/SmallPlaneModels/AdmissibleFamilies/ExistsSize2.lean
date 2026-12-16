module
public import P.SmallPlaneModels.AdmissibleFamilies.AdmissibleSizeLe
public import P.SmallPlaneModels.AdmissibleFamilies.ValueNeZero
public import P.SmallPlaneModels.AdmissibleFamilies.ExistsOfFiniteMvPolynomial
public import P.SmallPlaneModels.ChartEquations.ResultantDerivativeNeMonic
public import P.SmallPlaneModels.FunctionFieldReduction.AlgebraMapEqOne2
public import P.SmallPlaneModels.FunctionFieldReduction.MemSectionsIsSeparating
public import P.SmallPlaneModels.ChartEquations.LaLeValuationSubring
public import P.SmallPlaneModels.ChartEquations.MatrixCharpolyIdentity
public import P.SmallPlaneModels.FunctionFieldReduction.ExistsTranscendentalPlace

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

private def arithmeticInProof_226 (r m : ℕ) : ℕ := 4 * (r * m + 1) - 1

private def arithmeticInProof_239 (g r m : ℕ) : ℕ := 3 * m + 2 + (8 * g - 8) * m * (r * m + 1)

private def arithmeticInProof_190 (m : ℕ) : ℕ := 4 * m + 2

private def arithmeticInProof_294 (r m e : ℕ) : ℕ := arithmeticInProof_190 m + (e + 1) * arithmeticInProof_226 r m

private def arithmeticInProof_230 (g r m e : ℕ) : ℕ := 4 * arithmeticInProof_239 g r m - arithmeticInProof_190 m - arithmeticInProof_294 r m e

private theorem addEqMul_29 {g r m e : ℕ} (he : e < (8 * g - 8) * m) :
    4 * m + 4 ≤ arithmeticInProof_230 g r m e ∧
      arithmeticInProof_230 g r m e + arithmeticInProof_190 m + arithmeticInProof_294 r m e = 4 * arithmeticInProof_239 g r m := by
  unfold arithmeticInProof_230 arithmeticInProof_294 arithmeticInProof_190 arithmeticInProof_239 arithmeticInProof_226
  have h1 : (e + 1) * (4 * (r * m + 1) - 1) ≤ (8 * g - 8) * m * (4 * (r * m + 1) - 1) :=
    Nat.mul_le_mul_right _ he
  have h2 : 4 * ((8 * g - 8) * m * (r * m + 1)) =
      (8 * g - 8) * m * (4 * (r * m + 1) - 1) + (8 * g - 8) * m := by
    rw [show 4 * (r * m + 1) - 1 = 4 * (r * m) + 3 by omega]
    ring
  generalize (e + 1) * (4 * (r * m + 1) - 1) = a at h1 ⊢
  generalize (8 * g - 8) * m * (4 * (r * m + 1) - 1) = b at h1 h2 ⊢
  generalize (8 * g - 8) * m * (r * m + 1) = c at h2 ⊢
  omega

private abbrev ArithmeticCarrier_9 (g : ℕ) (Γ : Type) (r m : ℕ) : Type :=
  (Γ × Fin 3) ⊕ BranchCarrier g ⊕ (Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m))

private def inlInr_97 {g : ℕ} {Γ : Type} {r m : ℕ} : ArithmeticCarrier_9 g Γ r m → ℕ
  | .inl _ => 4
  | .inr (.inl i) => i.1.1
  | .inr (.inr (.inl _)) => 40
  | .inr (.inr (.inr (.inl _))) => arithmeticInProof_226 r m
  | .inr (.inr (.inr (.inr (.inl _)))) => 4 * arithmeticInProof_239 g r m
  | .inr (.inr (.inr (.inr (.inr (j, _, e))))) => ![arithmeticInProof_190 m, arithmeticInProof_294 r m e, arithmeticInProof_230 g r m e] j

private theorem inlInrPos {g : ℕ} {Γ : Type} {r m : ℕ} (t : ArithmeticCarrier_9 g Γ r m) : 0 < inlInr_97 t := by
  rcases t with _ | i | _ | _ | _ | ⟨j, i, e⟩
  · simp [inlInr_97]
  · exact lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.1 i.1.2).1
  · simp [inlInr_97]
  · simp only [inlInr_97, arithmeticInProof_226]; omega
  · simp only [inlInr_97, arithmeticInProof_239]; omega
  · have := (addEqMul_29 (r := r) e.2).1
    fin_cases j <;> simp [inlInr_97, arithmeticInProof_190, arithmeticInProof_294]
    omega

theorem basisEqBase_2 {g : ℕ} (hg : 2 ≤ g) (Γ : Type) [Fintype Γ] (base : Fin 2 → Γ) (r m : ℕ) (hm : 0 < m) :
    ∃ (mvPowerSeries_2 : Type) (_ : Fintype mvPowerSeries_2) (wt : mvPowerSeries_2 → ℕ) (valuePos_27 : ∀ t, 0 < wt t) (sec : Γ → Fin 3 → mvPowerSeries_2)
      (hEqInProof_3 : ∀ c j, wt (sec c j) = 4) (inf : Fin 2 → mvPowerSeries_2) (hInfIdentity : ∀ j, wt (inf j) = 40)
      (β : DPosEtaTopIrredData ⟨g, hg, Γ, base, mvPowerSeries_2, wt, valuePos_27, sec, hEqInProof_3, inf, hInfIdentity⟩) (basis : BranchCarrier g → mvPowerSeries_2)
      (hBasisIdentity : ∀ i, wt (basis i) = i.1.1), β.r = r ∧ β.d = m ∧
        BasisBranchData.LinearIndependentCondition ⟨⟨g, hg, Γ, base, mvPowerSeries_2, wt, valuePos_27, sec, hEqInProof_3, inf, hInfIdentity⟩, β, basis, hBasisIdentity⟩ := by
  classical
  let σ : DepTauCardDepData := ⟨g, hg, Γ, base, ArithmeticCarrier_9 g Γ r m, inlInr_97, inlInrPos, fun c j => .inl (c, j),
    fun _ _ => rfl, fun j => .inr (.inr (.inl j)), fun _ => rfl⟩
  let β : DPosEtaTopIrredData σ :=
    { r := r, d := m, d_pos := hm, m := r * m + 1, M := arithmeticInProof_239 g r m
      eta := .inr (.inr (.inr (.inl ())))
      hEtaEqMul := by change arithmeticInProof_226 r m + 1 = _; unfold arithmeticInProof_226; omega
      top := fun i e => .inr (.inr (.inr (.inr (.inr (0, i, e)))))
      bot := fun i e => .inr (.inr (.inr (.inr (.inr (1, i, e)))))
      yEqZero_2 := fun _ _ => rfl
      finiteIndexInProof_3 := fun i => .inr (.inr (.inr (.inr (.inl i))))
      hFiniteIndexEqMul := fun _ => rfl
      irredInProof_4 := fun i e => .inr (.inr (.inr (.inr (.inr (2, i, e)))))
      hTopEqMul := fun _ e => (addEqMul_29 e.2).2 }
  have aux : ∀ l, β.inlInf l = .inr (.inr l) := by
    rintro (_ | _ | _ | ⟨j, i, e⟩)
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
  refine ⟨σ.mvPowerSeries_2, σ.valuePosInf, σ.wt, σ.valuePos_27, σ.s, σ.hEqInProof_3, σ.inf, σ.hInfIdentity, β, fun i => .inr (.inl i), fun _ => rfl,
    rfl, rfl, ⟨⟨?_, fun _ _ => le_rfl, fun _ e => (addEqMul_29 e.2).1⟩, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact Nat.le_succ _
  · intro l l' h
    rw [aux, aux] at h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intro c j l
    rw [aux]
    exact Sum.inr_ne_inl
  · rintro (⟨c, j⟩ | i) (⟨c', j'⟩ | i') h <;> simp_all [σ]
  · intro l i
    rw [aux]
    exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)

theorem BaseRedAlgebraMapOnFunData.existsLaPlace {g d : ℕ} (hg : 2 ≤ g) {X : BaseRedAlgebraMapOnFunData g d} (hX : X.AsIdealCondition_2 (laInProof g)) {J : ℝ}
    {e : Fin (corollariesLogCotangent g d) → X.K} (he : X.SubmoduleReductionData J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) :
    ∃ la la' : TendstoFinsetSumCondition g d, X.IntermediateFieldReductionCondition e (X.place l hl) la la' ∧ (∃ G, X.AlgebraMapMapRingHomCondition e la G) ∧
      ∃ G, X.AlgebraMapMapRingHomCondition e la' G := by
  classical
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have hgood := (X.place l hl).good
  have hELeL : ∀ a, (X.place l hl).reduction.MemSectionsMemAlgebraMapMemData X.F X.x (X.place l hl).coord 4 (e a) := fun a => by
    show e a ∈ X.iffLinearIndependentSubmodule l hl 4
    rw [← he.hSubmoduleIdentity_2 l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have hgen : ∀ f, (X.place l hl).reduction.MemSectionsMemAlgebraMapMemData X.F X.x (X.place l hl).coord 4 f →
      ∃ c : Fin (corollariesLogCotangent g d) → X.F, (∀ i, algebraMap X.F X.L (c i) ∈ (X.place l hl).reduction.W) ∧
        f = ∑ i, c i • e i := by
    intro f hf
    have hf' : f ∈ X.iffLinearIndependentSubmodule l hl 4 := hf
    rw [← he.hSubmoduleIdentity_2 l hl] at hf'
    obtain ⟨c, hc, rfl⟩ := hf'
    exact ⟨c, fun a => ((X.place l hl).liesOver _).2 (hc a), rfl⟩
  have hg2 : 2 ≤ genusImpl X.existsCharZeroIsAlgClosed_2 X.L := by rw [X.genusIdentity]; exact hg
  have hspanImpl := hgood.submoduleIdentity_126 hx hz (n := 4) (by norm_num) hg2 hELeL hgen
  have hgb : genusImpl (X.place l hl).intermediateFieldInProof_24 (X.place l hl).carrierInProof_9 = g := hgood.genusIdentity.symm.trans X.genusIdentity
  have hA : (((4 : ℕ) : ℤ) • supportValuationSubring (X.place l hl).intermediateFieldInProof_24
      ((X.place l hl).reduction.existsPresheafStalk (algebraMap X.K X.L (X.place l hl).coord))).degree = (8 * g - 8 : ℕ) := by
    have hd := (degreeEqGenus hz.cardFactorial_10).1
    rw [hgb] at hd
    rw [map_zsmul, hd, smul_eq_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hg' : 2 * genusImpl (X.place l hl).intermediateFieldInProof_24 (X.place l hl).carrierInProof_9 + 1 ≤ 8 * g - 8 := by rw [hgb]; omega
  obtain ⟨la, la', G, G', hG, hG', -, sinInProof_4, -⟩ :=
    laLeValuationSubring hA hg' (BaseRedAlgebraMapOnFunData.placeIntermediateField hX hl) le_rfl hspanImpl
  exact ⟨la, la', ⟨_, G, G', fun _ => rfl, hG, hG', sinInProof_4⟩,
    BaseRedAlgebraMapOnFunData.existsTranscendentalPlace he hl hG, BaseRedAlgebraMapOnFunData.existsTranscendentalPlace he hl hG'⟩

theorem existsSize_2 {g d : ℕ} (hg : 2 ≤ g) {δ : ℝ}
    (h : ∀ (s : BasisBranchData), s.σ.g = g → s.LinearIndependentCondition → ∀ (Ω : Type) (V : SizeLeSizeAdmissibleAdmissibleData s d Ω),
      ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o → (V.X o).GeneratesIntermediateFieldCondition (δ * V.J o))
    {Ω : Type} (X : Ω → BaseRedAlgebraMapOnFunData g d) (J : Ω → ℝ) (e : ∀ o, Fin (corollariesLogCotangent g d) → (X o).K)
    (hX : ∀ o, (X o).AsIdealCondition_2 (laInProof g)) (hJImpl : ∀ o, (X o).size ≤ J o) (he : ∀ o, (X o).SubmoduleReductionData (J o) (e o)) :
    ∃ ρ > (0 : ℝ), ∀ o, (X o).size ≤ ρ * J o → (X o).GeneratesIntermediateFieldCondition (δ * J o) := by
  classical
  have hJ0Impl : ∀ o, 0 ≤ J o := fun o => zero_le_one.trans ((X o).oneLeMax.trans (hJImpl o))
  have hcov : ∀ o, ∃ (la la' : TendstoFinsetSumCondition g d) (G G' : (X o).F[X][Y]), (X o).AlgebraMapMapRingHomCondition (e o) la G ∧
      (X o).AlgebraMapMapRingHomCondition (e o) la' G' ∧ (X o).ElimCondition_2 (e o) la la' G G' ∧
      ∀ P : valuationSubringInProof (X o).existsCharZeroIsAlgClosed_2 (X o).L,
        P.valuationIdentity (algebraMap (X o).K (X o).L (arithmeticInProof_11 (e o) la 0)) + (X o).singleEqMul_2 P ≤ 1 :=
    fun o => BaseRedAlgebraMapOnFunData.laLeOne hg le_rfl (he o).span_eq
  choose la la' G G' hG hG' hC hS using hcov
  let γ : Ω → Fin 2 ⊕ TendstoFinsetSumCondition g d → TendstoFinsetSumCondition g d := fun o => Sum.elim ![la o, la' o]
    fun ga => if ∃ G, (X o).AlgebraMapMapRingHomCondition (e o) ga G then ga else la o
  have hγ : ∀ o c, ∃ G, (X o).AlgebraMapMapRingHomCondition (e o) (γ o c) G := by
    intro o c
    rcases c with b | ga
    · fin_cases b
      · exact ⟨_, hG o⟩
      · exact ⟨_, hG' o⟩
    · by_cases h : ∃ G, (X o).AlgebraMapMapRingHomCondition (e o) ga G
      · simp [γ, h]
      · simpa [γ, h] using (⟨_, hG o⟩ : ∃ G, (X o).AlgebraMapMapRingHomCondition (e o) (la o) G)
  let valuationBound_9 : ∀ o, Fin (2 * (8 * g - 8) ^ 2 + 2) → (X o).F := fun o =>
    Fin.append (consMatrixCharpoly (2 * (8 * g - 8) ^ 2)
      (natDegreeLeadingCoeff (2 * (8 * g - 8) ^ 2) (resultantDerivative (8 * g - 8) (G o)))) ![0, 1]
  let key : Ω → (Fin 2 ⊕ TendstoFinsetSumCondition g d → TendstoFinsetSumCondition g d) ×
      (Fin (2 * (8 * g - 8) ^ 2 + 2) → Fin (2 * (8 * g - 8) ^ 2 + 2) → Prop) :=
    fun o => (γ o, fun i j => valuationBound_9 o i = valuationBound_9 o j)
  refine existsOfFiniteMvPolynomial key (P := fun ρ o => (X o).size ≤ ρ * J o → (X o).GeneratesIntermediateFieldCondition (δ * J o))
    (fun ρ ρ' o _ hle hP hs => hP (hs.trans (mul_le_mul_of_nonneg_right hle (hJ0Impl o)))) ?_
  rintro ⟨γ₀, aevalIff_12⟩
  by_cases hNeInProof : ∃ o, key o = (γ₀, aevalIff_12)
  swap
  · exact ⟨1, one_pos, fun o ho => (hNeInProof ⟨o, ho⟩).elim⟩
  obtain ⟨finiteIndexInProof_14, hONonneg_3⟩ := hNeInProof
  obtain ⟨r, first, hOneBound_24⟩ := injectiveIdentity_7 aevalIff_12
  have hPrimrecSuccEqZero_15 : ∀ o, key o = (γ₀, aevalIff_12) → γ o = γ₀ := fun o ho => congrArg Prod.fst ho
  have hpat : ∀ o, key o = (γ₀, aevalIff_12) → ∀ i j, aevalIff_12 i j ↔ valuationBound_9 o i = valuationBound_9 o j := fun o ho i j => by
    have h2 := congrArg Prod.snd ho
    simp only [key] at h2
    rw [← h2]
  have hr2Impl : 2 ≤ r := by
    obtain ⟨-, hallImpl⟩ := hOneBound_24 _ (valuationBound_9 finiteIndexInProof_14) (hpat finiteIndexInProof_14 hONonneg_3)
    obtain ⟨k₀, hk₀⟩ := hallImpl (Fin.natAdd _ 0)
    obtain ⟨k₁, hk₁⟩ := hallImpl (Fin.natAdd _ 1)
    have hk : k₀ ≠ k₁ := fun h => by
      rw [h, hk₁] at hk₀
      simp [valuationBound_9] at hk₀
    by_contra hlt
    exact hk (Fin.ext (by have := k₀.2; have := k₁.2; omega))
  obtain ⟨mvPowerSeries_2, _, wt, valuePos_27, sec, hEqInProof_3, inf, hInfIdentity, β, basis, hBasisIdentity, hIsRootEqMemRoots, hSqrtBound_3, transcendentalAlgebraMap_9⟩ :=
    basisEqBase_2 hg (Fin 2 ⊕ TendstoFinsetSumCondition g d) Sum.inl r (2 * (8 * g - 8) ^ 2).factorial (Nat.factorial_pos _)
  let s : BasisBranchData := ⟨⟨g, hg, Fin 2 ⊕ TendstoFinsetSumCondition g d, Sum.inl, mvPowerSeries_2, wt, valuePos_27, sec, hEqInProof_3, inf, hInfIdentity⟩, β, basis,
    hBasisIdentity⟩
  have hchart : ∀ o : {o // key o = (γ₀, aevalIff_12)}, ∃ C : PairHeightOneSpectrumRangeLaData (s := s) γ₀ (X o.1) (e o.1),
      C.π = matrixCharpoly (2 * (8 * g - 8) ^ 2) (natDegreeLeadingCoeff (2 * (8 * g - 8) ^ 2) (resultantDerivative (8 * g - 8) (G o.1))) ∧
        C.a = fun k => valuationBound_9 o.1 (first (Fin.cast hIsRootEqMemRoots k)) := by
    rintro ⟨o, ho⟩
    obtain ⟨hinj, hallImpl⟩ := hOneBound_24 _ (valuationBound_9 o) (hpat o ho)
    suffices H : ∀ γ', γ o = γ' → ∃ C : PairHeightOneSpectrumRangeLaData (s := s) γ' (X o) (e o),
        C.π = matrixCharpoly (2 * (8 * g - 8) ^ 2) (natDegreeLeadingCoeff (2 * (8 * g - 8) ^ 2) (resultantDerivative (8 * g - 8) (G o))) ∧
          C.a = fun k => valuationBound_9 o (first (Fin.cast hIsRootEqMemRoots k)) from H γ₀ (hPrimrecSuccEqZero_15 o ho)
    rintro _ rfl
    refine BaseRedAlgebraMapOnFunData.matrixCharpolyIdentity (s := s) (γ o) (hγ o) (hG o) (hG' o) (hC o) (hS o) hSqrtBound_3 (hIsRootEqMemRoots ▸ hr2Impl)
      (hinj.comp (Fin.cast_injective hIsRootEqMemRoots)) (fun i => ?_) (fun l hl => ?_)
    · obtain ⟨k, hk⟩ := hallImpl (Fin.castAdd 2 i)
      refine ⟨Fin.cast hIsRootEqMemRoots.symm k, ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [hk]
      exact Fin.append_left _ _ i
    · obtain ⟨l₁, l₂, hfp, h₁, h₂⟩ := BaseRedAlgebraMapOnFunData.existsLaPlace hg (hX o) (he o) hl
      refine ⟨Sum.inr l₁, Sum.inr l₂, ?_⟩
      simpa [γ, h₁, h₂] using hfp
  choose C hchart_2 arithmeticSubmoduleMatrix_87 using hchart
  obtain ⟨MatrixAevalIffCondition, -, -, hBaseMembership⟩ := existsSubringMonic (X := fun o : {o // key o = (γ₀, aevalIff_12)} => X o.1)
    (J := fun o => J o.1) (e := fun o => e o.1) (la := γ₀ (Sum.inl 0)) hg (fun o => (he o.1).toSpanEqSubmoduleSpanReductionData)
    (fun o => by have h := hγ o.1 (Sum.inl 0); rw [hPrimrecSuccEqZero_15 o.1 o.2] at h; exact h)
  have hMapRingHomIdentity : ∀ o : {o // key o = (γ₀, aevalIff_12)}, G o.1 = MatrixAevalIffCondition.map (mapRingHom (subringInProof_31.valueImpl o)) := fun o => by
    have h' : (X o.1).AlgebraMapMapRingHomCondition (e o.1) (γ o.1 (Sum.inl 0)) (G o.1) := hG o.1
    rw [hPrimrecSuccEqZero_15 o.1 o.2] at h'
    exact h'.fieldIdentity_2.isomorphicImpl (hBaseMembership o).fieldIdentity_2
  have hBc : ∀ i, (fun o : {o // key o = (γ₀, aevalIff_12)} =>
      (natDegreeLeadingCoeff (2 * (8 * g - 8) ^ 2) (resultantDerivative (8 * g - 8) (G o.1))).coeff i) ∈
        subringInProof_31 (fun o : {o // key o = (γ₀, aevalIff_12)} => (X o.1).F) (fun o => J o.1) := fun i => by
    convert subringInProof_31.valueMembership_2 (resultantDerivative (8 * g - 8) MatrixAevalIffCondition) (2 * (8 * g - 8) ^ 2) i using 1
    funext o
    rw [hMapRingHomIdentity o, resultantDerivativeIdentity]
  obtain ⟨hSubring_6, hvb⟩ := subringInProof_31.matrixCharpolyMembership
    (fun o : {o // key o = (γ₀, aevalIff_12)} => natDegreeLeadingCoeff (2 * (8 * g - 8) ^ 2) (resultantDerivative (8 * g - 8) (G o.1)))
    (fun o => ((hG o.1).resultantDerivativeEqPow hg).1) (fun o => ((hG o.1).resultantDerivativeEqPow hg).2) hBc
  let V : SizeLeSizeAdmissibleAdmissibleData s d {o // key o = (γ₀, aevalIff_12)} :=
    { normLePow := γ₀
      X := fun o => X o.1
      J := fun o => J o.1
      e := fun o => e o.1
      C := C
      size_le := fun o => hJImpl o.1
      admissible := fun o => he o.1
      aevalMemValuationSubring := fun i => by
        have h : (fun o => (C o).π.coeff i) = fun o : {o // key o = (γ₀, aevalIff_12)} =>
            (matrixCharpoly (2 * (8 * g - 8) ^ 2) (natDegreeLeadingCoeff (2 * (8 * g - 8) ^ 2) (resultantDerivative (8 * g - 8) (G o.1)))).coeff i :=
          funext fun o => by rw [hchart_2 o]
        rw [h]
        exact hSubring_6 i
      isRightMembership := fun k => by
        have h : (fun o => (C o).a k) = fun o : {o // key o = (γ₀, aevalIff_12)} => valuationBound_9 o.1 (first (Fin.cast hIsRootEqMemRoots k)) :=
          funext fun o => by rw [arithmeticSubmoduleMatrix_87 o]
        rw [h]
        generalize first (Fin.cast hIsRootEqMemRoots k) = j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simpa [valuationBound_9] using hvb i
        · fin_cases i
          · show (fun o : {o // key o = (γ₀, aevalIff_12)} => valuationBound_9 o.1 (Fin.natAdd _ 0)) ∈ _
            rw [show (fun o : {o // key o = (γ₀, aevalIff_12)} => valuationBound_9 o.1 (Fin.natAdd _ 0)) = 0 from
              funext fun o => by simp [valuationBound_9]]
            exact zero_mem _
          · show (fun o : {o // key o = (γ₀, aevalIff_12)} => valuationBound_9 o.1 (Fin.natAdd _ 1)) ∈ _
            rw [show (fun o : {o // key o = (γ₀, aevalIff_12)} => valuationBound_9 o.1 (Fin.natAdd _ 1)) = 1 from
              funext fun o => by simp [valuationBound_9]]
            exact one_mem _ }
  obtain ⟨ρ, hρ, hV⟩ := h s rfl transcendentalAlgebraMap_9 _ V
  exact ⟨ρ, hρ, fun o ho => hV ⟨o, ho⟩⟩

end Arithmetic.CurveReduction
