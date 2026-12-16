import P.TranscendenceValuations.PrimeReductionFilters.HImageDisjoint
import P.TranscendenceValuations.ResidueMaps.Image2MulLinearIndependentOption
import P.TranscendenceValuations.ResidueMaps.IsIntegralIdeal
import P.TranscendenceValuations.ResidueMaps.ProdCongrRightLinearCombinationApply
import P.TranscendenceValuations.ResidueMaps.ComapRingHom

set_option autoImplicit false
namespace UniformBounds.algebraMapInProof_160
open IntermediateField Set Filter
open UniformBoundedness.ReductionModP (filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv
open DynamicalSetting (AlgebraicClosureCarrier)

theorem regMemBot {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] (h : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier K) : subringPadicAlgCl AlgebraicClosureCarrier K :=
  { zeroLocusGt AlgebraicClosureCarrier K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }

section
variable {K K' ι : Type} [Field K] [Field K'] [Algebra K K'] {O : ValuationSubring K} {O' : ValuationSubring K'} [subringMvPolynomial_3 O O'] [Fintype ι]
  {f : ι → K'} (h : ∀ i, f i ∈ O') (l : LinearIndependent (ValuationSubringOverCondition O) (submoduleInProof_2 O' ∘ f))
include h
theorem submoduleEqComap (a : ι → O) : submoduleInProof_2 O' (∑ i, (O.subtype ∘ a) i • f i) = ∑ i, comapInProof_2 O (a i) • submoduleInProof_2 O' (f i) :=
  (submoduleIdentity_86 (W := O) Finset.univ h fun i => (a i).2).2.trans (Finset.sum_congr rfl fun i _ => congrArg (· • submoduleInProof_2 O' (f i)) (submoduleEqResidue (a i)))
include l
theorem coeffEqConstantCoeff_2 {a : ι → K} (z : submoduleInProof_2 O' (∑ i, a i • f i) ≠ 0) (i : ι) : a i ∈ O :=
  (co h l (by_contra fun n => z (submoduleEqZero_10 n))).1 i
theorem valueGroupEqOne {a : ι → K} (z : submoduleInProof_2 O' (∑ i, a i • f i) ≠ 0) : ValuationHeightToolkit.valueGroupInProof O a = 1 := by
  have m := coeffEqConstantCoeff_2 h l z
  refine le_antisymm (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (m i)) (not_lt.1 fun c => z ?_)
  rw [(submoduleIdentity_86 (W := O) Finset.univ h m).2]
  exact Finset.sum_eq_zero fun i _ => by rw [(submoduleIffValuation (m i)).2 ((valuationBound_24 O a i).trans_lt c), zero_smul]
end

theorem polynomialIdentity_2 {W : Wf AlgebraicClosureCarrier} (hW : KillingFormToSubmoduleCondition W) {U : Filter ℕ} [U.NeBot] (hU : U ≤ filterInProof) {Ω R L Λ ρ ν : Type} [Field Ω] [Field R] [Field L] [Algebra AlgebraicClosureCarrier Ω]
    [Algebra Ω R] [Algebra Ω L] [Algebra AlgebraicClosureCarrier L] [IsScalarTower AlgebraicClosureCarrier Ω L] [subringPadicAlgCl AlgebraicClosureCarrier AlgebraicClosureCarrier] [subringPadicAlgCl AlgebraicClosureCarrier Ω] [subringPadicAlgCl AlgebraicClosureCarrier L] [Fintype Λ] [DecidableEq Λ]
    [Fintype ρ] [DecidableEq ρ] [Fintype ν] (ψ : ν → R) (ι : Λ × ρ → R →ₐ[Ω] L) (li : LinearIndependent Ω (inrGtEqMatrix fun i j => ι i (ψ j)))
    {F : ℕ → Set R} (hF : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g) {B : ∀ p, ρ → ν → ValuationSubringOverCondition (W Ω p)}
    (hB : ∀ᶠ p in U, (∀ x, B p x ∈ polynomialIdentity (comapInProof_2 (W Ω p)) ψ (F p)) ∧ polynomialIdentity (comapInProof_2 (W Ω p)) ψ (F p) ⊆ Submodule.span (ValuationSubringOverCondition (W Ω p)) (range (B p)) ∧
      LinearIndependent (ValuationSubringOverCondition (W Ω p)) (B p)) {M : Submodule AlgebraicClosureCarrier L} (fg : M.FG) (hM : ∀ g ∈ M, ∃ a, g = ev Ω (fun i j => ι i (ψ j)) a)
    (h : ∀ᶠ p in U, ∀ [subringMvPolynomial_3 (W Ω p) (W L p)] (T : Submodule (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W L p))),
      T = Submodule.span _ {a | ∃ g : Λ × ρ → R, (∀ i, g i ∈ F p) ∧ a = submoduleInProof_2 _ (∏ i, ι i (g i))} →
        T ≤ Submodule.span _ {a | a ∈ T ∧ a ∈ submoduleInProof_2 (W L p) '' M}) :
    ∃ (n : ℕ) (w : Fin n → (Λ × ρ → ν) → Ω) (T : ℕ → Fin n → AlgebraicClosureCarrier), LinearIndependent AlgebraicClosureCarrier w ∧
      (∀ i, ∃ a, ev Ω (fun i j => ι i (ψ j)) a ∈ M ∧ evalEqCoeff_2 a = w i) ∧ ∀ᶠ p in U, ValuationHeightToolkit.valueGroupInProof (W AlgebraicClosureCarrier p) (T p) = 1 ∧
        ∃ (a : (Λ × ρ → ν) → W Ω p) (c : ValuationSubringOverCondition (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧ comapInProof_2 (W Ω p) ∘ a = fun J => c * permSign (B p) J := by
  obtain ⟨n, w, lw, hw, equivPerm⟩ := sumIdentity_432 li fg
  have main : ∀ᶠ p in U, ∃ T : Fin n → AlgebraicClosureCarrier, ValuationHeightToolkit.valueGroupInProof (W AlgebraicClosureCarrier p) T = 1 ∧
      ∃ (a : (Λ × ρ → ν) → W Ω p) (c : ValuationSubringOverCondition (W Ω p)), ∑ i, T i • w i = (W Ω p).subtype ∘ a ∧ comapInProof_2 (W Ω p) ∘ a = fun J => c * permSign (B p) J := by
    filter_upwards [hF, hB, h, hU (pMemIdeal hW Ω L), hU (pMemIdeal hW AlgebraicClosureCarrier L), hU (eventuallyAllMemMem hW (inrGtEqMatrix fun i j => ι i (ψ j))),
      hU (eventuallyAllMemMem hW fun i => ev Ω (fun i j => ι i (ψ j)) (w i)), hU (hW.ind Ω L _ _ li), hU (hW.ind AlgebraicClosureCarrier L _ _ lw)]
      with p hF hB h oneMemPow powBoundInProof m1 prodEqMul l1 l2Impl
    obtain ⟨oneMemPow⟩ := oneMemPow
    obtain ⟨powBoundInProof⟩ := powBoundInProof
    obtain ⟨a, a', c, elimInProof_8, z, e1, e2⟩ := subtypeDistinct (comapInProof_2 (W Ω p)) ψ ι hF hB.1 hB.2.1 hB.2.2 (submoduleInProof_2 (W L p)) l1
      (fun a => by rw [depIdentity_2]; exact submoduleEqComap m1 a) (fun a z => by rw [depIdentity_2] at z; exact coeffEqConstantCoeff_2 m1 l1 z) hM h
    obtain ⟨T, hT⟩ := equivPerm a elimInProof_8
    refine ⟨T, valueGroupEqOne prodEqMul l2Impl ?_, a', c, hT.trans e1, e2⟩
    rw [← hT, map_sum] at z
    simpa only [LinearMap.map_smul_of_tower] using z
  obtain ⟨T, hT⟩ := main.choice
  exact ⟨n, w, T, LinearIndependent.of_comp ((ev Ω fun i j => ι i (ψ j)).restrictScalars AlgebraicClosureCarrier) lw, hw, hT⟩

theorem uniformBounds_33 : UniformBounds.SubmoduleMvPolynomialCondition_4 := by
  intro vEqZero _ pow pullIdentity aevalEqSpan Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D permInProof_13 tb hD aMemIntermediateField gt
  have : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := UniformBoundedness.RelativeReductionModP.isIntegralIdeal (k := AlgebraicClosureCarrier)
  obtain ⟨m, m1, c, l, b, E, V, F, fVImpl, e0, MvPolynomialCardCondition_5, top, -, hF, hM⟩ := aevalEqSpan Ω R τ κ t y D permInProof_13 tb hD aMemIntermediateField gt W hW
  have := zeroLocusGt AlgebraicClosureCarrier Ω
  have : subringPadicAlgCl AlgebraicClosureCarrier AlgebraicClosureCarrier := regMemBot (fg_top_iff.2 inferInstance)
  have := regMemBot permInProof_13
  have := regMemBot (permInProof_13.trans hD.fg)
  obtain ⟨ν, ψ, li, rfl⟩ := evalEqZero_3 fVImpl
  obtain ⟨U, hU, hm⟩ := filterEqOne m m1
  replace hU : (U : Filter ℕ) ≤ filterInProof := hU
  obtain ⟨r, B, hB⟩ := submoduleInclusion_3 U (fun p => ValuationSubringOverCondition (W Ω p)) fun p => polynomialIdentity (comapInProof_2 (W Ω p)) ψ (F p)
  have hF' : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g := by
    filter_upwards [hU (pMemIdeal hW Ω R), hU (eventuallyAllMemMem hW ψ), hU (hW.ind Ω R _ _ li)] with p o m1 l1 g hg
    obtain ⟨o⟩ := o
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 ((hF p g).2 hg).1
    exact ⟨fun j => ⟨a j, (co m1 l1 ((hF p _).2 hg).2).1 j⟩, rfl⟩
  have all : ∀ N : ℕ, ∃ (n : ℕ) (w : Fin n → (Fin N × Fin r → Fin ν) → Ω) (T : ℕ → Fin n → AlgebraicClosureCarrier), LinearIndependent AlgebraicClosureCarrier w ∧
      (∀ (s : Fin n → AlgebraicClosureCarrier) (I : Type) [Fintype I] [DecidableEq I] (e : Fin N × Fin r ≃ I), CharZeroCondition_3 AlgebraicClosureCarrier Ω R I fun _ _ _ _ _ ι =>
        ValuationCondition AlgebraicClosureCarrier t y ι m c b (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, s i • w i))) ∧ ∀ᶠ p in U, ValuationHeightToolkit.valueGroupInProof (W AlgebraicClosureCarrier p) (T p) = 1 ∧
        ∃ (a : (Fin N × Fin r → Fin ν) → W Ω p) (c : ValuationSubringOverCondition (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧
          comapInProof_2 (W Ω p) ∘ a = fun J => c * permSign (B p) J := by
    intro N
    obtain ⟨L, _, _, ι, finrankEqSubmodule⟩ := pow.1 Ω R hD.fg (Fin N × Fin r)
    let _ : Algebra AlgebraicClosureCarrier L := ((algebraMap Ω L).comp (algebraMap AlgebraicClosureCarrier Ω)).toAlgebra
    have : IsScalarTower AlgebraicClosureCarrier Ω L := .of_algebraMap_eq fun _ => rfl
    obtain ⟨fL, -, -, hEvalEqBy, lL, -, mp⟩ := pow.2 Ω R hD.fg aMemIntermediateField L _ ι finrankEqSubmodule
    have := regMemBot (permInProof_13.trans fL)
    obtain ⟨M, ptsImage, intermediateFieldInProof_7, sM⟩ := hM _ L ι finrankEqSubmodule
    obtain ⟨n, w, T, lw, hw, hT⟩ := polynomialIdentity_2 hW hU ψ ι (lL _ ψ li) hF' hB ptsImage (fun g hg => sumEqG ψ ι (intermediateFieldInProof_7 g hg).2)
      (by
        filter_upwards [hU sM, hm] with p h1 h2
        intro _ T e
        exact h1 h2 T e)
    refine ⟨n, w, T, lw, fun s I _ _ e L' _ _ _ _ ι' subInProof_43 => submoduleIffValuationCondition.1 ?_, hT⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha, e1⟩ := hw i
    rw [← e1, permProdCongrRight]
    refine sum_mem fun π _ => zsmul_mem ?_ _
    obtain ⟨α, hα⟩ := mp L' I ι' ((Equiv.prodCongrRight π).trans e).toEmbedding subInProof_43
    have g1 := comapRingHomInProof vEqZero (t := t) (y := y) ((Equiv.prodCongrRight π).trans e) α hα (permInProof_13.trans fL) (isTranscendenceBasisElim tb (hEvalEqBy κ y hD.tb)) (intermediateFieldInProof_7 _ ha).1
    rw [homogeneousSubmoduleEqPow] at g1
    simp only [hα] at g1
    exact submoduleIffValuationCondition.2 g1
  choose n w T lw subInProof_6 hT using all
  obtain ⟨T', n0, H⟩ := pullIdentity W hW U hU n (fun p v => T v.1 p v.2) fun N => (hT N).mono fun p h => h.1
  have s0 : ∀ N, ∑ i, T' ⟨N, i⟩ • w N i ≠ 0 := fun N z =>
    (n0 N).elim fun i h => h (Fintype.linearIndependent_iff.1 (lw N) (fun i => T' ⟨N, i⟩) z i)
  obtain ⟨J₁, hJImpl⟩ := Function.ne_iff.1 (s0 1)
  obtain ⟨J₀, rfl⟩ : ∃ J₀ : Fin r → Fin ν, J₁ = J₀ ∘ Prod.snd :=
    ⟨fun x => J₁ (0, x), funext fun p => congrArg J₁ (Prod.ext (Subsingleton.elim _ _) rfl)⟩
  obtain ⟨r1, r2⟩ := pass (κ := fun p => ValuationSubringOverCondition (W Ω p)) (O := fun p => W Ω p) (fun p => comapInProof_2 (W Ω p))
    (fun p a z => (submoduleIffValuation a.2).1 ((submoduleEqResidue a).trans z)) B w (fun p v => T v.1 p v.2) T'
    (H Ω) (fun N => (hT N).mono fun p h => h.2) J₀
  obtain ⟨u, euImpl⟩ : ∃ u : (Fin r → Fin ν) → Ω, (fun J : Fin r → Fin ν => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) = u := ⟨_, rfl⟩
  have u0 : u J₀ ≠ 0 := fun z => hJImpl ((congrFun euImpl J₀).trans z)
  rw [euImpl] at r1 r2
  have pr := fun N => diagonalEqZero u0 (s0 N) (r1 N)
  have submoduleInProof_684 := pEqZero li (A := ad u J₀) (J := J₀) fun z => by
    obtain ⟨g, -, e⟩ := pr 1
    refine hJImpl ((congrFun e _).trans ?_)
    rw [Pi.smul_apply, permSign, Fin.prod_univ_one]
    exact (congrArg (g • ·) z).trans (smul_zero g)
  obtain ⟨tendstoGtAtTop, top'⟩ := insertDistinct_2 submoduleInProof_684 e0 (fun g hg => by
    obtain ⟨e, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (MvPolynomialCardCondition_5 hg)
    refine sumMemSubmodule_5 ψ u0 (r2 e ?_)
    filter_upwards [hB, hU (eventuallyAllMemMem hW e), hU (hW.mem R (∑ j, e j • ψ j))] with p hB m1 prodEqMul
    exact ⟨fun j => ⟨e j, m1 j⟩, rfl, hB.2.1 ⟨fun j => ⟨e j, m1 j⟩, (hF p _).1 hg prodEqMul, rfl⟩⟩) top
  refine ⟨m, by omega, c, l, r, b, _, ⟨tendstoGtAtTop, submoduleInProof_684, top'⟩, fun Λ _ _ => ?_⟩
  obtain ⟨g, g0Impl, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, g0Impl, fun L _ _ _ _ ι finrankEqSubmodule => ?_⟩
  have g1 := subInProof_6 _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι finrankEqSubmodule
  beta_reduce at g1
  rw [e, map_smul, permSignEqMatrix] at g1
  have e2 : colIdentity (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [colIdentity, map_sum, map_smul]
  show ValuationCondition AlgebraicClosureCarrier t y ι m c b (g • colIdentity (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1

end UniformBounds.algebraMapInProof_160
