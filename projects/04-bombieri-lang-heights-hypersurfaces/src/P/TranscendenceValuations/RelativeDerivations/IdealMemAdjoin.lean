import P.TranscendenceValuations.ResidueMaps.SubmoduleConditionUniformBounds
import P.TranscendenceValuations.TaylorEmbeddings.ArtinLSeries
import P.TranscendenceValuations.ResidueMaps.UniformBounds
import P.TranscendenceValuations.RelativeDerivations.ValueGroupIsWeightedHomogeneous

set_option autoImplicit false
set_option linter.all false
namespace UniformPoints.AllUncountableTheory.V
open IntermediateField Set Filter UniformBounds UniformBounds.algebraMapInProof_160 UniformBoundedness.ReductionModP.J PointwiseStopTheory.GrwDenNzTheory
open UniformBoundedness.ReductionModP (filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv
open DynamicalSetting (AlgebraicClosureCarrier)

theorem sMemEval (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (pow : UniformBounds.NumberFieldSubfieldCondition) (pullIdentity : UniformBounds.CharZeroIsAlgClosedCondition_3) {Ω R τ κ κ' : Type} [Field Ω] [Field R] [Algebra AlgebraicClosureCarrier Ω] [Algebra Ω R]
    [Algebra AlgebraicClosureCarrier R] [IsScalarTower AlgebraicClosureCarrier Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {t : τ → Ω} {y : κ → R} {D : κ → Derivation Ω R R} (permInProof_13 : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier Ω) (tb : IsTranscendenceBasis AlgebraicClosureCarrier t) (hD : subringInProof_4 y D)
    (aMemIntermediateField : NumberFieldHeightOneSpectrum Ω R) {W : Wf AlgebraicClosureCarrier} (hW : KillingFormToSubmoduleCondition W) {m m' c' l' : ℕ} {b' : Fin l' → Ω} {V : Submodule Ω R} (fVImpl : V.FG) {x₀ : κ' → R}
    (m1 : 1 < m) {F : ℕ → Set R} (hF : ∀ p, ∀ g ∈ F p, g ∈ V ∧ g ∈ W R p)
    (hh : ∀ᶠ p in filterInProof, p % m = 1 → ∃ h ∈ F p, submoduleInProof_2 (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, submoduleInProof_2 (W R p) g = submoduleInProof_2 _ h * submoduleInProof_2 _ (x₀ i))
    (hM : ∀ (I : Type) [Fintype I] [DecidableEq I], CharZeroCondition_3 AlgebraicClosureCarrier Ω R I fun L _ _ _ _ ι => ∃ M : Submodule AlgebraicClosureCarrier L, M.FG ∧
      (∀ g ∈ M, ValuationCondition AlgebraicClosureCarrier t y ι m' c' b' g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in filterInProof, p % m = 1 → SubmoduleSpanCondition W ι p (F p) M) :
    ∃ (r : ℕ) (ψ : Fin r → R) (h : R), LinearIndependent Ω ψ ∧ (∀ i, ψ i ∈ V) ∧ h ≠ 0 ∧
      (∀ c ∈ insert 1 (range x₀), h * c ∈ UniformBounds.aevalIdentity_2 Ω ψ) ∧ ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω),
        CharZeroCondition_3 AlgebraicClosureCarrier Ω R (Λ × Fin r) fun _ _ _ _ _ ι => ValuationCondition AlgebraicClosureCarrier t y ι m' c' b' (g • colIdentity ψ ι) := by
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
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hF p g hg).1
    exact ⟨fun j => ⟨a j, (co m1 l1 (hF p _ hg).2).1 j⟩, rfl⟩
  have all : ∀ N : ℕ, ∃ (n : ℕ) (w : Fin n → (Fin N × Fin r → Fin ν) → Ω) (T : ℕ → Fin n → AlgebraicClosureCarrier), LinearIndependent AlgebraicClosureCarrier w ∧
      (∀ (c : Fin n → AlgebraicClosureCarrier) (I : Type) [Fintype I] [DecidableEq I] (e : Fin N × Fin r ≃ I), CharZeroCondition_3 AlgebraicClosureCarrier Ω R I fun _ _ _ _ _ ι =>
        ValuationCondition AlgebraicClosureCarrier t y ι m' c' b' (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, c i • w i))) ∧ ∀ᶠ p in U, ValuationHeightToolkit.valueGroupInProof (W AlgebraicClosureCarrier p) (T p) = 1 ∧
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
    refine ⟨n, w, T, lw, fun c I _ _ e L' _ _ _ _ ι' subInProof_43 => submoduleIffValuationCondition.1 ?_, hT⟩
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
  obtain ⟨r1, -⟩ := pass (κ := fun p => ValuationSubringOverCondition (W Ω p)) (O := fun p => W Ω p) (fun p => comapInProof_2 (W Ω p))
    (fun p a z => (submoduleIffValuation a.2).1 ((submoduleEqResidue a).trans z)) B w (fun p v => T v.1 p v.2) T'
    (H Ω) (fun N => (hT N).mono fun p h => h.2) J₀
  obtain ⟨u, euImpl⟩ : ∃ u : (Fin r → Fin ν) → Ω, (fun J : Fin r → Fin ν => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) = u := ⟨_, rfl⟩
  have u0 : u J₀ ≠ 0 := fun z => hJImpl ((congrFun euImpl J₀).trans z)
  rw [euImpl] at r1
  have pr := fun N => diagonalEqZero u0 (s0 N) (r1 N)
  have submoduleInProof_684 := pEqZero li (A := ad u J₀) (J := J₀) fun z => by
    obtain ⟨g, -, e⟩ := pr 1
    refine hJImpl ((congrFun e _).trans ?_)
    rw [Pi.smul_apply, permSign, Fin.prod_univ_one]
    exact (congrArg (g • ·) z).trans (smul_zero g)
  obtain ⟨μ, φ, c, valuesInProof_5, hc⟩ := linearIndependentEqInl (Ω := Ω) ψ x₀
  obtain ⟨q, hq, eq⟩ := natDegreeNeEval (Q := AlgebraicClosureCarrier) (n := n) 1 (w 1)
  obtain ⟨a, a0, z1Impl, z2Impl⟩ := updateDistinct (κ := fun p => ValuationSubringOverCondition (W Ω p)) (O := fun p => W Ω p) (fun p => comapInProof_2 (W Ω p))
    (fun p a z => (submoduleIffValuation a.2).1 ((submoduleEqResidue a).trans z)) (H Ω) (fun _ => valueNeZero_267) (fun J : Fin r → Fin ν => q (J ∘ Prod.snd)) (fun _ => hq _) c J₀
    (fun J => (eq T' _).trans (congrFun euImpl J)) u0 (by
      filter_upwards [hT 1, hB, hF', hU hh, hm, hU (pMemIdeal hW Ω R), hU (eventuallyAllMemMem hW ψ), hU (eventuallyAllMemMem hW φ), hU (eventuallyAllMemMem hW x₀), hU (hW.ind Ω R _ _ valuesInProof_5),
        hU (eventuallyAllMemMem hW (Function.uncurry c))] with p hT hB hF' hh hm o m1 prodEqMul maxLeMaxRightMap l2Impl modelInProof
      obtain ⟨o⟩ := o
      have sizeInProof : ∀ x y, c x y ∈ W Ω p := fun x y => modelInProof (x, y)
      obtain ⟨-, u, d, e1, e2⟩ := hT
      obtain ⟨h, h1, h0, hg⟩ := hh hm
      choose g g1 g2 using hg
      have ex : ∀ o : Option κ', ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = o.elim h g ∧ o.elim h g ∈ F p := fun o => by
        cases o with
        | none => exact (hF' h h1).imp fun _ e => ⟨e, h1⟩
        | some i => exact (hF' _ (g1 i)).imp fun _ e => ⟨e, g1 i⟩
      choose a singleIdentity fa using ex
      refine ⟨fun J => u (J ∘ Prod.snd), fun x y => ⟨c x y, sizeInProof x y⟩, fun x => comapInProof_2 _ (a x.1 x.2),
        fun J => (eq (fun v => T v.1 p v.2) _).trans (congrFun e1 _), fun _ _ => rfl, fun z => h0 ?_, fun y' => ?_, fun o j => ?_⟩
      · refine (congrArg (submoduleInProof_2 (W R p)) (singleIdentity none).symm).trans ((submoduleEqComap m1 (a none)).trans (Finset.sum_eq_zero fun j _ => ?_))
        exact (congrArg (· • submoduleInProof_2 (W R p) (ψ j)) (congrFun z (none, j))).trans (zero_smul _ _)
      · obtain ⟨i, l⟩ := y'
        have e3Impl : ∑ l, (∑ x : Option κ' × Fin ν, (a x.1 x.2 : Ω) * c x (i, l)) • φ l = g i - h * x₀ i :=
          (hc (fun x => a x.1 x.2) i).trans (congrArg₂ (fun s t => s - t * x₀ i) (singleIdentity (some i)) (singleIdentity none))
        have i1Impl := (hF p _ (g1 i)).2
        have i2Impl := mul_mem (hF p _ h1).2 (maxLeMaxRightMap i)
        have e4 := (co prodEqMul l2Impl (e3Impl ▸ sub_mem i1Impl i2Impl)).2 (by rw [e3Impl, submoduleIdentity_22 i1Impl i2Impl, submoduleIdentity_6 (hF p _ h1).2 (maxLeMaxRightMap i), g2, sub_self]) l
        rw [submoduleIdentity_18 _ fun x => mul_mem (a x.1 x.2).2 (sizeInProof x (i, l))] at e4
        refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) e4
        exact ((submoduleIdentity_6 (a x.1 x.2).2 (sizeInProof x (i, l))).trans (congrArg₂ (· * ·) (submoduleEqResidue (a x.1 x.2)) (submoduleEqIsLocalRing (sizeInProof x (i, l))))).symm
      · have e3Impl : ∀ J : Fin r → Fin ν, comapInProof_2 (W Ω p) (u (J ∘ Prod.snd)) = d * auxTerm (B p) J := fun J =>
          (congrFun e2 _).trans (congrArg (d * ·) (Fin.prod_univ_one _))
        simp only [e3Impl]
        exact mulEqZero_43 d (B p) (e := comapInProof_2 (W Ω p) ∘ a o) (hB.2.1 ⟨a o, (singleIdentity o).symm ▸ fa o, rfl⟩) J₀ j)
  have eyImpl : ∀ i, ∑ j, a (some i, j) • ψ j = (∑ j, a (none, j) • ψ j) * x₀ i := fun i =>
    sub_eq_zero.1 ((hc a i).symm.trans (Finset.sum_eq_zero fun l _ => by rw [z1Impl, zero_smul]))
  have sp := fun o => sumMemSubmodule_5 ψ u0 (e := fun j => a (o, j)) (z2Impl o)
  refine ⟨r, _, ∑ j, a (none, j) • ψ j, submoduleInProof_684, fun i => sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
    fun z => a0 (funext fun x => ?_), ?_, fun Λ _ _ => ?_⟩
  · rcases x with ⟨_ | i, j⟩
    · exact Fintype.linearIndependent_iff.1 li (fun j => a (none, j)) z j
    · exact Fintype.linearIndependent_iff.1 li (fun j => a (some i, j)) ((eyImpl i).trans (by rw [z, zero_mul])) j
  · rintro _ (rfl | ⟨i, rfl⟩)
    · rw [mul_one]
      exact sp none
    · rw [← eyImpl]
      exact sp (some i)
  obtain ⟨g, g0Impl, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, g0Impl, fun L _ _ _ _ ι finrankEqSubmodule => ?_⟩
  have g1 := subInProof_6 _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι finrankEqSubmodule
  beta_reduce at g1
  rw [e, map_smul, permSignEqMatrix] at g1
  have e2 : colIdentity (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [colIdentity, map_sum, map_smul]
  show ValuationCondition AlgebraicClosureCarrier t y ι m' c' b' (g • colIdentity (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1

theorem idealMemAdjoin {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {n m : ℕ} (e : Fin n ≃ σ)
    {D : σ → Derivation k K K} {g : K} (h : GT.Regular (D ∘ e) m g) : g ∈ ratFuncSubmodule D m := submoduleIff_5.2 fun O o => by
  obtain ⟨a, u, rfl⟩ := h O o.1 o.2
  refine ⟨fun i => u (e.symm i), fun i => (u _).2, ?_⟩
  have e1 : (Matrix.of fun i j => (D ∘ e) i (u j : K)).det = evalInProof D fun i => (u (e.symm i) : K) := by
    refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self e _)
    ext a b
    exact congrArg (fun x => D (e a) (u x : K)) (e.symm_apply_apply b).symm
  rw [e1, map_mul, map_pow]
  exact mul_le_mul_left (O.valuation_le_one a) _

end UniformPoints.AllUncountableTheory.V
