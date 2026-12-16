import P.TranscendenceValuations.ResidueMaps.UniformBoundsCondition
import P.TranscendenceValuations.ResidueMaps.UniformBounds
import P.TranscendenceValuations.ResidueMaps.CenterInvariant2

set_option autoImplicit false
noncomputable section
namespace UniformBounds.algebraMapInProof_160
open IntermediateField Set Filter
open UniformBoundedness.ReductionModP (filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open DynamicalSetting (AlgebraicClosureCarrier)

section
open UniformBoundedness.ReductionModP.J
variable {k Ω R L L' τ κ I I' : Type} [Field k] [Field Ω] [Field R] [Field L] [Field L'] [Algebra Ω R] [Algebra Ω L] [Algebra k L]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] {μ : submoduleInProof_69 Ω R} {t : τ → Ω} {y : κ → R}
  {ι : I → R →ₐ[Ω] L} {m c l : ℕ} {b : Fin l → Ω} {g : L}

variable (k μ t y ι m c b) in
def submoduleInProof_624 : Submodule k L where
  carrier := {g | SubringSubalgebraCondition_4 k μ t y ι m c b g}
  add_mem' p q D hD O hO π hπ := by
    rw [add_mul]
    exact (p D hD O hO π hπ).add (q D hD O hO π hπ)
  zero_mem' D _ O hO π _ := by
    rw [zero_mul]
    exact (submoduleInProof_104 D m _ k hO.2).zero_mem
  smul_mem' a g p D hD O hO π hπ := by
    rw [smul_mul_assoc]
    exact (submoduleInProof_104 D m _ k hO.2).smul_mem a (p D hD O hO π hπ)
theorem submoduleIff_71 : g ∈ submoduleInProof_624 k μ t y ι m c b ↔ SubringSubalgebraCondition_4 k μ t y ι m c b g := Iff.rfl

theorem hDFieldRange (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) [CharZero k] [Algebra k Ω] [Algebra Ω L'] [Algebra k L'] [IsScalarTower k Ω L] [IsScalarTower k Ω L']
    [Fintype I'] [DecidableEq I'] {D₀ : κ → Derivation Ω R R} (subIsSymm : EvenAevalIdentityValuationData k μ t y D₀) {ι' : I' → R →ₐ[Ω] L'} (e : I ≃ I') (α : L →ₐ[Ω] L')
    (hα : ∀ i a, α (ι i a) = ι' (e i) a) (finrankEqSubmodule : PadicAlgClCondition ι) (subInProof_43 : PadicAlgClCondition ι') (fg : IntermediateFieldCharZeroCondition k L) (tb : IsTranscendenceBasis k (Z t y ι))
    (h : SubringSubalgebraCondition_4 k μ t y ι m c b g) : SubringSubalgebraCondition_4 k μ t y ι' m c b (α g) := by
  intro D' hD' O hO π' hπ
  have le : ⨆ i, (ι' i).fieldRange ≤ α.fieldRange := iSup_le fun i => by
    rintro _ ⟨a, rfl⟩
    exact ⟨ι (e.symm i) a, (hα _ a).trans (congrArg (fun j => ι' j a) (e.apply_symm_apply i))⟩
  have sj : Function.Surjective α := fun x => le (subInProof_43.1.ge mem_top)
  have em := subIsSymm.inv I I' L L' ι e.symm (AlgEquiv.ofBijective α ⟨α.toRingHom.injective, sj⟩) O finrankEqSubmodule
  have condInr : (fun i => ((AlgEquiv.ofBijective α ⟨α.toRingHom.injective, sj⟩ : L ≃ₐ[Ω] L') : L →ₐ[Ω] L').comp (ι (e.symm i))) = ι' :=
    funext fun i => AlgHom.ext fun a => (hα _ a).trans (congrArg (fun j => ι' j a) (e.apply_symm_apply i))
  rw [condInr] at em
  replace em : μ I' L' ι' O = μ I L ι (O.comap (α : L →+* L')) := em
  obtain ⟨π, rfl⟩ := sj π'
  have eqv : (O.valuation.comap (α : L →+* L')).IsEquiv (O.comap (α : L →+* L')).valuation :=
    Valuation.isEquiv_iff_val_le_one.2 fun {a} => (O.valuation_le_one_iff _).trans ((O.comap (α : L →+* L')).valuation_le_one_iff a).symm
  have un : IooCarrierCondition (O.comap (α : L →+* L')) π := ⟨fun z => hπ.1 (by rw [z, map_zero]), eqv.lt_one_iff_lt_one.1 hπ.2.1,
    fun a p => (eqv a π).1 (hπ.2.2 _ (eqv.lt_one_iff_lt_one.2 p))⟩
  have o := (isDiscreteValuationRingMembership O hO.1 (α : L →+* L')).resolve_left fun a => by
    have p : O.valuation (α π⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (a π⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 hπ.1)] at p
    exact p.not_gt hπ.2.1
  obtain ⟨D, hD, -⟩ := (vEqZero k L fg _ _ tb).1
  have := hD.totalDegreeEqAeval_2
  obtain ⟨ε, hz⟩ : ∃ ε : τ ⊕ I × κ ≃ τ ⊕ I' × κ, ∀ a, α (Z t y ι a) = Z t y ι' (ε a) :=
    ⟨Equiv.sumCongr (Equiv.refl τ) (e.prodCongr (Equiv.refl κ)), fun a => by
      rcases a with a | ⟨i, a⟩
      · exact α.commutes _
      · exact hα i _⟩
  have key : ∀ u : τ ⊕ I × κ → L, evalInProof D' (fun a => α (u (ε.symm a))) = α (evalInProof D u) := by
    intro u
    have e1 : evalInProof (D' ∘ ε) (α.restrictScalars k ∘ u) = evalInProof D' (fun a => α (u (ε.symm a))) := by
      refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self ε _)
      ext a b
      exact congrArg (fun x => D' (ε a) (α (u x))) (ε.symm_apply_apply b).symm
    have e2 : evalInProof (D' ∘ ε) (α.restrictScalars k ∘ Z t y ι) = 1 := valuationLeOne_18 fun a b =>
      ((congrArg (D' (ε a)) (hz b)).trans (hD'.dual _ _)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)
    rw [← e1, evalIdentity_30 (du := hD.dual) (j := α.restrictScalars k) (D' ∘ ε) u, e2, one_mul]
    rfl
  obtain ⟨u, hu, l⟩ := h D hD _ ⟨o, fun a => by
    show α.restrictScalars k (algebraMap k L a) ∈ O
    rw [AlgHom.commutes]
    exact hO.2 a⟩ π un
  obtain ⟨β, hβ, -, eβ⟩ := valuationDistinct (algebraMap Ω L ∘ b) (O.comap (α : L →+* L'))
  beta_reduce at l
  rw [← eβ, ← map_pow, ← map_pow, ← map_mul] at l
  obtain ⟨⟨a, ha⟩, singleIdentity⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 l
  replace singleIdentity : a * (β ^ c * evalInProof D u ^ m) = g * π ^ (m - m ⌈/⌉ μ I L ι (O.comap (α : L →+* L'))) := singleIdentity
  rw [em, ← map_pow α, ← map_mul α, ← singleIdentity]
  refine ⟨fun a => α (u (ε.symm a)), fun _ => hu _, ?_⟩
  have l : O.valuation (α β) ≤ ht (algebraMap Ω L' ∘ b) O := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [map_one, map_one]
      exact oneBound_2 _ _
    · exact (congrArg O.valuation (α.commutes (b i))).trans_le (heightBound (algebraMap Ω L' ∘ b) O i)
  rw [key, map_mul α, map_mul α, map_pow α, map_pow α, map_mul, map_mul, map_pow, map_pow]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (mul_le_mul' (pow_le_pow_left' l c) le_rfl)

end

open Submodule UniformBounds.KerSubtypeAndTheory.submoduleInProof_105 in
theorem uniformBounds_74 (pow : UniformBounds.NumberFieldSubfieldCondition) (aevalEqSpan : UniformBounds.SubmoduleSubalgebraCondition_3) : UniformBounds.SubalgebraAckMembershipCondition_3 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ permInProof_13 tb isHomogeneousIdentity aMemIntermediateField gt
  obtain ⟨W, hW⟩ := UniformBoundedness.RelativeReductionModP.isIntegralIdeal (k := AlgebraicClosureCarrier)
  obtain ⟨m, m1, c, l, b, E, V, F, fVImpl, subalgebraInProof_4, MvPolynomialCardCondition_5, -, valuationLtOne, hF, h⟩ := aevalEqSpan Ω R τ κ t y D μ permInProof_13 tb isHomogeneousIdentity aMemIntermediateField gt W hW
  obtain ⟨r, ψ, li, rfl⟩ := linearIndependentMemSubmodule fVImpl
  refine ⟨m, by omega, c, l, r, b, ψ, fun i => valuationLtOne _ (subset_span ⟨i, rfl⟩), fun n L _ _ _ _ ι hι => ?_⟩
  obtain ⟨M, ptsImage, hM, ev⟩ := h (Fin n) L ι hι
  have r1 := regMemBot permInProof_13
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R isHomogeneousIdentity.fg aMemIntermediateField L (Fin n) ι hι
  have r2 : subringPadicAlgCl AlgebraicClosureCarrier R := regMemBot (permInProof_13.trans isHomogeneousIdentity.fg)
  have addBound : subringPadicAlgCl AlgebraicClosureCarrier L := regMemBot (permInProof_13.trans fL)
  obtain ⟨e, cardInProof_2, e0⟩ := (Submodule.ne_bot_iff E).1 subalgebraInProof_4
  have mem : ∏ i, ι i e ∈ span Ω (M : Set L) := by
    obtain ⟨k1Impl, -, k3, k4⟩ := UniformBoundedness.RelativeReductionModP.evalEqPow W hW Ω L
    have fr : ∃ᶠ p in filterInProof, p % m = 1 := idealNeZero m1
    obtain ⟨p, p1, ⟨⟨o⟩, -⟩, p3Impl, primrecGtPair, primrecGt, mulVecAddMulVecSmul⟩ := (fr.and_eventually (k1Impl.and ((k3 _ (finite_singleton (∏ i, ι i e))).and
      ((k4 _ _ (fg_span (finite_singleton (∏ i, ι i e))) (intermediateFieldInProof_20 ptsImage)).1.and ((hW.mem R e).and ev))))).exists
    refine primrecGtPair.2.2 ?_ (mem_span_singleton_self _)
    rw [p3Impl.1, image_singleton, span_singleton_le_iff_mem]
    have := mulVecAddMulVecSmul p1 _ rfl (subset_span ⟨fun _ => e, fun _ => (hF p e).1 cardInProof_2 primrecGt, rfl⟩)
    refine span_mono ?_ this
    rintro a ⟨-, g, intermediateFieldInProof_7, rfl⟩
    exact ⟨g, subset_span intermediateFieldInProof_7, rfl⟩
  obtain ⟨a, elimInProof_8, a0⟩ := centerInvariant ψ ι (ind _ ψ li) (MvPolynomialCardCondition_5 cardInProof_2) e0 M (fun g hg => (hM g hg).2) mem
  exact ⟨a, (hM _ elimInProof_8).1, a0⟩


open UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv in
theorem uniformBounds_166 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (pow : UniformBounds.NumberFieldSubfieldCondition) (pullIdentity : UniformBounds.CharZeroIsAlgClosedCondition_3) (aevalEqSpan : UniformBounds.SubmoduleSubalgebraCondition_3) : UniformBounds.SubalgebraAckMembershipCondition_2 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ permInProof_13 tb hD aMemIntermediateField gt
  have : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := UniformBoundedness.RelativeReductionModP.isIntegralIdeal (k := AlgebraicClosureCarrier)
  obtain ⟨m, m1, c, l, b, E, V, F, fVImpl, e0, MvPolynomialCardCondition_5, top, valuationLtOne, hF, hM⟩ := aevalEqSpan Ω R τ κ t y D μ permInProof_13 tb hD aMemIntermediateField gt W hW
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
        SubringSubalgebraCondition_4 AlgebraicClosureCarrier μ t y ι m c b (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, s i • w i))) ∧ ∀ᶠ p in U, ValuationHeightToolkit.valueGroupInProof (W AlgebraicClosureCarrier p) (T p) = 1 ∧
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
    refine ⟨n, w, T, lw, fun s I _ _ e L' _ _ _ _ ι' subInProof_43 => submoduleIff_71.1 ?_, hT⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha, e1⟩ := hw i
    rw [← e1, permProdCongrRight]
    refine sum_mem fun π _ => zsmul_mem ?_ _
    obtain ⟨α, hα⟩ := mp L' I ι' ((Equiv.prodCongrRight π).trans e).toEmbedding subInProof_43
    have g1 := hDFieldRange vEqZero gt ((Equiv.prodCongrRight π).trans e) α hα finrankEqSubmodule subInProof_43 (permInProof_13.trans fL) (isTranscendenceBasisElim tb (hEvalEqBy κ y hD.tb)) (intermediateFieldInProof_7 _ ha).1
    rw [homogeneousSubmoduleEqPow] at g1
    simp only [hα] at g1
    exact submoduleIff_71.2 g1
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
  refine ⟨m, by omega, c, l, r, b, _, ⟨tendstoGtAtTop, submoduleInProof_684, top'⟩, fun i => valuationLtOne _ (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)),
    fun Λ _ _ => ?_⟩
  obtain ⟨g, g0Impl, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, g0Impl, fun L _ _ _ _ ι finrankEqSubmodule => ?_⟩
  have g1 := subInProof_6 _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι finrankEqSubmodule
  beta_reduce at g1
  rw [e, map_smul, permSignEqMatrix] at g1
  have e2 : colIdentity (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [colIdentity, map_sum, map_smul]
  show SubringSubalgebraCondition_4 AlgebraicClosureCarrier μ t y ι m c b (g • colIdentity (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1


theorem uniformBounds_100 : UniformBounds.UniformBoundsCondition_7 := fun vEqZero _ pow _ pullIdentity aevalEqSpan => ⟨uniformBounds_166 vEqZero pow pullIdentity aevalEqSpan, uniformBounds_74 pow aevalEqSpan⟩

end UniformBounds.algebraMapInProof_160
