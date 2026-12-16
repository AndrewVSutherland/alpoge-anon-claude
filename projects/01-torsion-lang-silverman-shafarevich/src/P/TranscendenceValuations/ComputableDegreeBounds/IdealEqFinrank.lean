import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.ComputableDegreeBounds.Val

set_option autoImplicit false
namespace UniformPoints.IrreducibleOrFactorSubsetSdiffTheory
open MvPolynomial IntermediateField Set
open Filter hiding map
theorem idealEqFinrank (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (factorialBound : UniformBounds.NumberFieldFinrankCondition_2) (uniformPoints_16 : UniformPoints.AddSubgroupPreCondition) (uniformPoints_31 : UniformPoints.IsAlgClosedLangCondition) (mvPolynomialIffValuation : UniformPoints.ValuationSubringComapCondition) (aMemE : UniformPoints.AlgebraMapAlgCondition) (uniformPoints_30 : UniformPoints.AdjoinRangeCondition_5) : UniformPoints.IntermediateFieldCondition_2 := by
  intro E R kl m C N s r κ e ξ η f ⟨tendstoGtAtTop, m0, pairIdentity, hη, hf⟩
  by_contra no
  replace no := not_exists.1 no
  obtain ⟨Ω, F, L, _, _, _, _, _, _, _, _, _, _, φ, e, κ, ξ, rfl, rfl, rfl, mapMulMulNeZeroEq, relIntermediateField, hMonomialEqMemHomogeneousSubmodule⟩ := tow κ e ξ
  obtain ⟨W, χ, η, f, rfl, rfl, hCod, hχ⟩ := derivationEqTop φ κ ξ (fun o => (hη o).2) hf
  have h1 : ∀ c, φ.comp (algebraMap F L) c = χ (algebraMap F W c) := fun c => by rw [hχ]; rfl
  have cf : ∀ (σ : Type) [Fintype σ] (Q : MvPolynomial σ F), ∀ᶠ n in atTop, subringMvPolynomial_2 n (Sum.elim (φ ∘ algebraMap F L ∘ κ) (pre (φ ∘ algebraMap F L ∘ algebraMap Ω F ∘ e) n))
      (map (φ.comp (algebraMap F L)) Q) := fun σ _ => ((aMemE F L φ _ κ).2 σ).2 _ relIntermediateField
  have lang : LangImpl Ω E := by_contra fun q => by
    obtain ⟨b, hb⟩ := (uniformPoints_16 E Ω ℂ ((φ.comp (algebraMap F L)).comp (algebraMap Ω F)) e).2 mapMulMulNeZeroEq q
    obtain ⟨n, n1, n2Impl, toNNRealSubmodule⟩ := (hb.and ((kl.2 b).2.and (eventually_ge_atTop b))).exists
    exact no n (.inr (.inr (.inr ⟨b, toNNRealSubmodule, by omega, by rw [n2Impl]; exact n1⟩)))
  have ind : AlgebraicIndependent F fun i => f (some i) / f none := algebraicIndependent_iff.2 fun A q => by_contra fun u => (cf _ A).exists.elim fun n c =>
    no n (.inl ⟨_, fun z => u (MvPolynomial.map_injective _ (RingHom.injective _) (z.trans (map_zero _).symm)), c, (evalEqMatrix χ h1 _ (fun i => (map_div₀ χ _ _).symm) A).2 q⟩)
  have gt : GT.GeneralType F W := inrGeneralType vEqZero factorialBound hCod (fun o => vanishingIdealIff χ (Sum.forall.2 ⟨fun i => ⟨algebraMap F _ (κ i), (h1 _).symm⟩, fun i => ⟨⟨_, subset_adjoin F _ ⟨i, rfl⟩⟩, rfl⟩⟩) (hη o).1)
    ((_root_.map_ne_zero χ).1 pairIdentity) ind m0 fun fg D isHomogeneousIdentity o => by_contra fun q => by
      obtain ⟨n, hn⟩ := (uniformPoints_30 F W χ _ κ s r η m (f o) _ hCod relIntermediateField (mvPolynomialIffValuation F W fg _ _ D isHomogeneousIdentity inferInstance m m0 _ q)).exists
      subst hχ
      exact no n (.inr (.inl ⟨o, hn⟩))
  have pxImpl : ∀ i j, mvPolynomialEqAeval N (φ ∘ algebraMap F L ∘ κ) (φ ∘ algebraMap F L ∘ algebraMap Ω F ∘ e) i j = φ.comp (algebraMap F L) (mvPolynomialEqAeval N κ (algebraMap Ω F ∘ e) i j) := fun i j => by
    simp only [mvPolynomialEqAeval, map_sum, map_mul]
    rfl
  have e1 := fun i => evalEqMatrix (k := F) (φ.comp (algebraMap F L)) (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) _ (pxImpl i)
  have e2 := evalEqMatrix φ (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) ξ (z := φ ∘ ξ) fun _ => rfl
  have w := uniformPoints_31 E Ω F L inferInstance lang (Submodule.span Ω (range κ)) (Submodule.fg_span (finite_range κ)) _ ξ hMonomialEqMemHomogeneousSubmodule (fun P p => by
    obtain ⟨n, c⟩ := (cf _ P).exists
    obtain ⟨i, hi⟩ : ∃ i, ¬ aeval (mvPolynomialEqAeval N κ (algebraMap Ω F ∘ e) i) P = 0 := not_forall.1 fun q => no n (.inr (.inr (.inl ⟨_, c, .inr ⟨mt (e2 P).1 p, fun i _ => (e1 i P).2 (q i)⟩⟩)))
    refine ⟨_, fun j => Submodule.sum_mem _ fun l _ => ?_, fun Q q => by_contra fun u => ?_, hi⟩
    · rw [mul_comm, Function.comp_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · obtain ⟨n, c, l⟩ := ((cf _ Q).and (eventually_ge_atTop i)).exists
      exact no n (.inr (.inr (.inl ⟨_, c, .inl ⟨(e2 Q).2 q, i, l, mt (e1 i Q).1 u⟩⟩)))) W gt
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (w.le (f (some ⟨0, tendstoGtAtTop⟩) / f none).2)
  have : algebraMap F W c = f (some ⟨0, tendstoGtAtTop⟩) / f none := Subtype.ext hc
  exact ind.transcendental ⟨0, tendstoGtAtTop⟩ (this ▸ isAlgebraic_algebraMap c : IsAlgebraic F (f (some ⟨0, tendstoGtAtTop⟩) / f none))
end UniformPoints.IrreducibleOrFactorSubsetSdiffTheory
