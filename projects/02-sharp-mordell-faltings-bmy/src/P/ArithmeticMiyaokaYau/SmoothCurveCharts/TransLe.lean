import P.ArithmeticMiyaokaYau.SmoothCurveCharts.IntegralField
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.MvPolynomialField
import P.ArithmeticMiyaokaYau.ResidueFieldModels.HtIsFunctionField

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open Scheme (CoeffEvalCondition)
open scoped ENNReal NNReal TensorProduct

namespace transLe
variable {E : Type} [Field E] [NumberField E] (C : SmoothCurve E) {d : Derivation E C.field C.field} {t : C.field}

theorem bijectiveGtSmoothCurve (k : SchemeBranchSmoothCurveIntegralData) (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field => s • power E m (D E _ t) :=
  have := (k.mvPolynomialInProof_17 E C.field (k.uniformMordellCountSharpEqRoot E C).1.1).1 t ht
  (k.powers E C.field (k.uniformMordellCountSharpEqRoot E C).1.1 t m ⟨ht, inferInstance⟩).1

theorem uniformMordellCountSharpEqRoot (k : SchemeBranchSmoothCurveIntegralData) (ht : Transcendental E t) (d1 : d t = 1) (m : ℕ) (φ : C.field) :
    (φ • power E m (D E _ t) ∈ C.submoduleField_3 ∅ m ↔ CoeffEvalCondition d m φ) ∧ ∀ (v : AbsoluteValue E ℝ) (O : ValuationSubring E),
      (∀ a, a ∈ O ↔ v a ≤ 1) → (IsLogarithmic (φ • power E m (D E _ t)) v ↔ LogImpl d O m φ) := by
  obtain ⟨d', -, h2, h3, -, h4⟩ := Scheme.mvPolynomialField k.toCMFieldPropertiesCentreSmoothCurve E C t ht
  obtain rfl : d = d' := Derivation.ext fun a => by
    rw [← Derivation.liftKaehlerDifferential_comp_D, h2 a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D, d1, smul_eq_mul, mul_one]
  refine ⟨h3 m φ, fun v O hO => ⟨fun h W hW => h4 m φ v h W fun a => (hW a).trans (hO a), fun h W hW => ?_⟩⟩
  obtain ⟨c, hc, u, rfl⟩ := h W fun a => (hW a).trans (hO a).symm
  exact ⟨c, hc, u, by rw [h2 u, smul_smul, Scheme.mvPolynomialField.smoothCurveIdentity, smul_smul, div_eq_inv_mul]⟩

theorem idealIffSubmodule (k : SchemeBranchSmoothCurveIntegralData) (ht : Transcendental E t) (d1 : d t = 1) (m : ℕ) {n : ℕ} (s : Fin n → C.field) :
    Submodule.span E (.range fun j => s j • power E m (D E _ t)) = C.submoduleField_3 ∅ m ↔
      ∀ φ, CoeffEvalCondition d m φ ↔ φ ∈ Submodule.span E (.range s) := by
  have hb := bijectiveGtSmoothCurve C k ht m
  have h : ∀ φ, φ • power E m (D E _ t) ∈ Submodule.span E (.range fun j => s j • power E m (D E _ t)) ↔
      φ ∈ Submodule.span E (.range s) := fun φ => by
    simp only [Submodule.mem_span_range_iff_exists_fun, ← smul_assoc, ← Finset.sum_smul]
    exact exists_congr fun a => hb.1.eq_iff
  rw [SetLike.ext_iff, hb.2.forall]
  exact forall_congr' fun φ => by rw [h, (uniformMordellCountSharpEqRoot C k ht d1 m φ).1]; exact iff_comm

end transLe
open transLe

theorem transLe : BoundedDegreeCondition_16 := by
  intro k hb E _ _ C d t m h ht d1 _ hm
  refine ⟨fun hV n s γ γ' h1 h2 h3 h4 => hV n t s γ γ' ht h1.1 ((idealIffSubmodule C k ht d1 m s).2 h1.2)
    (fun v => ⟨(h2 v).1, fun i σ hσ => (k.fieldInProof_3 ..).trans_le ((h2 v).2 i σ hσ)⟩)
    (fun v => ⟨(h3 v).1, fun i => ((uniformMordellCountSharpEqRoot C k ht d1 m _).2 v.1 _ ((hb E).1 v)).2 ((h3 v).2 i)⟩) h4,
    fun hV n t' s γ γ' ht' h0 h1 h2 h3 h4 => ?_⟩
  obtain ⟨c, c0, hc⟩ := Scheme.htIsFunctionField k.toCMFieldPropertiesCentreSmoothCurve E C m t' t hm ht' ht
  have hs : ∀ a : Fin n → E, ∑ j, a j • (s j * c) = (∑ j, a j • s j) * c := fun a => by
    simp only [Finset.sum_mul, smul_mul_assoc]
  refine hV n (fun j => s j * c) γ γ' ⟨h0.map' (LinearMap.mulRight E c)
    (LinearMap.ker_eq_bot.2 (mul_left_injective₀ c0)), (idealIffSubmodule C k ht d1 m _).1 ?_⟩
    (fun v => ⟨(h2 v).1, fun i σ hσ => ?_⟩) (fun v => ⟨(h3 v).1, fun i => ?_⟩) h4
  · simpa only [← (hc _).1] using h1
  · rw [hs, ← (hc _).2]
    exact (h2 v).2 i σ hσ
  · rw [hs, ← (uniformMordellCountSharpEqRoot C k ht d1 m _).2 v.1 _ ((hb E).1 v), ← (hc _).1]
    exact (h3 v).2 i

end Arithmetic.Parshin.SchemeSetting
