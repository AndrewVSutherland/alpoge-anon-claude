import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace hdiffHspan

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem mvPolynomialEqTop {X : Model L K} {b : Fin (X.M + 1)} {n : ℕ} {z : Fin n → K}
    (hgen : ∀ w ∈ X.chartImpl b, KaehlerDifferential.D L K w ∈
      Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))) :
    Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i)) = ⊤ := by
  set N := Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation L K, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  obtain ⟨a, s, ha, hs, -, rfl⟩ := evalDistinct_3 X b w
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv]
  exact N.add_mem (N.smul_mem _ (N.smul_mem _ (hgen s hs))) (N.smul_mem _ (hgen a ha))

end hdiffHspan

theorem hdiffHspan : LiftEtaleCoordinatesCondition_3 := by
  intro hdiff hgen L K _ _ _ _ X n b q z htrImpl hmax hspanImpl
  obtain ⟨τ, hτ⟩ := htrImpl
  obtain ⟨hHdiff_3, hKaehlerDifferentialIdentity⟩ := (hdiff L K n).1 τ hτ.1
  have hli : LinearIndependent K (fun i => KaehlerDifferential.D L K (τ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have h := congrArg (hHdiff_3 a).liftKaehlerDifferential hc
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, hKaehlerDifferentialIdentity] using h
  obtain ⟨hMeasurableConditionIdentity_4⟩ : Nonempty (Module.Basis (Fin n) K Ω[K⁄L]) :=
    ⟨Module.Basis.mk hli ((hdiff L K n).2.1 τ hτ).1.ge⟩
  have hc : ∀ w ∈ X.chartImpl b, ∃ c : Fin n → K, (∀ i, c i ∈ X.localRingImpl b q) ∧
      KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i) :=
    fun w hw => hgen L K X n b q z hmax hspanImpl w (aMemLocalRing q hw)
  have htop := hdiffHspan.mvPolynomialEqTop (b := b) (z := z) fun w hw => by
    obtain ⟨c, -, h⟩ := hc w hw
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hLinearIndependentIdentity_20 : LinearIndependent K (fun i => KaehlerDifferential.D L K (z i)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge
      (Module.finrank_eq_card_basis hMeasurableConditionIdentity_4).symm
  obtain ⟨elimInProof_5, hbz⟩ : ∃ elimInProof_5 : Module.Basis (Fin n) K Ω[K⁄L],
      ∀ i, elimInProof_5 i = KaehlerDifferential.D L K (z i) :=
    ⟨Module.Basis.mk hLinearIndependentIdentity_20 htop.ge, fun i => Module.Basis.mk_apply hLinearIndependentIdentity_20 htop.ge i⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin n → Derivation L K K,
      ∀ a w, D a w = elimInProof_5.coord a (KaehlerDifferential.D L K w) :=
    ⟨fun a => (elimInProof_5.coord a).compDer (KaehlerDifferential.D L K), fun _ _ => rfl⟩
  have hDz : ∀ a i, D a (z i) = if a = i then 1 else 0 := by
    intro a i
    rw [hD, ← hbz, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have hcoefImpl : ∀ w ∈ X.chartImpl b, ∀ i, D i w ∈ X.localRingImpl b q := by
    intro w hw i
    obtain ⟨c, hcmImpl, h⟩ := hc w hw
    rw [hD, h, map_sum]
    simp_rw [map_smul, ← hD, hDz]
    simpa using hcmImpl i
  refine ⟨D, ⟨hDz, fun w => ?_⟩, ?_⟩
  · refine (elimInProof_5.sum_repr (KaehlerDifferential.D L K w)).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [hbz, hD, Module.Basis.coord_apply]
  · rintro p hpq i w ⟨s, hs, hMulMemAdjoin⟩
    have hs0 := dNeZero hs
    have key : D i w = (s : K)⁻¹ * (D i ((s : K) * w) - w * D i (s : K)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    have hw : w ∈ detLog p := ⟨s, hs, hMulMemAdjoin⟩
    rw [key]
    exact detLogIffSubring.1 ((detLog p).mul_mem (localRingMembership hs) ((detLog p).sub_mem
      (localRingInclusion hpq (hcoefImpl _ hMulMemAdjoin i))
      ((detLog p).mul_mem hw (localRingInclusion hpq (hcoefImpl _ s.2 i)))))

end Arithmetic.GeneralTypeModels
