import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleSourceData
import P.ShafarevichVarieties.LocalTrivialisations.Lift

set_option autoImplicit false
open Filter Topology
namespace ProjectiveVarieties.Hodge
namespace InlIdentityReprCondition
variable {n a : ℕ} {Z Y : submonoidInProof_2 n} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} {c : EtaleCoordinates n Z.M}

theorem matrixNeZero_3 (pl : EtaleCoordinatesSourceCondition_3) (h : EtaleCoordinatesSourceCondition_2 a Z Γ) (hc : SourceChartAtCondition c) {x : Z.M} (m : x ∈ c.source) : (arithmeticEqMvPolynomial (toP c (c x))).det ≠ 0 :=
  (pow_ne_zero_iff h.1.ne').1 (left_ne_zero_of_mul ((pl n a Z Γ h).1 c x hc m).2.1)

theorem mvPolynomialEqSubtype (pl : EtaleCoordinatesSourceCondition_3) (cl : ContinuousSurjectiveCondition) (h : ChartMvPolynomialChartAtSourceData a Z Γ Y π Ω) (hc : SourceChartAtCondition c) {y : Y.M} (m : π y ∈ c.source) :
    ContinuousAt (fun w => (arithmeticEqMvPolynomial (toP c (c (π w)))).det * Ω w) y := by
  obtain ⟨-, -, k₁, k₂, -⟩ := cl n a Z Γ Y π Ω h
  obtain ⟨c', m', u⟩ := k₁ c y m
  obtain ⟨h', k, -⟩ := k₂ c' c u
  have e : ∀ d : EtaleCoordinates n Y.M, toPDet 1 Ω d = toPDet_2 Ω d := fun d => funext fun z => by rw [toPDet, toPDet_2, pow_one]
  have p : EtaleCoordinatesSourceCondition_2 1 Y Ω := ⟨one_pos, fun w => ⟨(pow_ne_zero_iff h.inrGt_2.1.ne').1 ((h.pow w).trans_ne (h.inrGt_2.2 _).1),
    (h.top w).imp fun d l => ⟨l.1, l.2.1, (e d).symm ▸ l.2.2⟩⟩⟩
  have q : DifferentiableAt ℂ (toPDet 1 Ω c') (c' y) := Filter.Eventually.self_of_nhds ((pl n 1 Y Ω p).1 c' y (h' hc) m').1
  refine (q.continuousAt.comp (c'.continuousAt m')).congr ?_
  filter_upwards [c'.open_source.mem_nhds m'] with w l
  rw [Function.comp_apply, toPDet, pow_one, c'.left_inv l, (k _ (c'.map_source l)).2.2.1, (u w l).2]
end InlIdentityReprCondition

theorem liftBijMap : MvPolynomialEvalCondition_2 → EtaleCoordinatesSourceCondition_3 → ContinuousSurjectiveCondition → SubmonoidConditionSubmonoidCondition_3 := by
  intro _ pl cl n a Z Γ Y π Ω h Z₀ Γ₀ Y₀ π₀ Ω₀ Φ h₀ ⟨ρ, r⟩
  have k₀ := (cl n a Z₀ Γ₀ Y₀ π₀ Ω₀ h₀).1
  refine InlIdentityReprCondition.lift Φ k₀ (cl n a Z Γ Y π Ω h).1 h₀.pow h.pow h₀.bij h.bij (fun x => (r x).1)
    (fun x => (pow_ne_zero_iff h.inrGt_2.1.ne').1 (left_ne_zero_of_mul ((r x).1.trans_ne (h.inrGt_2.2 _).1))) fun y => ?_
  obtain ⟨c₀, c, a₀, a₁, m₀, m, k⟩ := (r (π₀ y)).2
  refine ⟨fun x => (arithmeticEqMvPolynomial (toP c (c x))).det, InlIdentityReprCondition.matrixNeZero_3 pl h.inrGt_2 a₁ m, fun w e => InlIdentityReprCondition.mvPolynomialEqSubtype pl cl h a₁ (e.symm ▸ m),
    ((k.comp k₀.continuousAt).mul (InlIdentityReprCondition.mvPolynomialEqSubtype pl cl h₀ a₀ m₀)).congr ?_⟩
  filter_upwards [k₀.continuousAt.preimage_mem_nhds (c₀.open_source.mem_nhds m₀)] with w l
  have d := InlIdentityReprCondition.matrixNeZero_3 pl h₀.inrGt_2 a₀ l
  simp only [Function.comp_apply, Pi.mul_apply]
  field_simp

end ProjectiveVarieties.Hodge
