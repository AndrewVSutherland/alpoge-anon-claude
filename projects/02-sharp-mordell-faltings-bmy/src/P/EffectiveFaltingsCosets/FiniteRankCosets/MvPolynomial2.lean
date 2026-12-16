module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialHomogeneousCondition
public import P.EffectiveFaltingsCosets.FiniteRankCosets.RelativeInequalityAtMemO
public import P.EffectiveFaltingsCosets.FiniteRankCosets.ExistsValuationSubringAlgebraMap

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace MvPolynomialHomogeneousCondition_2
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}

theorem aMemO_3 {L : Type} [Field L] (O : ValuationSubring L) {a : L} {n : ℕ} (hn : n ≠ 0) (h : a ^ n ∈ O) :
    a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff hn).1 h

theorem hMembership_5 {T : MvPolynomialGroupMapIdDualNumberData ρ} (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.CommGroupTopologicalSpaceOpenData b) {L : Type} [Field L] [Algebra k L]
    {O : ValuationSubring L} {G : ω.GroupLaw} (e : T.Pt L ≃+ G.Point L) (he : ∀ P x, (e P).SrcCompatAevalIffTgtData x ↔ T.SrcCompatAevalIffTgtData P x)
    {H : AddSubgroup (G.Point L)} (hH : ∀ P x, P.SrcCompatAevalIffTgtData x → (P ∈ H ↔ IntegralAtImpl ω.Λ O x)) {Q : T.Pt L}
    {j : Fin (r + 1)} {z : Fin (r + 1) → L} (hj : T.CommGroupTopologicalSpaceOpenData j) (hz : T.RelativeInequalityAt Q j z) (hO : ∀ l, z l ∈ O) :
    e Q ∈ H := by
  have h1 : z j = 1 := (T.relativeInequalityAtIff hz).1
  have hOneNeZeroIdentity : (e Q).SrcCompatAevalIffTgtData z := (he Q z).2 ⟨j, by rw [h1]; exact one_ne_zero, by rwa [h1, inv_one, one_smul]⟩
  exact (hH _ _ hOneNeZeroIdentity).2 ⟨j, (hΛ j).2 hj, by rw [h1]; exact one_ne_zero, fun l => by rw [h1, div_one]; exact hO l⟩

theorem relativeInequalityAtMemO_3 {T : MvPolynomialGroupMapIdDualNumberData ρ} (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.CommGroupTopologicalSpaceOpenData b) {L : Type} [Field L]
    [Algebra k L] {O : ValuationSubring L} {G : ω.GroupLaw} (e : T.Pt L ≃+ G.Point L)
    (he : ∀ P x, (e P).SrcCompatAevalIffTgtData x ↔ T.SrcCompatAevalIffTgtData P x) {H : AddSubgroup (G.Point L)}
    (hH : ∀ P x, P.SrcCompatAevalIffTgtData x → (P ∈ H ↔ IntegralAtImpl ω.Λ O x)) {Q : T.Pt L} (hQ : e Q ∈ H) :
    ∃ o y, T.RelativeInequalityAt Q o y ∧ ∀ l, y l ∈ O := by
  obtain ⟨w, hw⟩ : ∃ w, (e Q).SrcCompatAevalIffTgtData w := ⟨(e Q).1.rep, (e Q).1.rep_nonzero, (e Q).1.mk_rep⟩
  obtain ⟨o, ho, hwo, hwO⟩ := (hH _ _ hw).1 hQ
  obtain ⟨j, hwjImpl, hat⟩ := (he Q w).1 hw
  refine ⟨o, _, T.smul (u := w j / w o) ((hΛ o).1 ho) hat (by simp [field]), fun l => ?_⟩
  have : ((w j / w o) • (w j)⁻¹ • w) l = w l / w o := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [this]
  exact hwO l

end MvPolynomialHomogeneousCondition_2

open MvPolynomialHomogeneousCondition_2 in
theorem mvPolynomialInProof_503 : MvPolynomialHomogeneousCondition_2 := by
  intro k _ r ι ρ hρ T hT t X r' ι' ρ' hLamBound_4 T' φ hφ ω G hΛ he
  classical
  obtain ⟨T₁, h₁⟩ := mvPolynomialInProof_306 k r' ι' ρ' hLamBound_4 ω G
  obtain ⟨T₂, h₂⟩ := ofMulIdentity hT X T' φ hφ
  obtain ⟨T₃, h₃⟩ := relativeInequalityAtMemO_2 X T' φ hφ
  obtain ⟨filterEmb, h₄⟩ := existsValuationSubringAlgebraMap_5 X T' φ hφ
  refine ⟨T₁ ∪ T₂ ∪ T₃ ∪ filterEmb, fun L _ _ O hO n P x y hn hx hy hny => ?_⟩
  obtain ⟨H, hH⟩ := h₁ L O fun c hc => hO c (by simp [hc])
  obtain ⟨e, he⟩ := he L
  obtain ⟨Q, u, hPQ, j, z, hj, hz, hzO⟩ := h₂ L O (fun c hc => hO c (by simp [hc])) ((φ L).symm (e.symm P))
  have hQ : e (φ L Q) ∈ H := hMembership_5 hΛ e he hH hj hz hzO
  have hsum : P = e (φ L Q) + e (φ L (X.submoduleLeSum (.ofMul u))) := by
    rw [← map_add, ← map_add, ← hPQ]
    simp
  have hnuImpl : e (φ L (X.submoduleLeSum (.ofMul (u ^ n)))) ∈ H := by
    have ht : e (φ L (X.submoduleLeSum (.ofMul u))) = P - e (φ L Q) := by
      rw [hsum, add_sub_cancel_left]
    rw [ofMul_pow, map_nsmul, map_nsmul, map_nsmul, ht, nsmul_sub]
    exact H.sub_mem ((hH _ _ hy).2 hny) (H.nsmul_mem hQ n)
  obtain ⟨o, y', hy', hByIdentity_24⟩ := relativeInequalityAtMemO_3 hΛ e he hH hnuImpl
  have hunit : ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O := fun i => by
    obtain ⟨h1, h2⟩ := h₄ L O (fun c hc => hO c (by simp [hc])) (u ^ n) o y' hy' hByIdentity_24 i
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, ← inv_pow] at h1 h2
    exact ⟨aMemO_3 O hn h1, aMemO_3 O hn h2⟩
  obtain ⟨j', z', hj', hz', hSuccIdentity_2⟩ := h₃ L O (fun c hc => hO c (by simp [hc])) u hunit
  have hP : P ∈ H := by
    rw [hsum]
    exact H.add_mem hQ (hMembership_5 hΛ e he hH hj' hz' hSuccIdentity_2)
  exact (hH _ _ hx).1 hP

end Corollaries.LogCotangent
