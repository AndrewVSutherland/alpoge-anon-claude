module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.HomogeneousGtAeval

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointConditionCondition
open MvPolynomial

variable {S : UltrafilterTendstoTendstoCharZero} {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem aevalEqAlgebraMap_2 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Finite σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  have := Fintype.ofFinite σ
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem evalIdentity_111 {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {x y : Fin (S.r + 1) → S.E}
    {u : S.E} (h : (fun l => eval x (w l)) = u • y) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ}
    (hF : F.IsHomogeneous d) : eval x (bind₁ w F) = u ^ d * eval y F := by
  change aeval x (bind₁ w F) = u ^ d * aeval y F
  have h' : (fun i => aeval x (w i)) = u • y := h
  rw [aeval_bind₁, h', aevalEqAlgebraMap_2 hF]

omit [Algebra S.k K] [IsScalarTower S.k S.E K] in
theorem aevalIdentity_316 {κ : Type} (c : κ → S.E) (P : MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ)
    (u : Fin (S.r + 1) → K) :
    aeval u (aeval (Sum.elim X fun i => C (c i)) P : MvPolynomial (Fin (S.r + 1)) S.E) =
      aeval (Sum.elim u fun i => algebraMap S.E K (c i)) P := by
  rw [← AlgHom.restrictScalars_apply ℤ, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun s => ?_)
  rcases s with i | i <;> simp

variable (S) in
theorem homogeneousRestrictScalars_2 (H : Set (S.G.Point S.E)) (f : K →ₐ[S.E] L) {X : S.G.Point K} (h : S.MvPolynomialIsHomogeneousCondition_8 H X) :
    S.MvPolynomialIsHomogeneousCondition_8 H (S.G.map S.homogeneous (f.restrictScalars S.k) X) := by
  intro q e hq hvan
  have h1 := h q e hq hvan
  obtain ⟨u, hu, hrep⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange
    (S.G.pointGtHIdentityGt S.homogeneous (f.restrictScalars S.k) (LogForms.Point.repInProof X))
    (LogForms.Point.repInProof (S.G.map S.homogeneous (f.restrictScalars S.k) X))
  rw [hrep, aevalEqAlgebraMap_2 hq]
  have h2 : aeval (fun l => (f.restrictScalars S.k) (X.1.rep l)) q = f (aeval X.1.rep q) := by
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  rw [h2, h1, map_zero, mul_zero]

variable (S) in
theorem constInProof_5 (H : Set (S.G.Point S.E)) {s : S.G.Point S.E} (hs : s ∈ H) : S.MvPolynomialIsHomogeneousCondition_8 H (S.const K s) := by
  have h0 : S.MvPolynomialIsHomogeneousCondition_8 H s := fun q e hq hvan => hvan s hs
  have h1 := homogeneousRestrictScalars_2 S H (Algebra.ofId S.E K) h0
  have h2 : (Algebra.ofId S.E K).restrictScalars S.k = IsScalarTower.toAlgHom S.k S.E K := AlgHom.ext fun _ => rfl
  rwa [h2] at h1

omit [IsScalarTower S.k S.E K] in
theorem pMemH {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    {δ : S.G.Point M} {H : AddSubgroup (S.G.Point S.E)} (hH : S.supportMatrix δ = H) {X : S.G.Point K}
    (hX : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) X) {p : S.G.Point S.E} (hp : X.Specialises S.E p) : p ∈ H := by
  have h : S.MvPolynomialIsHomogeneousCondition_8 (S.supportMatrix δ) p := fun q e hq hvan => hp q e hq (hX q e hq (by rwa [← hH]))
  have h' : p ∈ S.supportMatrix δ := (S.supportMatrixIffSpecialises δ p).1 h
  rwa [hH] at h'

variable {x : Fin (S.r + 1) → S.E} {ζ : Fin (S.r + 1) → K} {J : AddSubgroup (S.G.Point K × S.G.Point S.E)}

theorem constMemJ
    (hJImpl : ∀ (Q : S.G.Point K) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.SrcCompatAevalIffTgtData (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.Point S.E, q.SrcCompatAevalIffTgtData (fun l => eval x (a l)) ∧ (Q, q) ∈ J) (c : S.G.Point S.E) :
    (S.const K c, c) ∈ J := by
  obtain ⟨b, hb, hcb⟩ := LogForms.Point.SrcCompatAevalIffTgtData.interiorInProof (LogForms.Point.repInProof c)
  have hc : (S.const K c).SrcCompatAevalIffTgtData fun l => aeval ζ (C (c.1.rep l)) := by
    simp only [aeval_C]
    exact S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (LogForms.Point.repInProof c)
  obtain ⟨q, hq, hJq⟩ := hJImpl _ _ hc b hb (by simpa using hcb)
  have hq' : q.SrcCompatAevalIffTgtData c.1.rep := by simpa using hq
  rwa [LogForms.Point.SrcCompatAevalIffTgtData.ext hq' (LogForms.Point.repInProof c)] at hJq

omit [IsScalarTower S.k S.E K] in
theorem jMembership
    (hJImpl : ∀ (Q : S.G.Point K) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.SrcCompatAevalIffTgtData (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.Point S.E, q.SrcCompatAevalIffTgtData (fun l => eval x (a l)) ∧ (Q, q) ∈ J)
    {Z : S.G.Point K} {p : S.G.Point S.E} (hZImpl : Z.SrcCompatAevalIffTgtData ζ) (hp : p.SrcCompatAevalIffTgtData x) {o : Fin (S.r + 1)} (hΛ : S.ω.Λ o = ∅)
    (hxo : x o = 1) : (Z, p) ∈ J := by
  obtain ⟨q, hq, hJq⟩ := hJImpl Z (fun l => X l) (by simpa using hZImpl) o hΛ (by simp [hxo])
  have hq' : q.SrcCompatAevalIffTgtData x := by simpa using hq
  rwa [LogForms.Point.SrcCompatAevalIffTgtData.ext hq' hp] at hJq

end Corollaries.LogCotangent.PointConditionCondition
