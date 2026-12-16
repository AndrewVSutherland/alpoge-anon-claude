import P.PadicFrobeniusMethod.FrobeniusDeformations.PdK
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ConstantCoeffPowerSeries
import P.PadicFrobeniusMethod.EffectiveSizeLevels.IdealIdentityMove
import P.PadicFrobeniusMethod.FrobeniusDeformations.MvPolynomialTop
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.FrobeniusMatrices
open Matrix X
abbrev MvPolynomialTopCondition_171 : Prop := ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 4)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} e => matrixInProof_18 p e.H e.μ ⊤
theorem idealIdentityMono (ty : MvPolynomialTopCondition_4) (fb : MvPolynomialTopCondition_2) (idealIdentity : MvPolynomialTopCondition_6) : MvPolynomialTopCondition_171 := PureShimura.PadicFrobenius.X.ExponentiationCondition.up ( (mvPolynomialMono (mvPolynomialTop_12 ty fb idealIdentity)).mono fun _ ⟨_, h⟩ => h)
theorem coprimeOneLeftObta (W : MvPolynomialTopCondition_171) (psImpl : PrimeLiftCondition) : MvPolynomialTopCondition_141 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( W.mono fun {_ _ p _} e W ok M c a ha O _ j φ t N a' ha' κ hκ B _ i ψ β φ' x x' G G' Γ Z
    P l st bi f1 f2 f3Impl ⟨φ₁, l₁, b⟩ ⟨φ₀, l₀, b'⟩ u pr z f => by
  intro β₀ ⟨x₂, Y₂, t₂, s⟩
  have o := submoduleInProof_18.phiReplace e ha' l₀
  obtain ⟨x₁, Y₁, m₁, t₁, f₁⟩ := W.existsIdealSpan_5 o (pderivEqTotalDegree W.hp.1 W.hp.2 P) x' z f
  obtain ⟨rfl, rfl⟩ := W.extIffOneApplyNeEq o (pderivEqTotalDegree W.hp.1 W.hp.2 t.1) (isRegularDet t.1.1 (mvPolynomialInProof_73 pr.up β₀)) (ringHomMapDetGt m₁ β₀ (idealBound _)) (idealSpan_5 t₁ β₀ (idealBound _))
    (by rw [← Matrix.map_mul]; exact kerRange f₁ _) (t₂ φ₀).1 (t₂ φ₀) (matrixIffEval_2 (dvdZeroMatrixIff t.1 s))
  obtain ⟨G₁, b₁, -⟩ := ((W.ch _ _ _ o).2.1 B ψ x₁ P l).1
  rw [← Matrix.map_mul] at s
  have := ok.toEToP M c a ha O j φ t N a' ha' κ hκ φ' (β.comp x) (β.comp x₁) (G.map β) (G₁.map β) ((Y₁ * Γ).map β) f1 f2
    ⟨φ₁, l₁, ringHomCompAssoc b β f3Impl⟩ ⟨φ₀, l₀, ringHomCompAssoc b₁ β f3Impl⟩ (hmapImpl u β)
    (mvPolynomialInProof_41 (coeffMemW pr.mvPolynomialNeAeval ((((W.ch _ _ _ o).2.1 B ψ x' P l).2 _ b').2.2 _ _ _ b₁ t₁)) β f3Impl) (kerRange f₁ β) s
  rw [← bi] at this
  exact ⟨x₁, Y₁, submoduleNilCons t₁, fun k q h => powDvdA st (psImpl p 0 O φ W.hp.1 t.1 t.2.1).2.2.2.2.2.2.2.1.1 k _ (unfoldSearchProcedureGt β q ▸ this k q h)⟩)
theorem depGtMono_2 (W : MvPolynomialTopCondition_171) (twoPosMono : MvPolynomialTopCondition_27) : MvPolynomialTopCondition_32 := PureShimura.PadicFrobenius.ToLocCondition_2.up ( (W.depGt (mvPolynomialToLoc_2 twoPosMono)).mono fun {_ _ p _} e ⟨W, _, twoPosMono⟩ r ok M c a ha a' ha' N κ f f' Γ k k' j d
    ⟨x₂, Y₂, t₂, s⟩ up hk ⟨Z, z, subringInProof_8, hZImpl⟩ jd i u π hi hu hπ => by
  obtain ⟨finsuppAntidiagIffDegree, iA, -, ad⟩ := twoPosMono r
  obtain ⟨u', π', hu', hπ', pd', -⟩ := ad d j jd
  obtain rfl : u = u' := Subtype.ext (hu.trans hu'.symm)
  obtain rfl : π = π' := Subtype.ext (hπ.trans hπ'.symm)
  obtain ⟨k1Impl, k2Impl⟩ := hk k (Or.inl rfl)
  obtain ⟨k1', matrixIdentity_41⟩ := hk k' (Or.inr rfl)
  obtain ⟨φ₀, l₀⟩ := submoduleInProof_18.existsMatrixLift e ha'
  have o := submoduleInProof_18.phiReplace e ha' l₀
  have := pd'.2.2.1
  have E := W.valuationLtOne _ _ this pd'.2.2.2.1
  have le : ∀ (v : r.A d) z, v.1 = p * z → Ideal.span {v} ≤ (Ideal.span {(p : r.O)}).comap (r.A d).subtype := fun v z h =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ⟨z, h⟩)
  obtain ⟨Z', hZ'⟩ : ∃ Z' : MatrixMvPolynomialCondition _ (r.A d), ∀ c, (Z' c).1 = r.τ.1 ^ j * Z c := ⟨fun c => ⟨_, finsuppAntidiagIffDegree (by omega) (hZImpl c)⟩, fun _ => rfl⟩
  have e1 : (ex e.H (π • Z') * Γ.map i).map (r.A d).subtype = ex e.H ((p : r.O) • Z) * Γ.map r.ι := by
    rw [Matrix.map_mul, E.expIdentity_6, ← hi, show (r.A d).subtype ∘ (π • Z') = (p : r.O) • Z from funext fun c =>
      show π.1 * (Z' c).1 = p * Z c by rw [hπ, hZ', mul_assoc, ← mul_assoc _ _ (Z c), ← mul_pow, Units.inv_mul, one_pow, one_mul]]
    rfl
  obtain ⟨Z₁, z₁, f₁⟩ := E.left (Γ := (k'⁻¹ * Γ * k).map i) (Z := Z') pd'.2.1 (IsAdicComplete.le_jacobson_bot _ pd'.2.2.2.2.1) (aevalIdentity_7 k1' i)
    (kerRange matrixIdentity_41 i) (fun c h => z c fun q => h (Subtype.ext (by rw [hZ', q, mul_zero]; rfl))) (by
      rw [← Matrix.map_mul, mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet k1'), Matrix.map_mul, ← mul_assoc]
      exact mulEqSubmodule (fun s t h => Subtype.ext ((congrFun₂ e1 s t).trans (subringInProof_8 s t h))) (kerRange k2Impl i))
  obtain ⟨x', Y, m₁, t₁, f₂⟩ := W.existsIdealSpan_5 o pd' (i.comp f') z₁ f₁
  have U := isRegularDet r.ringHomDFunLike.1.1 (mvPolynomialInProof_73 (mvPolynomialInProof_115 (isAlgebraicValuation k1') up k1Impl) r.ι)
  have polynomialEqMvPolynomial : ∀ t ev, r.subringInProof_10 d t ev → ev.comp (i.comp MvPowerSeries.C) = e.ι := fun t ev h => RingHom.ext fun c =>
    (congrArg ev (Subtype.ext (DFunLike.congr_fun hi (MvPowerSeries.C c)))).trans (h.2.2.1 c (iA d _))
  rw [← hi] at t₂ s U ⊢
  have f₃ := kerRange f₂ (r.A d).subtype
  rw [Matrix.map_mul] at f₃
  obtain ⟨rfl, rfl⟩ := W.extIffOneApplyNeEq o (pderivEqTotalDegree W.hp.1 W.hp.2 r.ringHomDFunLike.1) U (ringHomMapDetGt m₁ _ (le π _ hπ)) (idealSpan_5 t₁ _ (le u _ hu)) f₃ (t₂ φ₀).1 (t₂ φ₀)
    (matrixIffEval_2 (dvdZeroMatrixIff r.ringHomDFunLike.1 s))
  have s' : matrixPowerSeries e N a a' κ ((r.A d).subtype.comp (i.comp MvPowerSeries.C)) ((r.A d).subtype.comp (i.comp f))
      ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) := by rw [Matrix.map_mul]; exact s
  exact ⟨x', Y, m₁, submoduleNilCons t₁, s', fun t ev h => ok.proveClosedDistanceConstraints M c a ha a' ha' N κ _ _ _
    (polynomialEqMvPolynomial t ev h ▸ bindEqAlgebraMap_2 ev (mapZeroMapPow _ Subtype.val_injective (dvdZeroMatrixIff r.ringHomDFunLike.1 s')))⟩)
end PureShimura.PadicFrobenius.FrobeniusMatrices
