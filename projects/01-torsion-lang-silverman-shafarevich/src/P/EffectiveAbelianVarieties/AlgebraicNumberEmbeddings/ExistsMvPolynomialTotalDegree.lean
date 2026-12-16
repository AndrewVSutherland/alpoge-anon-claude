import P.EffectiveAbelianVarieties.AnalyticCones.TransLt
import P.EffectiveAbelianVarieties.AnalyticCones.MvPolynomialMemIdealIdentity
import P.EffectiveAbelianVarieties.AnalyticCones.ZMemRange
import P.EffectiveAbelianVarieties.AnalyticCones.PadicAlgClEqOne
import P.EffectiveAbelianVarieties.AnalyticCones.FinitePlaceIsUnramifiedIn
import P.EffectiveAbelianVarieties.AnalyticCones.NDistinct
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ValueEqZero

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module
noncomputable section
namespace ThetaConstants.repEqZero

variable {K M : snocLast} {A B C : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A}

theorem zIdentity_85 [NumberField K] (Y : Finset AlgebraicNumbers) :
    ∃ m, ∀ g : DualCondition K, PrimeAlgebraicNumbersCondition_5 m g.1 → ∀ z ∈ Y, g.1 z = z := by
  have f := finitePlaceIsUnramifiedIn (N := (AlgebraicNumberSetting.submoduleMatrix_2 (Y : Set AlgebraicNumbers)).comap (DualCondition K).subtype) ⟨Y, fun _ a => a⟩
  let E₀ := fun w : MatrixSubmoduleArithmeticAction K => (isMaximalIdeal w).some
  refine ⟨f.toFinset.sup fun w => (E₀ w).p, fun g ⟨p, hp, e, lt, i⟩ => by_contra fun c => ?_⟩
  let E : RankMatrixCondition (PadicAlgClNormedFieldTheory.isPrimeIffEval (e.comp (algebraMap K AlgebraicNumbers))) := ⟨p, e, fun _ => Iff.rfl⟩
  have a := Finset.le_sup (f := fun w => (E₀ w).p) (f.mem_toFinset.2 ⟨g, ⟨E, i⟩, c⟩)
  have b := ((E₀ _).valuationIff_4 _).1 ((E.valuationIff_4 p).2 dvd_rfl)
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (E₀ _).prime.out hp.out] at b
  exact (b ▸ a).not_gt lt

theorem KerIsOfFinAddOrderRangeKerData.evalDistinct (h : KerIsOfFinAddOrderRangeKerData A X π) (σ : DualCondition K) (a) : ∃ a', σ • π a = π a' := by
  obtain ⟨n, n0, k⟩ := nDistinct h a
  obtain ⟨a', e⟩ := h.gEqInl (σ • π a) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n, Nat.pos_of_ne_zero n0, by rw [← smul_comm, k, smul_zero]⟩)
  exact ⟨a', e.symm⟩

theorem KerIsOfFinAddOrderRangeKerData.starIdentity (h : KerIsOfFinAddOrderRangeKerData A X π) {j : ℕ} {P : AllData.MatrixMvPolynomialMatrixZeroLocus A} (p : 2 ^ j • P = 0) : ∃ a, π a = P :=
  h.gEqInl P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, p⟩)

theorem KerIsOfFinAddOrderRangeKerData.existsMvPolynomialTotalDegree [NumberField K] [NumberField M] (h : KerIsOfFinAddOrderRangeKerData A X π) : ∃ m, ∀ σ : DualCondition K, PrimeAlgebraicNumbersCondition_5 m σ.1 →
    ∀ (j : ℕ) (P : AllData.MatrixMvPolynomialMatrixZeroLocus A), 2 ^ j • P = 0 → σ • P = P := by
  obtain ⟨S, hS⟩ := AlgebraicNumberSetting.MatrixMvPolynomialMatrixZeroLocus.mvPolynomialMemIdealIdentity M
  obtain ⟨m₁, h₁⟩ := zIdentity_85 (K := K) S
  obtain ⟨m₂, h₂⟩ := X.avImpl.existsMvPolynomialTotalDegree
  obtain ⟨n, n0, hn⟩ := h.ker.2
  obtain ⟨k, c, hc, d⟩ := ComplexTori.T.GcdPosOfPosLeftGcdDvdLeftTheory.zMemRange (r := 2) n n0
  refine ⟨max m₁ m₂, fun σ i j P p => ?_⟩
  obtain ⟨a, rfl⟩ := h.starIdentity p
  let D : AllData.MatrixMvPolynomialMatrixZeroLocus A →+ AllData.MatrixMvPolynomialMatrixZeroLocus A := DistribSMul.toAddMonoidHom _ σ - AddMonoidHom.id _
  have hD : ∀ P, D P = σ • P - P := fun _ => rfl
  rw [← sub_eq_zero, ← hD]
  refine valueEqZero_582 π D hc d (aIdentity_19 (by positivity)) (fun j a p => ?_) j a p
  obtain ⟨a', e⟩ := h.evalDistinct σ a
  obtain ⟨γ, hγ⟩ : ∃ γ : DualCondition M, σ.1 = γ.1 :=
    ⟨⟨σ.1, hS _ (h₁ σ (transLt_2 i (le_max_left ..)))⟩, rfl⟩
  have u := h.overSpec γ σ hγ a a' e
  rw [h₂ γ (hγ ▸ transLt_2 i (le_max_right ..)) j _ (by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h.ker.1 ((map_nsmul π _ _).trans p))] at u
  rw [hD, e, ← map_sub, ← map_nsmul]
  exact hn _ (QuotientAddGroup.eq_iff_sub_mem.1 u.symm)

end ThetaConstants.repEqZero

end
